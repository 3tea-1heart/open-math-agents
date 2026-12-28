import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H2_R1
import Mathlib

-- Composed from the merged reduction and its child proofs.

/-! Threshold split of H2 of OeisA215926.conjecture_1.R1.H1.R1.H2.R3.H2.R1 at b = 325; the finite range is checked by computation. -/

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H2_R1_H2_R1

open OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H2_R1
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop := ∀ b : ℕ, 300 < b → b ≤ 325 → Odd b → 1 < b → b.primeFactors.card = 6 → 1 + σ 1 (b ^ 2) ≠ 2 * b ^ 2

def H2 : Prop := ∀ b : ℕ, 325 < b → Odd b → 1 < b → b.primeFactors.card = 6 → 1 + σ 1 (b ^ 2) ≠ 2 * b ^ 2

theorem H1_holds : H1 := by
  intro b hlo hhi
  interval_cases b <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H2_R1.H2 := by
  intro hA hB b hlo
  by_cases hle : b ≤ 325
  · exact hA b (by omega) hle
  · exact hB b (by omega)

end OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H2_R1_H2_R1


namespace Child0

theorem result : OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H2_R1_H2_R1.H1 := OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H2_R1_H2_R1.H1_holds

end Child0

namespace Child1

/-!
No odd almost perfect square with six distinct prime factors.
Credit: @mjkang-estrella.

Original conjecture by Michel Marcus: https://oeis.org/A215926
The prime-support reduction by @TianXyousa:
https://github.com/lefttosolve2/open-math-agents/blob/ad758a4f24f68c46a63370b4f246c6e420652d80/reductions/OeisA215926.conjecture_1.R1.H1.R1.H2.R3.lean
The split at 300 by @walterreade and further split at 325:
https://github.com/lefttosolve2/open-math-agents/blob/ad758a4f24f68c46a63370b4f246c6e420652d80/reductions/OeisA215926.conjecture_1.R1.H1.R1.H2.R3.H2.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/ad758a4f24f68c46a63370b4f246c6e420652d80/reductions/OeisA215926.conjecture_1.R1.H1.R1.H2.R3.H2.R1.H2.R1.lean

Following Shnoudi's theorem on odd almost perfect numbers and its use of
abundancy, coprimality and the residue restriction on divisors of sigma:
https://lifeofresearch.com/articles/144/files/152/Shnoudi_prime_factors_odd_almost_perfect.pdf
We use a different search for the six-prime case and verify it entirely
in Lean, including the enumeration.

The state records fixed prime-power factors (product x, divisor sum y),
a list l of powers with unknown exponents, and k missing primes. The
known part's abundancy is between v/u and r/w. If k is positive and
q is the first missing prime, then v/(2u-v) < q, and q ≤ 2kw/(2w-r)
when that denominator is positive. The upper bound uses only a union
bound on the reciprocal contributions and integrality. Otherwise, for
k = 0, the gap 2w-r times u is at most w.

Interleave choosing a new prime with increasing or fixing an exponent.
Only necessary tests are performed, even for primality. A Python model
selected the subtree roots and depths below to bound peak memory. Lean
checks every split and all the subtrees. No table of primes is assumed.
-/

namespace Six
private abbrev L := List (ℕ × ℕ)
private def S (p d : ℕ) := (p*d-1)/(p-1)

private def put (p d : ℕ) : L → L
  | [] => [(p,d)]
  | (q,e)::l => if p*d ≤ q*e then (p,d)::(q,e)::l else (q,e)::put p d l

private def a : L → ℕ
  | [] => 1
  | (_,d)::l => d*a l
private def b : L → ℕ
  | [] => 1
  | (p,d)::l => S p d*b l
private def A : L → ℕ
  | [] => 1
  | (p,_)::l => (p-1)*A l
private def B : L → ℕ
  | [] => 1
  | (p,_)::l => p*B l

private inductive Task where
  | main (k lo x y : ℕ) (l : L)
  | scan (k lo hi x y : ℕ) (l : L)

private inductive Next where
  | done
  | fail
  | one (u : Task)
  | two (u v : Task)

open Next Six.Task

private def sample : ℕ :=
  1075639854050361487600663318008069417399380764938702196200393734476242901232629567865700990662399626766235

private def good (s : ℕ) := s%8==1 || s%8==7

private def splitExp (k lo x y : ℕ) : L → Next
  | [] => fail
  | (p,d)::l =>
    let s := S p d
    let child := main k lo x y (put p (d*p*p) l)
    if good s && good (Nat.gcd s sample) && Nat.gcd (x*(d*a l)) s == 1 then
      two child (main k lo (x*d) (y*s) l)
    else one child

private def tryPrime (k lo hi x y : ℕ) (l : L) : Next :=
  if hi < lo then done
  else if lo < hi then
    let m := (lo+hi)/2
    two (scan k lo m x y l) (scan k (m+1) hi x y l)
  else if Nat.gcd lo (Nat.factorial (min (lo-1) 199)) == 1 && Nat.gcd lo y == 1 then
    one (main k (lo+1) x y (put lo (lo*lo) l))
  else done

private def visit (k lo x y : ℕ) (l : L) : Next :=
  let u := x*a l
  let v := y*b l
  let w := x*A l
  let r := y*B l
  let m := 2*u-v
  let g := 2*w-r
  if m == 0 then done
  else if k == 0 then
    if w < g*u then done else if l.isEmpty then
      if m == 1 then fail else done
    else splitExp k lo x y l
  else if g == 0 then splitExp k lo x y l
  else
    let t := max lo (v/m+1)
    let j := 2*k*w/g
    if j < t then done
    else if l.isEmpty || (decide (1 < k) && decide (10*m*w < 11*u*g)) ||
        decide (j-t ≤ max 3 (6*(k-1))) then tryPrime (k-1) t j x y l
    else splitExp k lo x y l

private def step : Task → Next
  | main k lo x y l => visit k lo x y l
  | scan k lo hi x y l => tryPrime k lo hi x y l

private def check : ℕ → Task → Bool
  | 0, _ => false
  | j+1,t => match step t with
    | done => true
    | fail => false
    | one u => check j u
    | two u v => check j u && check j v

private def Atom (p d D : ℕ) :=
  2 ≤ p ∧ (∃ e, d=p^e) ∧ p*p ≤ d ∧ ∃ t : ℕ, D=d*(p*p)^t

private lemma seq {p d : ℕ} (hp : 2 ≤ p) (hd : ∃ e, d=p^e) :
    (p-1)*S p d + 1 = p*d := by
  obtain ⟨e,rfl⟩ := hd
  unfold S
  rw [← pow_succ',← Nat.geomSum_eq hp]
  rw [mul_comm]
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using geom_sum_mul_add (p-1) (e+1)

private lemma atomS {p d D : ℕ} (h : Atom p d D) :
    (p-1)*S p d + 1 = p*d ∧ (p-1)*S p D + 1 = p*D ∧ d ∣ D ∧ 0 < d ∧ d ≤ D := by
  obtain ⟨hp,hd,hlo,t,rfl⟩ := h
  have h0 : 0 < p := by omega
  have hd0 : 0 < d := (Nat.mul_pos h0 h0).trans_le hlo
  refine ⟨seq hp hd,seq hp ?_,dvd_mul_right _ _,hd0,Nat.le_mul_of_pos_right _ (by positivity)⟩
  obtain ⟨e,rfl⟩ := hd
  exact ⟨e+2*t,by rw [pow_add,pow_mul,pow_two]⟩

private lemma atomRat {p d D : ℕ} (h : Atom p d D) :
    S p d * D ≤ d*S p D ∧ D ≤ S p D ∧ (p+1)*D ≤ p*S p D ∧
    (p-1)*S p D ≤ p*D := by
  obtain ⟨h₁,h₂,_,hd,hdD⟩ := atomS h
  have h' : 0 < p-1 := by have := h.1;omega
  have hp : p-1+1=p := by omega
  have e : S p D + p*D = p*S p D + 1 := by
    nlinarith only [h₂,congrArg (· * S p D) hp]
  have he : D ≤ S p D := by
    apply Nat.le_of_mul_le_mul_left _ h'
    nlinarith only [congrArg (· * D) hp,h₂,hdD,hd]
  refine ⟨?_,he,?_,by omega⟩
  · apply Nat.le_of_mul_le_mul_left _ h'
    nlinarith only [congrArg (· * D) h₁,congrArg (· * d) h₂,hdD]
  · have hlt : D < S p D := by
      by_contra! hi
      have hD : 1 < D := by have := h.1; nlinarith [h.2.2.1]
      rw [←he.antisymm hi] at e
      omega
    nlinarith only [e,hlt]

private lemma atomNext {p d D : ℕ} (h : Atom p d D) :
    D=d ∨ Atom p (d*p*p) D := by
  obtain ⟨hp,hd,hu,t,rfl⟩ := h
  cases t with
  | zero => left;simp
  | succ t =>
    right
    have hpos : 0 < d := by nlinarith
    refine ⟨hp,?_,?_,t,by rw [pow_succ'];ring⟩
    · obtain ⟨e,rfl⟩ := hd
      exact ⟨e+1+1,by rw [pow_succ,pow_succ]⟩
    · rw [mul_assoc]
      exact Nat.le_mul_of_pos_left _ hpos

private def Active : L → ℕ → ℕ → Prop
  | [],X,Y => X=1 ∧ Y=1
  | (p,d)::l,X,Y =>
    ∃ D v w, Atom p d D ∧ Active l v w ∧ X = D*v ∧ Y = S p D*w

private lemma Active.add {p d D X Y : ℕ} {l : L} (hl : Active l X Y) (h : Atom p d D) :
    Active (put p d l) (D*X) (S p D*Y) := by
  induction l generalizing X Y with
  | nil =>
    rw [put,Active]
    exact ⟨D,_,_,h,hl,rfl,rfl⟩
  | cons t l ih =>
    obtain ⟨q,e⟩ := t
    rw [put]
    split
    · rw [Active];exact ⟨D,_,_,h,hl,rfl,rfl⟩
    · rw [Active] at hl ⊢
      obtain ⟨E,v,w,he,hh,rfl,rfl⟩ := hl
      exact ⟨E,_,_,he,ih hh,by ring,by ring⟩

private lemma Active.ratio {l : L} {X Y : ℕ} (hl : Active l X Y) :
    0 < a l ∧ a l ∣ X ∧ a l ≤ X ∧ A l ≤ X ∧
    b l * X ≤ a l * Y ∧ A l * Y ≤ B l * X := by
  induction l generalizing X Y with
  | nil =>
    rw [Active] at hl
    simp [a,b,A,B,hl.1,hl.2]
  | cons t l ih =>
    obtain ⟨p,d⟩ := t
    rw [Active] at hl
    obtain ⟨D,V,W,h,hh,rfl,rfl⟩ := hl
    obtain ⟨hd,hdiv,hvl,hu,hb,ha⟩ := ih hh
    obtain ⟨_,_,hdD,hd0,hD⟩ := atomS h
    obtain ⟨h₁,_,_,h₂⟩ := atomRat h
    have hdp : p-1 ≤ D := by have := h.1; nlinarith [h.2.2.1]
    rw [a,A,b,B]
    refine ⟨Nat.mul_pos hd0 hd,mul_dvd_mul hdD hdiv,Nat.mul_le_mul hD hvl,
      Nat.mul_le_mul hdp hu,?_,?_⟩
    · rw [mul_mul_mul_comm,mul_mul_mul_comm d]
      exact Nat.mul_le_mul h₁ hb
    · rw [mul_mul_mul_comm,mul_mul_mul_comm p]
      exact Nat.mul_le_mul h₂ ha

private def Rest : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, _, U, V => U=1 ∧ V=1
  | k+1, lo, p, U, V => lo ≤ p ∧ p.Prime ∧
    ∃ D q X Y, Atom p (p*p) D ∧ Rest k (p+1) q X Y ∧ U=D*X ∧ V=S p D*Y

private lemma Rest.basic {k lo p U V : ℕ} (h : Rest k lo p U V) :
    0 < U ∧ U ≤ V ∧ ∀ r ≤ lo, r*V ≤ r*U+k*V := by
  induction k generalizing p lo U V with
  | zero =>
    rw [Rest] at h
    simp [h.1,h.2]
  | succ k ih =>
    rw [Rest] at h
    obtain ⟨hl,hp,D,q,X,Y,hd,ht,rfl,rfl⟩ := h
    obtain ⟨hx,hxy,f⟩ := ih ht
    obtain ⟨_,hs,_,he⟩ := atomRat hd
    have hd0 : 0 < D := (atomS hd).2.2.2.1.trans_le (atomS hd).2.2.2.2
    refine ⟨Nat.mul_pos hd0 hx,Nat.mul_le_mul hs hxy,?_⟩
    intro r hr
    have h₁ : r * S p D ≤ r * D + S p D := by
      have h₂ : p-1+1=p := by have := hp.two_le;omega
      have h₃ := Nat.mul_le_mul_left (p-r) hs
      nlinarith only [congrArg (· * S p D) h₂,he,h₃,
        congrArg (· * S p D) (Nat.sub_add_cancel (hr.trans hl)),
        congrArg (· * D) (Nat.sub_add_cancel (hr.trans hl))]
    nlinarith only [Nat.mul_le_mul_right Y h₁,
      Nat.mul_le_mul_left D (f r (by omega)),Nat.mul_le_mul_right (k*Y) hs]

private lemma Rest.first {k lo p U V : ℕ} (h : Rest (k+1) lo p U V) :
    p < U ∧ (p+1)*U ≤ p*V ∧ p*V ≤ p*U+(k+1)*V := by
  rw [Rest] at h
  obtain ⟨hl,hp,D,q,X,Y,hd,ht,rfl,rfl⟩ := h
  obtain ⟨hx,hxy,_⟩ := ht.basic
  obtain ⟨_,_,hs,_⟩ := atomRat hd
  have hp' := hp.two_le
  refine ⟨lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_right D hx),?_,?_⟩
  · exact lt_of_lt_of_le (by nlinarith : p < p*p) (atomS hd).2.2.2.2
  · rw [←mul_assoc,←mul_assoc p]
    exact Nat.mul_le_mul hs hxy
  · have h : Rest (k+1) p p (D*X) (S p D*Y) := by
      rw [Rest]
      exact ⟨le_rfl,hp,D,q,X,Y,hd,ht,rfl,rfl⟩
    exact h.basic.2.2 p le_rfl

private def OK (n s : ℕ) := 0 < n ∧ s+1=2*n ∧ IsSquare n

private lemma OK.coprime {n s d e : ℕ} (h : OK n s) (hd : d ∣ n) (he : e ∣ s) :
    Nat.gcd d e = 1 := by
  have h₁ := (Nat.gcd_dvd_left d e).trans hd
  have h₂ := (Nat.gcd_dvd_right d e).trans he
  have h₃ := h₁.trans (dvd_mul_left _ 2)
  rw [←h.2.1] at h₃
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h₂).mp h₃)

private lemma OK.good {n s d : ℕ} (h : OK n s) (hd : d ∣ s) : good d = true := by
  have hs : 0 < s := by have := h.1;have := h.2.1;omega
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd hs).ne'
  induction d using induction_on_primes with
  | zero => contradiction
  | one => decide
  | prime_mul p e hp he =>
    have hd' : p ∣ s := (dvd_mul_right _ _).trans hd
    have hp2 : p ≠ 2 := by
      intro E
      subst p
      have := h.2.1
      omega
    have : Fact p.Prime := ⟨hp⟩
    have ht : IsSquare (2:ZMod p) := by
      obtain ⟨b,hb⟩ := h.2.2
      have hx := (ZMod.natCast_eq_zero_iff s p).mpr hd'
      have hz := congrArg (Nat.cast : ℕ → ZMod p) h.2.1
      rw [hb] at hz
      push_cast at hz
      rw [hx,zero_add] at hz
      exact ⟨2*(b:ZMod p),by linear_combination 2*hz⟩
    have ha := (ZMod.exists_sq_eq_two_iff hp2).mp ht
    have h₀ : e ≠ 0 := (Nat.pos_of_dvd_of_pos ((dvd_mul_left _ _).trans hd) hs).ne'
    have h₁ := he ((dvd_mul_left _ _).trans hd) h₀
    simp only [Six.good,Bool.or_eq_true,beq_iff_eq] at h₁ ⊢
    rw [Nat.mul_mod]
    rcases h₁ with h₁|h₁ <;> rcases ha with ha|ha <;> rw [h₁,ha] <;> decide

private structure Data (l : L) (x y X Y : ℕ) : Prop where
  xpos : 0 < x*a l
  xle : x*a l ≤ X
  xhi : x*A l ≤ X
  low : y*b l * X ≤ x*a l * Y
  high : x*A l * Y ≤ y*B l * X

private lemma Active.data {l : L} {X Y x y : ℕ} (hl : Active l X Y) (hx : 0 < x) :
    Data l x y (x*X) (y*Y) := by
  obtain ⟨ha,_,he,hA,hb,hB⟩ := hl.ratio
  refine ⟨Nat.mul_pos hx ha,Nat.mul_le_mul_left x he,Nat.mul_le_mul_left x hA,?_,?_⟩
  · rw [mul_mul_mul_comm,mul_mul_mul_comm x,mul_comm y x]
    exact Nat.mul_le_mul_left _ hb
  · rw [mul_mul_mul_comm,mul_mul_mul_comm y,mul_comm y x]
    exact Nat.mul_le_mul_left _ hB

private lemma Data.pos {l : L} {x y X Y U V : ℕ} (h : Data l x y X Y)
    (he : OK (X*U) (Y*V)) (hv : U ≤ V) : 0 < 2*(x*a l)-y*b l := by
  have hu : 0 < U := Nat.pos_of_mul_pos_left he.1
  have hx : 0 < X := h.xpos.trans_le h.xle
  have hy : Y < 2*X := by
    apply Nat.lt_of_mul_lt_mul_right (a:=U)
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ hv).trans_lt (by have := he.2.1; omega)
  apply Nat.sub_pos_of_lt
  apply Nat.lt_of_mul_lt_mul_right (a:=X)
  nlinarith only [h.low,Nat.mul_lt_mul_of_pos_left hy h.xpos]

private lemma Data.closed {l : L} {x y X Y : ℕ} (h : Data l x y X Y)
    (he : OK X Y) : (2*(x*A l)-y*B l)*(x*a l) ≤ x*A l := by
  refine (Nat.mul_le_mul_left _ h.xle).trans ?_
  rw [Nat.sub_mul]
  have e := congrArg (fun t => x*A l*t) he.2.1
  rw [Nat.sub_le_iff_le_add]
  nlinarith only [h.high,e]

private lemma Data.start {l : L} {x y X Y k lo p U V : ℕ} (h : Data l x y X Y)
    (he : OK (X*U) (Y*V)) (hr : Rest (k+1) lo p U V) :
    max lo (y*b l / (2*(x*a l)-y*b l)+1) ≤ p := by
  have hu := hr.basic.1
  have hx : 0 < X := h.xpos.trans_le h.xle
  obtain ⟨_,h₁,_⟩ := hr.first
  have hs := h.pos he hr.basic.2.1
  have hlo : lo ≤ p := by rw [Rest] at hr; exact hr.1
  refine max_le hlo (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hs).mpr ?_))
  have hp : 0 < p := by rw [Rest] at hr; exact hr.2.1.pos
  have e : y*b l*X*((p+1)*U) < x*a l*(2*(X*U))*p := by
    calc
      _ ≤ x*a l*Y*(p*V) := Nat.mul_le_mul h.low h₁
      _ = x*a l*(Y*V)*p := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_left (by have := he.2.1;omega) h.xpos) hp
  rw [Nat.mul_sub, Nat.lt_sub_iff_add_lt]
  apply Nat.lt_of_mul_lt_mul_right (a:=X*U)
  nlinarith only [e]

private lemma Data.stop {l : L} {x y X Y k lo p U V : ℕ} (h : Data l x y X Y)
    (he : OK (X*U) (Y*V)) (hr : Rest (k+1) lo p U V)
    (hg : 0 < 2*(x*A l)-y*B l) :
    p ≤ 2*(k+1)*(x*A l)/(2*(x*A l)-y*B l) := by
  let w := x*A l
  let r := y*B l
  obtain ⟨hp,_,h₁⟩ := hr.first
  have hx : 0 < X := h.xpos.trans_le h.xle
  have he' := he.2.1
  have e : w*(Y*V)*p ≤ r*(X*U)*p + w*(k+1)*(Y*V) := by
    calc
      _ = w*Y*(p*V) := by ring
      _ ≤ w*Y*(p*U+(k+1)*V) := Nat.mul_le_mul_left _ h₁
      _ = w*Y*(p*U)+w*(k+1)*(Y*V) := by ring
      _ ≤ r*X*(p*U)+w*(k+1)*(Y*V) := Nat.add_le_add_right (Nat.mul_le_mul_right _ h.high) _
      _ = _ := by ring
  have hwp : w*p < X*U := (Nat.mul_le_mul_right _ h.xhi).trans_lt (Nat.mul_lt_mul_of_pos_left hp hx)
  rw [Nat.le_div_iff_mul_le hg,Nat.mul_sub,Nat.sub_le_iff_le_add]
  by_contra! hn
  change 2*(k+1)*w+p*r < p*(2*w) at hn
  have e₁ := Nat.mul_le_mul_right (X*U) (Nat.succ_le_of_lt hn)
  have e₂ := congrArg (fun t => w*t*p) he'
  have e₃ := Nat.mul_le_mul_left (w*(k+1)) (show Y*V ≤ 2*(X*U) by omega)
  nlinarith only [e,e₁,e₂,e₃,hwp]

private def Hit (k lo x y : ℕ) (l : L) : Prop :=
  0 < x ∧ ∃ X Y q U V, Active l X Y ∧ Rest k lo q U V ∧ OK (x*X*U) (y*Y*V)

private def Found : Task → Prop
  | main k lo x y l => Hit k lo x y l
  | scan k lo hi x y l =>
    ∃ p, lo ≤ p ∧ p ≤ hi ∧ p.Prime ∧ Nat.gcd p y = 1 ∧
      Hit k (p+1) x y (put p (p*p) l)

private def Live : Next → Prop
  | done => False
  | fail => True
  | one u => Found u
  | two u v => Found u ∨ Found v

private lemma split_live {k lo x y : ℕ} {l : L} (h : Hit k lo x y l) :
    Live (splitExp k lo x y l) := by
  cases l with
  | nil => exact True.intro
  | cons t l =>
    obtain ⟨p,d⟩ := t
    obtain ⟨hx,X,Y,q,U,V,hl,hr,he⟩ := h
    rw [Active] at hl
    obtain ⟨D,v,w,hat,ht,rfl,rfl⟩ := hl
    rcases atomNext hat with hd|hd
    · subst D
      have hd₁ : S p d ∣ y*(S p d*w)*V :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
      have hd₂ : x*(d*a l) ∣ x*(d*v)*U :=
        dvd_mul_of_dvd_left (mul_dvd_mul_left _ (mul_dvd_mul_left _ ht.ratio.2.1)) _
      have e := he.good hd₁
      have e' := he.good ((Nat.gcd_dvd_left _ sample).trans hd₁)
      have e'' := he.coprime hd₂ hd₁
      have hd0 := (atomS hat).2.2.2.1
      simp only [splitExp,e,e',e'',beq_self_eq_true,Bool.and_self,if_true,Live,Found]
      exact Or.inr ⟨Nat.mul_pos hx hd0,v,w,q,U,V,ht,hr,by simpa only [mul_assoc] using he⟩
    · have hc : Found (main k lo x y (put p (d*p*p) l)) :=
        ⟨hx,_,_,q,U,V,ht.add hd,hr,he⟩
      unfold splitExp
      dsimp only
      split
      · exact Or.inl hc
      · exact hc

private lemma prime_live {k lo hi x y : ℕ} {l : L}
    (h : Found (scan k lo hi x y l)) : Live (tryPrime k lo hi x y l) := by
  rw [Found] at h
  obtain ⟨p,h₁,h₂,hp,hg,h⟩ := h
  rw [tryPrime,if_neg (not_lt_of_ge (h₁.trans h₂))]
  split
  · rw [Live,Found,Found]
    rcases le_or_gt p ((lo+hi)/2) with h₃|h₃
    · exact Or.inl ⟨p,h₁,h₃,hp,hg,h⟩
    · exact Or.inr ⟨p,h₃,h₂,hp,hg,h⟩
  · have hq : p=lo := by omega
    subst p
    have h₄ : min (lo-1) 199 < lo := (min_le_left _ _).trans_lt (by have := hp.pos;omega)
    have e : Nat.gcd lo (Nat.factorial (min (lo-1) 199)) = 1 :=
      hp.coprime_factorial_of_lt h₄
    simp only [e,hg,beq_self_eq_true,Bool.and_self,if_true,Live,Found]
    exact h

private lemma visit_live {k lo x y : ℕ} {l : L} (h : Hit k lo x y l) :
    Live (visit k lo x y l) := by
  have hsplit := split_live h
  obtain ⟨hx,X,Y,q,U,V,hl,hr,he⟩ := h
  have hd := hl.data (y:=y) hx
  have hpos := hd.pos he hr.basic.2.1
  simp only [visit]
  rw [if_neg (by simpa using (Nat.ne_of_gt hpos) : ¬((2*(x*a l)-y*b l==0)=true))]
  cases k with
  | zero =>
    rw [Rest] at hr
    obtain ⟨rfl,rfl⟩ := hr
    rw [mul_one,mul_one] at he
    rw [if_pos (by decide : (0 == (0:ℕ)) = true), if_neg (not_lt.mpr (hd.closed he))]
    cases l with
    | nil =>
      rw [Active] at hl
      have hh : 2*(x*a [])-y*b [] = 1 := by
        simp only [a,b,mul_one]
        have ht := he.2.1
        rw [hl.1,hl.2,mul_one,mul_one] at ht
        omega
      rw [if_pos (by decide : ([] : L).isEmpty = true),hh]
      exact True.intro
    | cons _ _ => exact hsplit
  | succ k =>
    rw [if_neg (by simp : ¬((k+1 == (0:ℕ)) = true))]
    split
    · exact hsplit
    next hg =>
      have hg' : 0 < 2*(x*A l)-y*B l := Nat.pos_of_ne_zero (by simpa using hg)
      have h₁ := hd.start he hr
      have h₂ := hd.stop he hr hg'
      rw [if_neg (not_lt_of_ge (h₁.trans h₂))]
      split
      · apply prime_live
        rw [Rest] at hr
        obtain ⟨_,hp,D,q',X',Y',hat,hrest,rfl,rfl⟩ := hr
        have hdq : q ∣ x*X*(D*X') :=
          dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
            ((dvd_mul_right q q).trans (atomS hat).2.2.1) _) _
        have hgq := he.coprime hdq (show y ∣ y*Y*(S q D*Y') from dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
        rw [Found,Nat.add_sub_cancel]
        refine ⟨q,h₁,h₂,hp,hgq,hx,_,_,q',X',Y',hl.add hat,hrest,?_⟩
        convert he using 1 <;> ring
      · exact hsplit

private lemma progress {t : Task} (h : Found t) : Live (step t) := by
  cases t with
  | main => exact visit_live h
  | scan => exact prime_live h

private lemma win (t : Task) (i : ℕ) (e : check i t = true) : ¬ Found t := by
  intro h
  have hp := progress h
  induction i generalizing t with
  | zero => simp [check] at e
  | succ i ih =>
    rw [check] at e
    cases hh : step t <;> rw [hh] at hp e
    · exact hp
    · contradiction
    · exact ih _ e hp (progress hp)
    · rw [Bool.and_eq_true] at e
      rcases hp with h|h
      · exact ih _ e.1 h (progress h)
      · exact ih _ e.2 h (progress h)

private lemma via (t u : Task) (e : step t = one u) (h : ¬ Found u) : ¬ Found t := by
  intro ht
  have hp := progress ht
  rw [e] at hp
  exact h hp

private lemma both (t u v : Task) (e : step t = two u v)
    (h : ¬ Found u) (h' : ¬ Found v) : ¬ Found t := by
  intro ht
  have hp := progress ht
  rw [e,Live] at hp
  exact hp.elim h h'

private lemma construct (f : ℕ → ℕ) (s : Finset ℕ) (lo : ℕ)
    (h : ∀ p ∈ s, lo ≤ p ∧ p.Prime ∧ Atom p (p*p) (f p)) :
    ∃ q, Rest s.card lo q (∏ p ∈ s, f p) (∏ p ∈ s, S p (f p)) := by
  induction s using Finset.induction_on_min generalizing lo with
  | empty => exact ⟨0,by simp [Rest]⟩
  | insert p s hs ih =>
    have hp := h p (Finset.mem_insert_self _ _)
    have hn : p ∉ s := fun h => (hs p h).false
    obtain ⟨q,hq⟩ := ih (p+1) (fun a ha =>
      ⟨hs a ha,(h a (Finset.mem_insert_of_mem ha)).2⟩)
    rw [Finset.card_insert_of_notMem hn,Finset.prod_insert hn,Finset.prod_insert hn]
    refine ⟨p,?_⟩
    rw [Rest]
    exact ⟨hp.1,hp.2.1,_,q,_,_,hp.2.2,hq,rfl,rfl⟩

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma init (n : ℕ) (hn : 1 < n) (ho : Odd n) (hc : n.primeFactors.card=6)
    (e : 1 + σ 1 (n^2) = 2*n^2) : Found (main 6 3 1 1 []) := by
  have hn' : n ≠ 0 := by omega
  have hs : n^2 ≠ 0 := pow_ne_zero _ hn'
  have hf := Nat.primeFactors_pow n (by decide : 2 ≠ 0)
  let f := fun p : ℕ => p^(n^2).factorization p
  have ha : ∀ p ∈ (n^2).primeFactors, 3 ≤ p ∧ p.Prime ∧ Atom p (p*p) (f p) := by
    rw [hf]
    intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have h₂ := hpr.two_le
    have hne : p ≠ 2 := by
      intro he
      subst p
      exact ho.not_two_dvd_nat hd
    refine ⟨by omega,hpr,h₂,⟨2,by rw [pow_two]⟩,le_rfl,n.factorization p-1,?_⟩
    have hpos := hpr.factorization_pos_of_dvd hn' hd
    simp only [f,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    rw [pow_mul,←pow_two,←pow_succ',Nat.sub_add_cancel hpos]
  have h₁ : ∏ p ∈ (n^2).primeFactors, f p = n^2 :=
    (Nat.prod_primeFactors_pow_factorization hs).symm
  have h₂ : ∏ p ∈ (n^2).primeFactors, S p (f p) = σ 1 (n^2) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hs]
    refine Finset.prod_congr rfl ?_
    intro p hp
    simp only [mul_one,Nat.geomSum_eq (ha p hp).2.1.two_le,pow_succ',S,f]
  obtain ⟨q,hq⟩ := construct f _ 3 ha
  rw [h₁,h₂,hf,hc] at hq
  rw [Found]
  refine ⟨by decide,1,1,q,_,_,?_,hq,?_⟩
  · simp [Active]
  · simp only [one_mul]
    exact ⟨Nat.pos_of_ne_zero hs,by omega,⟨n,pow_two n⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem result : ¬Found (main 6 3 1 1 []) :=
  (both (main 6 3 1 1 []) (scan 5 3 7 1 1 []) (scan 5 8 12 1 1 []) rfl
   (both (scan 5 3 7 1 1 []) (scan 5 3 5 1 1 []) (scan 5 6 7 1 1 []) rfl
   (both (scan 5 3 5 1 1 []) (scan 5 3 4 1 1 []) (scan 5 5 5 1 1 []) rfl
   (both (scan 5 3 4 1 1 []) (scan 5 3 3 1 1 []) (scan 5 4 4 1 1 []) rfl
   (via (scan 5 3 3 1 1 []) (main 5 4 1 1 [(3,9)]) rfl
   (both (main 5 4 1 1 [(3,9)]) (scan 4 4 12 1 1 [(3,9)]) (scan 4 13 20 1 1 [(3,9)]) rfl
   (both (scan 4 4 12 1 1 [(3,9)]) (scan 4 4 8 1 1 [(3,9)]) (scan 4 9 12 1 1 [(3,9)]) rfl
   (both (scan 4 4 8 1 1 [(3,9)]) (scan 4 4 6 1 1 [(3,9)]) (scan 4 7 8 1 1 [(3,9)]) rfl
   (both (scan 4 4 6 1 1 [(3,9)]) (scan 4 4 5 1 1 [(3,9)]) (scan 4 6 6 1 1 [(3,9)]) rfl
   (both (scan 4 4 5 1 1 [(3,9)]) (scan 4 4 4 1 1 [(3,9)]) (scan 4 5 5 1 1 [(3,9)]) rfl
   (win (scan 4 4 4 1 1 [(3,9)]) 1 (by decide +kernel))
   (via (scan 4 5 5 1 1 [(3,9)]) (main 4 6 1 1 [(3,9),(5,25)]) rfl
   (via (main 4 6 1 1 [(3,9),(5,25)]) (main 4 6 1 1 [(5,25),(3,81)]) rfl
   (both (main 4 6 1 1 [(5,25),(3,81)]) (main 4 6 1 1 [(3,81),(5,625)]) (main 4 6 25 31 [(3,81)]) rfl
   (both (main 4 6 1 1 [(3,81),(5,625)]) (scan 3 15 39 1 1 [(3,81),(5,625)]) (scan 3 40 64 1 1 [(3,81),(5,625)]) rfl
   (both (scan 3 15 39 1 1 [(3,81),(5,625)]) (scan 3 15 27 1 1 [(3,81),(5,625)]) (scan 3 28 39 1 1 [(3,81),(5,625)]) rfl
   (both (scan 3 15 27 1 1 [(3,81),(5,625)]) (scan 3 15 21 1 1 [(3,81),(5,625)]) (scan 3 22 27 1 1 [(3,81),(5,625)]) rfl
   (both (scan 3 15 21 1 1 [(3,81),(5,625)]) (scan 3 15 18 1 1 [(3,81),(5,625)]) (scan 3 19 21 1 1 [(3,81),(5,625)]) rfl
   (both (scan 3 15 18 1 1 [(3,81),(5,625)]) (scan 3 15 16 1 1 [(3,81),(5,625)]) (scan 3 17 18 1 1 [(3,81),(5,625)]) rfl
   (win (scan 3 15 16 1 1 [(3,81),(5,625)]) 2 (by decide +kernel))
   (both (scan 3 17 18 1 1 [(3,81),(5,625)]) (scan 3 17 17 1 1 [(3,81),(5,625)]) (scan 3 18 18 1 1 [(3,81),(5,625)]) rfl
   (via (scan 3 17 17 1 1 [(3,81),(5,625)]) (main 3 18 1 1 [(3,81),(5,625),(17,289)]) rfl
   (via (main 3 18 1 1 [(3,81),(5,625),(17,289)]) (main 3 18 1 1 [(3,729),(5,625),(17,289)]) rfl
   (via (main 3 18 1 1 [(3,729),(5,625),(17,289)]) (main 3 18 1 1 [(5,625),(17,289),(3,6561)]) rfl
   (via (main 3 18 1 1 [(5,625),(17,289),(3,6561)]) (main 3 18 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (main 3 18 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 239 503 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 504 768 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 239 503 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 239 371 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 372 503 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 239 371 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 239 305 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 306 371 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 239 305 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 239 272 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 273 305 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 239 272 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 239 255 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 256 272 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 239 255 1 1 [(17,289),(3,6561),(5,15625)]) 7 (by decide +kernel))
   (both (scan 2 256 272 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 256 264 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 265 272 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 256 264 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 256 260 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 261 264 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 256 260 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 256 258 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 259 260 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 256 258 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 256 257 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 258 258 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 256 257 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 256 256 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 257 257 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 256 256 1 1 [(17,289),(3,6561),(5,15625)]) 1 (by decide +kernel))
   (via (scan 2 257 257 1 1 [(17,289),(3,6561),(5,15625)]) (main 2 258 1 1 [(17,289),(3,6561),(5,15625),(257,66049)]) rfl
   (via (main 2 258 1 1 [(17,289),(3,6561),(5,15625),(257,66049)]) (main 2 258 1 1 [(3,6561),(5,15625),(17,83521),(257,66049)]) rfl
   (via (main 2 258 1 1 [(3,6561),(5,15625),(17,83521),(257,66049)]) (main 2 258 1 1 [(5,15625),(3,59049),(17,83521),(257,66049)]) rfl
   (via (main 2 258 1 1 [(5,15625),(3,59049),(17,83521),(257,66049)]) (main 2 258 1 1 [(3,59049),(17,83521),(5,390625),(257,66049)]) rfl
   (via (main 2 258 1 1 [(3,59049),(17,83521),(5,390625),(257,66049)]) (main 2 258 1 1 [(17,83521),(3,531441),(5,390625),(257,66049)]) rfl
   (via (main 2 258 1 1 [(17,83521),(3,531441),(5,390625),(257,66049)]) (main 2 258 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (main 2 258 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 60755 95913 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 95914 131072 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 60755 95913 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 60755 78334 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 78335 95913 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 60755 78334 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 60755 69544 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 69545 78334 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 60755 69544 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 60755 65149 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 65150 69544 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 60755 65149 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 60755 62952 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 62953 65149 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 60755 62952 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 32 (by decide +kernel))
   (both (scan 1 62953 65149 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 62953 64051 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 64052 65149 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 62953 64051 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 32 (by decide +kernel))
   (win (scan 1 64052 65149 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 28 (by decide +kernel))))
   (both (scan 1 65150 69544 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 65150 67347 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 67348 69544 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 65150 67347 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 65150 66248 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 66249 67347 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 65150 66248 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 65150 65699 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 65700 66248 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 65150 65699 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 47 (by decide +kernel))
   (win (scan 1 65700 66248 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 42 (by decide +kernel)))
   (both (scan 1 66249 67347 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 66249 66798 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 66799 67347 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 66249 66798 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 35 (by decide +kernel))
   (win (scan 1 66799 67347 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 34 (by decide +kernel))))
   (both (scan 1 67348 69544 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 67348 68446 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 68447 69544 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 67348 68446 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 67348 67897 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 67898 68446 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 67348 67897 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 34 (by decide +kernel))
   (win (scan 1 67898 68446 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 34 (by decide +kernel)))
   (both (scan 1 68447 69544 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 68447 68995 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 68996 69544 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 68447 68995 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 32 (by decide +kernel))
   (win (scan 1 68996 69544 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 35 (by decide +kernel))))))
   (both (scan 1 69545 78334 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 69545 73939 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 73940 78334 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 69545 73939 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 69545 71742 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 71743 73939 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 69545 71742 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 69545 70643 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 70644 71742 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 69545 70643 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 69545 70094 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 70095 70643 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 69545 70094 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 34 (by decide +kernel))
   (win (scan 1 70095 70643 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 34 (by decide +kernel)))
   (both (scan 1 70644 71742 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 70644 71193 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 71194 71742 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 70644 71193 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel))
   (win (scan 1 71194 71742 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 33 (by decide +kernel))))
   (both (scan 1 71743 73939 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 71743 72841 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 72842 73939 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 71743 72841 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 33 (by decide +kernel))
   (win (scan 1 72842 73939 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 33 (by decide +kernel))))
   (both (scan 1 73940 78334 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 73940 76137 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 76138 78334 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 73940 76137 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 73940 75038 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 75039 76137 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 73940 75038 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 34 (by decide +kernel))
   (win (scan 1 75039 76137 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 35 (by decide +kernel)))
   (both (scan 1 76138 78334 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 76138 77236 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 77237 78334 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 76138 77236 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 35 (by decide +kernel))
   (win (scan 1 77237 78334 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 32 (by decide +kernel))))))
   (both (scan 1 78335 95913 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 78335 87124 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 87125 95913 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 78335 87124 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 78335 82729 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 82730 87124 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 78335 82729 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 78335 80532 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 80533 82729 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 78335 80532 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 78335 79433 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 79434 80532 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 78335 79433 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 33 (by decide +kernel))
   (win (scan 1 79434 80532 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 32 (by decide +kernel)))
   (both (scan 1 80533 82729 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 80533 81631 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 81632 82729 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 80533 81631 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 32 (by decide +kernel))
   (win (scan 1 81632 82729 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 32 (by decide +kernel))))
   (both (scan 1 82730 87124 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 82730 84927 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 84928 87124 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 82730 84927 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 82730 83828 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 83829 84927 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 82730 83828 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 30 (by decide +kernel))
   (win (scan 1 83829 84927 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 33 (by decide +kernel)))
   (both (scan 1 84928 87124 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 84928 86026 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 86027 87124 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 84928 86026 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel))
   (win (scan 1 86027 87124 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel)))))
   (both (scan 1 87125 95913 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 87125 91519 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 91520 95913 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 87125 91519 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 87125 89322 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 89323 91519 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 87125 89322 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 87125 88223 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 88224 89322 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 87125 88223 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel))
   (win (scan 1 88224 89322 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 32 (by decide +kernel)))
   (both (scan 1 89323 91519 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 89323 90421 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 90422 91519 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 89323 90421 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel))
   (win (scan 1 90422 91519 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel))))
   (both (scan 1 91520 95913 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 91520 93716 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 93717 95913 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 91520 93716 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 91520 92618 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 92619 93716 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 91520 92618 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 32 (by decide +kernel))
   (win (scan 1 92619 93716 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel)))
   (both (scan 1 93717 95913 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 93717 94815 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 94816 95913 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 93717 94815 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel))
   (win (scan 1 94816 95913 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel)))))))
   (both (scan 1 95914 131072 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 95914 113493 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 113494 131072 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 95914 113493 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 95914 104703 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 104704 113493 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 95914 104703 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 95914 100308 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 100309 104703 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 95914 100308 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 95914 98111 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 98112 100308 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 95914 98111 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 95914 97012 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 97013 98111 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 95914 97012 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel))
   (win (scan 1 97013 98111 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel)))
   (both (scan 1 98112 100308 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 98112 99210 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 99211 100308 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 98112 99210 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel))
   (win (scan 1 99211 100308 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel))))
   (both (scan 1 100309 104703 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 100309 102506 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 102507 104703 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 100309 102506 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 100309 101407 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 101408 102506 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 100309 101407 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel))
   (win (scan 1 101408 102506 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 30 (by decide +kernel)))
   (both (scan 1 102507 104703 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 102507 103605 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 103606 104703 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 102507 103605 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 27 (by decide +kernel))
   (win (scan 1 103606 104703 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 30 (by decide +kernel)))))
   (both (scan 1 104704 113493 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 104704 109098 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 109099 113493 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 104704 109098 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 104704 106901 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 106902 109098 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 104704 106901 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 104704 105802 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 105803 106901 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 104704 105802 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 30 (by decide +kernel))
   (win (scan 1 105803 106901 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 30 (by decide +kernel)))
   (both (scan 1 106902 109098 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 106902 108000 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 108001 109098 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 106902 108000 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 32 (by decide +kernel))
   (win (scan 1 108001 109098 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 30 (by decide +kernel))))
   (both (scan 1 109099 113493 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 109099 111296 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 111297 113493 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 109099 111296 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 109099 110197 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 110198 111296 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 109099 110197 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 29 (by decide +kernel))
   (win (scan 1 110198 111296 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 30 (by decide +kernel)))
   (both (scan 1 111297 113493 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 111297 112395 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 112396 113493 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 111297 112395 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 30 (by decide +kernel))
   (win (scan 1 112396 113493 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 30 (by decide +kernel))))))
   (both (scan 1 113494 131072 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 113494 122283 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 122284 131072 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 113494 122283 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 113494 117888 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 117889 122283 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 113494 117888 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 113494 115691 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 115692 117888 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 113494 115691 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 113494 114592 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 114593 115691 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 113494 114592 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 29 (by decide +kernel))
   (win (scan 1 114593 115691 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 30 (by decide +kernel)))
   (both (scan 1 115692 117888 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 115692 116790 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 116791 117888 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 115692 116790 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel))
   (win (scan 1 116791 117888 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 36 (by decide +kernel))))
   (both (scan 1 117889 122283 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 117889 120086 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 120087 122283 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 117889 120086 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 117889 118987 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 118988 120086 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 117889 118987 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 32 (by decide +kernel))
   (win (scan 1 118988 120086 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel)))
   (both (scan 1 120087 122283 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 120087 121185 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 121186 122283 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 120087 121185 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 30 (by decide +kernel))
   (win (scan 1 121186 122283 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 32 (by decide +kernel)))))
   (both (scan 1 122284 131072 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 122284 126678 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 126679 131072 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 122284 126678 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 122284 124481 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 124482 126678 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 122284 124481 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 122284 123382 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 123383 124481 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 122284 123382 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel))
   (win (scan 1 123383 124481 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel)))
   (both (scan 1 124482 126678 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 124482 125580 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 125581 126678 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 124482 125580 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 34 (by decide +kernel))
   (win (scan 1 125581 126678 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 29 (by decide +kernel))))
   (both (scan 1 126679 131072 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 126679 128875 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 128876 131072 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (both (scan 1 126679 128875 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 126679 127777 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 127778 128875 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 126679 127777 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 30 (by decide +kernel))
   (win (scan 1 127778 128875 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel)))
   (both (scan 1 128876 131072 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 128876 129974 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) (scan 1 129975 131072 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) rfl
   (win (scan 1 128876 129974 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 28 (by decide +kernel))
   (win (scan 1 129975 131072 1 1 [(3,531441),(5,390625),(257,66049),(17,24137569)]) 31 (by decide +kernel)))))))))))))))
   (win (scan 2 258 258 1 1 [(17,289),(3,6561),(5,15625)]) 1 (by decide +kernel)))
   (win (scan 2 259 260 1 1 [(17,289),(3,6561),(5,15625)]) 2 (by decide +kernel)))
   (both (scan 2 261 264 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 261 262 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 263 264 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 261 262 1 1 [(17,289),(3,6561),(5,15625)]) 2 (by decide +kernel))
   (both (scan 2 263 264 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 263 263 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 264 264 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (via (scan 2 263 263 1 1 [(17,289),(3,6561),(5,15625)]) (main 2 264 1 1 [(17,289),(3,6561),(5,15625),(263,69169)]) rfl
   (via (main 2 264 1 1 [(17,289),(3,6561),(5,15625),(263,69169)]) (main 2 264 1 1 [(3,6561),(5,15625),(17,83521),(263,69169)]) rfl
   (via (main 2 264 1 1 [(3,6561),(5,15625),(17,83521),(263,69169)]) (main 2 264 1 1 [(5,15625),(3,59049),(17,83521),(263,69169)]) rfl
   (via (main 2 264 1 1 [(5,15625),(3,59049),(17,83521),(263,69169)]) (main 2 264 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) rfl
   (both (main 2 264 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 8986 14074 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 14075 19163 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) rfl
   (both (scan 1 8986 14074 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 8986 11530 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 11531 14074 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) rfl
   (both (scan 1 8986 11530 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 8986 10258 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 10259 11530 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) rfl
   (both (scan 1 8986 10258 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 8986 9622 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 9623 10258 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) rfl
   (win (scan 1 8986 9622 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) 37 (by decide +kernel))
   (win (scan 1 9623 10258 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) 36 (by decide +kernel)))
   (both (scan 1 10259 11530 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 10259 10894 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 10895 11530 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) rfl
   (win (scan 1 10259 10894 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) 32 (by decide +kernel))
   (win (scan 1 10895 11530 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) 32 (by decide +kernel))))
   (both (scan 1 11531 14074 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 11531 12802 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 12803 14074 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) rfl
   (both (scan 1 11531 12802 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 11531 12166 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 12167 12802 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) rfl
   (win (scan 1 11531 12166 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) 29 (by decide +kernel))
   (win (scan 1 12167 12802 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) 28 (by decide +kernel)))
   (both (scan 1 12803 14074 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 12803 13438 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 13439 14074 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) rfl
   (win (scan 1 12803 13438 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) 29 (by decide +kernel))
   (win (scan 1 13439 14074 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) 26 (by decide +kernel)))))
   (both (scan 1 14075 19163 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 14075 16619 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 16620 19163 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) rfl
   (both (scan 1 14075 16619 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 14075 15347 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 15348 16619 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) rfl
   (both (scan 1 14075 15347 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 14075 14711 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 14712 15347 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) rfl
   (win (scan 1 14075 14711 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) 27 (by decide +kernel))
   (win (scan 1 14712 15347 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) 28 (by decide +kernel)))
   (win (scan 1 15348 16619 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) 32 (by decide +kernel)))
   (both (scan 1 16620 19163 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 16620 17891 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) (scan 1 17892 19163 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) rfl
   (win (scan 1 16620 17891 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) 32 (by decide +kernel))
   (win (scan 1 17892 19163 1 1 [(3,59049),(17,83521),(5,390625),(263,69169)]) 28 (by decide +kernel)))))))))
   (win (scan 2 264 264 1 1 [(17,289),(3,6561),(5,15625)]) 1 (by decide +kernel)))))
   (both (scan 2 265 272 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 265 268 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 269 272 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 265 268 1 1 [(17,289),(3,6561),(5,15625)]) 3 (by decide +kernel))
   (both (scan 2 269 272 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 269 270 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 271 272 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 269 270 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 269 269 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 270 270 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (via (scan 2 269 269 1 1 [(17,289),(3,6561),(5,15625)]) (main 2 270 1 1 [(17,289),(3,6561),(5,15625),(269,72361)]) rfl
   (via (main 2 270 1 1 [(17,289),(3,6561),(5,15625),(269,72361)]) (main 2 270 1 1 [(3,6561),(5,15625),(17,83521),(269,72361)]) rfl
   (via (main 2 270 1 1 [(3,6561),(5,15625),(17,83521),(269,72361)]) (main 2 270 1 1 [(5,15625),(3,59049),(17,83521),(269,72361)]) rfl
   (via (main 2 270 1 1 [(5,15625),(3,59049),(17,83521),(269,72361)]) (main 2 270 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) rfl
   (both (main 2 270 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) (scan 1 5091 7823 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) (scan 1 7824 10555 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) rfl
   (both (scan 1 5091 7823 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) (scan 1 5091 6457 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) (scan 1 6458 7823 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) rfl
   (both (scan 1 5091 6457 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) (scan 1 5091 5774 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) (scan 1 5775 6457 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) rfl
   (win (scan 1 5091 5774 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) 39 (by decide +kernel))
   (win (scan 1 5775 6457 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) 29 (by decide +kernel)))
   (win (scan 1 6458 7823 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) 32 (by decide +kernel)))
   (both (scan 1 7824 10555 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) (scan 1 7824 9189 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) (scan 1 9190 10555 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) rfl
   (win (scan 1 7824 9189 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) 29 (by decide +kernel))
   (win (scan 1 9190 10555 1 1 [(3,59049),(17,83521),(5,390625),(269,72361)]) 27 (by decide +kernel))))))))
   (win (scan 2 270 270 1 1 [(17,289),(3,6561),(5,15625)]) 1 (by decide +kernel)))
   (both (scan 2 271 272 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 271 271 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 272 272 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (via (scan 2 271 271 1 1 [(17,289),(3,6561),(5,15625)]) (main 2 272 1 1 [(17,289),(3,6561),(5,15625),(271,73441)]) rfl
   (via (main 2 272 1 1 [(17,289),(3,6561),(5,15625),(271,73441)]) (main 2 272 1 1 [(3,6561),(5,15625),(17,83521),(271,73441)]) rfl
   (via (main 2 272 1 1 [(3,6561),(5,15625),(17,83521),(271,73441)]) (main 2 272 1 1 [(5,15625),(3,59049),(17,83521),(271,73441)]) rfl
   (both (main 2 272 1 1 [(5,15625),(3,59049),(17,83521),(271,73441)]) (scan 1 4233 6724 1 1 [(5,15625),(3,59049),(17,83521),(271,73441)]) (scan 1 6725 9216 1 1 [(5,15625),(3,59049),(17,83521),(271,73441)]) rfl
   (both (scan 1 4233 6724 1 1 [(5,15625),(3,59049),(17,83521),(271,73441)]) (scan 1 4233 5478 1 1 [(5,15625),(3,59049),(17,83521),(271,73441)]) (scan 1 5479 6724 1 1 [(5,15625),(3,59049),(17,83521),(271,73441)]) rfl
   (win (scan 1 4233 5478 1 1 [(5,15625),(3,59049),(17,83521),(271,73441)]) 35 (by decide +kernel))
   (win (scan 1 5479 6724 1 1 [(5,15625),(3,59049),(17,83521),(271,73441)]) 28 (by decide +kernel)))
   (win (scan 1 6725 9216 1 1 [(5,15625),(3,59049),(17,83521),(271,73441)]) 29 (by decide +kernel))))))
   (win (scan 2 272 272 1 1 [(17,289),(3,6561),(5,15625)]) 1 (by decide +kernel)))))))
   (both (scan 2 273 305 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 273 289 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 290 305 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 273 289 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 273 281 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 282 289 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 273 281 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 273 277 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 278 281 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 273 277 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 273 275 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 276 277 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 273 275 1 1 [(17,289),(3,6561),(5,15625)]) 3 (by decide +kernel))
   (both (scan 2 276 277 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 276 276 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 277 277 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 276 276 1 1 [(17,289),(3,6561),(5,15625)]) 1 (by decide +kernel))
   (via (scan 2 277 277 1 1 [(17,289),(3,6561),(5,15625)]) (main 2 278 1 1 [(17,289),(3,6561),(5,15625),(277,76729)]) rfl
   (via (main 2 278 1 1 [(17,289),(3,6561),(5,15625),(277,76729)]) (main 2 278 1 1 [(3,6561),(5,15625),(17,83521),(277,76729)]) rfl
   (via (main 2 278 1 1 [(3,6561),(5,15625),(17,83521),(277,76729)]) (main 2 278 1 1 [(5,15625),(3,59049),(17,83521),(277,76729)]) rfl
   (both (main 2 278 1 1 [(5,15625),(3,59049),(17,83521),(277,76729)]) (scan 1 3160 4944 1 1 [(5,15625),(3,59049),(17,83521),(277,76729)]) (scan 1 4945 6729 1 1 [(5,15625),(3,59049),(17,83521),(277,76729)]) rfl
   (win (scan 1 3160 4944 1 1 [(5,15625),(3,59049),(17,83521),(277,76729)]) 37 (by decide +kernel))
   (win (scan 1 4945 6729 1 1 [(5,15625),(3,59049),(17,83521),(277,76729)]) 28 (by decide +kernel))))))))
   (both (scan 2 278 281 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 278 279 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 280 281 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 278 279 1 1 [(17,289),(3,6561),(5,15625)]) 2 (by decide +kernel))
   (both (scan 2 280 281 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 280 280 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 281 281 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 280 280 1 1 [(17,289),(3,6561),(5,15625)]) 1 (by decide +kernel))
   (via (scan 2 281 281 1 1 [(17,289),(3,6561),(5,15625)]) (main 2 282 1 1 [(17,289),(3,6561),(5,15625),(281,78961)]) rfl
   (via (main 2 282 1 1 [(17,289),(3,6561),(5,15625),(281,78961)]) (main 2 282 1 1 [(3,6561),(5,15625),(17,83521),(281,78961)]) rfl
   (via (main 2 282 1 1 [(3,6561),(5,15625),(17,83521),(281,78961)]) (main 2 282 1 1 [(5,15625),(3,59049),(17,83521),(281,78961)]) rfl
   (both (main 2 282 1 1 [(5,15625),(3,59049),(17,83521),(281,78961)]) (scan 1 2717 4225 1 1 [(5,15625),(3,59049),(17,83521),(281,78961)]) (scan 1 4226 5734 1 1 [(5,15625),(3,59049),(17,83521),(281,78961)]) rfl
   (win (scan 1 2717 4225 1 1 [(5,15625),(3,59049),(17,83521),(281,78961)]) 34 (by decide +kernel))
   (win (scan 1 4226 5734 1 1 [(5,15625),(3,59049),(17,83521),(281,78961)]) 28 (by decide +kernel)))))))))
   (both (scan 2 282 289 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 282 285 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 286 289 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 282 285 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 282 283 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 284 285 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 282 283 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 282 282 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 283 283 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 282 282 1 1 [(17,289),(3,6561),(5,15625)]) 1 (by decide +kernel))
   (via (scan 2 283 283 1 1 [(17,289),(3,6561),(5,15625)]) (main 2 284 1 1 [(17,289),(3,6561),(5,15625),(283,80089)]) rfl
   (via (main 2 284 1 1 [(17,289),(3,6561),(5,15625),(283,80089)]) (main 2 284 1 1 [(3,6561),(5,15625),(17,83521),(283,80089)]) rfl
   (via (main 2 284 1 1 [(3,6561),(5,15625),(17,83521),(283,80089)]) (main 2 284 1 1 [(5,15625),(3,59049),(17,83521),(283,80089)]) rfl
   (both (main 2 284 1 1 [(5,15625),(3,59049),(17,83521),(283,80089)]) (scan 1 2543 3945 1 1 [(5,15625),(3,59049),(17,83521),(283,80089)]) (scan 1 3946 5347 1 1 [(5,15625),(3,59049),(17,83521),(283,80089)]) rfl
   (win (scan 1 2543 3945 1 1 [(5,15625),(3,59049),(17,83521),(283,80089)]) 33 (by decide +kernel))
   (win (scan 1 3946 5347 1 1 [(5,15625),(3,59049),(17,83521),(283,80089)]) 27 (by decide +kernel)))))))
   (win (scan 2 284 285 1 1 [(17,289),(3,6561),(5,15625)]) 2 (by decide +kernel)))
   (win (scan 2 286 289 1 1 [(17,289),(3,6561),(5,15625)]) 3 (by decide +kernel))))
   (win (scan 2 290 305 1 1 [(17,289),(3,6561),(5,15625)]) 39 (by decide +kernel))))
   (both (scan 2 306 371 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 306 338 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 339 371 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 306 338 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 306 322 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 323 338 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 306 322 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 306 314 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 315 322 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 306 314 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 306 310 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 311 314 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 306 310 1 1 [(17,289),(3,6561),(5,15625)]) 36 (by decide +kernel))
   (both (scan 2 311 314 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 311 312 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 313 314 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 311 312 1 1 [(17,289),(3,6561),(5,15625)]) 37 (by decide +kernel))
   (win (scan 2 313 314 1 1 [(17,289),(3,6561),(5,15625)]) 33 (by decide +kernel))))
   (win (scan 2 315 322 1 1 [(17,289),(3,6561),(5,15625)]) 42 (by decide +kernel)))
   (win (scan 2 323 338 1 1 [(17,289),(3,6561),(5,15625)]) 42 (by decide +kernel)))
   (both (scan 2 339 371 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 339 355 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 356 371 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 339 355 1 1 [(17,289),(3,6561),(5,15625)]) 49 (by decide +kernel))
   (win (scan 2 356 371 1 1 [(17,289),(3,6561),(5,15625)]) 35 (by decide +kernel)))))
   (both (scan 2 372 503 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 372 437 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 438 503 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 372 437 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 372 404 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 405 437 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 372 404 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 372 388 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 389 404 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 372 388 1 1 [(17,289),(3,6561),(5,15625)]) 47 (by decide +kernel))
   (win (scan 2 389 404 1 1 [(17,289),(3,6561),(5,15625)]) 45 (by decide +kernel)))
   (both (scan 2 405 437 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 405 421 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 422 437 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 405 421 1 1 [(17,289),(3,6561),(5,15625)]) 40 (by decide +kernel))
   (win (scan 2 422 437 1 1 [(17,289),(3,6561),(5,15625)]) 37 (by decide +kernel))))
   (both (scan 2 438 503 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 438 470 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 471 503 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 438 470 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 438 454 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 455 470 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 438 454 1 1 [(17,289),(3,6561),(5,15625)]) 41 (by decide +kernel))
   (win (scan 2 455 470 1 1 [(17,289),(3,6561),(5,15625)]) 34 (by decide +kernel)))
   (win (scan 2 471 503 1 1 [(17,289),(3,6561),(5,15625)]) 43 (by decide +kernel)))))
   (both (scan 2 504 768 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 504 636 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 637 768 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (both (scan 2 504 636 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 504 570 1 1 [(17,289),(3,6561),(5,15625)]) (scan 2 571 636 1 1 [(17,289),(3,6561),(5,15625)]) rfl
   (win (scan 2 504 570 1 1 [(17,289),(3,6561),(5,15625)]) 34 (by decide +kernel))
   (win (scan 2 571 636 1 1 [(17,289),(3,6561),(5,15625)]) 31 (by decide +kernel)))
   (win (scan 2 637 768 1 1 [(17,289),(3,6561),(5,15625)]) 34 (by decide +kernel))))))))
   (win (scan 3 18 18 1 1 [(3,81),(5,625)]) 1 (by decide +kernel))))
   (both (scan 3 19 21 1 1 [(3,81),(5,625)]) (scan 3 19 20 1 1 [(3,81),(5,625)]) (scan 3 21 21 1 1 [(3,81),(5,625)]) rfl
   (both (scan 3 19 20 1 1 [(3,81),(5,625)]) (scan 3 19 19 1 1 [(3,81),(5,625)]) (scan 3 20 20 1 1 [(3,81),(5,625)]) rfl
   (via (scan 3 19 19 1 1 [(3,81),(5,625)]) (main 3 20 1 1 [(3,81),(5,625),(19,361)]) rfl
   (via (main 3 20 1 1 [(3,81),(5,625),(19,361)]) (main 3 20 1 1 [(3,729),(5,625),(19,361)]) rfl
   (both (main 3 20 1 1 [(3,729),(5,625),(19,361)]) (scan 2 88 188 1 1 [(3,729),(5,625),(19,361)]) (scan 2 189 288 1 1 [(3,729),(5,625),(19,361)]) rfl
   (both (scan 2 88 188 1 1 [(3,729),(5,625),(19,361)]) (scan 2 88 138 1 1 [(3,729),(5,625),(19,361)]) (scan 2 139 188 1 1 [(3,729),(5,625),(19,361)]) rfl
   (both (scan 2 88 138 1 1 [(3,729),(5,625),(19,361)]) (scan 2 88 113 1 1 [(3,729),(5,625),(19,361)]) (scan 2 114 138 1 1 [(3,729),(5,625),(19,361)]) rfl
   (both (scan 2 88 113 1 1 [(3,729),(5,625),(19,361)]) (scan 2 88 100 1 1 [(3,729),(5,625),(19,361)]) (scan 2 101 113 1 1 [(3,729),(5,625),(19,361)]) rfl
   (both (scan 2 88 100 1 1 [(3,729),(5,625),(19,361)]) (scan 2 88 94 1 1 [(3,729),(5,625),(19,361)]) (scan 2 95 100 1 1 [(3,729),(5,625),(19,361)]) rfl
   (win (scan 2 88 94 1 1 [(3,729),(5,625),(19,361)]) 6 (by decide +kernel))
   (both (scan 2 95 100 1 1 [(3,729),(5,625),(19,361)]) (scan 2 95 97 1 1 [(3,729),(5,625),(19,361)]) (scan 2 98 100 1 1 [(3,729),(5,625),(19,361)]) rfl
   (both (scan 2 95 97 1 1 [(3,729),(5,625),(19,361)]) (scan 2 95 96 1 1 [(3,729),(5,625),(19,361)]) (scan 2 97 97 1 1 [(3,729),(5,625),(19,361)]) rfl
   (win (scan 2 95 96 1 1 [(3,729),(5,625),(19,361)]) 2 (by decide +kernel))
   (via (scan 2 97 97 1 1 [(3,729),(5,625),(19,361)]) (main 2 98 1 1 [(3,729),(5,625),(19,361),(97,9409)]) rfl
   (via (main 2 98 1 1 [(3,729),(5,625),(19,361),(97,9409)]) (main 2 98 1 1 [(5,625),(19,361),(3,6561),(97,9409)]) rfl
   (via (main 2 98 1 1 [(5,625),(19,361),(3,6561),(97,9409)]) (main 2 98 1 1 [(19,361),(3,6561),(5,15625),(97,9409)]) rfl
   (via (main 2 98 1 1 [(19,361),(3,6561),(5,15625),(97,9409)]) (main 2 98 1 1 [(3,6561),(5,15625),(97,9409),(19,130321)]) rfl
   (via (main 2 98 1 1 [(3,6561),(5,15625),(97,9409),(19,130321)]) (main 2 98 1 1 [(5,15625),(3,59049),(97,9409),(19,130321)]) rfl
   (via (main 2 98 1 1 [(5,15625),(3,59049),(97,9409),(19,130321)]) (main 2 98 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) rfl
   (both (main 2 98 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) (scan 1 8608 13520 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) (scan 1 13521 18432 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) rfl
   (both (scan 1 8608 13520 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) (scan 1 8608 11064 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) (scan 1 11065 13520 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) rfl
   (both (scan 1 8608 11064 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) (scan 1 8608 9836 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) (scan 1 9837 11064 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) rfl
   (win (scan 1 8608 9836 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) 40 (by decide +kernel))
   (win (scan 1 9837 11064 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) 30 (by decide +kernel)))
   (both (scan 1 11065 13520 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) (scan 1 11065 12292 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) (scan 1 12293 13520 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) rfl
   (win (scan 1 11065 12292 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) 29 (by decide +kernel))
   (win (scan 1 12293 13520 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) 31 (by decide +kernel))))
   (both (scan 1 13521 18432 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) (scan 1 13521 15976 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) (scan 1 15977 18432 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) rfl
   (both (scan 1 13521 15976 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) (scan 1 13521 14748 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) (scan 1 14749 15976 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) rfl
   (win (scan 1 13521 14748 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) 29 (by decide +kernel))
   (win (scan 1 14749 15976 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) 27 (by decide +kernel)))
   (both (scan 1 15977 18432 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) (scan 1 15977 17204 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) (scan 1 17205 18432 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) rfl
   (win (scan 1 15977 17204 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) 26 (by decide +kernel))
   (win (scan 1 17205 18432 1 1 [(3,59049),(97,9409),(5,390625),(19,130321)]) 27 (by decide +kernel))))))))))))
   (win (scan 2 98 100 1 1 [(3,729),(5,625),(19,361)]) 3 (by decide +kernel))))
   (both (scan 2 101 113 1 1 [(3,729),(5,625),(19,361)]) (scan 2 101 107 1 1 [(3,729),(5,625),(19,361)]) (scan 2 108 113 1 1 [(3,729),(5,625),(19,361)]) rfl
   (both (scan 2 101 107 1 1 [(3,729),(5,625),(19,361)]) (scan 2 101 104 1 1 [(3,729),(5,625),(19,361)]) (scan 2 105 107 1 1 [(3,729),(5,625),(19,361)]) rfl
   (both (scan 2 101 104 1 1 [(3,729),(5,625),(19,361)]) (scan 2 101 102 1 1 [(3,729),(5,625),(19,361)]) (scan 2 103 104 1 1 [(3,729),(5,625),(19,361)]) rfl
   (both (scan 2 101 102 1 1 [(3,729),(5,625),(19,361)]) (scan 2 101 101 1 1 [(3,729),(5,625),(19,361)]) (scan 2 102 102 1 1 [(3,729),(5,625),(19,361)]) rfl
   (via (scan 2 101 101 1 1 [(3,729),(5,625),(19,361)]) (main 2 102 1 1 [(3,729),(5,625),(19,361),(101,10201)]) rfl
   (via (main 2 102 1 1 [(3,729),(5,625),(19,361),(101,10201)]) (main 2 102 1 1 [(5,625),(19,361),(3,6561),(101,10201)]) rfl
   (via (main 2 102 1 1 [(5,625),(19,361),(3,6561),(101,10201)]) (main 2 102 1 1 [(19,361),(3,6561),(5,15625),(101,10201)]) rfl
   (via (main 2 102 1 1 [(19,361),(3,6561),(5,15625),(101,10201)]) (main 2 102 1 1 [(3,6561),(5,15625),(101,10201),(19,130321)]) rfl
   (via (main 2 102 1 1 [(3,6561),(5,15625),(101,10201),(19,130321)]) (main 2 102 1 1 [(5,15625),(3,59049),(101,10201),(19,130321)]) rfl
   (both (main 2 102 1 1 [(5,15625),(3,59049),(101,10201),(19,130321)]) (scan 1 1849 2844 1 1 [(5,15625),(3,59049),(101,10201),(19,130321)]) (scan 1 2845 3840 1 1 [(5,15625),(3,59049),(101,10201),(19,130321)]) rfl
   (win (scan 1 1849 2844 1 1 [(5,15625),(3,59049),(101,10201),(19,130321)]) 35 (by decide +kernel))
   (win (scan 1 2845 3840 1 1 [(5,15625),(3,59049),(101,10201),(19,130321)]) 27 (by decide +kernel))))))))
   (win (scan 2 102 102 1 1 [(3,729),(5,625),(19,361)]) 1 (by decide +kernel)))
   (win (scan 2 103 104 1 1 [(3,729),(5,625),(19,361)]) 45 (by decide +kernel)))
   (win (scan 2 105 107 1 1 [(3,729),(5,625),(19,361)]) 35 (by decide +kernel)))
   (win (scan 2 108 113 1 1 [(3,729),(5,625),(19,361)]) 38 (by decide +kernel))))
   (win (scan 2 114 138 1 1 [(3,729),(5,625),(19,361)]) 39 (by decide +kernel)))
   (win (scan 2 139 188 1 1 [(3,729),(5,625),(19,361)]) 38 (by decide +kernel)))
   (win (scan 2 189 288 1 1 [(3,729),(5,625),(19,361)]) 36 (by decide +kernel)))))
   (win (scan 3 20 20 1 1 [(3,81),(5,625)]) 1 (by decide +kernel)))
   (win (scan 3 21 21 1 1 [(3,81),(5,625)]) 1 (by decide +kernel))))
   (both (scan 3 22 27 1 1 [(3,81),(5,625)]) (scan 3 22 24 1 1 [(3,81),(5,625)]) (scan 3 25 27 1 1 [(3,81),(5,625)]) rfl
   (both (scan 3 22 24 1 1 [(3,81),(5,625)]) (scan 3 22 23 1 1 [(3,81),(5,625)]) (scan 3 24 24 1 1 [(3,81),(5,625)]) rfl
   (both (scan 3 22 23 1 1 [(3,81),(5,625)]) (scan 3 22 22 1 1 [(3,81),(5,625)]) (scan 3 23 23 1 1 [(3,81),(5,625)]) rfl
   (win (scan 3 22 22 1 1 [(3,81),(5,625)]) 1 (by decide +kernel))
   (via (scan 3 23 23 1 1 [(3,81),(5,625)]) (main 3 24 1 1 [(3,81),(5,625),(23,529)]) rfl
   (via (main 3 24 1 1 [(3,81),(5,625),(23,529)]) (main 3 24 1 1 [(3,729),(5,625),(23,529)]) rfl
   (both (main 3 24 1 1 [(3,729),(5,625),(23,529)]) (scan 2 48 99 1 1 [(3,729),(5,625),(23,529)]) (scan 2 100 150 1 1 [(3,729),(5,625),(23,529)]) rfl
   (both (scan 2 48 99 1 1 [(3,729),(5,625),(23,529)]) (scan 2 48 73 1 1 [(3,729),(5,625),(23,529)]) (scan 2 74 99 1 1 [(3,729),(5,625),(23,529)]) rfl
   (both (scan 2 48 73 1 1 [(3,729),(5,625),(23,529)]) (scan 2 48 60 1 1 [(3,729),(5,625),(23,529)]) (scan 2 61 73 1 1 [(3,729),(5,625),(23,529)]) rfl
   (both (scan 2 48 60 1 1 [(3,729),(5,625),(23,529)]) (scan 2 48 54 1 1 [(3,729),(5,625),(23,529)]) (scan 2 55 60 1 1 [(3,729),(5,625),(23,529)]) rfl
   (win (scan 2 48 54 1 1 [(3,729),(5,625),(23,529)]) 38 (by decide +kernel))
   (win (scan 2 55 60 1 1 [(3,729),(5,625),(23,529)]) 35 (by decide +kernel)))
   (win (scan 2 61 73 1 1 [(3,729),(5,625),(23,529)]) 35 (by decide +kernel)))
   (win (scan 2 74 99 1 1 [(3,729),(5,625),(23,529)]) 32 (by decide +kernel)))
   (win (scan 2 100 150 1 1 [(3,729),(5,625),(23,529)]) 29 (by decide +kernel))))))
   (win (scan 3 24 24 1 1 [(3,81),(5,625)]) 1 (by decide +kernel)))
   (win (scan 3 25 27 1 1 [(3,81),(5,625)]) 3 (by decide +kernel))))
   (both (scan 3 28 39 1 1 [(3,81),(5,625)]) (scan 3 28 33 1 1 [(3,81),(5,625)]) (scan 3 34 39 1 1 [(3,81),(5,625)]) rfl
   (win (scan 3 28 33 1 1 [(3,81),(5,625)]) 44 (by decide +kernel))
   (win (scan 3 34 39 1 1 [(3,81),(5,625)]) 33 (by decide +kernel))))
   (win (scan 3 40 64 1 1 [(3,81),(5,625)]) 35 (by decide +kernel)))
   (both (main 4 6 25 31 [(3,81)]) (scan 3 13 35 25 31 [(3,81)]) (scan 3 36 57 25 31 [(3,81)]) rfl
   (both (scan 3 13 35 25 31 [(3,81)]) (scan 3 13 24 25 31 [(3,81)]) (scan 3 25 35 25 31 [(3,81)]) rfl
   (both (scan 3 13 24 25 31 [(3,81)]) (scan 3 13 18 25 31 [(3,81)]) (scan 3 19 24 25 31 [(3,81)]) rfl
   (both (scan 3 13 18 25 31 [(3,81)]) (scan 3 13 15 25 31 [(3,81)]) (scan 3 16 18 25 31 [(3,81)]) rfl
   (win (scan 3 13 15 25 31 [(3,81)]) 4 (by decide +kernel))
   (both (scan 3 16 18 25 31 [(3,81)]) (scan 3 16 17 25 31 [(3,81)]) (scan 3 18 18 25 31 [(3,81)]) rfl
   (both (scan 3 16 17 25 31 [(3,81)]) (scan 3 16 16 25 31 [(3,81)]) (scan 3 17 17 25 31 [(3,81)]) rfl
   (win (scan 3 16 16 25 31 [(3,81)]) 1 (by decide +kernel))
   (via (scan 3 17 17 25 31 [(3,81)]) (main 3 18 25 31 [(3,81),(17,289)]) rfl
   (via (main 3 18 25 31 [(3,81),(17,289)]) (main 3 18 25 31 [(3,729),(17,289)]) rfl
   (both (main 3 18 25 31 [(3,729),(17,289)]) (scan 2 79 165 25 31 [(3,729),(17,289)]) (scan 2 166 252 25 31 [(3,729),(17,289)]) rfl
   (both (scan 2 79 165 25 31 [(3,729),(17,289)]) (scan 2 79 122 25 31 [(3,729),(17,289)]) (scan 2 123 165 25 31 [(3,729),(17,289)]) rfl
   (both (scan 2 79 122 25 31 [(3,729),(17,289)]) (scan 2 79 100 25 31 [(3,729),(17,289)]) (scan 2 101 122 25 31 [(3,729),(17,289)]) rfl
   (win (scan 2 79 100 25 31 [(3,729),(17,289)]) 37 (by decide +kernel))
   (win (scan 2 101 122 25 31 [(3,729),(17,289)]) 34 (by decide +kernel)))
   (win (scan 2 123 165 25 31 [(3,729),(17,289)]) 34 (by decide +kernel)))
   (win (scan 2 166 252 25 31 [(3,729),(17,289)]) 30 (by decide +kernel))))))
   (win (scan 3 18 18 25 31 [(3,81)]) 1 (by decide +kernel))))
   (both (scan 3 19 24 25 31 [(3,81)]) (scan 3 19 21 25 31 [(3,81)]) (scan 3 22 24 25 31 [(3,81)]) rfl
   (win (scan 3 19 21 25 31 [(3,81)]) 41 (by decide +kernel))
   (both (scan 3 22 24 25 31 [(3,81)]) (scan 3 22 23 25 31 [(3,81)]) (scan 3 24 24 25 31 [(3,81)]) rfl
   (both (scan 3 22 23 25 31 [(3,81)]) (scan 3 22 22 25 31 [(3,81)]) (scan 3 23 23 25 31 [(3,81)]) rfl
   (win (scan 3 22 22 25 31 [(3,81)]) 1 (by decide +kernel))
   (via (scan 3 23 23 25 31 [(3,81)]) (main 3 24 25 31 [(3,81),(23,529)]) rfl
   (via (main 3 24 25 31 [(3,81),(23,529)]) (main 3 24 25 31 [(3,729),(23,529)]) rfl
   (both (main 3 24 25 31 [(3,729),(23,529)]) (scan 2 35 71 25 31 [(3,729),(23,529)]) (scan 2 72 108 25 31 [(3,729),(23,529)]) rfl
   (both (scan 2 35 71 25 31 [(3,729),(23,529)]) (scan 2 35 53 25 31 [(3,729),(23,529)]) (scan 2 54 71 25 31 [(3,729),(23,529)]) rfl
   (both (scan 2 35 53 25 31 [(3,729),(23,529)]) (scan 2 35 44 25 31 [(3,729),(23,529)]) (scan 2 45 53 25 31 [(3,729),(23,529)]) rfl
   (win (scan 2 35 44 25 31 [(3,729),(23,529)]) 32 (by decide +kernel))
   (win (scan 2 45 53 25 31 [(3,729),(23,529)]) 26 (by decide +kernel)))
   (win (scan 2 54 71 25 31 [(3,729),(23,529)]) 26 (by decide +kernel)))
   (win (scan 2 72 108 25 31 [(3,729),(23,529)]) 27 (by decide +kernel))))))
   (win (scan 3 24 24 25 31 [(3,81)]) 1 (by decide +kernel)))))
   (win (scan 3 25 35 25 31 [(3,81)]) 36 (by decide +kernel)))
   (win (scan 3 36 57 25 31 [(3,81)]) 31 (by decide +kernel)))))))
   (win (scan 4 6 6 1 1 [(3,9)]) 1 (by decide +kernel)))
   (win (scan 4 7 8 1 1 [(3,9)]) 46 (by decide +kernel)))
   (win (scan 4 9 12 1 1 [(3,9)]) 31 (by decide +kernel)))
   (win (scan 4 13 20 1 1 [(3,9)]) 14 (by decide +kernel))))
   (win (scan 5 4 4 1 1 []) 1 (by decide +kernel)))
   (win (scan 5 5 5 1 1 []) 14 (by decide +kernel)))
   (win (scan 5 6 7 1 1 []) 6 (by decide +kernel)))
   (win (scan 5 8 12 1 1 []) 4 (by decide +kernel)))

end Six

theorem result : OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro n _ ho hn hc e
  exact Six.result (Six.init n hn ho hc e)

end Child1

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H2_R1.H2 :=
  OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H2_R1_H2_R1.main Child0.result Child1.result
