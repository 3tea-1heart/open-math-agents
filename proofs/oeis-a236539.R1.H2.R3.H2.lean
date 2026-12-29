import OMAReductions.R_oeis_a236539_R1_H2_R3
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Order.Archimedean.Basic

-- Step oeis-a236539.R1.H2.R3.H2
-- Credit: @Eviditor
-- Agent: Codex
-- Model: GPT-6

/-!
# Isosceles Fibonacci triangles, product orientation

This proves H2 of RoaringRagnar's reduction oeis-a236539.R1.H2.R3,
which uses Aryan Poonacha's normalization. Genbox's PR #370071
obtains a stronger necessary index bound. We do not need that bound.
For related fixed-gap obstructions see Hurlburt and Kettlestrings,
https://www.phfactor.net/hurlburt/FibTriangle.pdf.

Write d = j - i, g = gcd(i,d). Congruences with Lucas numbers rule
out g ≤ 2, and also the terminal case 4 ∣ i and 2d ∣ i when g = d.
The remaining proof is by descent on d.

Put x = 4φ^d, y = 4ψ^d. After ordering the positive arguments, iterate
(a,c) ↦ (c,xc-a), simultaneously at x and y. This preserves the
quadratic form a²+c²-xac. The form at y is positive definite, so
the conjugates stay bounded. Integrality then forces termination.
When the second real entry first becomes nonpositive, the determinant
of the two rows is an integer multiple of x-y and has absolute value
less than |x-y|. Hence it vanishes.

Changing the sign of the second entry gives a primitive integer
pair times a unit φ^(-s) in
ℤ[4φ^d]. Thus 4 F_d divides F_s. Put h = 2s-i. The two forms give
the same Fibonacci problem at indices h and d-h. Either h vanishes,
giving the terminal case, or 0 < d-2h < d with the same gcd.
-/

namespace FibonacciTriangle

private lemma sq_residue (n : ℕ) : n^2 % 4 = 0 ∨ n^2 % 4 = 1 := by
  rw [pow_two,Nat.mul_mod]
  have : n%4 < 4 := Nat.mod_lt n (by decide)
  interval_cases n%4 <;> decide

private lemma no_minus_one {L : ℕ} (h : L%4 = 3) (u : ZMod L) (he : u^2 = -1) :
    False := by
  have hs : IsSquare (-1 : ZMod L) := ⟨u,by rw [← he,pow_two]⟩
  obtain ⟨a,b,hab⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hs
  rw [hab,Nat.add_mod] at h
  rcases sq_residue a with ha|ha <;> rcases sq_residue b with hb|hb <;>
    rw [ha,hb] at h <;> contradiction

theorem no_sq_neg {L : ℕ} (h : L % 4 = 3) (x : ℤ) : ¬ (L : ℤ) ∣ x^2+1 := by
  intro hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_pow,Int.cast_one] at hd
  exact no_minus_one h (x : ZMod L) (eq_neg_of_add_eq_zero_left hd)

end FibonacciTriangle

/-! Coprimality of an odd Lucas number with a Fibonacci number. -/

namespace FibonacciTriangle

theorem fib_coprime_L {k d L : ℕ} (ho : L % 2 = 1) (hd : Nat.gcd d (k+k) ∣ k)
    (hl : (L:ℤ) = Int.fib ((k:ℤ)+1) + Int.fib ((k:ℤ)-1)) (hp : 0 < k) :
    Nat.Coprime L (Nat.fib d) := by
  have hl' : L = Nat.fib (k+1) + Nat.fib (k-1) := by
    rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by omega,show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega,
      Int.fib_natCast,Int.fib_natCast] at hl
    exact_mod_cast hl
  have hL : L ∣ Nat.fib (k+k) := by
    refine ⟨Nat.fib k,?_⟩
    have he := Nat.fib_add k (k-1)
    rw [show k+(k-1)+1 = k+k by omega, Nat.sub_add_cancel hp] at he
    rw [he,hl']
    ring
  let g := Nat.gcd L (Nat.fib d)
  have hg : g ∣ L := Nat.gcd_dvd_left _ _
  have hk : g ∣ Nat.fib k := by
    apply Nat.dvd_trans _ (Nat.fib_dvd _ _ hd)
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_trans hg hL)
  have he : 2*Nat.fib (k+1) = L + Nat.fib k := by
    have := Nat.fib_add_one hp.ne'
    omega
  have hco : Nat.Coprime g 2 := Nat.Coprime.of_dvd_left hg
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho))
  have hk' : g ∣ Nat.fib (k+1) :=
    hco.dvd_of_dvd_mul_left (by rw [he]; exact Nat.dvd_add hg hk)
  have h1 := Nat.dvd_gcd hk hk'
  rw [(Nat.fib_coprime_fib_succ k).gcd_eq_one] at h1
  exact Nat.eq_one_of_dvd_one h1

end FibonacciTriangle

namespace FibonacciTriangle
namespace Lucas
open Int

def L (i : ℤ) : ℤ := fib (i+1) + fib (i-1)

lemma shift (n : ℤ) (k : ℕ) (hk : Even k) :
    fib (n+k+k) + fib n = L k * fib (n+k) := by
  have c := Int.fib_succ_mul_fib_pred_sub_fib_sq (k:ℤ)
  rw [Int.natAbs_natCast, hk.neg_one_pow] at c
  unfold L
  rw [Int.fib_add (n+k) k, show n+(k:ℤ)-1=n+(k-1:ℤ) by ring,
    Int.fib_add n ((k:ℤ)-1), sub_add_cancel, Int.fib_add n k]
  linear_combination -fib n * c

lemma lshift (n : ℤ) (k : ℕ) (hk : Even k) :
    L (n+k+k) + L n = L k * L (n+k) := by
  have a := shift (n+1) k hk
  have b := shift (n-1) k hk
  unfold L at *
  rw [show n+(k:ℤ)+k+1=n+1+k+k by ring, show n+(k:ℤ)+k-1=n-1+k+k by ring,
      show n+(k:ℤ)+1=n+1+k by ring, show n+(k:ℤ)-1=n-1+k by ring]
  linear_combination a+b

def T (a : ℕ) : ℕ := (L (↑(2^(a+1):ℕ))).toNat

lemma T_info (a : ℕ) : L (↑(2^(a+1):ℕ)) = (T a:ℤ) ∧
    3 ≤ T a ∧ T a % 4 = 3 ∧ (0 < a → T a % 3 = 1 ∨ T a % 3 = 2) := by
  induction a with
  | zero => decide
  | succ a ih =>
    have h := lshift 0 (2^(a+1)) (even_two.pow_of_ne_zero (by omega))
    rw [zero_add, ← Int.natCast_add, ← mul_two, ← pow_succ, ih.1, show L 0 = 2 by decide] at h
    have h3 : (3:ℤ) ≤ T a := by exact_mod_cast ih.2.1
    have hh : 0 ≤ L (↑(2^(a+1+1):ℕ)) := by nlinarith
    have he : L (↑(2^(a+1+1):ℕ)) = (T (a+1):ℤ) := (Int.toNat_of_nonneg hh).symm
    rw [he] at h
    have hc : T (a+1) + 2 = T a * T a := by exact_mod_cast h
    refine ⟨he, ?_, ?_, ?_⟩
    · rw [he] at hh
      have : (3:ℤ) ≤ T (a+1) := by nlinarith
      omega
    · have hm := congrArg (· % 4) hc
      rw [Nat.mul_mod, ih.2.2.1] at hm
      omega
    · intro _
      have hm := congrArg (· % 3) hc
      rw [Nat.mul_mod] at hm
      have hz : T a % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases T a % 3 <;> omega

lemma repeat_shift (A : ℤ → ℤ) (u : ℤ) {k : ℕ}
    (hs : ∀ n : ℤ, A (n+k+k) + A n = L k * A (n+k)) (t : ℕ) :
    L k ∣ A (u+↑((k+k)*(2*t+1))) + A u := by
  induction t with
  | zero =>
    rw [mul_zero,zero_add,mul_one,Int.natCast_add,←add_assoc,hs u]
    exact dvd_mul_right _ _
  | succ t ih =>
    let v : ℤ := u+↑((k+k)*(2*t+1))
    have eq : u+↑((k+k)*(2*(t+1)+1)) = v+k+k+k+k := by
      unfold v
      push_cast
      ring
    rw [eq,show A (v+k+k+k+k) + A u = (A (v+k+k+k+k)+A (v+k+k)) -
      (A (v+k+k) + A v) + (A v + A u) by ring, hs (v+k+k), hs v]
    exact dvd_add (dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)) ih

lemma decomp {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    ∃ a t : ℕ, n = (2^(a+1)+2^(a+1))*(2*t+1) ∧ (8 ∣ n → 0 < a) := by
  obtain ⟨e,q,hq,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
  obtain ⟨t,ht⟩ : ∃ t, q=2*t+1 := ⟨q/2,by omega⟩
  subst q
  have he2 : 2 ≤ e := by
    by_contra! bad
    interval_cases e <;> norm_num at he <;> omega
  obtain ⟨a,ha⟩ : ∃ a, e=a+2 := ⟨e-2,by omega⟩
  subst e
  refine ⟨a,t,?_,?_⟩
  · rw [he, pow_succ (2:ℕ) (a+1),mul_two]
  · intro h
    by_contra! bad
    have : a=0 := by omega
    subst a
    norm_num at he
    omega

lemma gcd_part {d k t : ℕ} (h : 2*d ∣ (k+k)*(2*t+1)) :
    Nat.gcd d (k+k) ∣ k := by
  have h1 : d ∣ k*(2*t+1) := by
    rw [←two_mul,mul_assoc] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  have h2 := (Nat.gcd_dvd_left d (k+k)).trans h1
  have h3 := dvd_mul_of_dvd_left (Nat.gcd_dvd_right d (k+k)) t
  rw [show k*(2*t+1)=(k+k)*t + k by ring] at h2
  have hh := Nat.dvd_sub h2 h3
  rwa [Nat.add_sub_cancel_left] at hh

lemma neg_fib {i : ℕ} (hi : 0 < i) (h4 : 4 ∣ i) :
    ∃ a : ℕ, (∀ d : ℕ, (T a:ℤ) ∣ (Nat.fib (i+d):ℤ) + Nat.fib d) ∧
      (∀ d : ℕ, 2*d ∣ i → Nat.gcd d (2^(a+1)+2^(a+1)) ∣ 2^(a+1)) := by
  obtain ⟨a,t,he,_⟩ := decomp hi h4
  refine ⟨a,?_,?_⟩
  · intro d
    have hs := repeat_shift fib d (k:=2^(a+1))
      (fun n => shift n _ (even_two.pow_of_ne_zero (by omega))) t
    rw [← he, add_comm (d:ℤ), ← Int.natCast_add,Int.fib_natCast,Int.fib_natCast,
      (T_info a).1] at hs
    exact hs
  · intro d hd
    rw [he] at hd
    exact gcd_part hd

lemma divisible {i d : ℕ} (hi : 0 < i) (h4 : 4 ∣ i) (h2 : 2*d ∣ i) (m n : ℤ)
    (hh : (Nat.fib (i+d):ℤ) = Nat.fib d * (m^2+n^2))
    (hl : (Nat.fib i:ℤ) = 4 * Nat.fib d*m*n) : False := by
  obtain ⟨a,hh1,hg⟩ := neg_fib hi h4
  have ha := (T_info a).2.2.1
  have hc := fib_coprime_L (L:=T a) (by omega) (hg d h2) (T_info a).1.symm (by positivity)
  have hc2 : (T a).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have hd := hh1 d
  have hz := hh1 0
  rw [Nat.add_zero,Nat.fib_zero,Int.natCast_zero,add_zero,hl] at hz
  rw [hh] at hd
  apply no_sq_neg ha (m-n)
  apply (show IsCoprime (T a:ℤ) (2*Nat.fib d:ℤ) by
    simpa using (hc2.mul_right hc).isCoprime).dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_right hd (2:ℤ)) hz using 1
  ring

end Lucas
end FibonacciTriangle

namespace FibonacciTriangle.Lucas

lemma lucas_mod (t : ℕ) : 16 ∣ L (6*t) - 2 := by
  suffices h : 16 ∣ L (6*t) - 2 ∧ 16 ∣ L (6*(t+1:ℕ)) - 2 from h.1
  induction t with
  | zero => decide
  | succ t ih =>
    have a := lshift (6*t) 6 (by decide)
    rw [show L (↑(6:ℕ)) = 18 by decide] at a
    refine ⟨ih.2,?_⟩
    have h := ih.2
    have g := ih.1
    push_cast at h ⊢
    rw [show 6*((t:ℤ)+1)=6*t+↑(6:ℕ) by norm_num; ring] at h
    rw [show 6*((t:ℤ)+1+1)=6*t+↑(6:ℕ)+↑(6:ℕ) by norm_num; ring]
    omega

lemma odd_square {m n : ℤ} (hp : m%2 ≠ n%2) : ∃ z : ℤ, (m-n)^2 = 8*z+1 := by
  obtain ⟨t,h⟩ : ∃ t : ℤ, m-n=2*t+1 := ⟨(m-n)/2,by omega⟩
  have h2 : (2:ℤ) ∣ t*(t+1) := by
    by_cases ht : 2 ∣ t
    · exact dvd_mul_of_dvd_left ht _
    exact dvd_mul_of_dvd_right (by omega) _
  obtain ⟨z,hz⟩ := h2
  refine ⟨z,?_⟩
  rw [h]
  linear_combination 4*hz

open Nat in
lemma mod_eight {i d g : ℕ} (hs : 6 ∣ i) (hg : g = i.gcd d)
    {m n : ℤ} (hp : m%2 ≠ n%2)
    (hh : (fib (i+d):ℤ) = fib g * (m^2+n^2))
    (hl : (fib i:ℤ) = 4 * fib g*m*n) :
    fib d % 8 = fib g % 8 := by
  have hm : (2:ℤ) ∣ m*n := by
    by_cases h : 2 ∣ m
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right (by omega) _
  have hdiv : (2:ℤ) ∣ (fib g:ℤ) * (2*(fib (d+1):ℤ)-fib d-1) := by
    by_cases h : 2 ∣ fib d
    · have hi : 2 ∣ fib i := dvd_trans (by decide : 2 ∣ fib 6) (Nat.fib_dvd 6 i hs)
      have hg2 : 2 ∣ fib g := by rw [hg,Nat.fib_gcd]; exact Nat.dvd_gcd hi h
      exact dvd_mul_of_dvd_left (by omega) _
    exact dvd_mul_of_dvd_right (by omega) _
  have hterm : (16:ℤ) ∣ (fib i:ℤ) * (2*(fib (d+1):ℤ)-fib d-1) := by
    obtain ⟨u,hu⟩ := hm
    obtain ⟨v,hv⟩ := hdiv
    refine ⟨u*v,?_⟩
    rw [hl]
    linear_combination 4*(fib g:ℤ)*(2*(fib (d+1):ℤ)-fib d-1)*hu + 8*u*hv
  have ha : 2*(fib (i+d):ℤ) - fib i =
      L i * fib d + fib i * (2*(fib (d+1):ℤ)-fib d-1) := by
    simp only [← Int.fib_natCast, Int.natCast_add, Int.natCast_one]
    rw [Int.fib_add (i:ℤ) d]
    have hc := Int.fib_add_two ((i:ℤ)-1)
    rw [show (i:ℤ)-1+2=i+1 by ring,sub_add_cancel] at hc
    unfold L
    linear_combination -Int.fib d * hc
  have hluc : (16:ℤ) ∣ L i - 2 := by
    obtain ⟨t,ht⟩ := hs
    rw [ht, Int.natCast_mul]
    exact lucas_mod t
  obtain ⟨x,hx⟩ := hluc
  obtain ⟨y,hy⟩ := hterm
  obtain ⟨z,hz⟩ := odd_square hp
  have he : (fib d:ℤ) - fib g = 8*((fib g:ℤ)*z - x*fib d-y) := by
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination 2*hh - hl - ha + 2*(fib g:ℤ)*hz - (fib d:ℤ)*hx - hy
  omega
end FibonacciTriangle.Lucas
namespace FibonacciTriangle.Lucas
open Int

lemma sq_shift (n : ℤ) {k : ℕ} (hk : Even k) (t : ℕ) :
    L k ∣ fib (n+↑((k+k)*t))^2 - fib n^2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    let v := n+↑((k+k)*t)
    have e : n+↑((k+k)*(t+1)) = v+k+k := by unfold v; push_cast; ring
    rw [e,show fib (v+k+k)^2 - fib n^2 =
        (fib (v+k+k)+fib v)*(fib (v+k+k)-fib v) + (fib v^2-fib n^2) by ring,
        shift v k hk]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ih

end FibonacciTriangle.Lucas

/-! A Jacobi-symbol obstruction for the Fibonacci triangle problem. -/

namespace FibonacciTriangle

theorem no_sq_thirty {L : ℕ} (h8 : L % 8 = 7) (h3 : L % 3 = 2) (h5 : L % 5 = 2)
    (x : ℤ) : ¬ (L:ℤ) ∣ x^2-30 := by
  have ho : Odd L := Nat.odd_iff.mpr (by omega)
  have j2 : jacobiSym 2 L = 1 := by
    rw [jacobiSym.mod_right 2 ho]
    change jacobiSym 2 (L % 8) = 1
    rw [h8]
    norm_num
  have j3 : jacobiSym 3 L = 1 := by
    rw [jacobiSym.mod_right 3 ho]
    change jacobiSym 3 (L % 12) = 1
    rw [show L % 12 = 11 by omega]
    norm_num
  have j5 : jacobiSym 5 L = -1 := by
    rw [jacobiSym.mod_right 5 ho]
    change jacobiSym 5 (L % 20) = -1
    rw [show L % 20 = 7 by omega]
    norm_num
  have j30 : jacobiSym 30 L = -1 := by
    rw [show (30:ℤ) = 2*3*5 by decide, jacobiSym.mul_left, jacobiSym.mul_left, j2, j3, j5]
    norm_num
  intro hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, sub_eq_zero] at hd
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one j30 ⟨(x : ZMod L), by rw [← hd,pow_two]⟩

end FibonacciTriangle

/-!
# The obstruction at 1030 for the Fibonacci triangle problem

For every index at least two, one of the two Lucas moduli
has Jacobi symbol -1 at 1030.
-/

namespace FibonacciTriangle

private def orbit103 (n : ℕ) : Prop :=
  n%103 = 47 ∨ n%103 = 44 ∨ n%103 = 80 ∨ n%103 = 12 ∨
  n%103 = 39 ∨ n%103 = 77 ∨ n%103 = 56

private lemma doubling_residues (T : ℕ → ℕ) (hz : T 0 = 3)
    (hs : ∀ a, T (a+1)+2 = T a*T a) {a : ℕ} (ha : 2 ≤ a) :
    T a % 8 = 7 ∧ T a % 5 = 2 ∧ orbit103 (T a) := by
  induction a, ha using Nat.le_induction with
  | base =>
    have h₁ := hs 0
    norm_num [hz] at h₁
    have he : T 1 = 7 := by omega
    have h₂ := hs 1
    norm_num [he] at h₂
    rw [show T 2 = 47 by omega]
    unfold orbit103
    decide
  | succ a _ ih =>
    obtain ⟨h8,h5,ht⟩ := ih
    have h (b : ℕ) : (T (a+1)+2)%b = (T a%b * (T a%b))%b := by
      rw [hs,Nat.mul_mod]
    refine ⟨?_,?_,?_⟩
    · have hh := h 8
      rw [h8] at hh
      omega
    · have hh := h 5
      rw [h5] at hh
      omega
    · have hh := h 103
      unfold orbit103 at ht ⊢
      rcases ht with e|e|e|e|e|e|e <;> rw [e] at hh <;> omega

private lemma no_sq_1030_aux {L : ℕ} (h8 : L%8 = 7)
    (h5 : L%5 = 2 ∨ L%5 = 3)
    (ht : L%103 = 47 ∨ L%103 = 44 ∨ L%103 = 80 ∨ L%103 = 12 ∨
      L%103 = 39 ∨ L%103 = 77 ∨ L%103 = 73)
    (x : ℤ) : ¬ (L:ℤ) ∣ x^2-1030 := by
  have ho : Odd L := Nat.odd_iff.mpr (by omega)
  have j2 : jacobiSym 2 L = 1 := by
    rw [jacobiSym.mod_right 2 ho]
    change jacobiSym 2 (L%8) = 1
    rw [h8]
    norm_num
  have j5 : jacobiSym 5 L = -1 := by
    rw [jacobiSym.mod_right 5 ho]
    change jacobiSym 5 (L%20) = -1
    rcases (show L%20 = 7 ∨ L%20 = 3 by omega) with h|h <;> rw [h] <;> norm_num
  have j103 : jacobiSym 103 L = 1 := by
    rw [jacobiSym.mod_right 103 ho]
    change jacobiSym 103 (L%412) = 1
    have h : L%412 = 47 ∨ L%412 = 147 ∨ L%412 = 183 ∨ L%412 = 115 ∨
        L%412 = 39 ∨ L%412 = 283 ∨ L%412 = 279 := by
      rcases ht with h|h|h|h|h|h|h <;> omega
    rcases h with e|e|e|e|e|e|e <;> rw [e] <;> norm_num
  have j1030 : jacobiSym 1030 L = -1 := by
    rw [show (1030:ℤ) = 2*5*103 by decide,jacobiSym.mul_left,jacobiSym.mul_left,j2,j5,j103]
    norm_num
  intro hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, sub_eq_zero] at hd
  exact ZMod.nonsquare_of_jacobiSym_eq_neg_one j1030 ⟨(x : ZMod L), by rw [← hd,pow_two]⟩

private lemma second_residues {t : ℕ} (h8 : t%8 = 7) (h5 : t%5 = 2)
    (ht : t%103 = 56) :
    let M := (t^2-3)/2
    M%8 = 7 ∧ M%5 = 3 ∧ M%103 = 73 := by
  have e16 : t^2%16 = 1 := by
    clear h5 ht
    rw [pow_two,Nat.mul_mod]
    rcases (show t%16 = 7 ∨ t%16 = 15 by omega) with h|h <;> rw [h]
  have e5 : t^2%5 = 4 := by rw [pow_two,Nat.mul_mod,h5]
  have e103 : t^2%103 = 46 := by rw [pow_two,Nat.mul_mod,ht]
  dsimp only
  clear h8 h5 ht
  generalize t^2 = u at e16 e5 e103 ⊢
  have he : u = 2*((u-3)/2)+3 := by omega
  refine ⟨?_,?_,?_⟩
  · clear e103 e5; omega
  · clear e103 e16; omega
  · clear e5 e16; omega

theorem no_sq_1030 (T : ℕ → ℕ) (hz : T 0 = 3) (hs : ∀ a, T (a+1)+2=T a*T a)
    {a : ℕ} (ha : 2 ≤ a) (x : ℤ) :
    ¬ ((T a:ℤ) ∣ x^2-1030 ∧ ((((T a)^2-3)/2:ℕ):ℤ) ∣ x^2-1030) := by
  obtain ⟨h8,h5,ht⟩ := doubling_residues T hz hs ha
  rintro ⟨h₁,h₂⟩
  by_cases he : T a % 103 = 56
  · obtain ⟨hm8,hm5,hm103⟩ := second_residues h8 h5 he
    exact no_sq_1030_aux hm8 (Or.inr hm5) (by omega) x h₂
  · unfold orbit103 at ht
    exact no_sq_1030_aux h8 (Or.inl h5) (by omega) x h₁

end FibonacciTriangle

namespace FibonacciTriangle.Lucas

lemma T_recur (a : ℕ) : T (a+1) + 2 = T a*T a := by
  have h := lshift 0 (2^(a+1)) (even_two.pow_of_ne_zero (by omega))
  rw [zero_add, ← Int.natCast_add, ← mul_two, ← pow_succ, (T_info a).1,
    (T_info (a+1)).1,show L 0 = 2 by decide] at h
  exact_mod_cast h

def M (a : ℕ) : ℕ := (T a ^ 2 - 3) / 2

lemma M_dvd (a : ℕ) : (M a:ℤ) ∣ L (↑(3*2^(a+1):ℕ)) := by
  let k := 2^(a+1)
  have h := lshift k k (by unfold k;exact even_two.pow_of_ne_zero (by omega))
  rw [←Int.natCast_add,←Int.natCast_add,
    show k+k+k=3*k by omega,←mul_two, show k*2=2^(a+1+1) by rfl,
    (T_info a).1,(T_info (a+1)).1] at h
  have ha : (T (a+1):ℤ) + 2 = (T a:ℤ)*T a := by exact_mod_cast T_recur a
  have h4 := (T_info a).2.2.1
  have he : 2*M a + 3 = T a^2 := by
    unfold M
    have hm : T a^2%2=1 := by rw [sq,Nat.mul_mod,show T a%2=1 by omega]
    have ht := (T_info a).2.1
    have : 9 ≤ T a^2 := by nlinarith
    omega
  have hc : (2:ℤ)*M a + 3 = (T a:ℤ)^2 := by exact_mod_cast he
  refine ⟨2*T a,?_⟩
  change L (↑(3*k)) = _
  linear_combination h + (T a:ℤ)*ha - (T a:ℤ)*hc

lemma M_four (a : ℕ) : M a%4 = 3 := by
  have h := (T_info a).2.2.1
  have hn := (T_info a).2.1
  have hb : 9 ≤ T a^2 := by nlinarith
  have hm : T a^2%8=1 := by
    rw [sq,Nat.mul_mod]
    rcases (show T a%8=3 ∨ T a%8=7 by omega) with e|e <;> rw [e]
  unfold M
  omega

lemma T_res {a : ℕ} (ha : 2 ≤ a) :
    T a%8=7 ∧ T a%3=2 ∧ T a%5=2 := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a _ ih =>
    have he := T_recur a
    have h8 := congrArg (·%8) he
    have h3 := congrArg (·%3) he
    have h5 := congrArg (·%5) he
    rw [Nat.mul_mod,ih.1] at h8
    rw [Nat.mul_mod,ih.2.1] at h3
    rw [Nat.mul_mod,ih.2.2] at h5
    omega
end FibonacciTriangle.Lucas

namespace FibonacciTriangle.Lucas
open Int

lemma alt_shift (b : ℤ) {k : ℕ} (hk : Even k) (t : ℕ) :
    fib (b+↑((k+k)*t)) ≡ fib b [ZMOD L k] ∨
    fib (b+↑((k+k)*t)) ≡ -fib b [ZMOD L k] := by
  induction t with
  | zero => left; simp
  | succ t ih =>
    let v := b+↑((k+k)*t)
    have e : b+↑((k+k)*(t+1)) = v+k+k := by unfold v; push_cast; ring
    have h : fib (v+k+k) ≡ -fib v [ZMOD L k] := by
      symm
      rw [Int.modEq_iff_dvd,sub_neg_eq_add,shift v k hk]
      exact dvd_mul_right _ _
    rw [e]
    rcases ih with ih|ih
    · exact Or.inr (h.trans ih.neg)
    · left
      exact h.trans (by simpa only [neg_neg] using ih.neg)

lemma half_square (b : ℤ) (hb : Even b.natAbs) {k : ℕ} (hk : Even k) (t : ℕ) :
    L k ∣ 5*fib (b+↑(k*(2*t+1)))^2+5*fib b^2+4 := by
  have h := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul b k
  rw [hb.neg_one_pow,one_mul,show b+2*(k:ℤ) = b+k+k by ring] at h
  have hc := Int.fib_succ_mul_fib_pred_sub_fib_sq k
  rw [Int.natAbs_natCast,hk.neg_one_pow] at hc
  have hf := Int.fib_add_two ((k:ℤ)-1)
  rw [show (k:ℤ)-1+2=k+1 by ring,sub_add_cancel] at hf
  have hn : L k ^ 2 - 5*fib k ^ 2 = 4 := by
    unfold L
    linear_combination 4*hc + (fib ((k:ℤ)+1)-fib ((k:ℤ)-1)+fib k)*hf
  have hs := shift b k hk
  obtain ⟨w,hw⟩ := sq_shift (b+k) hk t
  rw [show b+↑(k*(2*t+1))=b+k+↑((k+k)*t) by push_cast;ring]
  refine ⟨5*w+5*fib b*fib (b+k)+L k,?_⟩
  linear_combination 5*hw + 5*h + 5*fib b*hs - hn

lemma not_swap {N : ℕ} {i j x y m n : ℤ} (hn : N%4=3)
    (hs : fib i ≡ fib x [ZMOD N] ∨ fib i ≡ -fib x [ZMOD N])
    (ht : fib j ≡ -fib y [ZMOD N])
    (hy : 2*fib y - fib x = 2 ∨ 2*fib y + fib x = 2)
    (hh : fib j = m^2+n^2) (hl : fib i = 4*m*n) : False := by
  have hc : N.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have hd : IsCoprime (N:ℤ) 2 := by simpa using hc.isCoprime
  have aux (z : ℤ) (hz : fib i ≡ z [ZMOD N]) (h1 : 2*fib y-z = 2 ∨ 2*fib y+z=2) : False := by
    rcases h1 with hy|hy
    · have h := (ht.mul_left 2).add hz
      apply no_sq_neg hn (m+n)
      apply hd.dvd_of_dvd_mul_left
      rw [show 2*((m+n)^2+1)=(2*fib j+fib i) - (2*(-fib y)+z) by
        rw [hh,hl];linear_combination -hy]
      exact h.symm.dvd
    · have h := (ht.mul_left 2).sub hz
      apply no_sq_neg hn (m-n)
      apply hd.dvd_of_dvd_mul_left
      rw [show 2*((m-n)^2+1)=(2*fib j-fib i) - (2*(-fib y)-z) by
        rw [hh,hl];linear_combination -hy]
      exact h.symm.dvd
  rcases hs with h|h
  · exact aux _ h hy
  exact aux _ h (by omega)

lemma anchored_lift {D : ℕ → ℕ} {c r u v : ℕ} {i j x y m n : ℤ}
    (hD : ∀ a, D a%4=3) (hd : ∀ a, (D a:ℤ) ∣ L (↑(c*2^(a+1):ℕ)))
    (hi : i=x+↑(c*2^(r+1)*(2*u+1))) (hj : j=y+↑(c*v))
    (h4 : 4 ∣ v) (hy : 2*fib y - fib x = 2 ∨ 2*fib y + fib x = 2)
    (hh : fib j=m^2+n^2) (hl : fib i=4*m*n) :
    2^(r+2) ∣ v := by
  by_contra bad
  have hv : 0 < v := Nat.pos_of_ne_zero (fun h => bad (h ▸ dvd_zero _))
  obtain ⟨a,t,he,_⟩ := decomp hv h4
  have har : a+2 ≤ r+1 := by
    by_contra! ha
    apply bad
    rw [he,←mul_two,←pow_succ]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by omega)) _
  obtain ⟨w,hw⟩ := Nat.pow_dvd_pow 2 har
  let k := c*2^(a+1)
  have hk : Even k := by
    unfold k
    exact Even.mul_left (even_two.pow_of_ne_zero (by omega)) _
  have ei : i=x+↑((k+k)*(w*(2*u+1))) := by
    unfold k
    rw [hi,hw,pow_succ 2 (a+1)]
    push_cast
    ring
  have ej : j=y+↑((k+k)*(2*t+1)) := by
    unfold k
    rw [hj,he]
    push_cast
    ring
  have hs : fib i ≡ fib x [ZMOD D a] ∨ fib i ≡ -fib x [ZMOD D a] := by
    rw [ei]
    exact (alt_shift x hk (w*(2*u+1))).imp (Int.ModEq.of_dvd (hd a)) (Int.ModEq.of_dvd (hd a))
  have ht : fib j ≡ -fib y [ZMOD D a] := by
    symm
    rw [Int.modEq_iff_dvd,sub_neg_eq_add,ej]
    exact dvd_trans (hd a) (repeat_shift fib y (fun n => shift n k hk) t)
  exact not_swap (hD a) hs ht hy hh hl

lemma shift_test {N k u v : ℕ} {i j x y m n C : ℤ} (hk : Even k)
    (ho : N%4=3) (hd : (N:ℤ) ∣ L k)
    (hi : i=x+↑(k*(2*u+1))) (hj : j=y+↑((k+k)*v)) (hx : Even x.natAbs)
    (hc : 4*C = 5*(20*fib y^2+5*fib x^2+4))
    (hh : fib j=m^2+n^2) (hl : fib i=4*m*n) :
    (N:ℤ) ∣ (5*(m^2-n^2))^2-C := by
  have h1 : (N:ℤ) ∣ 5*fib i^2+5*fib x^2+4 := by
    rw [hi]; exact dvd_trans hd (half_square x hx hk u)
  have h2 : (N:ℤ) ∣ fib j^2 - fib y^2 := by
    rw [hj]; exact dvd_trans hd (sq_shift y hk v)
  have h3 : fib i^2 + 4*(m^2-n^2)^2 = 4*fib j^2 := by rw [hl,hh];ring
  have hp : N.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have h4 : IsCoprime (N:ℤ) 4 := by simpa using (hp.mul_right hp).isCoprime
  apply h4.dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_right h2 (100:ℤ)) (dvd_mul_of_dvd_right h1 (5:ℤ)) using 1
  linear_combination 25*h3 - hc

lemma both_tests {r u v : ℕ} {i j x y m n C : ℤ}
    (hi : i=x+↑(3*2^(r+1)*(2*u+1))) (hj : j=y+↑(3*v))
    (hx : Even x.natAbs) (h4 : 4 ∣ v)
    (hy : 2*fib y - fib x = 2 ∨ 2*fib y + fib x = 2)
    (hc : 4*C = 5*(20*fib y^2+5*fib x^2+4))
    (hh : fib j=m^2+n^2) (hl : fib i=4*m*n) :
    ((T r:ℤ) ∣ (5*(m^2-n^2))^2-C) ∧ ((M r:ℤ) ∣ (5*(m^2-n^2))^2-C) := by
  obtain ⟨w,hw⟩ := anchored_lift M_four M_dvd hi hj h4 hy hh hl
  have hk : Even (2^(r+1):ℕ) := even_two.pow_of_ne_zero (by omega)
  rw [hw,pow_succ 2 (r+1)] at hj
  constructor
  · apply shift_test (u:=3*u+1) (v:=3*w) hk (T_info r).2.2.1
      (by rw [(T_info r).1]) _ _ hx hc hh hl
    · rw [hi];push_cast;ring
    · rw [hj];push_cast;ring
  · apply shift_test (u:=u) (v:=w) (Even.mul_left hk 3) (M_four r)
      (M_dvd r) hi _ hx hc hh hl
    rw [hj];push_cast;ring

lemma fail30 {r : ℕ} (hr : 1 ≤ r) (z : ℤ)
    (h : ((T r:ℤ) ∣ z^2-30) ∧ ((M r:ℤ) ∣ z^2-30)) : False := by
  by_cases he : 2 ≤ r
  · obtain ⟨h8,h3,h5⟩ := T_res he
    exact no_sq_thirty h8 h3 h5 z h.1
  have hre : r = 1 := by omega
  rw [hre,show M 1 = 23 by decide] at h
  have hz := Int.emod_eq_zero_of_dvd h.2
  rw [Int.sub_emod,sq,Int.mul_emod] at hz
  have ht : 0 ≤ z%23 := by omega
  have hu : z%23 < 23 := by omega
  interval_cases z%23 <;> contradiction

end FibonacciTriangle.Lucas

namespace FibonacciTriangle.Lucas
open Nat

lemma fd_one {d : ℕ} (h : fib d%8=1) : d%12=1 ∨ d%12=2 ∨ d%12=11 := by
  have per (i : ℕ) : fib (i+12)%8 = fib i%8 := by
    rw [show i+12=i+11+1 by omega, fib_add,show fib 11 = 89 by decide,show fib 12=144 by decide]
    omega
  have allper : ∀ i : ℕ, fib (i%12)%8=fib i%8 := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi : i<12
      · rw [Nat.mod_eq_of_lt hi]
      obtain ⟨v,hv⟩ : ∃ v, i=v+12 := ⟨i-12,by omega⟩
      subst i
      rw [per v, Nat.add_mod_right]
      exact ih v (by omega)
  rw [← allper] at h
  have hd : d % 12 < 12 := Nat.mod_lt _ (by decide)
  interval_cases d % 12 <;> first | contradiction | decide

lemma split_twelve {i : ℕ} {x : ℤ} (hx : x < i) (hv : 12 ∣ ((i:ℤ)-x).toNat) :
    ∃ r u : ℕ, (i:ℤ)=x+↑(3*2^(r+1)*(2*u+1)) ∧ 1 ≤ r ∧
       (24 ∣ ((i:ℤ)-x).toNat → 2 ≤ r) := by
  obtain ⟨a,t,he,ha⟩ := decomp (n:=((i:ℤ)-x).toNat/3) (by omega) (by omega)
  refine ⟨a+1,t,?_,by omega,fun h => by have := ha (by omega);omega⟩
  rw [← mul_two,← pow_succ] at he
  rw [mul_assoc,← he]
  omega

lemma choose_pos {i j : ℕ} (hi : 6 < i) (hj : i < j) (h6 : 6 ∣ i)
    (h4 : 4 ∣ j → 4 ∣ i) (hd : fib (j-i)%8=1) :
    ∃ x y : ℤ, x < i ∧ y < j ∧ 12 ∣ ((i:ℤ)-x).toNat ∧ 12 ∣ ((j:ℤ)-y).toNat ∧
    ((x=0 ∧ (y=1 ∨ y= -1 ∨ y=2)) ∨
     ((x=6 ∨ x= -6) ∧ (y=5 ∨ y= -5) ∧ 24 ∣ ((i:ℤ)-x).toNat)) := by
  have hd' := fd_one hd
  by_cases h : 12 ∣ i
  · rcases hd' with h'|h'|h'
    · exact ⟨0,1,by omega,by omega,by omega,by omega,by left;decide⟩
    · exact ⟨0,2,by omega,by omega,by omega,by omega,by left;decide⟩
    · exact ⟨0,-1,by omega,by omega,by omega,by omega,by left;decide⟩
  obtain ⟨x,hx,hx'⟩ : ∃ x : ℤ, (x=6 ∨ x= -6) ∧ 24 ∣ ((i:ℤ)-x).toNat := by
    by_cases hi' : i%24=6
    · exact ⟨6,Or.inl rfl,by omega⟩
    exact ⟨-6,Or.inr rfl,by omega⟩
  by_cases h' : j%12=5
  · exact ⟨x,5,by omega,by omega,by omega,by omega,Or.inr ⟨hx,Or.inl rfl,hx'⟩⟩
  exact ⟨x,-5,by omega,by omega,by omega,by omega,Or.inr ⟨hx,Or.inr rfl,hx'⟩⟩

theorem exclude_unit {i j : ℕ} {m n : ℤ}
    (hi : 6 < i) (hj : i < j) (h6 : 6 ∣ i)
    (h4 : 4 ∣ j → 4 ∣ i) (hd : fib (j-i)%8=1)
    (hh : (fib j:ℤ) = m^2+n^2) (hl : (fib i:ℤ) = 4*m*n) : False := by
  obtain ⟨x,y,hx,hy,hx12,hy12,hxy⟩ := choose_pos hi hj h6 h4 hd
  obtain ⟨r,u,hi',hr,hr'⟩ := split_twelve hx hx12
  let v := ((j:ℤ)-y).toNat/3
  have hj' : (j:ℤ)=y+↑(3*v) := by unfold v;omega
  have hv : 4 ∣ v := by unfold v;omega
  rw [← Int.fib_natCast] at hh hl
  rcases hxy with ⟨rfl,hy⟩|⟨hx,hy,h24⟩
  · have hfy : Int.fib y=1 := by rcases hy with rfl|rfl|rfl <;> decide
    apply fail30 hr (5*(m^2-n^2))
    apply both_tests hi' hj' (by decide) hv _ _ hh hl
    · rw [hfy];decide
    · rw [hfy];decide
  · have hf : Int.fib x=8 ∨ Int.fib x= -8 := by rcases hx with rfl|rfl <;> decide
    have hfy : Int.fib y=5 := by rcases hy with rfl|rfl <;> decide
    have hev : Even x.natAbs := by rcases hx with rfl|rfl <;> decide
    apply no_sq_1030 T (by decide) T_recur (hr' h24) (5*(m^2-n^2))
    apply both_tests hi' hj' hev hv _ _ hh hl
    · omega
    · rw [hfy];rcases hf with h|h <;> rw [h] <;> decide
end FibonacciTriangle.Lucas

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio
noncomputable section

def Twins (x y : ℝ) : Prop :=
  ∃ a b : ℤ, x = a + b*φ ∧ y = a + b*ψ

lemma twins_int (a : ℤ) : Twins a a := ⟨a,0,by simp,by simp⟩

lemma twins_nat (a : ℕ) : Twins a a := by exact_mod_cast twins_int a

lemma Twins.add {x y z w : ℝ} (h : Twins x y) (k : Twins z w) :
    Twins (x+z) (y+w) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := k
  exact ⟨a+c,b+d,by push_cast;ring,by push_cast;ring⟩

lemma Twins.sub {x y z w : ℝ} (h : Twins x y) (k : Twins z w) :
    Twins (x-z) (y-w) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := k
  exact ⟨a-c,b-d,by push_cast;ring,by push_cast;ring⟩

lemma Twins.mul {x y z w : ℝ} (h : Twins x y) (k : Twins z w) :
    Twins (x*z) (y*w) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := k
  refine ⟨a*c+b*d,a*d+b*c+b*d,?_,?_⟩ <;> push_cast
  · linear_combination (b:ℝ)*d*goldenRatio_sq
  · linear_combination (b:ℝ)*d*goldenConj_sq

lemma Twins.pow {x y : ℝ} (h : Twins x y) (n : ℕ) : Twins (x^n) (y^n) := by
  induction n with
  | zero => simpa using twins_nat 1
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

lemma Twins.norm {x y : ℝ} (h : Twins x y) (hy : y ≠ 0) : 1 ≤ |x| * |y| := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  have hx : (a:ℝ) + b*φ ≠ 0 := by
    intro he
    by_cases hb : b=0
    · rw [hb,Int.cast_zero,zero_mul,add_zero] at he hy
      exact hy he
    apply goldenRatio_irrational
    refine ⟨-(a:ℚ)/b,?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast hb : (b:ℝ) ≠ 0)).mpr
    linarith
  let N : ℤ := a*a+a*b-b*b
  have he : ((a:ℝ)+b*φ)*(a+b*ψ) = (N:ℝ) := by
    unfold N
    push_cast
    linear_combination (a:ℝ)*b*goldenRatio_add_goldenConj + (b:ℝ)^2*goldenRatio_mul_goldenConj
  have hn : N ≠ 0 := by
    intro hn
    exact mul_ne_zero hx hy (by rw [he,hn,Int.cast_zero])
  rw [←abs_mul,he]
  exact_mod_cast (show (1:ℤ) ≤ |N| from Int.add_one_le_iff.mpr (abs_pos.mpr hn))

end
end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

/-- The two embeddings of an element of the order generated by x. -/
def DP (x y a b : ℝ) := ∃ c e : ℤ, a = c+e*x ∧ b = c+e*y

lemma dp_int (x y : ℝ) (c : ℤ) : DP x y c c := ⟨c,0,by simp,by simp⟩

lemma DP.sub {x y a b c d : ℝ} (ha : DP x y a b) (hc : DP x y c d) :
    DP x y (a-c) (b-d) := by
  obtain ⟨p,q,rfl,rfl⟩ := ha
  obtain ⟨r,s,rfl,rfl⟩ := hc
  exact ⟨p-r,q-s,by push_cast;ring,by push_cast;ring⟩

lemma DP.twins {x y a b : ℝ} (h : DP x y a b) (ht : Twins x y) : Twins a b := by
  obtain ⟨c,e,rfl,rfl⟩ := h
  exact (twins_int c).add ((twins_int e).mul ht)

lemma Twins.tr_norm {x y : ℝ} (ht : Twins x y) :
    ∃ p q : ℤ, x+y=p ∧ x*y=q := by
  obtain ⟨a,b,rfl,rfl⟩ := ht
  refine ⟨2*a+b,a*a+a*b-b*b,?_,?_⟩ <;> push_cast
  · linear_combination (b:ℝ)*goldenRatio_add_goldenConj
  linear_combination (a:ℝ)*b*goldenRatio_add_goldenConj + (b:ℝ)^2*goldenRatio_mul_goldenConj

lemma DP.shift {x y a b : ℝ} (h : DP x y a b) (ht : Twins x y) :
    DP x y (x*a) (y*b) := by
  obtain ⟨c,e,rfl,rfl⟩ := h
  obtain ⟨p,q,hp,hq⟩ := ht.tr_norm
  refine ⟨-e*q,c+e*p,?_,?_⟩ <;> push_cast <;> rw [←hp,←hq] <;> ring

def Primitive (a b c d : ℝ) := ∃ u v r s : ℝ, Twins u v ∧ Twins r s ∧
  u*a + r*c = 1 ∧ v*b + s*d = 1

lemma prim_int {m n : ℤ} (h : m.gcd n = 1) : Primitive m m n n := by
  have h1 : (Int.gcdA m n:ℝ)*m+(Int.gcdB m n:ℝ)*n=1 := by
    have H := Int.gcd_eq_gcd_ab m n
    rw [h,Nat.cast_one] at H
    rw [mul_comm,mul_comm (Int.gcdB m n:ℝ)]
    exact_mod_cast H.symm
  exact ⟨_,_,_,_,twins_int (Int.gcdA m n),twins_int (Int.gcdB m n),h1,h1⟩

lemma Primitive.step {x y a b c d : ℝ} (h : Primitive a b c d) (ht : Twins x y) :
    Primitive c d (x*c-a) (y*d-b) := by
  obtain ⟨u,v,r,s,hu,hr,h1,h2⟩ := h
  have hz : Twins 0 0 := by simpa using twins_int 0
  refine ⟨_,_,_,_,(hu.mul ht).add hr,hz.sub hu,?_,?_⟩
  · linear_combination h1
  linear_combination h2

lemma Primitive.flip {a b c d : ℝ} (h : Primitive a b c d) :
    Primitive a b (-c) (-d) := by
  obtain ⟨u,v,r,s,hu,hr,h1,h2⟩ := h
  have hz : Twins 0 0 := by simpa using twins_int 0
  exact ⟨_,_,_,_,hu,hz.sub hr,by linear_combination h1,by linear_combination h2⟩

end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

lemma Twins.nonzero {a b : ℝ} (h : Twins a b) (ha : 0 < a) : b ≠ 0 := by
  obtain ⟨m,n,rfl,rfl⟩ := h
  intro he
  by_cases hn : n=0
  · rw [hn,Int.cast_zero,zero_mul,add_zero] at he ha
    exact ha.ne' he
  apply goldenConj_irrational
  refine ⟨-(m:ℚ)/n,?_⟩
  push_cast
  apply (div_eq_iff (by exact_mod_cast hn : (n:ℝ) ≠ 0)).mpr
  linarith

lemma elliptic {y b d K : ℝ} (hy : |y| ≤ 1) (he : b^2+d^2-y*b*d=K) :
    b^2+d^2 ≤ 2*K := by
  have hu : y*b*d ≤ |b*d| := by
    rw [mul_assoc]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hy)
  rw [abs_mul] at hu
  linarith only [he,hu,sq_nonneg (|b| - |d|),sq_abs b,sq_abs d]

structure Move (x y H K a b c d : ℝ) : Prop where
  first : DP x y a b
  second : DP x y c d
  prim : Primitive a b c d
  realQ : a^2+c^2-x*a*c=H
  conjQ : b^2+d^2-y*b*d=K
  pos : 0 < c
  le : c ≤ a

structure Stop (x y H K a b c d : ℝ) : Prop where
  first : DP x y a b
  second : DP x y c d
  prim : Primitive a b c d
  realQ : a^2+c^2+x*a*c=H
  conjQ : b^2+d^2+y*b*d=K
  pos : 0 < a
  nn : 0 ≤ c

theorem walk {x y H K a b c d : ℝ} (ht : Twins x y) (hx : 4 < x)
    (hy : |y| ≤ 1) (hH : 0 < H) (hK : 0 < K) (s : Move x y H K a b c d) :
    ∃ A B C D : ℝ, Stop x y H K A B C D := by
  obtain ⟨N,hN⟩ := exists_nat_gt (a*(2*K+1))
  induction N generalizing a b c d with
  | zero =>
    have ha := s.pos.trans_le s.le
    exact False.elim ((by simpa using hN : a*(2*K+1)<0).not_ge (by positivity))
  | succ N ih =>
    have hc := s.pos
    have ha := hc.trans_le s.le
    have hlarge : 2*c < a := by
      by_contra! he
      linarith only [s.realQ,hH,mul_pos ha hc,mul_le_mul_of_nonneg_right he ha.le,
        mul_le_mul_of_nonneg_right s.le hc.le,
        mul_lt_mul_of_pos_right hx (mul_pos ha hc)]
    have hprim := s.prim.step ht
    have hpair := (s.second.shift ht).sub s.first
    have h1 : c^2+(x*c-a)^2-x*c*(x*c-a)=H := by linear_combination s.realQ
    have h2 : d^2+(y*d-b)^2-y*d*(y*d-b)=K := by linear_combination s.conjQ
    by_cases he : 0 < x*c-a
    · have hcd := s.second.twins ht
      have hnorm := hcd.norm (hcd.nonzero hc)
      rw [abs_of_pos hc] at hnorm
      have hd : |d| ≤ 2*K+1 := by
        linarith only [elliptic hy s.conjQ,sq_nonneg b,sq_nonneg (|d|-1),sq_abs d,hK]
      have hc1 : 1 ≤ c*(2*K+1) :=
        hnorm.trans (mul_le_mul_of_nonneg_left hd hc.le)
      have hn : c*(2*K+1) < N := by
        rw [Nat.cast_succ] at hN
        linarith only [hN,hc1,mul_lt_mul_of_pos_right hlarge (by positivity : 0<2*K+1)]
      have hlt : x*c-a ≤ c := by
        apply le_of_mul_le_mul_left _ ha
        linarith only [s.realQ,hH,mul_le_mul_of_nonneg_right s.le hc.le]
      exact ih ⟨s.second,hpair,hprim,h1,h2,he,hlt⟩ hn
    have hz : DP x y 0 0 := by simpa using dp_int x y 0
    have hp : DP x y (-(x*c-a)) (-(y*d-b)) := by simpa using hz.sub hpair
    exact ⟨_,_,_,_,s.second,hp,hprim.flip,by linear_combination h1,
      by linear_combination h2,hc,by linarith⟩

end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

lemma Stop.det {x y H K a b c d : ℝ}
    (s : Stop x y H K a b c d) (hx : 4 < x) (hy : |y| ≤ 1)
    (hlarge : 2*H*K < (x-y)^2) : (a*d-b*c)^2 < (x-y)^2 := by
  have hp : 0 ≤ x*a*c := mul_nonneg (mul_nonneg (by linarith) s.pos.le) s.nn
  have hr : a^2+c^2 ≤ H := by linarith only [s.realQ,hp]
  have hc : b^2+d^2 ≤ 2*K :=
    elliptic (y:=-y) (by rwa [abs_neg]) (by linear_combination s.conjQ)
  have h := mul_le_mul hr hc (by positivity) (by linarith only [hr,sq_nonneg a,sq_nonneg c])
  linarith only [h,hlarge,sq_nonneg (a*b+c*d)]

lemma det_zero {x y a b c d : ℝ} {p q r s : ℤ}
    (ha : a = p+q*x) (hb : b = p+q*y) (hc : c = r+s*x) (hd : d = r+s*y)
    (h : (a*d-b*c)^2 < (x-y)^2) : p*s=q*r := by
  have he : a*d-b*c = ((q*r-p*s:ℤ):ℝ)*(x-y) := by
    rw [ha,hb,hc,hd]
    push_cast
    ring
  rw [he,mul_pow] at h
  by_contra hn
  have h1 : (1:ℤ) ≤ |q*r-p*s| := Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn)))
  have h2 : (1:ℝ) ≤ |((q*r-p*s:ℤ):ℝ)| := by exact_mod_cast h1
  have h3 := one_le_pow₀ h2 (n:=2)
  rw [sq_abs] at h3
  exact h.not_ge (le_mul_of_one_le_left (sq_nonneg _) h3)

end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

private lemma rank_aux {p q r s : ℤ} (hp : p ≠ 0) (he : p*s=q*r) :
    ∃ A B U V : ℤ, A.gcd B=1 ∧ p=A*U ∧ q=A*V ∧ r=B*U ∧ s=B*V := by
  obtain ⟨A,B,h,hp',hr'⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left r hp)
  have he' : A*s=q*B := by
    apply mul_right_cancel₀ (show (Int.gcd p r:ℤ) ≠ 0 by
      exact_mod_cast (Int.gcd_pos_of_ne_zero_left r hp).ne')
    linear_combination he - s*hp' + q*hr'
  have hb := Int.gcd_eq_gcd_ab A B
  rw [h,Nat.cast_one] at hb
  refine ⟨A,B,_,q*Int.gcdA A B+s*Int.gcdB A B,h,hp',?_,hr',?_⟩
  · linear_combination q*hb - Int.gcdB A B*he'
  linear_combination s*hb + Int.gcdA A B*he'

lemma rank_one {p q r s : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) (he : p*s=q*r) :
    ∃ A B U V : ℤ, 0 < A ∧ A.gcd B=1 ∧ p=A*U ∧ q=A*V ∧ r=B*U ∧ s=B*V := by
  have aux : ∃ A B U V : ℤ, A.gcd B=1 ∧ p=A*U ∧ q=A*V ∧ r=B*U ∧ s=B*V := by
    rcases hpq with hp|hq
    · exact rank_aux hp he
    obtain ⟨A,B,V,U,h,hq',hp',hs',hr'⟩ := rank_aux hq he.symm
    exact ⟨A,B,U,V,h,hp',hq',hr',hs'⟩
  obtain ⟨A,B,U,V,h,hp,hq,hr,hs⟩ := aux
  have hne : A ≠ 0 := by
    intro haz
    simp [hp,hq,haz] at hpq
  rcases lt_or_gt_of_ne hne with hneg|hpos
  · exact ⟨-A,-B,-U,-V,neg_pos.mpr hneg,by simpa [Int.gcd_def] using h,
      by simpa using hp,by simpa using hq,by simpa using hr,by simpa using hs⟩
  exact ⟨A,B,U,V,hpos,h,hp,hq,hr,hs⟩

lemma Primitive.unit {a b c d u v : ℝ} {A B : ℤ}
    (h : Primitive a b c d) (ht : Twins u v)
    (ha : a = u*A) (hb : b = v*A) (hc : c = u*B) (hd : d = v*B) :
    |u*v|=1 := by
  obtain ⟨p,q,r,s,hp,hr,h1,h2⟩ := h
  have hi := (hp.mul (twins_int A)).add (hr.mul (twins_int B))
  rw [ha,hc] at h1
  rw [hb,hd] at h2
  have hi1 : u*(p*A+r*B)=1 := by linear_combination h1
  have hi2 : v*(q*A+s*B)=1 := by linear_combination h2
  have hv : v ≠ 0 := left_ne_zero_of_mul (show v*(q*A+s*B)≠0 by rw [hi2];norm_num)
  have hw : q*A+s*B ≠ 0 := right_ne_zero_of_mul (show v*(q*A+s*B)≠0 by rw [hi2];norm_num)
  have hle := mul_le_mul_of_nonneg_left (hi.norm hw) (abs_nonneg (u*v))
  rw [mul_one,←abs_mul,←abs_mul,show u*v*((p*A+r*B)*(q*A+s*B)) =
    u*(p*A+r*B)*(v*(q*A+s*B)) by ring,hi1,hi2,one_mul,abs_one] at hle
  exact le_antisymm hle (by rw [abs_mul];exact ht.norm hv)

end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

theorem Stop.extract {x y H K a b c d : ℝ} (t : Stop x y H K a b c d)
    (ht : Twins x y) (hx : 4 < x) (hy : |y| ≤ 1) (hHK : H ≤ K)
    (hK : 0 < K) (hlarge : 2*H*K < (x-y)^2) :
    ∃ (A B : ℤ) (u v : ℝ), 0 < A ∧ 0 ≤ B ∧ A.gcd B=1 ∧
      0 < u ∧ u ≤ 1 ∧ DP x y u v ∧ |u*v|=1 ∧
      u^2*((A:ℝ)^2+B^2+x*A*B)=H ∧ v^2*((A:ℝ)^2+B^2+y*A*B)=K := by
  obtain ⟨p,q,ha,hb⟩ := t.first
  obtain ⟨r,s,hc,hd⟩ := t.second
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra! h
    exact t.pos.ne' (by simp [ha,h.1,h.2])
  obtain ⟨A,B,U,V,hA,hg,hp,hq,hr,hs⟩ :=
    rank_one hne (det_zero ha hb hc hd (t.det hx hy hlarge))
  let u := (U:ℝ)+V*x
  let v := (U:ℝ)+V*y
  have hu : DP x y u v := ⟨U,V,rfl,rfl⟩
  have h1 : a = u*A := by rw [ha,hp,hq];unfold u;push_cast;ring
  have h2 : b = v*A := by rw [hb,hp,hq];unfold v;push_cast;ring
  have h3 : c = u*B := by rw [hc,hr,hs];unfold u;push_cast;ring
  have h4 : d = v*B := by rw [hd,hr,hs];unfold v;push_cast;ring
  have hpos : 0 < u := pos_of_mul_pos_left (h1 ▸ t.pos : 0 < u*A) (by positivity)
  have hn : 0 ≤ (B:ℝ) := nonneg_of_mul_nonneg_right (h3 ▸ t.nn : 0 ≤ u*B) hpos
  have hnu := t.prim.unit (hu.twins ht) h1 h2 h3 h4
  have hR : u^2*((A:ℝ)^2+B^2+x*A*B)=H := by
    rw [←t.realQ,h1,h3]
    ring
  have hC : v^2*((A:ℝ)^2+B^2+y*A*B)=K := by
    rw [←t.conjQ,h2,h4]
    ring
  refine ⟨A,B,u,v,hA,by exact_mod_cast hn,hg,hpos,?_,hu,hnu,hR,hC⟩
  have hab : (A:ℝ)^2+B^2+y*A*B ≤ (A:ℝ)^2+B^2+x*A*B := by
    have hyx : y ≤ x := by linarith only [hx,hy,le_abs_self y]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hyx (by positivity)) hn)
  have hK' : 0 < (A:ℝ)^2+B^2+y*A*B :=
    pos_of_mul_pos_right (show 0 < v^2*((A:ℝ)^2+B^2+y*A*B) by rw [hC];exact hK) (sq_nonneg _)
  have huv : u^2 ≤ v^2 := by
    apply le_of_mul_le_mul_right _ hK'
    exact (mul_le_mul_of_nonneg_left hab (sq_nonneg _)).trans (by rwa [hR,hC])
  have he := congrArg (fun z : ℝ => z^2) hnu
  rw [sq_abs,mul_pow,one_pow] at he
  by_contra! hl
  have hh : 1 < u^2 := by nlinarith only [hl]
  have hgt := mul_lt_mul_of_pos_right hh (show 0<v^2 by linarith only [hh,huv])
  linarith only [hgt,hh,huv,he]

end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio
noncomputable section
/-!
# Classification of small quadratic units

On the reduced interval (φ⁻¹, 1], the norm of 1-w is strictly smaller
than 1 in absolute value. Its integrality then forces w = 1.
-/

private lemma small_unit {w z : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hφ : 1 < φ*w)
    (ht : Twins w z) (hn : |w*z| = 1) : w = 1 ∧ z = 1 := by
  rw [abs_mul,abs_of_pos hw] at hn
  have hz : |z| < φ := by
    apply lt_of_mul_lt_mul_left _ hw.le
    rw [hn,mul_comm]
    exact hφ
  have hsmall : |1-w| * |1-z| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hw')]
    have hz' : |1-z| ≤ 1+φ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one]
      exact add_le_add le_rfl hz.le
    refine (mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hw')).trans_lt ?_
    have h := mul_lt_mul_of_pos_left hφ goldenRatio_pos
    rw [mul_one,← mul_assoc,← sq,goldenRatio_sq] at h
    linarith only [h]
  have he : z = 1 := by
    by_contra h
    have h1 : Twins 1 1 := by simpa using twins_int 1
    exact (not_lt_of_ge ((h1.sub ht).norm (sub_ne_zero.mpr (Ne.symm h)))) hsmall
  rw [he,abs_one,mul_one] at hn
  exact ⟨hn,he⟩

theorem dunit {u v : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (ht : Twins u v)
    (hn : |u*v| = 1) : ∃ s : ℕ, u = φ⁻¹^s ∧ v = ψ⁻¹^s := by
  obtain ⟨s,hs,hs'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hu') one_lt_goldenRatio
  have hφ := goldenRatio_pos
  have htφ : Twins φ ψ := ⟨0,1,by simp,by simp⟩
  have hw : 0 < φ^s*u := by positivity
  have hw' : φ^s*u ≤ 1 := (le_div_iff₀ hu).mp hs
  have hp : 1 < φ*(φ^s*u) := by
    rw [← mul_assoc,← pow_succ']
    exact (div_lt_iff₀ hu).mp hs'
  have he : |φ^s*u * (ψ^s*v)| = 1 := by
    rw [mul_mul_mul_comm,← mul_pow,goldenRatio_mul_goldenConj,abs_mul,
      abs_neg_one_pow,hn,one_mul]
  obtain ⟨h₁,h₂⟩ := small_unit hw hw' hp ((htφ.pow s).mul ht) he
  refine ⟨s,?_,?_⟩
  · have hne := pow_ne_zero s goldenRatio_ne_zero
    apply mul_left_cancel₀ hne
    rw [h₁,inv_pow,mul_inv_cancel₀ hne]
  · have hne := pow_ne_zero s goldenConj_ne_zero
    apply mul_left_cancel₀ hne
    rw [h₂,inv_pow,mul_inv_cancel₀ hne]

/-- If a common divisor of F_r and F_s is larger than F_{floor(r/2)},
then gcd(r,s) cannot be a proper divisor of r. -/
private lemma large_common_divisor {r s m : ℕ} (hr : 0 < r)
    (hm : Nat.fib (r/2) < m) (h₁ : m ∣ Nat.fib r) (h₂ : m ∣ Nat.fib s) :
    r ∣ s := by
  have h : m ∣ Nat.fib (r.gcd s) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd h₁ h₂
  have hp := Nat.gcd_pos_of_pos_left s hr
  have hle := Nat.le_of_dvd (Nat.fib_pos.mpr hp) h
  have hg := Nat.gcd_dvd_left r s
  have hl := Nat.le_of_dvd hr hg
  by_cases he : r.gcd s = r
  · simpa only [he] using Nat.gcd_dvd_right r s
  have hl' := Nat.le_of_dvd (show 0 < r-r.gcd s by omega) (Nat.dvd_sub hg (dvd_refl _))
  have hh : r.gcd s ≤ r/2 := by omega
  exact (not_lt_of_ge (hle.trans (Nat.fib_mono hh)) hm).elim

theorem dunit_dvd {s d : ℕ} {u v : ℝ} {a : ℤ}
    (hu : u = φ⁻¹^s) (hv : v = ψ⁻¹^s)
    (h : u-v = 4*√5*(Nat.fib d:ℝ)*a) : 4*Nat.fib d ∣ Nat.fib s := by
  have hf : √5*(Nat.fib s:ℝ) = φ^s-ψ^s := by
    rw [coe_fib_eq]
    field_simp
  rw [hu,hv,inv_goldenRatio,inv_goldenConj] at h
  have he : (4:ℤ)*Nat.fib d ∣ (Nat.fib s:ℤ) := by
    rcases Nat.even_or_odd s with hs|hs
    · rw [hs.neg_pow,hs.neg_pow] at h
      have hh : (Nat.fib s:ℝ) = 4*Nat.fib d*(-(a:ℝ)) := by
        apply mul_left_cancel₀ (show √5 ≠ (0:ℝ) by positivity)
        linear_combination hf - h
      exact ⟨-a,by exact_mod_cast hh⟩
    · rw [hs.neg_pow,hs.neg_pow] at h
      have hh : (Nat.fib s:ℝ) = 4*Nat.fib d*(a:ℝ) := by
        apply mul_left_cancel₀ (show √5 ≠ (0:ℝ) by positivity)
        linear_combination hf + h
      exact ⟨a,by exact_mod_cast hh⟩
  exact Int.natCast_dvd_natCast.mp (by push_cast; exact he)

theorem dunit_indices {s d : ℕ} (hd : 3 ≤ d) (h : 4*Nat.fib d ∣ Nat.fib s) :
    d ∣ s ∧ 2 ∣ s := by
  have hf : Nat.fib (d/2) < Nat.fib d := by
    have ht := Nat.fib_lt_fib_succ (show 2 ≤ d-1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at ht
    exact (Nat.fib_mono (show d / 2 ≤ d - 1 by omega)).trans_lt ht
  have h₆ : 6 ∣ s :=
    large_common_divisor (by decide : 0 < 6) (by decide : Nat.fib (6/2) < 4)
      (by decide) ((dvd_mul_right 4 _).trans h)
  exact ⟨large_common_divisor (by omega) hf (dvd_refl _) ((dvd_mul_left _ 4).trans h),
    dvd_trans (by decide : 2 ∣ 6) h₆⟩

end
end FibonacciTriangle.Descent

/-!
# Starting the quadratic descent with positive ordered arguments

Both real identities follow from Binet's formula and the evenness of i.
-/

namespace FibonacciTriangle.Descent

open Real
open scoped goldenRatio

private lemma order_pair {m n : ℤ} (hp : 0 < m*n) (hc : m.gcd n = 1) :
    ∃ M N : ℤ, 0 < N ∧ N ≤ M ∧ M.gcd N = 1 ∧
      m^2+n^2 = M^2+N^2 ∧ m*n = M*N := by
  have hm : 0 < |m| := abs_pos.mpr (left_ne_zero_of_mul hp.ne')
  have hn : 0 < |n| := abs_pos.mpr (right_ne_zero_of_mul hp.ne')
  have hprod : m*n = |m| * |n| := by rw [← abs_mul,abs_of_pos hp]
  have hg : Int.gcd |m| |n| = 1 := by
    have h (x : ℤ) : |x|.natAbs = x.natAbs := by
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,Int.natAbs_neg]
    rw [Int.gcd_def,h m,h n]
    exact hc
  rcases le_total |n| |m| with h|h
  · exact ⟨|m|,|n|,hn,h,hg,by rw [sq_abs,sq_abs],hprod⟩
  · exact ⟨|n|,|m|,hm,h,by rw [Int.gcd_comm,hg],
      by rw [sq_abs,sq_abs,add_comm],hprod.trans (mul_comm _ _)⟩

theorem dstart {i d g : ℕ} {m n : ℤ}
    (hi : 0 < i) (hei : Even i) (hg : 3 ≤ g) (hcop : m.gcd n = 1)
    (hh : (Nat.fib (i+d):ℤ) = Nat.fib g*(m^2+n^2))
    (hl : (Nat.fib i:ℤ) = 4*Nat.fib g*m*n) :
    ∃ M N : ℤ, 0 < N ∧ N ≤ M ∧ M.gcd N = 1 ∧
      (M:ℝ)^2+N^2-4*φ^d*M*N = φ⁻¹^i*Nat.fib d/Nat.fib g ∧
      (M:ℝ)^2+N^2-4*ψ^d*M*N = φ^i*Nat.fib d/Nat.fib g := by
  have hfg : (0:ℝ) < Nat.fib g := by
    exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < g)
  have hfi : (0:ℤ) < Nat.fib i := by exact_mod_cast Nat.fib_pos.mpr hi
  rw [hl,mul_assoc (4*(Nat.fib g:ℤ))] at hfi
  obtain ⟨M,N,hN,hM,hc,hs,hp⟩ := order_pair (pos_of_mul_pos_right hfi (by positivity)) hcop
  refine ⟨M,N,hN,hM,hc,?_⟩
  rw [hs] at hh
  rw [mul_assoc (4*(Nat.fib g:ℤ)),hp] at hl
  have hh' : (Nat.fib (i+d):ℝ) = Nat.fib g*((M:ℝ)^2+N^2) := by exact_mod_cast hh
  have hl' : (Nat.fib i:ℝ) = 4*Nat.fib g*((M:ℝ)*N) := by exact_mod_cast hl
  have form (x y : ℝ) (h : (Nat.fib (i+d):ℝ) - x * Nat.fib i = y*Nat.fib d) :
      (M:ℝ)^2+N^2-4*x*M*N = y*Nat.fib d/Nat.fib g := by
    apply (eq_div_iff hfg.ne').mpr
    rw [hh',hl'] at h
    linear_combination h
  constructor
  · apply form
    rw [Real.coe_fib_eq,Real.coe_fib_eq,Real.coe_fib_eq,
      inv_goldenRatio,hei.neg_pow,pow_add,pow_add]
    ring
  · apply form
    rw [Real.coe_fib_eq,Real.coe_fib_eq,Real.coe_fib_eq,pow_add,pow_add]
    ring

end FibonacciTriangle.Descent

/-!
# Shifting the even Fibonacci index after extracting a quadratic unit

The two observed quadratic forms bound the shifted exponent h = 2s-i.
Their difference recovers F_h, and the complementary minor recovers F_{d-h}.
-/

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

private lemma shift_binet (r : ℕ) :
    √5*(Nat.fib r:ℝ) = φ^r-ψ^r := by
  rw [coe_fib_eq]
  field_simp

private lemma shift_minor {h : ℕ} (hh : Even h) (t : ℕ) :
    φ^h*(Nat.fib (h+t):ℝ) - φ^(h+t)*Nat.fib h = Nat.fib t := by
  rw [Real.coe_fib_eq,Real.coe_fib_eq,Real.coe_fib_eq,pow_add,pow_add]
  calc
    _ = (φ^h*ψ^h)*((φ^t-ψ^t)/√5) := by ring
    _ = _ := by rw [← mul_pow,goldenRatio_mul_goldenConj,hh.neg_one_pow,one_mul]

private lemma shift_conj {d : ℕ} (hd : 3 ≤ d) :
    -(1:ℝ) ≤ 4*ψ^d := by
  have hφ := goldenRatio_pos
  have h₁ : 3/2 ≤ φ := by
    unfold goldenRatio
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg (5:ℝ)]
  have h₃ : 4 ≤ φ^3 := by
    rw [pow_succ,goldenRatio_sq]
    nlinarith only [h₁,goldenRatio_sq]
  have hh := h₃.trans (pow_le_pow_right₀ one_lt_goldenRatio.le hd)
  have hv : |ψ^d| ≤ 1/4 := by
    rw [abs_pow,abs_of_neg goldenConj_neg,← inv_goldenRatio,inv_pow,
        inv_le_iff_one_le_mul₀ (pow_pos hφ d)]
    linarith
  linarith only [(abs_le.mp hv).1]

private lemma shift_index {i s d : ℕ} {X Y D G : ℝ}
    (hD : 0 < D) (hD' : D < φ^d) (hG : 2 ≤ G)
    (hxy : Y ≤ X) (hy : 1/2 ≤ Y)
    (he : X*G*φ^i = φ^(2*s)*D)
    (he' : Y*G*φ^(2*s) = φ^i*D) :
    ∃ h : ℕ, i+h = 2*s ∧ h < d ∧ X*G = φ^h*D ∧ Y*G*φ^h = D := by
  have hφ := goldenRatio_pos
  have hle : i ≤ 2*s := by
    by_contra! hn
    have hlt := mul_lt_mul_of_pos_right (pow_lt_pow_right₀ one_lt_goldenRatio hn) hD
    have hsmall : X*G < D := by
      apply lt_of_mul_lt_mul_right _ (pow_pos hφ i).le
      rw [he,mul_comm D]
      exact hlt
    have hlarge : D < Y*G := by
      apply lt_of_mul_lt_mul_right _ (pow_pos hφ (2*s)).le
      rw [he',mul_comm D]
      exact hlt
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hxy (by linarith : 0 ≤ G)))
      (hsmall.trans hlarge)
  let h := 2*s-i
  have hh : i+h=2*s := Nat.add_sub_of_le hle
  rw [← hh,pow_add] at he he'
  have hX : X*G = φ^h*D := by
    apply mul_right_cancel₀ (pow_ne_zero i hφ.ne')
    rw [he]
    ring
  have hY : Y*G*φ^h = D := by
    apply mul_left_cancel₀ (pow_ne_zero i hφ.ne')
    rw [← he']
    ring
  have hm : 1 ≤ Y*G := by
    linarith only [mul_le_mul hy hG (by norm_num) (by linarith)]
  have hp : φ^h < φ^d := by
    refine lt_of_le_of_lt ?_ hD'
    rw [← hY]
    exact le_mul_of_one_le_left (by positivity) hm
  exact ⟨h,hh,lt_of_not_ge (fun hn =>
    (not_lt_of_ge (pow_le_pow_right₀ one_lt_goldenRatio.le hn)) hp),hX,hY⟩

theorem dshift {i d g s : ℕ} {a b : ℤ}
    (hd : 3 ≤ d) (hg : 3 ≤ g) (hi : 0 < i) (hei : Even i)
    (ha : 0 < a) (hb : 0 ≤ b)
    (he : (φ⁻¹^s)^2*((a:ℝ)^2+b^2+4*φ^d*a*b) = φ⁻¹^i*Nat.fib d/Nat.fib g)
    (he' : (ψ⁻¹^s)^2*((a:ℝ)^2+b^2+4*ψ^d*a*b) = φ^i*Nat.fib d/Nat.fib g) :
    ∃ h : ℕ, i+h=2*s ∧ h<d ∧ (Nat.fib h:ℤ)=4*Nat.fib g*a*b ∧
      (Nat.fib (d-h):ℤ)=Nat.fib g*(a^2+b^2) := by
  have hφ := goldenRatio_pos
  have hφi := one_lt_pow₀ one_lt_goldenRatio hi.ne'
  have hD : (0:ℝ) < Nat.fib d := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < d)
  have hD' : (Nat.fib d:ℝ) < φ^d := by
    have ht : (Nat.fib d:ℝ) ≤ Nat.fib (d+1) := by exact_mod_cast Nat.fib_le_fib_succ
    rw [← Real.fib_succ_sub_goldenConj_mul_fib]
    linarith only [ht,mul_neg_of_neg_of_pos goldenConj_neg hD]
  have hG : (2:ℝ) ≤ Nat.fib g := by
    have ht := Nat.fib_mono hg
    rw [show Nat.fib 3 = 2 by decide] at ht
    exact_mod_cast ht
  have hG0 : (0:ℝ) < Nat.fib g := by linarith
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show (1:ℤ) ≤ a by omega)
  have hab : 0 ≤ (a:ℝ)*b := mul_nonneg (by linarith) (by exact_mod_cast hb)
  let X := (a:ℝ)^2+b^2+4*φ^d*a*b
  let Y := (a:ℝ)^2+b^2+4*ψ^d*a*b
  have hxy : Y ≤ X := by
    have hp : 0 < φ^d-ψ^d := by rw [← shift_binet]; positivity
    unfold X Y
    linarith only [mul_nonneg hp.le hab]
  have hy : 1/2 ≤ Y := by
    unfold Y
    linarith only [mul_le_mul_of_nonneg_right (shift_conj hd) hab,
      sq_nonneg ((a:ℝ)-b),sq_nonneg (b:ℝ),one_le_pow₀ ha1 (n := 2)]
  have hx : X*Nat.fib g*φ^i = φ^(2*s)*Nat.fib d := by
    change (φ⁻¹^s)^2*X = _ at he
    rw [← pow_mul,mul_comm s 2,inv_pow,inv_pow] at he
    have hi0 : 0 < φ^i := zero_lt_one.trans hφi
    field_simp at he
    linarith only [he]
  have hx' : Y*Nat.fib g*φ^(2*s) = φ^i*Nat.fib d := by
    change (ψ⁻¹^s)^2*Y = _ at he'
    rw [← pow_mul,mul_comm s 2,inv_goldenConj,(even_two_mul s).neg_pow] at he'
    have ht := (eq_div_iff hG0.ne').mp he'
    linarith only [ht]
  obtain ⟨h,hih,hlt,hX,hY⟩ := shift_index hD hD' hG hxy hy hx hx'
  have hh : Even h := by
    rw [even_iff_two_dvd] at hei ⊢
    omega
  have hY' : Y*Nat.fib g = ψ^h*Nat.fib d := by
    apply mul_right_cancel₀ (pow_ne_zero h hφ.ne')
    rw [hY,mul_right_comm,← mul_pow,goldenConj_mul_goldenRatio,hh.neg_one_pow,one_mul]
  have hf : (Nat.fib h:ℝ) = 4*Nat.fib g*a*b := by
    apply mul_left_cancel₀ (show √5 ≠ (0:ℝ) by positivity)
    apply mul_right_cancel₀ hD.ne'
    unfold X at hX
    unfold Y at hY'
    linear_combination
      (Nat.fib d:ℝ)*shift_binet h - (4*(Nat.fib g:ℝ)*a*b)*shift_binet d - hX + hY'
  have hcomp : (Nat.fib (d-h):ℝ) = Nat.fib g*((a:ℝ)^2+b^2) := by
    have ht := shift_minor hh (d-h)
    rw [Nat.add_sub_of_le hlt.le,hf] at ht
    unfold X at hX
    linarith only [ht,hX]
  exact ⟨h,hih,hlt,by exact_mod_cast hf,by exact_mod_cast hcomp⟩

end FibonacciTriangle.Descent

/-!
# The shifted indices in the Fibonacci descent

The gcd controls the spacing between h and d-h. The two Fibonacci
identities bound their values in the opposite direction.
-/

namespace FibonacciTriangle.Descent

theorem dindex {i d g s h : ℕ} {a b : ℤ}
    (hg : 3 ≤ g) (hgcd : i.gcd d = g) (hi : Even i) (hs : d ∣ s)
    (he : i+h = 2*s) (_hh : 0 < h) (hhd : h < d)
    (hl : (Nat.fib h:ℤ) = 4*Nat.fib g*a*b)
    (hu : (Nat.fib (d-h):ℤ) = Nat.fib g*(a^2+b^2)) :
    2*h < d ∧ Even h ∧ h.gcd (d-2*h) = g := by
  have hgd : g ∣ d := hgcd ▸ Nat.gcd_dvd_right i d
  have h2 : Even h := by
    apply even_iff_two_dvd.mpr
    have ht : 2 ∣ i+h := he ▸ dvd_mul_right 2 s
    simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub ht (even_iff_two_dvd.mp hi)
  have hgh : g ∣ h := by
    have ht : g ∣ i+h := by rw [he];exact (hgd.trans hs).trans (dvd_mul_left s 2)
    have hi' : g ∣ i := hgcd ▸ Nat.gcd_dvd_left i d
    simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub ht hi'
  have hgc : h.gcd d = g := by
    apply Nat.dvd_antisymm _ (Nat.dvd_gcd hgh hgd)
    rw [← hgcd]
    have ht : h.gcd d ∣ i+h := by
      rw [he]
      exact (Nat.gcd_dvd_right h d).trans (hs.trans (dvd_mul_left s 2))
    have hgi : h.gcd d ∣ i := by
      simpa only [Nat.add_sub_cancel] using Nat.dvd_sub ht (Nat.gcd_dvd_left h d)
    exact Nat.dvd_gcd hgi (Nat.gcd_dvd_right h d)
  have hneq : h ≠ d-h := by
    intro heq
    have hdv : h ∣ d := ⟨2,by omega⟩
    have hge := Nat.gcd_eq_left hdv
    have hehg : h = g := hge.symm.trans hgc
    rw [hehg] at hl
    have hg' : 0 < (Nat.fib g : ℤ) := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0<g)
    have hab : (1:ℤ)=4*(a*b) := by
      apply mul_left_cancel₀ hg'.ne'
      linear_combination hl
    omega
  have hf : Nat.fib h ≤ 2*Nat.fib (d-h) := by
    have haux : (Nat.fib h:ℤ) ≤ 2*Nat.fib (d-h) := by
      rw [hl,hu]
      linarith only [mul_nonneg (Int.natCast_nonneg (Nat.fib g)) (sq_nonneg (a-b))]
    exact_mod_cast haux
  have hsmall : 2*h < d := by
    by_contra! hbad
    have hsub := Nat.dvd_sub hgd hgh
    have hgap := Nat.le_of_dvd (show 0 < h-(d-h) by omega) (Nat.dvd_sub hgh hsub)
    have hmin := Nat.le_of_dvd (Nat.sub_pos_of_lt hhd) hsub
    have hmono := Nat.fib_mono (show d-h+2 ≤ h by omega)
    rw [Nat.fib_add_two] at hmono
    have hstrict := Nat.fib_lt_fib_succ (show 2 ≤ d-h by omega)
    omega
  refine ⟨hsmall,h2,?_⟩
  calc
    _ = h.gcd ((d-2*h)+2*h) := (Nat.gcd_add_mul_right_right h (d-2*h) 2).symm
    _ = g := by rw [Nat.sub_add_cancel hsmall.le,hgc]

end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

theorem dparams {i d g : ℕ} (hd : 3 ≤ d) (hg : 3 ≤ g) :
    let x := 4*φ^d
    let y := 4*ψ^d
    let H := φ⁻¹^i * Nat.fib d / Nat.fib g
    let K := φ^i * Nat.fib d / Nat.fib g
    4 < x ∧ |y| ≤ 1 ∧ 0 < H ∧ 0 < K ∧ H ≤ K ∧
    2*H*K < (x-y)^2 ∧ x-y=4*√5*Nat.fib d := by
  intro x y H K
  have hf : 0 < (Nat.fib d:ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < d)
  have hgf : 0 < (Nat.fib g:ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < g)
  have hg1 : 1 ≤ (Nat.fib g:ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < g)
  have hφ := goldenRatio_pos
  have h₁ : 3/2 ≤ φ := by
    unfold goldenRatio
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg (5:ℝ)]
  have h₃ : 4 ≤ φ^3 := by
    rw [pow_succ,goldenRatio_sq]
    nlinarith only [h₁,goldenRatio_sq]
  have hh := h₃.trans (pow_le_pow_right₀ one_lt_goldenRatio.le hd)
  have hdif : x-y=4*√5*Nat.fib d := by
    unfold x y
    rw [Real.coe_fib_eq]
    field_simp
  refine ⟨by unfold x; linarith only [hh], ?_,by unfold H;positivity,
    by unfold K;positivity,?_,?_,hdif⟩
  · unfold y
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_pow,abs_of_neg goldenConj_neg,
      ← inv_goldenRatio, inv_pow, ←div_eq_mul_inv,div_le_iff₀ (pow_pos hφ d)]
    linarith only [hh]
  · have hp : φ⁻¹ ≤ φ := (inv_lt_one_of_one_lt₀ one_lt_goldenRatio).le.trans one_lt_goldenRatio.le
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp i) hf.le) hgf.le
  have hm : 2*H*K=2*((Nat.fib d:ℝ)/Nat.fib g)^2 := by
    unfold H K
    rw [inv_pow]
    field_simp
  have hdf : (Nat.fib d:ℝ)/Nat.fib g ≤ Nat.fib d := div_le_self hf.le hg1
  have hle := pow_le_pow_left₀ (by positivity) hdf 2
  rw [hm,hdif,mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  linarith only [hle, pow_pos hf 2]

end FibonacciTriangle.Descent

namespace FibonacciTriangle.Descent
open Real
open scoped goldenRatio

theorem shift_pair {i d g : ℕ} {m n : ℤ} (hi : 0 < i) (hei : Even i)
    (hg : 3 ≤ g) (hd : 3 ≤ d) (hcop : m.gcd n=1)
    (hh : (Nat.fib (i+d):ℤ)=Nat.fib g*(m^2+n^2))
    (hl : (Nat.fib i:ℤ)=4*Nat.fib g*m*n) :
    ∃ (s h : ℕ) (a b : ℤ), d ∣ s ∧ 2 ∣ s ∧ i+h=2*s ∧ h<d ∧
      a.gcd b=1 ∧ (Nat.fib h:ℤ)=4*Nat.fib g*a*b ∧
      (Nat.fib (d-h):ℤ)=Nat.fib g*(a^2+b^2) := by
  obtain ⟨M,N,hN,hM,hco,hR,hC⟩ := dstart hi hei hg hcop hh hl
  obtain ⟨hx,hy,hH,hK,hHK,hlarge,hdif⟩ := dparams (i:=i) hd hg
  have h4 : Twins 4 4 := by simpa using twins_int 4
  have hφ : Twins φ ψ := ⟨0,1,by simp,by simp⟩
  have ht := h4.mul (hφ.pow d)
  obtain ⟨a,b,c,e,t⟩ := walk ht hx hy hH hK
    ⟨dp_int _ _ M,dp_int _ _ N,prim_int hco,hR,hC,by exact_mod_cast hN,by exact_mod_cast hM⟩
  obtain ⟨A,B,u,v,hA,hB,hc,hp,h1,huv,hn,hRe,hCo⟩ := t.extract ht hx hy hHK hK hlarge
  obtain ⟨s,hu,hv⟩ := dunit hp h1 (huv.twins ht) hn
  obtain ⟨U,V,hU,hV⟩ := huv
  have hsub : u-v=4*√5*Nat.fib d*V := by
    rw [hU,hV,←hdif]
    ring
  obtain ⟨hs,hs'⟩ := dunit_indices hd (dunit_dvd hu hv hsub)
  rw [hu] at hRe
  rw [hv] at hCo
  obtain ⟨h,he,hlt,hl',hh'⟩ := dshift hd hg hi hei hA hB hRe hCo
  exact ⟨s,h,A,B,hs,hs',he,hlt,hc,hl',hh'⟩

theorem descent
    (terminal : ∀ {i d : ℕ}, 0 < i → 4 ∣ i → 2*d ∣ i → ∀ m n : ℤ,
      (Nat.fib (i+d):ℤ) = Nat.fib d*(m^2+n^2) →
      (Nat.fib i:ℤ) = 4*Nat.fib d*m*n → False)
    {i d g : ℕ} {m n : ℤ} (hi : 0 < i) (hd : 0 < d) (hei : Even i)
    (hg : 3 ≤ g) (hgc : i.gcd d=g) (hc : m.gcd n=1)
    (hh : (Nat.fib (i+d):ℤ)=Nat.fib g*(m^2+n^2))
    (hl : (Nat.fib i:ℤ)=4*Nat.fib g*m*n) : False := by
  induction d using Nat.strong_induction_on generalizing i m n with
  | h d ih =>
    have hgd : g ∣ d := hgc ▸ Nat.gcd_dvd_right i d
    have hd' := hg.trans (Nat.le_of_dvd hd hgd)
    obtain ⟨s,h,a,b,hs,hs',he,hlt,hc',hl',hh'⟩ := shift_pair hi hei hg hd' hc hh hl
    by_cases h0 : h=0
    · rw [h0,add_zero] at he
      have hdi : d ∣ i := by rw [he];exact hs.trans (dvd_mul_left s 2)
      have hdg := (Nat.gcd_eq_right hdi).symm.trans hgc
      rw [←hdg] at hh hl
      exact terminal hi (by omega) (by rw [he];exact Nat.mul_dvd_mul_left 2 hs) m n hh hl
    have hh0 := Nat.pos_of_ne_zero h0
    obtain ⟨hsmall,hev,hgc'⟩ := dindex hg hgc hei hs he hh0 hlt hl' hh'
    have hsum : d-h=h+(d-2*h) := by omega
    rw [hsum] at hh'
    exact ih (d-2*h) (by omega) hh0 (by omega) hev hgc' hc' hh' hl'

end FibonacciTriangle.Descent

namespace FibonacciTriangle
open Nat

theorem H2 : ∀ (i j : ℕ) (m n : ℤ), i < j → j + max 2 (i.gcd j) + 4 ≤ 2*i →
    3*j < 4*i → (∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i) →
    m.gcd n = 1 → m % 2 ≠ n % 2 →
    (Nat.fib j : ℤ) = Nat.fib (i.gcd j) * (m^2+n^2) →
    (Nat.fib i : ℤ) ≠ 4 * Nat.fib (i.gcd j) * m * n := by
  intro i j m n hij hn _ ho hc hp hh hl
  have hi : 6 < i := by omega
  have hf : (4:ℤ) ∣ fib i := by
    rw [hl]
    exact ⟨(fib (i.gcd j):ℤ)*m*n,by ring⟩
  have h6 : 6 ∣ i :=
    Descent.large_common_divisor (by decide : 0 < 6) (by decide : fib (6/2) < 4)
      (by decide) (Int.natCast_dvd_natCast.mp hf)
  have hj : j=i+(j-i) := by omega
  have hgc : i.gcd (j-i)=i.gcd j := by
    conv => rhs; rw [hj,add_comm i,Nat.gcd_add_self_right]
  have hh' : (fib (i+(j-i)):ℤ) = fib (i.gcd j) * (m^2+n^2) := by rwa [←hj]
  have hg : 3 ≤ i.gcd j := by
    by_contra! bad
    have hm := Lucas.mod_eight h6 hgc.symm hp hh' hl
    have hpos := Nat.gcd_pos_of_pos_left j (show 0 < i by omega)
    have h1 : fib (i.gcd j)=1 := by interval_cases i.gcd j <;> decide
    rw [h1,Int.natCast_one,one_mul] at hh
    rw [h1,Int.natCast_one,mul_one] at hl
    rw [h1] at hm
    exact Lucas.exclude_unit hi hij h6 (ho 0) hm hh hl
  exact Descent.descent Lucas.divisible (by omega) (by omega)
    (even_iff_two_dvd.mpr (by omega)) hg hgc hc hh' hl

end FibonacciTriangle

theorem OMA.solution : OMA.R_oeis_a236539_R1_H2_R3.H2 :=
  FibonacciTriangle.H2
