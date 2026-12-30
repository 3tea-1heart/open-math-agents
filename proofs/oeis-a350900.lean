import OMAStatements.S_oeis_a350900
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
Werner Schulte posed the identities in OEIS A350900 (https://oeis.org/A350900).
The Lean statement is by @sturdy4days in
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/8272.
We count the fibers of gcd on a full residue system and express the result
as an iterated Dirichlet convolution.
-/

open Finset ArithmeticFunction OMA.S_oeis_a350900
open scoped ArithmeticFunction.zeta


lemma shift (n : ℕ) (F : ℕ → ℂ) (h : F n = F 0) :
    ∑ i ∈ Icc 1 n, F i = ∑ i ∈ range n, F i := by
  rw [←Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range,show Order.succ n = n+1 by rfl,Nat.add_sub_cancel]
  have e := (sum_range_succ' F n).symm.trans (sum_range_succ F n)
  rw [h] at e
  simpa [Nat.add_comm] using add_right_cancel e

lemma fibers (n : ℕ) (hn : n ≠ 0) (F : ℕ → ℂ) :
    ∑ j ∈ range n, F (n.gcd j) =
      ∑ d ∈ n.divisors, ((n / d).totient : ℂ) * F d := by
  have hmap (j : ℕ) (_ : j ∈ range n) : n.gcd j ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n j, hn⟩
  rw [← sum_fiberwise_of_maps_to' hmap F]
  exact sum_congr rfl fun d hd => by
    rw [sum_const, nsmul_eq_mul, Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]

lemma blocks (g q : ℕ) (F : ℕ → ℂ) :
    ∑ k ∈ range (q * g), F (g.gcd k) = (q : ℂ) * ∑ k ∈ range g, F (g.gcd k) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    exact sum_congr rfl fun k _ => by simp [Nat.add_comm (q * g) k]

def wt (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun d => f d * (d.totient : ℂ), by simp⟩

lemma conv (F G : ArithmeticFunction ℂ) (n : ℕ) :
    (F * G) n = ∑ d ∈ n.divisors, F d * G (n / d) := by
  rw [ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun d e => F d * G e)

lemma row (f : ℕ → ℂ) (n g : ℕ) (hg : 0 < g) (hgn : g ∣ n) :
    ∑ k ∈ Icc 1 n, f (g / g.gcd k) = ((n / g : ℕ) : ℂ) * (wt f * ζ) g := by
  rw [shift n (fun k => f (g / g.gcd k)) (by simp [Nat.gcd_eq_left hgn])]
  have hb := blocks g (n / g) (fun d => f (g / d))
  rw [Nat.div_mul_cancel hgn] at hb
  rw [hb, fibers g hg.ne' (fun d => f (g / d)),
    Nat.sum_div_divisors g (fun d => (d.totient : ℂ) * f d), coe_mul_zeta_apply]
  congr 1
  exact sum_congr rfl fun d _ => by simp [wt, mul_comm]

lemma total (f : ℕ → ℂ) (n : ℕ) :
    weightedRowSum f n = (wt f * (ζ * wt (fun d => (d : ℂ)))) n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [weightedRowSum]
  let F (g : ℕ) := ∑ k ∈ Icc 1 n, f (g / g.gcd k)
  have e : weightedRowSum f n = ∑ i ∈ Icc 1 n, F (n.gcd i) := by
    simp only [weightedRowSum,F,Nat.gcd_left_comm,Nat.gcd_comm]
  rw [e,shift n (fun i => F (n.gcd i)) (by simp),fibers n hn.ne' F,←mul_assoc,conv]
  refine sum_congr rfl fun g hg => ?_
  rw [show F g = _ from row f n g (Nat.pos_of_mem_divisors hg) (Nat.dvd_of_mem_divisors hg)]
  simp [wt]
  ring

lemma formula (f : ℕ → ℂ) (n : ℕ) :
    weightedRowSum f n =
      ∑ d ∈ n.divisors, f d * (d.totient : ℂ) * (orderSum (n / d) : ℂ) := by
  rw [total, conv]
  refine sum_congr rfl fun d _ => ?_
  rw [coe_zeta_mul_apply]
  simp [wt,orderSum]

lemma mult (f : ℕ → ℂ)
    (hf : IsMultiplicative f) :
    (wt f).IsMultiplicative := by
  refine ⟨by simp [wt, hf.1], ?_⟩
  intro m n hcop
  simp [wt,hf.2 m n hcop,Nat.totient_mul hcop]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a350900.main := by
  refine ⟨fun f n _ => formula f n, ?_, ?_⟩
  · intro f hf
    rw [funext (total f)]
    exact (mult f hf).mul (isMultiplicative_zeta.natCast.mul
      (mult _ ⟨Nat.cast_one,fun a b _ => Nat.cast_mul a b⟩))
  · intro n _
    rw [formula]
    refine sum_congr rfl fun d hd => ?_
    have e := Nat.totient_gcd_mul_totient_mul d d
    rw [Nat.gcd_self,←sq,mul_assoc,mul_comm d.totient d] at e
    rw [Nat.mul_left_cancel (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd)) e,Nat.cast_mul]
