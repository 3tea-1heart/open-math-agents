import OMAReductions.R_Erdos935_erdos_935_parts_iii_R3_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos935.erdos_935.parts.i.R3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos935.erdos_935.parts.i.R3.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos935.erdos_935.parts.i.R3.H1.R1.H2.lean
-- Credit: @steven-khimba
-- Credit: @GusEllerm

/-!
# Proof of `Erdos935.erdos_935.parts.iii.R3.H2.R1.H2`

Inlines the merged polynomial-cover proof of `Erdos935.erdos_935.parts.i` from the abc
conjecture (`@steven-khimba`, `@GusEllerm`), yielding `B₂(∏_{m=n}^{n+ℓ} m) < n^(5/2)`
eventually, and divides by `n^(ℓ+1)` (since `ℓ ≥ 2`, `n^(5/2) / n^(ℓ+1) ≤ n^(-1/2) < ε`).
-/


-- Credit: @steven-khimba
/-!
# Erdős 935 (i) via a polynomial cover and a fixed-shift radical estimate

The radical estimate for squarefree polynomials suggested by the Granville–Langevin
argument can be obtained here using just integer polynomials. H1 is the abc
estimate for a fixed difference. H2 asks for a polynomial with two distinguished
fibres, supported on a polynomial of degree at most one more than its own,
containing any prescribed finite set of integers.

Apply H2 to 0, -1, ..., -l. Remove these l+1 roots from the auxiliary
polynomial. The remaining factor costs at most D-l degrees, where D is
the degree of P. H1 applied to P(n) then bounds the radical of the block
from below with exponent arbitrarily close to l. Finally Q₂(M) rad(M)² ≤ M².
-/

open Filter Polynomial Finset
namespace OMA.E935III_Inline.R3

/-- A fixed nonzero difference, with the constant allowed to depend on it. -/
def H1 : Prop :=
  ∀ k : ℤ, k ≠ 0 → ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
    ∀ z : ℤ, k.natAbs < z → (z : ℝ) ≤
      K * ((∏ p ∈ (z * (z-k)).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1+δ)

/-- A polynomial cover with a degree budget for the two fibres. -/
def H2 : Prop :=
  ∀ A : Finset ℤ, ∃ (P U : ℤ[X]) (k : ℤ) (m : ℕ),
    k ≠ 0 ∧ P.leadingCoeff > 0 ∧ 0 < P.natDegree ∧ U ≠ 0 ∧
    U.natDegree ≤ P.natDegree + 1 ∧ P * (P - C k) ∣ U^m ∧
    ∀ a ∈ A, (X - C a) ∣ U

/- Extract the marked linear factors, each once, from the covering polynomial. -/
namespace E935
open Polynomial Finset

private theorem remove_linear (l : ℕ) (U : ℤ[X]) (hu : U ≠ 0)
    (h : ∀ i : ℕ, i < l → eval (-(i : ℤ)) U = 0) :
    ∃ T : ℤ[X], T ≠ 0 ∧ U = (∏ i ∈ range l, (X + C (i : ℤ))) * T ∧
      U.natDegree = l + T.natDegree := by
  induction l generalizing U with
  | zero => exact ⟨U,hu,by simp,by simp⟩
  | succ l ih =>
    obtain ⟨V,hV⟩ := dvd_iff_isRoot.mpr (show IsRoot U (-(l : ℤ)) from h l (by omega))
    rw [map_neg, sub_neg_eq_add] at hV
    have hv : V ≠ 0 := by intro e; simp [e] at hV; exact hu hV
    have hl : ∀ i : ℕ, i < l → eval (-(i : ℤ)) V = 0 := by
      intro i hi
      have hh := h i (by omega)
      rw [hV,eval_mul,eval_add,eval_X,eval_C] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by omega)
    obtain ⟨T,ht,he,hd⟩ := ih V hv hl
    have hx : (X + C (l : ℤ)) ≠ 0 := by
      intro e; rw [e, zero_mul] at hV; exact hu hV
    refine ⟨T,ht,?_,?_⟩
    · rw [hV,he,prod_range_succ]; ring
    · rw [hV, natDegree_mul hx hv, natDegree_X_add_C, hd]; omega

theorem extract_certificate
    (cover : ∀ A : Finset ℤ, ∃ (P U : ℤ[X]) (k : ℤ) (m : ℕ),
      k ≠ 0 ∧ P.leadingCoeff > 0 ∧ 0 < P.natDegree ∧ U ≠ 0 ∧
      U.natDegree ≤ P.natDegree + 1 ∧ P * (P - C k) ∣ U^m ∧
      ∀ a ∈ A, (X - C a) ∣ U)
    (l : ℕ) : ∃ (P T : ℤ[X]) (k : ℤ) (m : ℕ), T ≠ 0 ∧ k ≠ 0 ∧
      P.leadingCoeff > 0 ∧ 0 < P.natDegree ∧ T.natDegree + l ≤ P.natDegree ∧
      P * (P - C k) ∣ ((∏ i ∈ range (l+1), (X + C (i : ℤ))) * T)^m := by
  obtain ⟨P,U,k,m,hk,hp,hd,hu,hdg,hdiv,hr⟩ := cover ((range (l+1)).image (fun i : ℕ => -(i : ℤ)))
  have he : ∀ i : ℕ, i < l+1 → eval (-(i : ℤ)) U = 0 := fun i hi =>
    dvd_iff_isRoot.mp (hr _ (mem_image_of_mem _ (mem_range.mpr hi)))
  obtain ⟨T,ht,heq,hdeg⟩ := remove_linear (l+1) U hu he
  exact ⟨P,T,k,m,ht,hk,hp,hd,by omega,by rw [← heq]; exact hdiv⟩
end E935

/- Evaluating a polynomial certificate for a consecutive interval. -/
open Polynomial Filter Finset

namespace E935

private theorem partial_bound (P : ℤ[X]) (d n : ℕ) (hn : 1 ≤ n) :
    |∑ i ∈ range (d+1), P.coeff i * (n : ℤ)^i| ≤
      (∑ i ∈ range (d+1), |P.coeff i|) * (n : ℤ)^d := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul, abs_pow, abs_of_nonneg (Int.natCast_nonneg n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hn)
    (Nat.le_of_lt_succ (mem_range.mp hi))) (abs_nonneg _)

private theorem lower_bound (P : ℤ[X]) (hp : 0 < P.leadingCoeff)
    (hd : 0 < P.natDegree) (k : ℤ) :
    ∀ᶠ n : ℕ in atTop, (k.natAbs : ℤ) < P.eval (n : ℤ) ∧
      (n : ℝ)^P.natDegree ≤ 2 * ((P.eval (n : ℤ) : ℤ) : ℝ) := by
  let d := P.natDegree - 1
  have he : P.natDegree = d + 1 := by omega
  let S := ∑ i ∈ range (d+1), |P.coeff i|
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℤ)).eventually (eventually_ge_atTop (2*S)),
    eventually_gt_atTop (2*k.natAbs)] with n hn hS hk
  have h1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have lead : 1 ≤ P.coeff (d+1) := by
    rw [← he]; exact hp
  have hle : (n : ℤ)^P.natDegree ≤ 2 * P.eval (n : ℤ) := by
    rw [eval_eq_sum_range, he, sum_range_succ]
    have h := (abs_le.mp (partial_bound P d n hn)).1
    change -(S * (n : ℤ)^d) ≤ _ at h
    have hu := mul_le_mul_of_nonneg_right hS (show 0 ≤ (n : ℤ)^d by positivity)
    have hv := mul_le_mul_of_nonneg_right lead (show 0 ≤ (n : ℤ)^(d+1) by positivity)
    rw [pow_succ] at hv ⊢
    linarith
  constructor
  · have hh := pow_le_pow_right₀ h1 hd
    rw [pow_one] at hh
    omega
  · exact_mod_cast hle

private theorem upper_bound (T : ℤ[X]) (ht : T ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      T.eval (n : ℤ) ≠ 0 ∧ ((T.eval (n : ℤ)).natAbs : ℝ) ≤ B * (n : ℝ)^T.natDegree := by
  let S := ∑ i ∈ range (T.natDegree+1), |T.coeff i|
  have hs : 0 ≤ S := sum_nonneg fun i _ => abs_nonneg _
  refine ⟨((S+1 : ℤ) : ℝ), by exact_mod_cast (show 0 < S+1 by omega), ?_⟩
  have hf := (finite_setOfPred_isRoot ht).eventually_cofinite_notMem
  have hh : ∀ᶠ z : ℤ in atTop, T.eval z ≠ 0 := hf.filter_mono atTop_le_cofinite
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually hh] with n hn h
  refine ⟨h, ?_⟩
  have hv : ((T.eval (n : ℤ)).natAbs : ℤ) ≤ (S+1) * (n : ℤ)^T.natDegree := by
    rw [Int.natCast_natAbs, eval_eq_sum_range]
    exact (partial_bound _ _ _ hn).trans
      (mul_le_mul_of_nonneg_right (show S ≤ S + 1 by omega) (by positivity))
  have hv' := (Int.cast_le (R := ℝ)).mpr hv
  simp only [Int.cast_natCast, Int.cast_mul, Int.cast_pow] at hv'
  exact hv'

private theorem rad_transfer {x a b m : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : x ∣ (a*b)^m) :
    (∏ p ∈ x.primeFactors, p) ≤ (∏ p ∈ a.primeFactors, p) * b := by
  have hab := mul_ne_zero ha hb
  have hsub : x.primeFactors ⊆ a.primeFactors ∪ b.primeFactors := by
    have hm := Nat.primeFactors_mono hd (pow_ne_zero m hab)
    by_cases h : m = 0
    · simp [h] at hm
      rcases hm with rfl | rfl <;> simp
    rw [Nat.primeFactors_pow _ h, Nat.primeFactors_mul ha hb] at hm
    exact hm
  have hpos : 0 < (∏ p ∈ a.primeFactors, p) * b :=
    mul_pos (prod_pos fun _ h => Nat.pos_of_mem_primeFactors h) (Nat.pos_of_ne_zero hb)
  refine Nat.le_of_dvd hpos ((prod_dvd_prod_of_subset _ _ id hsub).trans ?_)
  refine dvd_trans ?_ (mul_dvd_mul_left _ (Nat.prod_primeFactors_dvd b))
  rw [← prod_union_inter]
  exact dvd_mul_right _ _

private theorem eval_interval (n l : ℕ) :
    eval (n : ℤ) (∏ i ∈ range (l+1), (X + C (i : ℤ))) =
      ((∏ m ∈ Icc n (n+l), m : ℕ) : ℤ) := by
  rw [eval_prod, Nat.cast_prod]
  refine prod_bij (fun i _ => n+i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_range] at hi; rw [mem_Icc]; omega
  · intros; omega
  · intro b hb; rw [mem_Icc] at hb; exact ⟨b-n, mem_range.mpr (by omega), by omega⟩
  · intros; simp

end E935

namespace E935

theorem transfer (l : ℕ) (P T : ℤ[X]) (k : ℤ) (m : ℕ) (ht : T ≠ 0)
    (hp : P.leadingCoeff > 0) (hd : 0 < P.natDegree)
    (hdiv : P * (P - C k) ∣ ((∏ i ∈ range (l+1), (X + C (i : ℤ))) * T)^m)
    (δ : ℝ) (hdlt : 0 < δ)
    (hshift : ∃ K : ℝ, 0 < K ∧ ∀ z : ℤ, k.natAbs < z → (z : ℝ) ≤
      K * ((∏ p ∈ (z * (z-k)).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1+δ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ)^P.natDegree ≤ K *
      (((∏ p ∈ (∏ j ∈ Icc n (n+l), j).primeFactors, p : ℕ) : ℝ) *
      (n : ℝ)^T.natDegree) ^ (1+δ) := by
  obtain ⟨B,hB,hT⟩ := upper_bound T ht
  obtain ⟨K,hK,hs⟩ := hshift
  refine ⟨2 * K * B^(1+δ), by positivity, ?_⟩
  filter_upwards [lower_bound P hp hd k, hT, eventually_gt_atTop 0] with n hn htn hn0
  let z := P.eval (n : ℤ)
  let a := ∏ j ∈ Icc n (n+l), j
  let b := (T.eval (n : ℤ)).natAbs
  have ha : 0 < a := prod_pos fun j hj => hn0.trans_le (mem_Icc.mp hj).1
  have hb : b ≠ 0 := Int.natAbs_ne_zero.mpr htn.1
  have hdv : (z * (z-k)).natAbs ∣ (a*b)^m := by
    obtain ⟨q,hq⟩ := hdiv
    have hh := congrArg (eval (n : ℤ)) hq
    rw [eval_pow, eval_mul, eval_interval, eval_mul, eval_mul, eval_sub, eval_C] at hh
    have hi := congrArg Int.natAbs hh
    rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul] at hi
    exact ⟨_, hi⟩
  let r := (∏ p ∈ a.primeFactors, p : ℕ)
  let s := (∏ p ∈ (z * (z-k)).natAbs.primeFactors, p : ℕ)
  have he : (s : ℝ) ≤ (r : ℝ) * (b : ℝ) := by
    exact_mod_cast (rad_transfer ha.ne' hb hdv)
  have hr : (s : ℝ) ≤ B * (r * (n : ℝ)^T.natDegree) := by
    refine (he.trans (mul_le_mul_of_nonneg_left htn.2 (by positivity))).trans_eq ?_
    ring
  calc
    _ ≤ 2 * (z : ℝ) := hn.2
    _ ≤ 2 * (K * (s : ℝ)^(1+δ)) := by gcongr; exact hs z hn.1
    _ ≤ 2 * (K * (B * (r * (n : ℝ)^T.natDegree))^(1+δ)) := by
      gcongr
    _ = 2 * K * B^(1+δ) * (r * (n : ℝ)^T.natDegree)^(1+δ) := by
      rw [Real.mul_rpow hB.le (by positivity)]
      ring
end E935

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e123e2b36501ac044cc3c7a538c70b62c26bad82/proofs/Erdos935.erdos_935.parts.iii.R1.H2.R1.H2.R1.H2.lean
section
-- P. Erdős (1976), Problems and results on number theoretic properties of consecutive integers
-- and related questions, pp. 25–44. https://www.erdosproblems.com/935
-- Erdős 935(iii), reduction by tox5tox5. Mathlib's Nat factorization API
-- (Stuart Presnell and contributors) lets us compare the exponents prime by prime.
private theorem qr_bound : ∀ m : ℕ, 0 < m →
    Erdos367.B 2 m * (∏ p ∈ m.primeFactors, p) ^ 2 ≤ m ^ 2 := by
  intro m hm
  unfold Erdos367.B
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm.ne']
  rw [Nat.support_factorization, Finset.prod_filter, ← Finset.prod_pow,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun p hp => ?_
  have h := (Nat.prime_of_mem_primeFactors hp).pos
  have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [← pow_mul]
  split_ifs
  · rw [← pow_add]
    exact Nat.pow_le_pow_right h (by omega)
  · rw [one_mul]
    exact Nat.pow_le_pow_right h (by omega)
end

open Filter
open scoped BigOperators

namespace E935

private lemma interval_product_le (l n : ℕ) (hn : l ≤ n) :
    ∏ m ∈ Finset.Icc n (n + l), m ≤ (2 * n) ^ (l + 1) := by
  calc
    ∏ m ∈ Finset.Icc n (n + l), m ≤ ∏ _m ∈ Finset.Icc n (n + l), (2 * n) := by
      gcongr with m hm
      have hm' := (Finset.mem_Icc.mp hm).2
      omega
    _ = (2 * n) ^ (l + 1) := by
      rw [Finset.prod_const, Nat.card_Icc]
      congr 1
      omega

theorem finish (l D t : ℕ) (hl : 1 ≤ l) (ht : t + l ≤ D)
    (h : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^D ≤ K * (((∏ p ∈ (∏ m ∈ Finset.Icc n (n+l), m).primeFactors,
        p : ℕ) : ℝ) * (n : ℝ)^t) ^ (1+δ))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + l), m) : ℕ) : ℝ) <
        (n : ℝ) ^ (2 + ε) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ((t : ℝ) + l) / ε)
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  have hgap : 2 * ((t : ℝ) + l) < ε * (N + 1) := by
    apply (div_lt_iff₀ he).mp at hN
    linarith
  obtain ⟨K, hK, hABC⟩ := h (1 / (N + 1 : ℝ)) (by positivity)
  let A : ℕ := 2 * ((l + 1) * (N + 2))
  let C : ℝ := K ^ (2 * (N + 1)) * 2 ^ A
  let g : ℝ := ε * (N + 2) - 2 * ((t : ℝ) + l)
  have hg : 0 < g := by
    dsimp [g]
    have : ε * (N + 1) < ε * (N + 2) := by
      gcongr
      norm_num
    linarith
  have hC : 0 < C := by dsimp [C]; positivity
  let cutoff : ℕ := ⌈C ^ (1 / g)⌉₊ + 1
  filter_upwards [hABC, eventually_ge_atTop (max (max l 1) cutoff)] with n habc hn
  have hnbase : max l 1 ≤ n := le_trans (le_max_left _ _) hn
  have hncut : cutoff ≤ n := le_trans (le_max_right _ _) hn
  have hnl : l ≤ n := le_trans (le_max_left _ _) hnbase
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hnbase
  have hroot : C ^ (1 / g) < (n : ℝ) := by
    have hceil : C ^ (1 / g) ≤ (⌈C ^ (1 / g)⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : ((⌈C ^ (1 / g)⌉₊ : ℕ) : ℝ) < n := by
      exact_mod_cast (show ⌈C ^ (1 / g)⌉₊ < n by
        dsimp [cutoff] at hncut
        omega)
    exact hceil.trans_lt hcast
  have hCn : C < (n : ℝ) ^ g := by
    have hp := Real.rpow_lt_rpow (by positivity : 0 ≤ C ^ (1 / g)) hroot hg
    calc
      C = (C ^ (1 / g)) ^ g := by
        rw [← Real.rpow_mul hC.le]
        congr 1
        field_simp
        rw [Real.rpow_one]
      _ < (n : ℝ) ^ g := hp
  set M : ℕ := ∏ m ∈ Finset.Icc n (n + l), m with hM
  set R : ℕ := ∏ p ∈ M.primeFactors, p with hR
  set Q : ℕ := Erdos367.B 2 M with hQ
  have hM0 : 0 < M := by
    rw [hM]
    exact Finset.prod_pos fun m hm => lt_of_lt_of_le (by omega) (Finset.mem_Icc.mp hm).1
  have hR0 : 0 < R := by
    rw [hR]
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hQR : Q * R ^ 2 ≤ M ^ 2 := by
    rw [hQ, hR]
    exact qr_bound M hM0
  have hMle : M ≤ (2 * n) ^ (l + 1) := by
    rw [hM]
    exact interval_product_le l n hnl
  change (n : ℝ)^D ≤ K * (((R : ℕ) : ℝ) * (n : ℝ)^t) ^
    (1 + 1 / ((N : ℝ) + 1)) at habc
  have hrbase : 0 ≤ (R : ℝ) * (n : ℝ)^t := by positivity
  have hrpow :
      ((((R : ℕ) : ℝ) * (n : ℝ)^t) ^ (1 + 1 / ((N : ℝ) + 1))) ^ (N + 1) =
        (((R : ℕ) : ℝ) * (n : ℝ)^t) ^ (N + 2) := by
    have hexp : (1 + 1 / ((N : ℝ) + 1)) * ((N + 1 : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrbase]
    rw [hexp, Real.rpow_natCast]
  have habcpow :
      (n : ℝ) ^ (D * (N + 1)) ≤
        K ^ (N + 1) * (((R : ℕ) : ℝ) * (n : ℝ)^t) ^ (N + 2) := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)^D) habc (N + 1)
    rw [mul_pow, hrpow] at hp
    rwa [← pow_mul] at hp
  have hQRr : (Q : ℝ) * (R : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by exact_mod_cast hQR
  have hQRpow :
      (Q : ℝ) ^ (N + 2) * (R : ℝ) ^ (2 * (N + 2)) ≤
        (M : ℝ) ^ (2 * (N + 2)) := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (Q : ℝ) * (R : ℝ)^2) hQRr (N + 2)
    calc
      (Q : ℝ) ^ (N + 2) * (R : ℝ) ^ (2 * (N + 2)) =
          ((Q : ℝ) * (R : ℝ)^2) ^ (N + 2) := by
            rw [mul_pow, ← pow_mul]
      _ ≤ ((M : ℝ)^2) ^ (N + 2) := hp
      _ = (M : ℝ) ^ (2 * (N + 2)) := by rw [pow_mul]
  have habc2 :
      (n : ℝ) ^ (2 * (D * (N + 1))) ≤
        K ^ (2 * (N + 1)) * (R : ℝ) ^ (2 * (N + 2)) *
          (n : ℝ) ^ (2 * (t * (N + 2))) := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) ^ (D * (N + 1))) habcpow 2
    calc
      (n : ℝ) ^ (2 * (D * (N + 1))) = ((n : ℝ) ^ (D * (N + 1)))^2 := by
        rw [mul_comm 2, pow_mul]
      _ ≤ (K ^ (N + 1) * (((R : ℕ) : ℝ) * (n : ℝ)^t) ^ (N + 2))^2 := hp
      _ = K ^ (2 * (N + 1)) * (R : ℝ) ^ (2 * (N + 2)) *
          (n : ℝ) ^ (2 * (t * (N + 2))) := by
        simp only [mul_pow, pow_mul]
        ring
  have hcombo :
      (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) ≤
        K ^ (2 * (N + 1)) * (M : ℝ) ^ (2 * (N + 2)) *
          (n : ℝ) ^ (2 * (t * (N + 2))) := by
    calc
      (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) ≤
          (Q : ℝ) ^ (N + 2) *
            (K ^ (2 * (N + 1)) * (R : ℝ) ^ (2 * (N + 2)) *
              (n : ℝ) ^ (2 * (t * (N + 2)))) := by gcongr
      _ = K ^ (2 * (N + 1)) *
          ((Q : ℝ) ^ (N + 2) * (R : ℝ) ^ (2 * (N + 2))) *
            (n : ℝ) ^ (2 * (t * (N + 2))) := by ring
      _ ≤ K ^ (2 * (N + 1)) * (M : ℝ) ^ (2 * (N + 2)) *
          (n : ℝ) ^ (2 * (t * (N + 2))) := by gcongr
  have hMler : (M : ℝ) ≤ (2 * (n : ℝ)) ^ (l + 1) := by
    exact_mod_cast hMle
  have htwo :
      (((2 : ℝ) * n) ^ (l + 1)) ^ (2 * (N + 2)) =
        2 ^ A * (n : ℝ) ^ A := by
    have hexp : (l + 1) * (2 * (N + 2)) = A := by
      dsimp [A]
      ring
    rw [← pow_mul, hexp, mul_pow]
  have hcombobound :
      (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) ≤
        C * (n : ℝ) ^ (A + 2 * (t * (N + 2))) := by
    calc
      (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) ≤
          K ^ (2 * (N + 1)) * (M : ℝ) ^ (2 * (N + 2)) *
            (n : ℝ) ^ (2 * (t * (N + 2))) := hcombo
      _ ≤ K ^ (2 * (N + 1)) *
          (((2 : ℝ) * n) ^ (l + 1)) ^ (2 * (N + 2)) *
            (n : ℝ) ^ (2 * (t * (N + 2))) := by gcongr
      _ = C * (n : ℝ) ^ (A + 2 * (t * (N + 2))) := by
        rw [htwo, pow_add]
        dsimp [C]
        ring
  change (Q : ℝ) < (n : ℝ) ^ (2 + ε)
  by_contra hc
  push Not at hc
  have hcpow :
      (n : ℝ) ^ ((2 + ε) * (N + 2 : ℝ)) ≤ (Q : ℝ) ^ (N + 2) := by
    have hxpow : 0 ≤ (n : ℝ) ^ (2 + ε) := Real.rpow_nonneg (by positivity) _
    have hp := pow_le_pow_left₀ hxpow hc (N + 2)
    calc
      (n : ℝ) ^ ((2 + ε) * (N + 2 : ℝ)) =
          ((n : ℝ) ^ (2 + ε)) ^ (N + 2) := by
            simpa using Real.rpow_mul_natCast (show 0 ≤ (n : ℝ) by positivity) (2 + ε) (N + 2)
      _ ≤ (Q : ℝ) ^ (N + 2) := hp
  have hlower :
      (n : ℝ) ^ ((2 + ε) * (N + 2 : ℝ) + (2 * (D * (N + 1)) : ℕ)) ≤
        (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) := by
    rw [Real.rpow_add (by positivity), Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right hcpow (by positivity)
  have hexp :
      ((A + 2 * (t * (N + 2)) : ℕ) : ℝ) + g ≤
        (2 + ε) * (N + 2 : ℝ) + (2 * (D * (N + 1)) : ℕ) := by
    have ht' : (t : ℝ) + l ≤ D := by exact_mod_cast ht
    dsimp [A, g]
    push_cast
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ D - (t + l) by linarith)
      (show (0 : ℝ) ≤ N + 1 by positivity)]
  have hbase : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpower :
      (n : ℝ) ^ (((A + 2 * (t * (N + 2)) : ℕ) : ℝ) + g) ≤
        (n : ℝ) ^ ((2 + ε) * (N + 2 : ℝ) + (2 * (D * (N + 1)) : ℕ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hbad :
      (n : ℝ) ^ (A + 2 * (t * (N + 2))) * (n : ℝ) ^ g ≤
        C * (n : ℝ) ^ (A + 2 * (t * (N + 2))) := by
    calc
      (n : ℝ) ^ (A + 2 * (t * (N + 2))) * (n : ℝ) ^ g =
          (n : ℝ) ^ (((A + 2 * (t * (N + 2)) : ℕ) : ℝ) + g) := by
            rw [Real.rpow_add (by positivity), Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ ((2 + ε) * (N + 2 : ℝ) + (2 * (D * (N + 1)) : ℕ)) := hpower
      _ ≤ (Q : ℝ) ^ (N + 2) * (n : ℝ) ^ (2 * (D * (N + 1))) := hlower
      _ ≤ C * (n : ℝ) ^ (A + 2 * (t * (N + 2))) := hcombobound
  have hcancel : (n : ℝ) ^ g ≤ C := by
    have hfac : 0 < (n : ℝ) ^ (A + 2 * (t * (N + 2))) := by positivity
    apply (mul_le_mul_iff_left₀ hfac).mp
    simpa [mul_comm] using hbad
  exact (not_le_of_gt hCn) hcancel

end E935


theorem main : H1 → H2 → (∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in Filter.atTop, ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)) := by
  intro hshift hcover ε he l hl
  obtain ⟨P,T,k,m,ht,hk,hp,hd,hdeg,hdiv⟩ :=
    E935.extract_certificate hcover l
  exact E935.finish l P.natDegree T.natDegree hl hdeg (fun δ hδ =>
    E935.transfer l P T k m ht hp hd hdiv δ hδ (hshift k hk δ hδ)) ε he

end OMA.E935III_Inline.R3



-- Credit: @GusEllerm

namespace OMA.E935III_Inline.Belyi

open Polynomial Finset

private lemma prime_dvd_quot_of_dvd {Q W U π : ℚ[X]}
    (hQ : Q ≠ 0) (hπ : Prime π)
    (heq : Q * W = Q.derivative * U) (hπQ : π ∣ Q) : π ∣ U := by
  have hdeg_pos : 1 ≤ π.natDegree := by
    by_contra h0
    have hdeg0 : π.natDegree = 0 := by omega
    have hC : π = C (π.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : π.coeff 0 ≠ 0 := fun hc => hπ.ne_zero (by rw [hC, hc, map_zero])
    exact hπ.not_isUnit (hC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hfin : FiniteMultiplicity π Q := by
    refine ⟨Q.natDegree, fun hdvd => ?_⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hQ
    rw [Polynomial.natDegree_pow] at hle
    have : Q.natDegree + 1 ≤ (Q.natDegree + 1) * π.natDegree :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  set e : ℕ := multiplicity π Q
  have he_pos : 1 ≤ e := by
    have h1 : π ^ 1 ∣ Q := by simpa using hπQ
    exact hfin.le_multiplicity_of_pow_dvd h1
  obtain ⟨R, hR⟩ := pow_multiplicity_dvd π Q
  change Q = π ^ e * R at hR
  have hπR : ¬ π ∣ R := by
    intro hdiv
    obtain ⟨S, rfl⟩ := hdiv
    have hpow : π ^ (e + 1) ∣ Q := ⟨S, by rw [hR, pow_succ]; ring⟩
    have hle := hfin.le_multiplicity_of_pow_dvd hpow
    omega
  have hderiv : Q.derivative =
      π ^ (e - 1) * ((e : ℚ[X]) * π.derivative * R + π * R.derivative) := by
    rw [hR, Polynomial.derivative_mul, Polynomial.derivative_pow]
    have he1 : e = (e - 1) + 1 := by omega
    conv_lhs => rhs; rw [he1, pow_succ]
    simp only [map_natCast]
    ring
  have hmul_eq : π ^ (e - 1) * (π * R * W) =
      π ^ (e - 1) * (((e : ℚ[X]) * π.derivative * R + π * R.derivative) * U) := by
    have he1 : π ^ e = π ^ (e - 1) * π := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
    calc
      π ^ (e - 1) * (π * R * W) = Q * W := by rw [hR, he1]; ring
      _ = Q.derivative * U := heq
      _ = π ^ (e - 1) * (((e : ℚ[X]) * π.derivative * R + π * R.derivative) * U) := by
            rw [hderiv]; ring
  have hcancel : π * R * W = ((e : ℚ[X]) * π.derivative * R + π * R.derivative) * U :=
    mul_left_cancel₀ (pow_ne_zero (e - 1) hπ.ne_zero) hmul_eq
  have hdvd_prod : π ∣ ((e : ℚ[X]) * π.derivative * R + π * R.derivative) * U :=
    ⟨R * W, by rw [← hcancel]; ring⟩
  have hnot_dvd : ¬ π ∣ ((e : ℚ[X]) * π.derivative * R + π * R.derivative) := by
    intro hdiv
    have hdiv1 : π ∣ (e : ℚ[X]) * π.derivative * R := by
      have hsub : (e : ℚ[X]) * π.derivative * R =
          ((e : ℚ[X]) * π.derivative * R + π * R.derivative) - π * R.derivative := by ring
      rw [hsub]
      exact dvd_sub hdiv (dvd_mul_right π R.derivative)
    have hdiv2 : π ∣ (e : ℚ[X]) * π.derivative :=
      (hπ.dvd_or_dvd hdiv1).resolve_right hπR
    have he_ne : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv3 : π ∣ π.derivative := by
      have hcast : (e : ℚ[X]) = C (e : ℚ) := by simp
      rw [hcast] at hdiv2
      have hunit : IsUnit (C (e : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr he_ne)
      exact hunit.dvd_mul_left.mp hdiv2
    have hderiv_ne : π.derivative ≠ 0 := by
      intro h0
      have hlc : π.derivative.coeff (π.natDegree - 1) = (π.natDegree : ℚ) * π.leadingCoeff := by
        rw [Polynomial.coeff_derivative, show π.natDegree - 1 + 1 = π.natDegree by omega,
          Polynomial.leadingCoeff]
        have hcast : ((π.natDegree - 1 : ℕ) : ℚ) + 1 = (π.natDegree : ℚ) := by
          exact_mod_cast (show π.natDegree - 1 + 1 = π.natDegree by omega)
        rw [hcast, mul_comm]
      rw [h0, Polynomial.coeff_zero] at hlc
      have hnd_ne : (π.natDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlc_ne : π.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hπ.ne_zero
      exact mul_ne_zero hnd_ne hlc_ne hlc.symm
    have hle := Polynomial.natDegree_le_of_dvd hdiv3 hderiv_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : π.natDegree ≠ 0)
    omega
  exact (hπ.dvd_or_dvd hdvd_prod).resolve_left hnot_dvd

private lemma prime_dvd_quot_of_mul_sub_one {P U π : ℚ[X]}
    (hP_deg : 0 < P.natDegree) (hπ : Prime π)
    (heq : P * (P - 1) = P.derivative * U) (hπF : π ∣ P * (P - 1)) : π ∣ U := by
  have hP_ne : P ≠ 0 := fun h0 => by simp [h0] at hP_deg
  have hP1_ne : P - 1 ≠ 0 := by
    intro h0
    have hP1 : P = 1 := sub_eq_zero.mp h0
    simp [hP1] at hP_deg
  rcases hπ.dvd_or_dvd hπF with hπP | hπP1
  · exact prime_dvd_quot_of_dvd hP_ne hπ heq hπP
  · have heq' : (P - 1) * P = (P - 1).derivative * U := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero, mul_comm]
      exact heq
    exact prime_dvd_quot_of_dvd hP1_ne hπ heq' hπP1

private lemma dvd_pow_of_prime_dvd {F U : ℚ[X]} (hF : F ≠ 0)
    (h : ∀ π : ℚ[X], Prime π → π ∣ F → π ∣ U) :
    ∃ m : ℕ, 1 ≤ m ∧ F ∣ U ^ m := by
  suffices ∀ d : ℕ, ∀ G : ℚ[X], G.natDegree = d → G ≠ 0 →
      (∀ π : ℚ[X], Prime π → π ∣ G → π ∣ U) → ∃ m : ℕ, 1 ≤ m ∧ G ∣ U ^ m by
    exact this F.natDegree F rfl hF h
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro G hG_deg hG_ne hG_prime
    by_cases hd0 : d = 0
    · subst hd0
      have hC : G = C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hG_deg
      have hc0 : G.coeff 0 ≠ 0 := fun hc => hG_ne (by rw [hC, hc, map_zero])
      have hunit : IsUnit G := hC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
      exact ⟨1, le_rfl, hunit.dvd⟩
    · have hnot_unit : ¬ IsUnit G := by
        intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hG_ne
      have hπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
      obtain ⟨G₁, hG_eq⟩ := hπ_dvd
      have hG₁_ne : G₁ ≠ 0 := fun h0 => hG_ne (by rw [hG_eq, h0, mul_zero])
      have hπ_deg : 1 ≤ π.natDegree := by
        by_contra h0
        have hdeg0 : π.natDegree = 0 := by omega
        have hC : π = C (π.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc0 : π.coeff 0 ≠ 0 := fun hc => hπ.ne_zero (by rw [hC, hc, map_zero])
        exact hπ.not_isUnit (hC ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      have hdeg_sum : G.natDegree = π.natDegree + G₁.natDegree := by
        rw [hG_eq, Polynomial.natDegree_mul hπ.ne_zero hG₁_ne]
      have hG₁_lt : G₁.natDegree < d := by omega
      obtain ⟨m₁, hm₁, hG₁_dvd⟩ := ih G₁.natDegree hG₁_lt G₁ rfl hG₁_ne
        (fun q hq hqG₁ => hG_prime q hq (dvd_trans hqG₁ ⟨π, by rw [hG_eq]; ring⟩))
      have hπ_U : π ∣ U := hG_prime π hπ ⟨G₁, hG_eq⟩
      refine ⟨m₁ + 1, by omega, ?_⟩
      rw [hG_eq, pow_succ']
      exact mul_dvd_mul hπ_U hG₁_dvd

private lemma natDegree_linear {a b : ℚ} (ha : a ≠ 0) :
    (C a * X + C b : ℚ[X]).natDegree = 1 := by
  have h1 : (C a * X : ℚ[X]).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact h1
  · simp [h1]

private lemma leadingCoeff_linear {a b : ℚ} (ha : a ≠ 0) :
    (C a * X + C b : ℚ[X]).leadingCoeff = a := by
  have hdeg := natDegree_linear (b := b) ha
  rw [Polynomial.leadingCoeff, hdeg]
  simp

private noncomputable def belyiPoly (a b : ℕ) : ℚ[X] :=
  C (((a + b : ℚ) ^ (a + b)) / ((a : ℚ) ^ a * (b : ℚ) ^ b)) * X ^ a * (1 - X) ^ b

private lemma belyiPoly_props {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (belyiPoly a b).natDegree = a + b ∧
    (belyiPoly a b).eval 0 = 0 ∧
    (belyiPoly a b).eval 1 = 0 ∧
    (belyiPoly a b).eval ((a : ℚ) / (a + b : ℚ)) = 1 ∧
    (belyiPoly a b).derivative ∣ belyiPoly a b * (belyiPoly a b - 1) := by
  set c : ℚ := ((a + b : ℚ) ^ (a + b)) / ((a : ℚ) ^ a * (b : ℚ) ^ b)
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have habQ : (a : ℚ) + (b : ℚ) ≠ 0 := by positivity
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    positivity
  have h1mX_deg : (1 - X : ℚ[X]).natDegree = 1 := by
    have : (1 - X : ℚ[X]) = C (-1 : ℚ) * X + C 1 := by
      rw [map_neg, map_one]; ring
    rw [this, natDegree_linear (by norm_num)]
  have h1mX_ne : (1 - X : ℚ[X]) ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    simp [h1mX_deg] at this
  have hdeg : (belyiPoly a b).natDegree = a + b := by
    dsimp only [belyiPoly]
    rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) (pow_ne_zero a Polynomial.X_ne_zero))
        (pow_ne_zero b h1mX_ne),
      Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc_ne) (pow_ne_zero a Polynomial.X_ne_zero),
      Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow, Polynomial.natDegree_pow,
      h1mX_deg, mul_one]
  have hev0 : (belyiPoly a b).eval 0 = 0 := by
    simp [belyiPoly, zero_pow (by omega : a ≠ 0)]
  have hev1 : (belyiPoly a b).eval 1 = 0 := by
    simp [belyiPoly, zero_pow (by omega : b ≠ 0)]
  have hevr : (belyiPoly a b).eval ((a : ℚ) / (a + b : ℚ)) = 1 := by
    have hsub : 1 - (a : ℚ) / (a + b : ℚ) = (b : ℚ) / (a + b : ℚ) := by
      field_simp [habQ]
      ring
    simp only [belyiPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, hsub]
    rw [div_pow, div_pow, pow_add]
    field_simp [haQ, hbQ, habQ]
  have hdvd : (belyiPoly a b).derivative ∣ belyiPoly a b * (belyiPoly a b - 1) := by
    have hderiv : (belyiPoly a b).derivative =
        (C c * X ^ (a - 1) * (1 - X) ^ (b - 1)) * (C (a : ℚ) - C ((a : ℚ) + (b : ℚ)) * X) := by
      dsimp only [belyiPoly]
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
        zero_add, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
        Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X, zero_sub]
      have ha1 : (X : ℚ[X]) ^ a = X ^ (a - 1) * X := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      have hb1 : (1 - X : ℚ[X]) ^ b = (1 - X) ^ (b - 1) * (1 - X) := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
      rw [ha1, hb1]
      simp only [map_add, map_natCast]
      ring
    have hpart1 : C c * X ^ (a - 1) * (1 - X) ^ (b - 1) ∣ belyiPoly a b := by
      refine ⟨X * (1 - X), ?_⟩
      dsimp only [belyiPoly]
      have ha1 : (X : ℚ[X]) ^ a = X ^ (a - 1) * X := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      have hb1 : (1 - X : ℚ[X]) ^ b = (1 - X) ^ (b - 1) * (1 - X) := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
      rw [ha1, hb1]
      ring
    have hpart2 : C (a : ℚ) - C ((a : ℚ) + (b : ℚ)) * X ∣ belyiPoly a b - 1 := by
      have hroot : (belyiPoly a b - 1).IsRoot ((a : ℚ) / (a + b : ℚ)) := by
        simp [Polynomial.IsRoot.def, hevr]
      have hlin := Polynomial.dvd_iff_isRoot.mpr hroot
      have hfac : C (a : ℚ) - C ((a : ℚ) + (b : ℚ)) * X =
          C (-((a : ℚ) + (b : ℚ))) * (X - C ((a : ℚ) / (a + b : ℚ))) := by
        rw [mul_sub, ← map_mul]
        have hmul : -((a : ℚ) + (b : ℚ)) * ((a : ℚ) / (a + b : ℚ)) = -(a : ℚ) := by
          field_simp [habQ]
        rw [hmul, map_neg, map_neg]
        ring
      rw [hfac]
      have hunit : IsUnit (C (-((a : ℚ) + (b : ℚ)))) :=
        isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr habQ))
      exact hunit.mul_left_dvd.mpr hlin
    rw [hderiv]
    exact mul_dvd_mul hpart1 hpart2
  exact ⟨hdeg, hev0, hev1, hevr, hdvd⟩

private lemma belyi_comp {R Q : ℚ[X]} (hR_deg : 0 < R.natDegree)
    (hR_dvd : R.derivative ∣ R * (R - 1)) (hQ_dvd : Q.derivative ∣ Q * (Q - 1))
    (hR0 : R.eval 0 = 0 ∨ R.eval 0 = 1) (hR1 : R.eval 1 = 0 ∨ R.eval 1 = 1) :
    (R.comp Q).derivative ∣ (R.comp Q) * (R.comp Q - 1) := by
  obtain ⟨U, hU⟩ := hR_dvd
  have hX_prime : Prime (X : ℚ[X]) := Polynomial.prime_X
  have hX1_prime : Prime (X - 1 : ℚ[X]) := by
    rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
    refine Polynomial.irreducible_of_degree_eq_one ?_
    rw [show (X - 1 : ℚ[X]) = X - C 1 by simp]
    exact Polynomial.degree_X_sub_C 1
  have hX_dvd_F : (X : ℚ[X]) ∣ R * (R - 1) := by
    have hr : (R * (R - 1)).IsRoot 0 := by
      simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_one]
      rcases hR0 with h0 | h1
      · simp [h0]
      · simp [h1]
    simpa using Polynomial.dvd_iff_isRoot.mpr hr
  have hX1_dvd_F : (X - 1 : ℚ[X]) ∣ R * (R - 1) := by
    have hr : (R * (R - 1)).IsRoot 1 := by
      simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_one]
      rcases hR1 with h0 | h1
      · simp [h0]
      · simp [h1]
    simpa using Polynomial.dvd_iff_isRoot.mpr hr
  have hX_dvd_U : (X : ℚ[X]) ∣ U := prime_dvd_quot_of_mul_sub_one hR_deg hX_prime hU hX_dvd_F
  have hX1_dvd_U : (X - 1 : ℚ[X]) ∣ U :=
    prime_dvd_quot_of_mul_sub_one hR_deg hX1_prime hU hX1_dvd_F
  have hcop : IsCoprime (X : ℚ[X]) (X - 1 : ℚ[X]) := ⟨1, -1, by ring⟩
  have hXX1_dvd_U : (X * (X - 1) : ℚ[X]) ∣ U := hcop.mul_dvd hX_dvd_U hX1_dvd_U
  obtain ⟨V, hV⟩ := hXX1_dvd_U
  have hcomp_eq : (R.comp Q) * (R.comp Q - 1) =
      (R.derivative.comp Q) * (Q * (Q - 1)) * (V.comp Q) := by
    have h1 := congrArg (fun p : ℚ[X] => p.comp Q) hU
    rw [hV] at h1
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp] at h1
    rw [h1]
    ring
  rw [Polynomial.derivative_comp, hcomp_eq]
  obtain ⟨W, hW⟩ := hQ_dvd
  refine ⟨W * (V.comp Q), ?_⟩
  rw [hW]
  ring

private lemma belyi_exists (S : Finset ℚ) :
    ∃ P : ℚ[X], 0 < P.natDegree ∧
      (∀ s ∈ S, P.eval s = 0 ∨ P.eval s = 1) ∧
      P.derivative ∣ P * (P - 1) := by
  suffices ∀ n : ℕ, ∀ T : Finset ℚ, T.card = n →
      ∃ P : ℚ[X], 0 < P.natDegree ∧
        (∀ s ∈ T, P.eval s = 0 ∨ P.eval s = 1) ∧
        P.derivative ∣ P * (P - 1) by
    exact this S.card S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hT_card
    by_cases hle2 : n ≤ 2
    · have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · refine ⟨X, by simp, fun s hs => by simp [Finset.card_eq_zero.mp hT_card] at hs, ?_⟩
        simp
      · obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.mp hT_card
        refine ⟨X - C x₀, by simp, fun s hs => ?_, ?_⟩
        · simp only [Finset.mem_singleton] at hs
          left; simp [hs]
        · simp
      · obtain ⟨x₀, x₁, hne, rfl⟩ := Finset.card_eq_two.mp hT_card
        have hdiff : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hne.symm
        let P : ℚ[X] := C ((x₁ - x₀)⁻¹) * (X - C x₀)
        have hP_deg : P.natDegree = 1 := by
          have : P = C ((x₁ - x₀)⁻¹) * X + C (-((x₁ - x₀)⁻¹ * x₀)) := by
            simp only [P, mul_sub, ← map_mul, sub_eq_add_neg, map_neg]
          rw [this, natDegree_linear (inv_ne_zero hdiff)]
        have hP_deriv : P.derivative = C ((x₁ - x₀)⁻¹) := by
          simp [P]
        refine ⟨P, by omega, fun s hs => ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · left; simp [P]
          · right; simp [P, inv_mul_cancel₀ hdiff]
        · rw [hP_deriv]
          exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hdiff))).dvd
    · have h3 : 3 ≤ T.card := by omega
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      let x₀ := T.min' hne
      let x₂ := T.max' hne
      have hx₀ : x₀ ∈ T := Finset.min'_mem T hne
      have hx₂ : x₂ ∈ T := Finset.max'_mem T hne
      have hrem_card : ((T.erase x₀).erase x₂).card ≥ 1 := by
        have h1 : (T.erase x₀).card = T.card - 1 := Finset.card_erase_of_mem hx₀
        have h2 : ((T.erase x₀).erase x₂).card ≥ (T.erase x₀).card - 1 :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨x₁, hx₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((T.erase x₀).erase x₂).card)
      have hx₁_ne2 : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₁_mem).1
      have hx₁_in1 : x₁ ∈ T.erase x₀ := (Finset.mem_erase.mp hx₁_mem).2
      have hx₁_ne0 : x₁ ≠ x₀ := (Finset.mem_erase.mp hx₁_in1).1
      have hx₁ : x₁ ∈ T := (Finset.mem_erase.mp hx₁_in1).2
      have hx₀_lt1 : x₀ < x₁ := lt_of_le_of_ne (Finset.min'_le T x₁ hx₁) hx₁_ne0.symm
      have hx₁_lt2 : x₁ < x₂ := lt_of_le_of_ne (Finset.le_max' T x₁ hx₁) hx₁_ne2
      have hx₀_lt2 : x₀ < x₂ := hx₀_lt1.trans hx₁_lt2
      have hdiff_pos : 0 < x₂ - x₀ := sub_pos.mpr hx₀_lt2
      let L : ℚ[X] := C ((x₂ - x₀)⁻¹) * (X - C x₀)
      let t₁ : ℚ := (x₁ - x₀) / (x₂ - x₀)
      have ht₁_pos : 0 < t₁ := div_pos (sub_pos.mpr hx₀_lt1) hdiff_pos
      have ht₁_lt1 : t₁ < 1 := (div_lt_one hdiff_pos).mpr (by linarith)
      have hnum_pos : 0 < t₁.num := Rat.num_pos.mpr ht₁_pos
      have hnum_lt_den : t₁.num < (t₁.den : ℤ) := by
        have h1 : (t₁.num : ℚ) / (t₁.den : ℚ) < 1 := by
          simpa [Rat.num_div_den] using ht₁_lt1
        have hden_pos : (0 : ℚ) < (t₁.den : ℚ) := Nat.cast_pos.mpr t₁.den_pos
        have hltQ : (t₁.num : ℚ) < (t₁.den : ℚ) := (div_lt_one hden_pos).mp h1
        exact_mod_cast hltQ
      let a : ℕ := t₁.num.natAbs
      let b : ℕ := t₁.den - a
      have ha_eq : (a : ℤ) = t₁.num := Int.natAbs_of_nonneg hnum_pos.le
      have ha_pos : 1 ≤ a := by omega
      have hb_pos : 1 ≤ b := by omega
      have hab_eq : a + b = t₁.den := by omega
      have ht₁_eq : (a : ℚ) / ((a : ℚ) + (b : ℚ)) = t₁ := by
        have habQ : (a : ℚ) + (b : ℚ) = (t₁.den : ℚ) := by exact_mod_cast hab_eq
        have haQ : (a : ℚ) = (t₁.num : ℚ) := by exact_mod_cast ha_eq
        rw [habQ, haQ, Rat.num_div_den]
      let B : ℚ[X] := belyiPoly a b
      let Q : ℚ[X] := B.comp L
      have hB := belyiPoly_props ha_pos hb_pos
      have hL_deg : L.natDegree = 1 := by
        have : L = C ((x₂ - x₀)⁻¹) * X + C (-((x₂ - x₀)⁻¹ * x₀)) := by
          simp only [L, mul_sub, ← map_mul, sub_eq_add_neg, map_neg]
        rw [this, natDegree_linear (inv_ne_zero hdiff_pos.ne')]
      have hQ_deg : Q.natDegree = a + b := by
        rw [Polynomial.natDegree_comp, hB.1, hL_deg, mul_one]
      have hQ_ev0 : Q.eval x₀ = 0 := by
        rw [Polynomial.eval_comp]
        have : L.eval x₀ = 0 := by simp [L]
        rw [this, hB.2.1]
      have hQ_ev2 : Q.eval x₂ = 0 := by
        rw [Polynomial.eval_comp]
        have : L.eval x₂ = 1 := by simp [L, inv_mul_cancel₀ hdiff_pos.ne']
        rw [this, hB.2.2.1]
      have hQ_ev1 : Q.eval x₁ = 1 := by
        rw [Polynomial.eval_comp]
        have : L.eval x₁ = t₁ := by
          simp [L, t₁, div_eq_inv_mul]
        rw [this, ← ht₁_eq, hB.2.2.2.1]
      have hQ_dvd : Q.derivative ∣ Q * (Q - 1) := by
        rw [Polynomial.derivative_comp]
        have hL_deriv : L.derivative = C ((x₂ - x₀)⁻¹) := by simp [L]
        rw [hL_deriv]
        obtain ⟨W, hW⟩ := hB.2.2.2.2
        have hcompW := congrArg (fun p : ℚ[X] => p.comp L) hW
        simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp] at hcompW
        refine ⟨C (x₂ - x₀) * (W.comp L), ?_⟩
        have hinv : C ((x₂ - x₀)⁻¹) * C (x₂ - x₀) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hdiff_pos.ne', map_one]
        calc
          B.comp L * (B.comp L - 1) = (B.derivative.comp L) * (W.comp L) := hcompW
          _ = (B.derivative.comp L) * (C ((x₂ - x₀)⁻¹) * C (x₂ - x₀)) * (W.comp L) := by
                rw [hinv, mul_one]
          _ = C (x₂ - x₀)⁻¹ * B.derivative.comp L * (C (x₂ - x₀) * W.comp L) := by ring
      let T' : Finset ℚ := T.image (fun s => Q.eval s)
      have hT'_eq : T' = (T.erase x₂).image (fun s => Q.eval s) := by
        ext y
        simp only [T', Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨s, hs, rfl⟩
          by_cases hs2 : s = x₂
          · subst hs2
            exact ⟨x₀, ⟨hx₀_lt2.ne, hx₀⟩, by rw [hQ_ev0, hQ_ev2]⟩
          · exact ⟨s, ⟨hs2, hs⟩, rfl⟩
        · rintro ⟨s, ⟨_, hs⟩, rfl⟩
          exact ⟨s, hs, rfl⟩
      have hT'_lt : T'.card < n := by
        rw [hT'_eq]
        have hle := Finset.card_image_le (s := T.erase x₂) (f := fun s => Q.eval s)
        have herase : (T.erase x₂).card = n - 1 := by
          rw [Finset.card_erase_of_mem hx₂, hT_card]
        omega
      obtain ⟨R, hR_deg, hR_ev, hR_dvd⟩ := ih T'.card hT'_lt T' rfl
      have h0_in : (0 : ℚ) ∈ T' := Finset.mem_image.mpr ⟨x₀, hx₀, hQ_ev0⟩
      have h1_in : (1 : ℚ) ∈ T' := Finset.mem_image.mpr ⟨x₁, hx₁, hQ_ev1⟩
      refine ⟨R.comp Q, ?_, fun s hs => ?_, ?_⟩
      · rw [Polynomial.natDegree_comp, hQ_deg]
        exact Nat.mul_pos hR_deg (by omega)
      · rw [Polynomial.eval_comp]
        exact hR_ev (Q.eval s) (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
      · exact belyi_comp hR_deg hR_dvd hQ_dvd (hR_ev 0 h0_in) (hR_ev 1 h1_in)

private lemma exists_clear_den (f : ℚ[X]) :
    ∃ (d : ℕ) (g : ℤ[X]), 0 < d ∧ g.map (Int.castRingHom ℚ) = C (d : ℚ) * f := by
  let d : ℕ := ∏ i ∈ f.support, (f.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (f.coeff i).den_pos
  have hmul_int : ∀ i : ℕ, ∃ z : ℤ, (z : ℚ) = (d : ℚ) * f.coeff i := by
    intro i
    by_cases hi : i ∈ f.support
    · have hdvd : (f.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ hi
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(q : ℤ) * (f.coeff i).num, ?_⟩
      have hqQ : (d : ℚ) = (f.coeff i).den * (q : ℚ) := by exact_mod_cast hq
      rw [hqQ, Int.cast_mul, Int.cast_natCast]
      have hden_ne : ((f.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff i).den_pos.ne'
      have hrat := (f.coeff i).num_div_den
      calc
        (q : ℚ) * (f.coeff i).num = ((f.coeff i).den : ℚ) * (q : ℚ) * ((f.coeff i).num / (f.coeff i).den) := by
          field_simp [hden_ne]
        _ = (f.coeff i).den * (q : ℚ) * f.coeff i := by rw [hrat]
    · have hc0 : f.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      exact ⟨0, by simp [hc0]⟩
  let g : ℤ[X] := ∑ i ∈ f.support, Polynomial.monomial i (hmul_int i).choose
  refine ⟨d, g, hd_pos, ?_⟩
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  dsimp only [g]
  rw [Polynomial.finsetSum_coeff]
  by_cases hi : i ∈ f.support
  · rw [Finset.sum_eq_single i]
    · rw [Polynomial.coeff_monomial_same]
      exact (hmul_int i).choose_spec
    · intro j _ hji
      simp [Polynomial.coeff_monomial, hji]
    · intro hnot; exact absurd hi hnot
  · have hsum0 : ∑ j ∈ f.support, (Polynomial.monomial j (hmul_int j).choose).coeff i = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [Polynomial.coeff_monomial, hne]
    rw [hsum0, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]

end OMA.E935III_Inline.Belyi

theorem OMA.E935III_Inline.belyi_cover : OMA.E935III_Inline.R3.H2 := by
  intro A
  open Polynomial Finset in
  let S : Finset ℚ := A.image (fun a : ℤ => (a : ℚ))
  obtain ⟨P₁, hP₁_deg, hP₁_ev, hP₁_dvd⟩ := OMA.E935III_Inline.Belyi.belyi_exists S
  let g : ℚ[X] := (2 * X - 1) ^ 2
  have h2X1 : (2 * X - 1 : ℚ[X]) = C (2 : ℚ) * X + C (-1 : ℚ) := by
    rw [map_ofNat, map_neg, map_one]; ring
  have hg_deg : g.natDegree = 2 := by
    dsimp only [g]
    rw [Polynomial.natDegree_pow, h2X1, OMA.E935III_Inline.Belyi.natDegree_linear (by norm_num)]
  have hg_lc : g.leadingCoeff = 4 := by
    dsimp only [g]
    rw [Polynomial.leadingCoeff_pow, h2X1, OMA.E935III_Inline.Belyi.leadingCoeff_linear (by norm_num)]
    norm_num
  have hg_ev0 : g.eval 0 = 1 := by simp [g]
  have hg_ev1 : g.eval 1 = 1 := by norm_num [g]
  have hg_dvd : g.derivative ∣ g * (g - 1) := by
    have hgd : g.derivative = C (4 : ℚ) * (2 * X - 1) := by
      dsimp only [g]
      rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X,
        Polynomial.derivative_one, sub_zero]
      simp [map_ofNat]
      ring
    rw [hgd]
    refine ⟨C (1 / 4 : ℚ) * (2 * X - 1) * (g - 1), ?_⟩
    dsimp only [g]
    have h4 : C (4 : ℚ) * C (1 / 4 : ℚ) = 1 := by rw [← map_mul]; norm_num
    calc
      (2 * X - 1) ^ 2 * ((2 * X - 1) ^ 2 - 1)
          = (C (4 : ℚ) * C (1 / 4 : ℚ)) * ((2 * X - 1) ^ 2 * ((2 * X - 1) ^ 2 - 1)) := by
              rw [h4, one_mul]
      _ = C 4 * (2 * X - 1) * (C (1 / 4) * (2 * X - 1) * ((2 * X - 1) ^ 2 - 1)) := by ring
  let P₀ : ℚ[X] := g.comp P₁
  have hP₁_ne : P₁ ≠ 0 := fun h0 => by simp [h0] at hP₁_deg
  have hP₀_deg : P₀.natDegree = 2 * P₁.natDegree := by
    dsimp only [P₀]
    rw [Polynomial.natDegree_comp, hg_deg]
  have hP₀_deg_pos : 0 < P₀.natDegree := by omega
  have hP₀_lc_pos : 0 < P₀.leadingCoeff := by
    dsimp only [P₀]
    rw [Polynomial.leadingCoeff_comp (by omega : P₁.natDegree ≠ 0), hg_lc, hg_deg]
    have hne : P₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₁_ne
    positivity
  have hP₀_ev : ∀ a ∈ A, P₀.eval (a : ℚ) = 0 ∨ P₀.eval (a : ℚ) = 1 := by
    intro a ha
    dsimp only [P₀]
    rw [Polynomial.eval_comp]
    rcases hP₁_ev (a : ℚ) (Finset.mem_image.mpr ⟨a, ha, rfl⟩) with h0 | h1
    · right; rw [h0, hg_ev0]
    · right; rw [h1, hg_ev1]
  have hP₀_dvd : P₀.derivative ∣ P₀ * (P₀ - 1) :=
    OMA.E935III_Inline.Belyi.belyi_comp (by omega : 0 < g.natDegree) hg_dvd hP₁_dvd
      (Or.inr hg_ev0) (Or.inr hg_ev1)
  obtain ⟨U₀, hU₀⟩ := hP₀_dvd
  have hP₀_ne : P₀ ≠ 0 := fun h0 => by simp [h0] at hP₀_deg_pos
  have hP₀1_ne : P₀ - 1 ≠ 0 := by
    intro h0
    have : P₀ = 1 := sub_eq_zero.mp h0
    simp [this] at hP₀_deg_pos
  have hP₀_deriv_ne : P₀.derivative ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hU₀
    exact mul_ne_zero hP₀_ne hP₀1_ne hU₀
  have hU₀_ne : U₀ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hU₀
    exact mul_ne_zero hP₀_ne hP₀1_ne hU₀
  have hP₀_deriv_deg : P₀.derivative.natDegree = P₀.natDegree - 1 := by
    have hlc : P₀.derivative.coeff (P₀.natDegree - 1) = (P₀.natDegree : ℚ) * P₀.leadingCoeff := by
      rw [Polynomial.coeff_derivative, show P₀.natDegree - 1 + 1 = P₀.natDegree by omega,
        Polynomial.leadingCoeff]
      have hcast : ((P₀.natDegree - 1 : ℕ) : ℚ) + 1 = (P₀.natDegree : ℚ) := by
        exact_mod_cast (show P₀.natDegree - 1 + 1 = P₀.natDegree by omega)
      rw [hcast, mul_comm]
    have hcoeff_ne : P₀.derivative.coeff (P₀.natDegree - 1) ≠ 0 := by
      rw [hlc]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hP₀_lc_pos.ne'
    have hle : P₀.natDegree - 1 ≤ P₀.derivative.natDegree :=
      Polynomial.le_natDegree_of_ne_zero hcoeff_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : P₀.natDegree ≠ 0)
    omega
  have hU₀_deg : U₀.natDegree = P₀.natDegree + 1 := by
    have h1 := congrArg Polynomial.natDegree hU₀
    rw [Polynomial.natDegree_mul hP₀_ne hP₀1_ne, Polynomial.natDegree_mul hP₀_deriv_ne hU₀_ne,
      hP₀_deriv_deg] at h1
    have hP₀1_deg : (P₀ - 1).natDegree = P₀.natDegree := by
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      simp [hP₀_deg_pos]
    rw [hP₀1_deg] at h1
    omega
  obtain ⟨m, hm_pos, hm_dvd⟩ := OMA.E935III_Inline.Belyi.dvd_pow_of_prime_dvd
    (mul_ne_zero hP₀_ne hP₀1_ne)
    (fun π hπ hπF => OMA.E935III_Inline.Belyi.prime_dvd_quot_of_mul_sub_one hP₀_deg_pos hπ hU₀ hπF)
  obtain ⟨H₀, hH₀⟩ := hm_dvd
  obtain ⟨dP, P, hdP_pos, hP_map⟩ := OMA.E935III_Inline.Belyi.exists_clear_den P₀
  obtain ⟨dU, U₁, hdU_pos, hU₁_map⟩ := OMA.E935III_Inline.Belyi.exists_clear_den U₀
  obtain ⟨dH, H₁, hdH_pos, hH₁_map⟩ := OMA.E935III_Inline.Belyi.exists_clear_den H₀
  let k : ℤ := (dP : ℤ)
  let cScale : ℤ := (dP : ℤ) ^ 2 * (dH : ℤ)
  let U : ℤ[X] := C cScale * U₁
  have hdP_ne : (dP : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdP_pos.ne'
  have hdU_ne : (dU : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdU_pos.ne'
  have hdH_ne : (dH : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdH_pos.ne'
  have hcScale_ne : (cScale : ℚ) ≠ 0 := by
    dsimp only [cScale]; push_cast; positivity
  have hU_map : U.map (Int.castRingHom ℚ) = C ((cScale : ℚ) * (dU : ℚ)) * U₀ := by
    dsimp only [U]
    rw [Polynomial.map_mul, Polynomial.map_C, hU₁_map, ← mul_assoc, ← map_mul]
    simp
  have hP_deg : P.natDegree = P₀.natDegree := by
    have h1 := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective P
    rw [hP_map, Polynomial.natDegree_C_mul hdP_ne] at h1
    exact h1.symm
  have hP_lc : P.leadingCoeff > 0 := by
    have h1 : (P.leadingCoeff : ℚ) = (P.map (Int.castRingHom ℚ)).leadingCoeff := by
      rw [Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℚ) Int.cast_injective]
      rfl
    rw [hP_map, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at h1
    have hpos : (0 : ℚ) < (P.leadingCoeff : ℚ) := by
      rw [h1]
      exact mul_pos (Nat.cast_pos.mpr hdP_pos) hP₀_lc_pos
    exact_mod_cast hpos
  have hU_ne : U ≠ 0 := by
    intro h0
    have hm0 := congrArg (Polynomial.map (Int.castRingHom ℚ)) h0
    rw [Polynomial.map_zero, hU_map] at hm0
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero hcScale_ne hdU_ne)) hU₀_ne hm0
  have hU_deg : U.natDegree = U₀.natDegree := by
    have h1 := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective U
    rw [hU_map, Polynomial.natDegree_C_mul (mul_ne_zero hcScale_ne hdU_ne)] at h1
    exact h1.symm
  have hdvd_Z : P * (P - C k) ∣ U ^ m := by
    let fac : ℤ := (dP : ℤ) ^ (2 * m - 2) * (dH : ℤ) ^ (m - 1) * (dU : ℤ) ^ m
    refine ⟨C fac * H₁, ?_⟩
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_pow, hU_map, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hP_map, hH₁_map]
    simp only [Int.coe_castRingHom]
    rw [mul_pow, ← map_pow, hH₀]
    have hP_sub : C (dP : ℚ) * P₀ - C (k : ℚ) = C (dP : ℚ) * (P₀ - 1) := by
      dsimp only [k]; push_cast; ring
    rw [hP_sub]
    have hpow_eq : ((cScale : ℚ) * (dU : ℚ)) ^ m =
        (dP : ℚ) ^ 2 * (fac : ℚ) * (dH : ℚ) := by
      dsimp only [cScale, fac]
      push_cast
      rw [mul_pow, mul_pow, ← pow_mul]
      have hP_pow : (dP : ℚ) ^ (2 * m) = (dP : ℚ) ^ 2 * (dP : ℚ) ^ (2 * m - 2) := by
        rw [← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]
      have hH_pow : (dH : ℚ) ^ m = (dH : ℚ) ^ (m - 1) * (dH : ℚ) := by
        rw [← pow_succ, show m - 1 + 1 = m by omega]
      rw [hP_pow, hH_pow]
      ring
    have hC_eq : C (((cScale : ℚ) * (dU : ℚ)) ^ m) =
        C (dP : ℚ) * C (dP : ℚ) * C (fac : ℚ) * C (dH : ℚ) := by
      rw [hpow_eq, map_mul, map_mul, map_pow, sq]
    rw [hC_eq]
    ring
  have hroots_Z : ∀ a ∈ A, (X - C a) ∣ U := by
    intro a ha
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have hF0 : (P₀ * (P₀ - 1)).eval (a : ℚ) = 0 := by
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one]
      rcases hP₀_ev a ha with h0 | h1
      · simp [h0]
      · simp [h1]
    have hU₀_pow0 : (U₀.eval (a : ℚ)) ^ m = 0 := by
      have := congrArg (Polynomial.eval (a : ℚ)) hH₀
      simpa [Polynomial.eval_pow, Polynomial.eval_mul, hF0] using this
    have hU₀_0 : U₀.eval (a : ℚ) = 0 := eq_zero_of_pow_eq_zero hU₀_pow0
    have hU_evQ : ((U.eval a : ℤ) : ℚ) = 0 := by
      have h1 : ((U.eval a : ℤ) : ℚ) = (U.map (Int.castRingHom ℚ)).eval (a : ℚ) := by
        rw [Polynomial.eval_map]
        exact (Polynomial.eval₂_hom (Int.castRingHom ℚ) a).symm
      rw [h1, hU_map, Polynomial.eval_mul, Polynomial.eval_C, hU₀_0, mul_zero]
    exact_mod_cast hU_evQ
  refine ⟨P, U, k, m, ?_, hP_lc, ?_, hU_ne, ?_, hdvd_Z, hroots_Z⟩
  · exact Nat.cast_ne_zero.mpr hdP_pos.ne'
  · omega
  · omega



/-!
# Proof of `Erdos935.erdos_935.parts.i.R3.H1.R1.H2`

Given the abc conjecture, let `m = |k| ≥ 1`. For `z > m`, divide `{z, |z - k|, m}` by their
common gcd `d ≤ m` to obtain a pairwise coprime positive triple summing to the largest term.
The radical of the triple divides `m * rad(|z * (z - k)|)`, giving `z ≤ K * rad(|z * (z - k)|)^(1+δ)`
with `K = max K₀ 1 * m * m^(1+δ)`.
-/

private lemma shift_rad_mul_le (x y : ℕ) (hx : 0 < x) :
    (∏ p ∈ (x * y).primeFactors, p) ≤ x * (∏ p ∈ y.primeFactors, p) := by
  by_cases hy : y = 0
  · subst hy; simp; exact hx
  have hsub : (x * y).primeFactors ⊆ x.primeFactors ∪ y.primeFactors := by
    rw [Nat.primeFactors_mul hx.ne' hy]
  calc (∏ p ∈ (x * y).primeFactors, p)
      ≤ ∏ p ∈ x.primeFactors ∪ y.primeFactors, p :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => by
          rcases Finset.mem_union.mp hp with h | h <;> exact (Nat.prime_of_mem_primeFactors h).pos
    _ ≤ (∏ p ∈ x.primeFactors, p) * (∏ p ∈ y.primeFactors, p) := by
        have h1 : ∀ p ∈ x.primeFactors ∩ y.primeFactors, 1 ≤ p := fun p hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
        have := Finset.prod_union_inter (s₁ := x.primeFactors) (s₂ := y.primeFactors) (f := id)
        have hge : 1 ≤ ∏ p ∈ x.primeFactors ∩ y.primeFactors, p :=
          Finset.one_le_prod' fun p hp => h1 p hp
        calc (∏ p ∈ x.primeFactors ∪ y.primeFactors, p)
            ≤ (∏ p ∈ x.primeFactors ∪ y.primeFactors, p) * (∏ p ∈ x.primeFactors ∩ y.primeFactors, p) :=
              Nat.le_mul_of_pos_right _ hge
          _ = (∏ p ∈ x.primeFactors, p) * (∏ p ∈ y.primeFactors, p) := this
    _ ≤ x * (∏ p ∈ y.primeFactors, p) :=
        Nat.mul_le_mul_right _ (Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x))

private lemma shift_rad_dvd_le {u v : ℕ} (hv : 0 < v) (h : u ∣ v) :
    (∏ p ∈ u.primeFactors, p) ≤ ∏ p ∈ v.primeFactors, p :=
  Finset.prod_le_prod_of_subset_of_one_le' (Nat.primeFactors_mono h hv.ne') fun p hp _ =>
    (Nat.prime_of_mem_primeFactors hp).pos

theorem OMA.E935III_Inline.abc_to_shift :
  (∀ (ε : ℝ), 0 < ε → ∃ K : ℝ,
  ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)) → OMA.E935III_Inline.R3.H1 := by
  intro habc k hk δ hδ
  obtain ⟨K0, hK0⟩ := habc δ hδ
  set m : ℕ := k.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hk
  let K : ℝ := max K0 1 * (m : ℝ) * (m : ℝ) ^ (1 + δ)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < max K0 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    positivity
  refine ⟨K, hK_pos, ?_⟩
  intro z hz
  have hz_pos_Z : 0 < z := lt_trans (by exact_mod_cast hm_pos) hz
  set zn : ℕ := z.toNat
  have hzn_eq : (zn : ℤ) = z := Int.toNat_of_nonneg hz_pos_Z.le
  have hzn_gt : m < zn := by
    have : (m : ℤ) < (zn : ℤ) := by rw [hzn_eq]; exact hz
    exact_mod_cast this
  have hzn_pos : 0 < zn := lt_trans hm_pos hzn_gt
  set yn : ℕ := (z - k).natAbs
  have hyn_pos : 0 < yn := by
    apply Int.natAbs_pos.mpr
    have : k ≤ (m : ℤ) := Int.le_natAbs
    omega
  -- Form ordered triple (A, B, C) with A + B = C where C = max zn yn
  have htri : (k > 0 ∧ yn + m = zn) ∨ (k < 0 ∧ zn + m = yn) := by
    by_cases hkp : k > 0
    · left; refine ⟨hkp, ?_⟩
      have hk_eq : (m : ℤ) = k := Int.natAbs_of_nonneg hkp.le
      have hzk : 0 ≤ z - k := by omega
      have hyn_eq : (yn : ℤ) = z - k := Int.natAbs_of_nonneg hzk
      omega
    · right; refine ⟨lt_of_le_of_ne (not_lt.mp hkp) hk, ?_⟩
      have hk_eq : (m : ℤ) = -k := by
        have := Int.ofNat_natAbs_of_nonpos (not_lt.mp hkp); exact this
      have hzk : 0 ≤ z - k := by omega
      have hyn_eq : (yn : ℤ) = z - k := Int.natAbs_of_nonneg hzk
      omega
  have step : ∀ (A B C : ℕ), 0 < A → 0 < B → 0 < C → B = m → A + B = C →
      zn ≤ C → A * B * C ∣ m * (zn * yn) →
      (z : ℝ) ≤ K * ((∏ p ∈ (z * (z - k)).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
    intro A B C hA hB hC hBm hsum hznC hdvd
    set d : ℕ := Nat.gcd A B
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left B hA
    have hdA : d ∣ A := Nat.gcd_dvd_left A B
    have hdB : d ∣ B := Nat.gcd_dvd_right A B
    have hdC : d ∣ C := hsum ▸ dvd_add hdA hdB
    set a := A / d; set b := B / d; set c := C / d
    have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hA hdA) hd_pos
    have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hB hdB) hd_pos
    have hc_pos : 0 < c := Nat.div_pos (Nat.le_of_dvd hC hdC) hd_pos
    have habc_sum : a + b = c := by
      apply Nat.mul_left_cancel hd_pos
      calc d * (a + b) = d * a + d * b := mul_add _ _ _
        _ = A + B := by rw [Nat.mul_div_cancel' hdA, Nat.mul_div_cancel' hdB]
        _ = C := hsum
        _ = d * c := (Nat.mul_div_cancel' hdC).symm
    have hcop_ab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd_pos
    have hcop_ac : Nat.Coprime a c := by rw [← habc_sum, add_comm]; exact Nat.coprime_add_self_right.mpr hcop_ab
    have hcop_bc : Nat.Coprime b c := by rw [← habc_sum]; exact Nat.coprime_add_self_right.mpr hcop_ab.symm
    have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
      intro x hx y hy hxy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hcop_ab
      · exact hcop_ac
      · exact hcop_ab.symm
      · exact (hxy rfl).elim
      · exact hcop_bc
      · exact hcop_ac.symm
      · exact hcop_bc.symm
      · exact (hxy rfl).elim
    have hbd := hK0 a b c ha_pos hb_pos hc_pos hpair habc_sum
    have hprod_dvd : a * b * c ∣ m * (zn * yn) :=
      dvd_trans (mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd hdA) (Nat.div_dvd_of_dvd hdB)) (Nat.div_dvd_of_dvd hdC)) hdvd
    have hprod_pos : 0 < m * (zn * yn) := Nat.mul_pos hm_pos (Nat.mul_pos hzn_pos hyn_pos)
    have hrad_le_nat : (∏ p ∈ (a * b * c).primeFactors, p) ≤ m * (∏ p ∈ (zn * yn).primeFactors, p) :=
      (shift_rad_dvd_le hprod_pos hprod_dvd).trans (shift_rad_mul_le m (zn * yn) hm_pos)
    have hrad_eq : (z * (z - k)).natAbs = zn * yn := by
      rw [Int.natAbs_mul, ← hzn_eq, Int.natAbs_natCast, hzn_eq]
    have hd_le_m : d ≤ m := Nat.le_of_dvd hm_pos (hBm ▸ hdB)
    have hrad_rpow :
        ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ) ≤
          (m : ℝ) ^ (1 + δ) * ((∏ p ∈ (zn * yn).primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
      have h1 : ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ≤ (m : ℝ) * ((∏ p ∈ (zn * yn).primeFactors, p : ℕ) : ℝ) := by
        exact_mod_cast hrad_le_nat
      calc ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ)
          ≤ ((m : ℝ) * ((∏ p ∈ (zn * yn).primeFactors, p : ℕ) : ℝ)) ^ (1 + δ) :=
            Real.rpow_le_rpow (by positivity) h1 (by linarith)
        _ = (m : ℝ) ^ (1 + δ) * ((∏ p ∈ (zn * yn).primeFactors, p : ℕ) : ℝ) ^ (1 + δ) :=
            Real.mul_rpow (by positivity) (by positivity)
    have hC_eq : C = d * c := (Nat.mul_div_cancel' hdC).symm
    have hK0_le : K0 ≤ max K0 1 := le_max_left _ _
    have hz_le_C : (z : ℝ) ≤ (C : ℝ) := by rw [← hzn_eq]; exact_mod_cast hznC
    calc (z : ℝ) ≤ (C : ℝ) := hz_le_C
      _ = (d : ℝ) * (c : ℝ) := by rw [hC_eq]; push_cast; rfl
      _ ≤ (m : ℝ) * (K0 * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + δ)) := by
          apply mul_le_mul (by exact_mod_cast hd_le_m) hbd.le (by positivity) (by positivity)
      _ ≤ (m : ℝ) * (max K0 1 * ((m : ℝ) ^ (1 + δ) * ((∏ p ∈ (zn * yn).primeFactors, p : ℕ) : ℝ) ^ (1 + δ))) := by
          gcongr
      _ = K * ((∏ p ∈ (z * (z - k)).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ) := by
          rw [hrad_eq]; dsimp only [K]; ring
  rcases htri with ⟨_, heq⟩ | ⟨_, heq⟩
  · exact step yn m zn hyn_pos hm_pos hzn_pos rfl heq le_rfl (by
      have : yn * m * zn = m * (zn * yn) := by ring
      rw [this])
  · exact step zn m yn hzn_pos hm_pos hyn_pos rfl heq (by omega) (by
      have : zn * m * yn = m * (zn * yn) := by ring
      rw [this])


theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R3_H2_R1.H2 := by
  intro habc ℓ hℓ ε hε
  have hpart1 := OMA.E935III_Inline.R3.main
    (OMA.E935III_Inline.abc_to_shift habc)
    OMA.E935III_Inline.belyi_cover
    (1 / 2) (by norm_num) ℓ (by omega)
  let N : ℕ := max 1 (⌈(1 / ε) ^ 2⌉₊ + 1)
  filter_upwards [hpart1, Filter.eventually_ge_atTop N] with n hn hge _hnsq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left _ _) hge)
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have hsq : (1 / ε) ^ 2 < (n : ℝ) := by
    have h1 : ⌈(1 / ε) ^ 2⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hge
    have h2 : (1 / ε) ^ 2 ≤ (⌈(1 / ε) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈(1 / ε) ^ 2⌉₊ : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_succ_le h1)
    exact lt_of_le_of_lt h2 h3
  have hsqrt : 1 / ε < Real.sqrt (n : ℝ) := by
    have h1 : Real.sqrt ((1 / ε) ^ 2) < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hdiv_lt : (1 : ℝ) / Real.sqrt (n : ℝ) < ε := by
    have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hmul : 1 < Real.sqrt (n : ℝ) * ε := (div_lt_iff₀ hε).mp hsqrt
    exact (div_lt_iff₀ hs_pos).mpr (by linarith)
  have hexp_le : (n : ℝ) ^ (2 + 1 / 2 : ℝ) ≤ (n : ℝ) ^ (ℓ + 1) / Real.sqrt (n : ℝ) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hn_pos), Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos,
      ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    push_cast
    linarith
  have hratio : ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1) <
      (n : ℝ) ^ (2 + 1 / 2 : ℝ) / (n : ℝ) ^ (ℓ + 1) :=
    div_lt_div_of_pos_right hn (pow_pos hn_pos _)
  refine hratio.trans_le ?_ |>.trans hdiv_lt
  rw [div_le_iff₀ (pow_pos hn_pos _)]
  calc (n : ℝ) ^ (2 + 1 / 2 : ℝ)
      ≤ (n : ℝ) ^ (ℓ + 1) / Real.sqrt (n : ℝ) := hexp_le
    _ = 1 / Real.sqrt (n : ℝ) * (n : ℝ) ^ (ℓ + 1) := by ring
