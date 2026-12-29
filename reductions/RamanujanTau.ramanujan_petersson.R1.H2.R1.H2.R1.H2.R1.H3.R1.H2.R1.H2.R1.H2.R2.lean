import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Reduction RamanujanTau.ramanujan_petersson.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R2 of step RamanujanTau.ramanujan_petersson.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R2

-- Two signed residue estimates for the Laplace bound
--
-- For n = p^(2k), expand the coefficient of E₆² as a sum over pairs d,e
-- of divisors on the two sides of i + (n-i) = n. Compatible i form a
-- progression of period l = lcm(d,e), starting at a in [0,l).
--
-- For l ≤ n the integral of x^5 (n-x)^5 on [0,n] is n^11/2772.
-- Subtract the progression sum from its integral approximation and
-- normalize by p^(11k). Exact discrete summation leaves two evaluations
-- of a fixed polynomial W on the unit square, divided by p^k gcd(d,e)^5.
-- The two arguments use the first hit and the distance from the last
-- hit to n. H1 asks for cancellation in this bounded polynomial sum.
--
-- For l > n the only possible hit is a itself. H2 compares its weighted
-- count with the remaining center after the short periods have been
-- accounted for. The extra σ₅ term is treated in small_sigma.
--
-- Both estimates use L X(k+1) - X(k) - X(k+2), where L = p + 1/p.
-- This removes drift proportional to p^k or p^(-k). The estimates are
-- one-sided and allow any fixed geometric damping 0 < r < 1.
--
-- For the normalized even Hecke sequence the same difference is exactly
-- (L-q) X(k+1), with q = τ(p)^2 / p^11 - 2. A strict maximum argument
-- gives q < L. If q > 2, then X(k) grows at least as fast as (q-1)^k.
-- Taking r = 1/(q-1) contradicts the estimates. The resulting local
-- bound controls every tensor degree by a divisor bound and a p-series.

open Finset Filter
open scoped Topology

def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
  let W := fun (v x : ℝ) =>
      (x^6/6 - x^5/2 + 5*x^4/12 - x^2/12 + 1/252)
      - v * (5*x^7/7 - 5*x^6/2 + 5*x^5/2 - 5*x^3/6 + 5*x/42)
      + v^2 * (5*x^8/4 - 5*x^7 + 35*x^6/6 - 35*x^4/12 + 5*x^2/6 - 1/24)
      - v^3 * (10*x^9/9 - 5*x^8 + 20*x^7/3 - 14*x^5/3 + 20*x^3/9 - x/3)
      + v^4 * (x^10/2 - 5*x^9/2 + 15*x^8/4 - 7*x^6/2 + 5*x^4/2 - 3*x^2/4 + 5/132)
      - v^5 * (x^11/11 - x^10/2 + 5*x^9/6 - x^7 + x^5 - x^3/2 + 5*x/66)
  let X := fun k : ℕ =>
      let n := p^(2*k)
      ∑ d ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n, if Nat.lcm d e ≤ n then
        if h : 0 ≡ n [MOD Nat.gcd d e] then
          let a := (Nat.chineseRemainder' h).val
          let l := Nat.lcm d e
          let b := (n-a) % l
          (W ((l:ℝ)/n) ((a:ℝ)/l) + W ((l:ℝ)/n) ((b:ℝ)/l)) /
            ((p:ℝ)^k * (Nat.gcd d e:ℝ)^5)
        else 0
      else 0
  ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ K : ℕ,
      ∑ k ∈ Finset.range K, r^k * (((p:ℝ) + (p:ℝ)⁻¹) * X (k+1) - X k - X (k+2)) ≤ C

def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
  let D := fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n,
      if Nat.lcm d e ≤ n ∧ Nat.gcd d e ∣ n then
        (n:ℝ)^11 * (Nat.gcd d e:ℝ) / (2772 * ((d:ℝ)*e)^6) else 0
  let B := fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n,
      if n < Nat.lcm d e then
        if h : 0 ≡ n [MOD Nat.gcd d e] then
          let a := (Nat.chineseRemainder' h).val
          ((a/d:ℕ):ℝ)^5 * (((n-a)/e:ℕ):ℝ)^5
        else 0
      else 0
  let Y := fun k : ℕ =>
      let n := p^(2*k)
      (65 * (ArithmeticFunction.sigma 11 n : ℝ) / 174132 - D n - B n) / ((p:ℝ)^11)^k
  ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ K : ℕ,
      ∑ k ∈ Finset.range K, r^k * (((p:ℝ) + (p:ℝ)⁻¹) * Y (k+1) - Y k - Y (k+2)) ≤ C


lemma no_points {n d e : ℕ} (h : ¬ 0 ≡ n [MOD Nat.gcd d e]) :
    (range (n+1)).filter (fun i => d ∣ i ∧ e ∣ n-i) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  rw [mem_filter,mem_range] at hi
  have hd := Nat.modEq_zero_iff_dvd.mpr hi.2.1
  have he := (Nat.modEq_iff_dvd' (show i ≤ n by omega)).mpr hi.2.2
  exact h ((hd.symm.of_dvd (Nat.gcd_dvd_left _ _)).trans
    (he.of_dvd (Nat.gcd_dvd_right _ _)))


set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
/-- A homogeneous discrete antiderivative of the beta weight, written with
its Bernoulli constants. The second identity reflects across the two ends. -/
lemma beta_differences :
  let F := fun (n l x : ℝ) =>
      n^5 * (x^6/6 - x^5*l/2 + 5*x^4*l^2/12 - x^2*l^4/12 + l^6/252)
      - n^4 * (5*x^7/7 - 5*x^6*l/2 + 5*x^5*l^2/2 - 5*x^3*l^4/6 + 5*x*l^6/42)
      + n^3 * (5*x^8/4 - 5*x^7*l + 35*x^6*l^2/6 - 35*x^4*l^4/12 + 5*x^2*l^6/6 - l^8/24)
      - n^2 * (10*x^9/9 - 5*x^8*l + 20*x^7*l^2/3 - 14*x^5*l^4/3 + 20*x^3*l^6/9 - x*l^8/3)
      + n * (x^10/2 - 5*x^9*l/2 + 15*x^8*l^2/4 - 7*x^6*l^4/2 + 5*x^4*l^6/2 - 3*x^2*l^8/4 + 5*l^10/132)
      - (x^11/11 - x^10*l/2 + 5*x^9*l^2/6 - x^7*l^4 + x^5*l^6 - x^3*l^8/2 + 5*x*l^10/66)
  ∀ n l x : ℝ, F n l (x+l) - F n l x = l*x^5*(n-x)^5 ∧
    F n l (n+l-x) + F n l x = n^11 / 2772 := by
  intro F n l x
  unfold F
  constructor <;> ring

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
lemma beta_rescale :
  let F := fun (n l x : ℝ) =>
      n^5 * (x^6/6 - x^5*l/2 + 5*x^4*l^2/12 - x^2*l^4/12 + l^6/252)
      - n^4 * (5*x^7/7 - 5*x^6*l/2 + 5*x^5*l^2/2 - 5*x^3*l^4/6 + 5*x*l^6/42)
      + n^3 * (5*x^8/4 - 5*x^7*l + 35*x^6*l^2/6 - 35*x^4*l^4/12 + 5*x^2*l^6/6 - l^8/24)
      - n^2 * (10*x^9/9 - 5*x^8*l + 20*x^7*l^2/3 - 14*x^5*l^4/3 + 20*x^3*l^6/9 - x*l^8/3)
      + n * (x^10/2 - 5*x^9*l/2 + 15*x^8*l^2/4 - 7*x^6*l^4/2 + 5*x^4*l^6/2 - 3*x^2*l^8/4 + 5*l^10/132)
      - (x^11/11 - x^10*l/2 + 5*x^9*l^2/6 - x^7*l^4 + x^5*l^6 - x^3*l^8/2 + 5*x*l^10/66)
  let W := fun (v x : ℝ) =>
      (x^6/6 - x^5/2 + 5*x^4/12 - x^2/12 + 1/252)
      - v * (5*x^7/7 - 5*x^6/2 + 5*x^5/2 - 5*x^3/6 + 5*x/42)
      + v^2 * (5*x^8/4 - 5*x^7 + 35*x^6/6 - 35*x^4/12 + 5*x^2/6 - 1/24)
      - v^3 * (10*x^9/9 - 5*x^8 + 20*x^7/3 - 14*x^5/3 + 20*x^3/9 - x/3)
      + v^4 * (x^10/2 - 5*x^9/2 + 15*x^8/4 - 7*x^6/2 + 5*x^4/2 - 3*x^2/4 + 5/132)
      - v^5 * (x^11/11 - x^10/2 + 5*x^9/6 - x^7 + x^5 - x^3/2 + 5*x/66)
  ∀ n l x : ℝ, 0 < n → 0 < l → F n l x = n^5*l^6*W (l/n) (x/l) := by
  intro F W n l x hn hl
  unfold F W
  field_simp


lemma progression {n d e a : ℕ} (hd : 0 < d) (he : 0 < e)
    (hl : Nat.lcm d e ≤ n) (ha : a < Nat.lcm d e)
    (had : a ≡ 0 [MOD d]) (hae : a ≡ n [MOD e]) (f : ℕ → ℝ) :
    ∑ i ∈ (range (n+1)).filter (fun i => d ∣ i ∧ e ∣ n-i), f i =
      ∑ j ∈ range ((n-a) / Nat.lcm d e + 1), f (a + j * Nat.lcm d e) := by
  let l := Nat.lcm d e
  have hlp : 0 < l := Nat.lcm_pos hd he
  have heq (j : ℕ) : j ∈ range ((n-a)/l+1) ↔ a+j*l ≤ n := by
    rw [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hlp]
    dsimp [l]
    omega
  symm
  apply sum_bij (fun j _ => a+j*l)
  · intro j hj
    have h := (heq j).mp hj
    have hm : a+j*l ≡ a [MOD l] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_right]
    rw [mem_filter,mem_range]
    exact ⟨by omega, Nat.modEq_zero_iff_dvd.mp (((hm.of_dvd (Nat.dvd_lcm_left _ _))).trans had),
      (Nat.modEq_iff_dvd' h).mp ((hm.of_dvd (Nat.dvd_lcm_right _ _)).trans hae)⟩
  · intro j hj j' hj' h
    exact Nat.eq_of_mul_eq_mul_right hlp (Nat.add_left_cancel h)
  · intro i hi
    rw [mem_filter,mem_range] at hi
    have hi1 : a ≡ i [MOD d] := had.trans (Nat.modEq_zero_iff_dvd.mpr hi.2.1).symm
    have hi2 : a ≡ i [MOD e] :=
      hae.trans ((Nat.modEq_iff_dvd' (show i ≤ n by omega)).mpr hi.2.2).symm
    have hai : a ≤ i := by
      by_contra! h
      have hdv := Nat.lcm_dvd ((Nat.modEq_iff_dvd' h.le).mp hi1.symm)
        ((Nat.modEq_iff_dvd' h.le).mp hi2.symm)
      have := Nat.le_of_dvd (by omega : 0 < a-i) hdv
      omega
    obtain ⟨j,hj⟩ := Nat.lcm_dvd ((Nat.modEq_iff_dvd' hai).mp hi1) ((Nat.modEq_iff_dvd' hai).mp hi2)
    have h : a+j*l = i := by unfold l; rw [Nat.mul_comm j]; omega
    exact ⟨j,(heq j).mpr (by omega),h⟩
  · intro _ _
    rfl


lemma sum_beta {F : ℝ → ℝ → ℝ → ℝ} {n a l : ℕ}
    (han : a ≤ n) (hF : ∀ n l x : ℝ, F n l (x+l) - F n l x = l*x^5*(n-x)^5 ∧
      F n l (n+l-x) + F n l x = n^11 / 2772) :
    (l:ℝ) * (∑ j ∈ range ((n-a)/l+1),
      ((a+j*l:ℕ):ℝ)^5 * ((n:ℝ)-((a+j*l:ℕ):ℝ))^5) =
      (n:ℝ)^11/2772 - F n l a - F n l ((n-a)%l:ℕ) := by
  let f := fun j : ℕ => F n l ((a+j*l:ℕ):ℝ)
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range ((n-a)/l+1), (f (j+1) - f j) := by
      apply sum_congr rfl
      intro j _
      unfold f
      rw [show a+(j+1)*l = a+j*l+l by rw [add_mul,one_mul,add_assoc],Nat.cast_add (a+j*l) l,
        (hF _ _ _).1]
      ring
    _ = _ := by
      rw [sum_range_sub]
      unfold f
      have hr := Nat.mod_add_div (n-a) l
      have h : a+((n-a)/l+1)*l + (n-a)%l = n+l := by
        rw [add_mul,one_mul,Nat.mul_comm ((n-a)/l)]
        omega
      have h' : ((a+((n-a)/l+1)*l:ℕ):ℝ) + (((n-a)%l:ℕ):ℝ) = (n:ℝ) + l := by exact_mod_cast h
      rw [eq_sub_of_add_eq h',zero_mul,add_zero]
      linarith only [(hF (n:ℝ) l ((n-a)%l:ℕ)).2]


lemma weighted_points {n d e a : ℕ} (hd : 0 < d) (he : 0 < e)
    (hl : Nat.lcm d e ≤ n) (ha : a < Nat.lcm d e)
    (had : a ≡ 0 [MOD d]) (hae : a ≡ n [MOD e]) :
    let l := Nat.lcm d e
    let S := fun (n d e : ℕ) => (Finset.range (n+1)).filter (fun i => d ∣ i ∧ e ∣ n-i)
    let w := fun (n i d e : ℕ) => ((i/d:ℕ):ℝ)^5 * (((n-i)/e:ℕ):ℝ)^5
    (∑ i ∈ S n d e, w n i d e) * ((d:ℝ)*e)^5 =
      ∑ j ∈ range ((n-a)/l+1), ((a+j*l:ℕ):ℝ)^5 * ((n:ℝ)-((a+j*l:ℕ):ℝ))^5 := by
  intro l S w
  rw [sum_mul,← progression hd he hl ha had hae (fun i => (i:ℝ)^5 * ((n:ℝ)-i)^5)]
  apply sum_congr rfl
  intro i hi
  dsimp [S] at hi
  rw [mem_filter,mem_range] at hi
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  unfold w
  rw [Nat.cast_div_charZero hi.2.1,Nat.cast_div_charZero hi.2.2,Nat.cast_sub (by omega : i ≤ n)]
  field_simp


lemma beta_scaling {A U V t g l : ℝ} (ht : 0 < t) (hg : 0 < g) (hl : 0 < l)
    (h : l * (A * (g*l)^5) =
      (t^2)^11/2772 - (t^2)^5*l^6*U - (t^2)^5*l^6*V) :
    ((t^2)^11*g / (2772*(g*l)^6) - A)/t^11 = (U+V)/(t*g^5) := by
  field_simp
  linarith only [h]


set_option maxHeartbeats 500000 in
lemma progression_error {F : ℝ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hF : ∀ n l x : ℝ, F n l (x+l) - F n l x = l*x^5*(n-x)^5 ∧
      F n l (n+l-x) + F n l x = n^11 / 2772)
    (hW : ∀ n l x : ℝ, 0 < n → 0 < l → F n l x = n^5*l^6*W (l/n) (x/l))
    {p k n d e : ℕ} (hp : p.Prime) (hn : n = p^(2*k)) (hd : 0 < d) (he : 0 < e)
    (hl : Nat.lcm d e ≤ n) (h : 0 ≡ n [MOD Nat.gcd d e]) :
    let a := (Nat.chineseRemainder' h).val
    let l := Nat.lcm d e
    let b := (n-a) % l
    let S := fun (n d e : ℕ) => (Finset.range (n+1)).filter (fun i => d ∣ i ∧ e ∣ n-i)
    let w := fun (n i d e : ℕ) => ((i/d:ℕ):ℝ)^5 * (((n-i)/e:ℕ):ℝ)^5
    ((n:ℝ)^11 * (Nat.gcd d e:ℝ) / (2772 * ((d:ℝ)*e)^6) -
      ∑ i ∈ S n d e, w n i d e) / ((p:ℝ)^11)^k =
      (W ((l:ℝ)/n) ((a:ℝ)/l) + W ((l:ℝ)/n) ((b:ℝ)/l)) /
        ((p:ℝ)^k * (Nat.gcd d e:ℝ)^5) := by
  intro a l b S w
  have ha : a < l := Nat.chineseRemainder'_lt_lcm h hd.ne' he.ne'
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hnl : 0 < l := Nat.lcm_pos hd he
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hnl
  have hn' : 0 < (n:ℝ) := by exact_mod_cast lt_of_lt_of_le hnl hl
  have hg' : 0 < (Nat.gcd d e:ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left e hd
  have ht : (n:ℝ) = ((p:ℝ)^k)^2 := by
    rw [hn,Nat.cast_pow,← pow_mul,mul_comm]
  have hprod : (d:ℝ)*e = (Nat.gcd d e:ℝ)*l := by exact_mod_cast (Nat.gcd_mul_lcm d e).symm
  have hsum := sum_beta (l:=l) (ha.le.trans hl) hF
  have hc := weighted_points hd he hl ha (Nat.chineseRemainder' h).property.1
    (Nat.chineseRemainder' h).property.2
  change (∑ i ∈ S n d e, w n i d e) * ((d:ℝ)*e)^5 = _ at hc
  rw [← hc,hprod,hW _ _ _ hn' hl',hW _ _ _ hn' hl'] at hsum
  have hpot : ((p:ℝ)^11)^k = ((p:ℝ)^k)^11 := by rw [← pow_mul,← pow_mul,mul_comm]
  rw [hprod,hpot]
  generalize hu : W ((l:ℝ)/n) ((a:ℝ)/l) = U
  generalize hv : W ((l:ℝ)/n) ((b:ℝ)/l) = V
  rw [ht]
  apply beta_scaling (pow_pos hp' k) hg' hl'
  rw [← ht,← hu,← hv]
  exact hsum


lemma dense_to_residues {F : ℝ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hF : ∀ n l x : ℝ, F n l (x+l) - F n l x = l*x^5*(n-x)^5 ∧
      F n l (n+l-x) + F n l x = n^11 / 2772)
    (hW : ∀ n l x : ℝ, 0 < n → 0 < l → F n l x = n^5*l^6*W (l/n) (x/l))
    {p : ℕ} (hp : p.Prime) :
  let S := fun (n d e : ℕ) => (Finset.range (n+1)).filter (fun i => d ∣ i ∧ e ∣ n-i)
  let w := fun (n i d e : ℕ) => ((i/d:ℕ):ℝ)^5 * (((n-i)/e:ℕ):ℝ)^5
  let D := fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n,
      if Nat.lcm d e ≤ n ∧ Nat.gcd d e ∣ n then
        (n:ℝ)^11 * (Nat.gcd d e:ℝ) / (2772 * ((d:ℝ)*e)^6) else 0
  let A := fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n,
      if Nat.lcm d e ≤ n then ∑ i ∈ S n d e, w n i d e else 0
  let X := fun k : ℕ =>
      let n := p^(2*k)
      (D n - A n) / ((p:ℝ)^11)^k
  X = fun k : ℕ =>
      let n := p^(2*k)
      ∑ d ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n, if Nat.lcm d e ≤ n then
        if h : 0 ≡ n [MOD Nat.gcd d e] then
          let a := (Nat.chineseRemainder' h).val
          let l := Nat.lcm d e
          let b := (n-a) % l
          (W ((l:ℝ)/n) ((a:ℝ)/l) + W ((l:ℝ)/n) ((b:ℝ)/l)) /
            ((p:ℝ)^k * (Nat.gcd d e:ℝ)^5)
        else 0
      else 0 := by
  intro S w D A X
  funext k
  let n := p^(2*k)
  change (D n - A n) / ((p:ℝ)^11)^k = ∑ d ∈ Icc 1 n, ∑ e ∈ Icc 1 n,
    if Nat.lcm d e ≤ n then
      if h : 0 ≡ n [MOD Nat.gcd d e] then
          let a := (Nat.chineseRemainder' h).val
          let l := Nat.lcm d e
          let b := (n-a) % l
          (W ((l:ℝ)/n) ((a:ℝ)/l) + W ((l:ℝ)/n) ((b:ℝ)/l)) /
            ((p:ℝ)^k * (Nat.gcd d e:ℝ)^5)
        else 0
    else 0
  unfold D A
  rw [← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro d hd
  rw [← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro e he
  by_cases hl : Nat.lcm d e ≤ n
  · rw [if_pos hl, if_pos hl]
    by_cases h : 0 ≡ n [MOD Nat.gcd d e]
    · rw [dif_pos h,if_pos ⟨hl,Nat.modEq_zero_iff_dvd.mp h.symm⟩]
      exact progression_error hF hW hp rfl (mem_Icc.mp hd).1 (mem_Icc.mp he).1 hl h
    · rw [dif_neg h,if_neg (fun hx => h (Nat.modEq_zero_iff_dvd.mpr hx.2).symm)]
      unfold S
      rw [no_points h,sum_empty,sub_zero,zero_div]
  · rw [if_neg hl,if_neg hl,if_neg (fun hx => hl hx.1),sub_zero,zero_div]

section Analytic

lemma coeff_geom_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ i ∈ s, ‖f i‖ ≤ R) (k : ℕ) :
    ‖(∏ i ∈ s, PowerSeries.mk fun r => f i ^ r).coeff k‖ ≤
      ((k:ℝ)+1)^s.card * R^k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [prod_empty,PowerSeries.coeff_one,card_empty,pow_zero,one_mul]
    split
    · subst k
      simp
    · simpa using pow_nonneg hR k
  | @insert i s hi ih =>
    rw [prod_insert hi,PowerSeries.coeff_mul,card_insert_of_notMem hi]
    have h0 := hf i (mem_insert_self _ _)
    have h1 := fun k => ih (fun j hj => hf j (mem_insert_of_mem hj)) k
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ HasAntidiagonal.antidiagonal k, ((k:ℝ)+1)^s.card * R^k := by
        refine sum_le_sum fun v hv => ?_
        have he : v.1 + v.2 = k := by simpa using hv
        rw [PowerSeries.coeff_mk,norm_mul,norm_pow]
        have hv2 : (v.2 : ℝ) ≤ k := by exact_mod_cast (show v.2 ≤ k by omega)
        calc
          _ ≤ R ^ v.1 * (((k:ℝ)+1)^s.card * R^v.2) := by
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h0 _)
              ((h1 v.2).trans (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) (by linarith) _) (pow_nonneg hR _)))
              (norm_nonneg _) (pow_nonneg hR _)
          _ = ((k:ℝ)+1)^s.card * R^k := by rw [mul_left_comm,← pow_add,he]
      _ = _ := by rw [sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,pow_succ]; push_cast; ring


lemma small_prime_cost (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, ((k:ℝ)+1)^d ≤ C * ((2:ℝ)^δ)^k := by
  let r := (2:ℝ)^δ
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hδ
  have hr0 : 0 < r := by linarith
  have hsum := summable_pow_mul_geometric_of_norm_lt_one d (r:=r⁻¹)
    (by rw [Real.norm_of_nonneg (by positivity)]; exact inv_lt_one_of_one_lt₀ hr)
  let S := ∑' j : ℕ, (j:ℝ)^d * r⁻¹ ^ j
  refine ⟨max 1 (S*r),le_max_left _ _, fun k => ?_⟩
  have hle : ((k:ℝ)+1)^d / r^(k+1) ≤ S := by
    have h := hsum.le_tsum (k+1) (fun j _ => by positivity)
    simpa [S,div_eq_mul_inv,inv_pow] using h
  calc
    _ ≤ S * r^(k+1) := (div_le_iff₀ (by positivity)).mp hle
    _ = (S*r)*r^k := by ring
    _ ≤ max 1 (S*r) * r^k := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)


lemma divisor_cost (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n : ℕ, n ≠ 0 →
      (∏ p ∈ n.primeFactors, ((n.factorization p:ℝ)+1)^d) ≤ A * (n:ℝ)^δ := by
  obtain ⟨C,hC,hsmall⟩ := small_prime_cost d hδ
  have hc : 0 ≤ C := by linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((2:ℝ)^d)))
  refine ⟨C^N,one_le_pow₀ hC, fun n hn => ?_⟩
  have he : (∏ p ∈ n.primeFactors, ((p:ℝ)^(n.factorization p))^δ) = (n:ℝ)^δ := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  have h1 : (∏ p ∈ n.primeFactors, if p < N then C else 1) ≤ C^N := by
    rw [← prod_filter,prod_const]
    have hsub : n.primeFactors.filter (· < N) ⊆ range N :=
      fun p hp => mem_range.mpr (mem_filter.mp hp).2
    exact pow_le_pow_right₀ hC (by simpa using card_le_card hsub)
  calc
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < N then C else 1) * (((p:ℝ)^(n.factorization p))^δ) := by
      refine prod_le_prod (fun p _ => by positivity) ?_
      intro p hp
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      let k := n.factorization p
      have ep : ((p:ℝ)^k)^δ = ((p:ℝ)^δ)^k := by
        rw [← Real.rpow_natCast_mul (by positivity),mul_comm, Real.rpow_mul_natCast (by positivity)]
      rw [ep]
      split
      · exact (hsmall k).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (Real.rpow_le_rpow (by norm_num) hp2 hδ.le) _) hc)
      · rename_i hf
        rw [one_mul]
        have ht : (2:ℝ)^d ≤ (p:ℝ)^δ := hN p (le_of_not_gt hf)
        have hk : (k:ℝ)+1 ≤ 2^k := by exact_mod_cast Nat.lt_two_pow_self (n:=k)
        refine (pow_le_pow_left₀ (by positivity) hk d).trans ?_
        rw [← pow_mul,mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by positivity) ht _
    _ ≤ C^N * (n:ℝ)^δ := by
      rw [prod_mul_distrib,he]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)


lemma exp_majorant {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    x^s * Real.exp (-x) ≤ s^s := by
  have hdiv : x / s ≤ Real.exp (x / s) := by linarith [Real.add_one_le_exp (x/s)]
  have h : x ≤ s * Real.exp (x/s) := by
    rw [mul_comm]
    exact (div_le_iff₀ hs).mp hdiv
  rw [Real.exp_neg,← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
  calc
    _ ≤ (s * Real.exp (x/s)) ^ s := Real.rpow_le_rpow hx h hs.le
    _ = _ := by rw [Real.mul_rpow hs.le (Real.exp_pos _).le,← Real.exp_mul,div_mul_cancel₀ _ hs.ne']

lemma laplace {c : ℕ → ℂ} {u δ A : ℝ} (hc : c 0 = 0)
    (hu : 0 ≤ u) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hh : ∀ n : ℕ, n ≠ 0 → ‖c n‖ ≤ A * (n:ℝ)^(u+δ)) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t →
      ‖∑' n : ℕ, c n * Complex.exp (-((n:ℂ)*(t:ℂ)))‖ ≤ C * t^(-(u+1+2*δ)) := by
  let s := u+1+2*δ
  let v := 1+δ
  have hs : 0 < s := by unfold s; positivity
  have hv : 1 < v := by unfold v; linarith
  let g := fun n : ℕ => 1 / (n:ℝ)^v
  have hsum : Summable g := Real.summable_one_div_nat_rpow.mpr hv
  refine ⟨A * s^s * ∑' n, g n, fun t ht => ?_⟩
  let D := A * s^s * t^(-s)
  let f := fun n : ℕ => c n * Complex.exp (-((n:ℂ)*(t:ℂ)))
  have hb : ∀ n, ‖f n‖ ≤ D * g n := by
    intro n
    by_cases hn : n = 0
    · rw [hn]
      simp only [f,hc,zero_mul,norm_zero]
      unfold D g
      positivity
    have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hnt := exp_majorant hs (mul_nonneg hn'.le ht.le)
    have hm : ‖f n‖ * (n:ℝ)^v * t^s ≤ A * s^s := by
      simp only [f,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.mul_re,
        Complex.natCast_re,Complex.natCast_im,Complex.ofReal_re,zero_mul,sub_zero]
      calc
        _ ≤ A * (n:ℝ)^(u+δ) * Real.exp (-((n:ℝ)*t)) * (n:ℝ)^v * t^s := by
          gcongr
          exact hh n hn
        _ = A * (((n:ℝ)*t)^s * Real.exp (-((n:ℝ)*t))) := by
          rw [Real.mul_rpow hn'.le ht.le,
            show (n:ℝ)^s = (n:ℝ)^(u+δ) * (n:ℝ)^v by
              rw [← Real.rpow_add hn']; congr 1; unfold s v; ring]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hnt hA
    unfold D g
    rw [mul_one_div,Real.rpow_neg ht.le,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr ((le_div_iff₀ (by positivity)).mpr hm)
  have hD := hsum.mul_left D
  have hf : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hD
  refine (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum hb hD).trans ?_)
  rw [tsum_mul_left]
  unfold D s
  exact le_of_eq (by ring)


lemma root_norm (t P : ℝ) (h : t^2 ≤ 4*P) :
    let α : ℂ := if 4*P ≤ t^2 then (((t + Real.sqrt (t^2 - 4*P))/2 : ℝ) : ℂ)
                 else ⟨t/2,Real.sqrt (4*P-t^2)/2⟩
    let β : ℂ := if 4*P ≤ t^2 then (((t - Real.sqrt (t^2 - 4*P))/2 : ℝ) : ℂ)
                 else ⟨t/2,-Real.sqrt (4*P-t^2)/2⟩
    ‖α‖^2 = P ∧ ‖β‖^2 = P := by
  dsimp only
  by_cases h' : 4*P ≤ t^2
  · have he := le_antisymm h h'
    have hs : Real.sqrt (t^2-4*P) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    simp only [if_pos h',hs,add_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    constructor <;> nlinarith
  · have hs := Real.sq_sqrt (show 0 ≤ 4*P-t^2 by linarith)
    simp only [if_neg h',← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    constructor <;> nlinarith

lemma tensor_weight {α β : ℂ} {P : ℝ} (hα : ‖α‖^2 = P) (hβ : ‖β‖^2 = P)
    {m i j : ℕ} (hi : i < 2) (hj : j < 2*m) :
    ‖α^i * β^(1-i) * α^j * β^(2*m-1-j)‖ = P^m := by
  have h : ‖β‖ = ‖α‖ := by nlinarith [norm_nonneg α,norm_nonneg β]
  simp only [norm_mul,norm_pow,h,← pow_add]
  rw [show i+(1-i)+j+(2*m-1-j) = 2*m by omega,pow_mul,hα]


lemma tensor_coeff {α β : ℂ} {P : ℝ} (hα : ‖α‖^2 = P) (hβ : ‖β‖^2 = P)
    (m k : ℕ) :
    ‖(∏ i ∈ range 2, ∏ j ∈ range (2*m), PowerSeries.mk fun r =>
      (α^i * β^(1-i) * α^j * β^(2*m-1-j))^r).coeff k‖ ≤
        ((k:ℝ)+1)^(2*(2*m)) * (P^m)^k := by
  let f := fun u : ℕ × ℕ => α^u.1 * β^(1-u.1) * α^u.2 * β^(2*m-1-u.2)
  have hp : 0 ≤ P := hα ▸ sq_nonneg ‖α‖
  have h := coeff_geom_prod (range 2 ×ˢ range (2*m)) f (pow_nonneg hp m)
    (fun u hu => (tensor_weight hα hβ (mem_range.mp (mem_product.mp hu).1)
      (mem_range.mp (mem_product.mp hu).2)).le) k
  rw [prod_product,card_product,card_range,card_range] at h
  exact h


lemma from_prime (h : ∀ p : ℕ, p.Prime →
      ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re ^ 2 ≤
        4 * (p:ℝ)^11) :
  let α : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩
  let β : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩
  let b : ℕ → ℕ → ℂ := fun m n =>
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range (2 * m),
        PowerSeries.mk fun k =>
          (α p ^ i * β p ^ (1 - i) * α p ^ j * β p ^ (2 * m - 1 - j)) ^ k).coeff
        (n.factorization p)
  ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖∑' n : ℕ, b m n * Complex.exp (-((n : ℂ) * (t : ℂ)))‖ ≤
        C * t ^ (-(11 * (m : ℝ) + 1 + ε)) := by
  intro α β b m _ ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨A,hA,hc⟩ := divisor_cost (2*(2*m)) hδ
  have hnorm : ∀ n : ℕ, n ≠ 0 →
      ‖b m n‖ ≤ A * (n:ℝ)^(11*(m:ℝ)+δ) := by
    intro n hn
    have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    unfold b
    rw [if_neg hn,norm_prod]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, ((n.factorization p:ℝ)+1)^(2*(2*m)) *
          (((p:ℝ)^11)^m)^(n.factorization p) := by
        refine prod_le_prod (fun _ _ => norm_nonneg _) ?_
        intro p hpn
        have hr : ‖α p‖ ^ 2 = (p:ℝ)^11 ∧ ‖β p‖ ^ 2 = (p:ℝ)^11 :=
          root_norm _ _ (h p (Nat.mem_primeFactors.mp hpn).1)
        exact tensor_coeff hr.1 hr.2 m _
      _ = (∏ p ∈ n.primeFactors, ((n.factorization p:ℝ)+1)^(2*(2*m))) *
          (((n:ℝ)^11)^m) := by
        rw [prod_mul_distrib]
        congr 1
        have hn' : (∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p)) = n := by
          exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
        calc
          _ = ∏ p ∈ n.primeFactors, (((p:ℝ)^(n.factorization p))^11)^m := by
            apply prod_congr rfl
            intro p _
            simp only [← pow_mul]
            rw [mul_comm (11*m),mul_assoc]
          _ = _ := by rw [prod_pow,prod_pow,hn']
      _ ≤ A * (n:ℝ)^δ * (((n:ℝ)^11)^m) :=
        mul_le_mul_of_nonneg_right (hc n hn) (by positivity)
      _ = _ := by
        rw [Real.rpow_add hp,Real.rpow_mul_natCast hp.le,Real.rpow_ofNat]
        ring
  obtain ⟨C,hC⟩ := laplace (c:=b m) (u:=11*(m:ℝ)) (by simp [b]) (by positivity)
    hδ (show 0 ≤ A by linarith) hnorm
  refine ⟨C,fun t ht _ => ?_⟩
  have hh := hC t ht
  rwa [show 2*δ = ε by unfold δ; ring] at hh

end Analytic
section HeckeBound

open UpperHalfPlane ModularForm ModularGroup MatrixGroups
open scoped ModularForm Real


set_option maxHeartbeats 750000 in
/-- At some maximum the upward branch of the correspondence is strictly smaller. -/
lemma strict_peak {p : ℕ} (hp : p.Prime) (U : ℍ → ℍ) (hu : ∀ z, (U z).im = p * z.im) :
    let F := fun z : ℍ => ‖ModularForm.discriminant z‖ * z.im^6
    ∃ z, (∀ w, F w ≤ F z) ∧ F (U z) < F z := by
  intro F
  let D := CuspForm.discriminant
  let G := petersson 12 D D
  have hG (z : ℍ) : ‖G z‖ = F z ^ 2 := by
    dsimp [G,petersson,F,D]
    rw [norm_mul,norm_mul,Complex.norm_conj,norm_zpow,Complex.norm_real,Real.norm_of_nonneg z.im_pos.le]
    norm_num
    ring
  have hzero : IsZeroAtImInfty G :=
    (CuspFormClass.zero_at_infty CuspForm.discriminant).petersson_isZeroAtImInfty_left 12 _ D
  have hpos (z : ℍ) : 0 < F z :=
    mul_pos (norm_pos_iff.mpr (ModularForm.discriminant_ne_zero z)) (pow_pos z.im_pos _)
  obtain ⟨A,hA⟩ := isZeroAtImInfty_iff.mp hzero (F I ^ 2 / 2)
    (half_pos (pow_pos (hpos I) _))
  let Y := max A I.im
  have hm : I ∈ truncatedFundamentalDomain Y := ⟨I_mem_fd,le_max_right _ _⟩
  have hc : Continuous (fun z => ‖G z‖) := (petersson_continuous 12
    (ModularFormClass.continuous D) (ModularFormClass.continuous D)).norm
  obtain ⟨z,hz,hmax⟩ := (isCompact_truncatedFundamentalDomain Y).exists_isMaxOn
    ⟨I,hm⟩ hc.continuousOn
  have hbase : F I ^ 2 ≤ ‖G z‖ := (hG I).symm.trans_le (hmax hm)
  have hsmall (w : ℍ) (hw : A ≤ w.im) : ‖G w‖ < ‖G z‖ :=
    lt_of_le_of_lt (hA w hw) (lt_of_lt_of_le (half_lt_self (pow_pos (hpos I) 2)) hbase)
  have hmG (w : ℍ) : ‖G w‖ ≤ ‖G z‖ := by
    obtain ⟨g,hg⟩ := exists_smul_mem_fd w
    have he : ‖G (g • w)‖ = ‖G w‖ :=
      SlashInvariantFormClass.norm_petersson_smul (f := D) (f' := D)
        (g := (g : GL (Fin 2) ℝ)) (τ := w) ⟨g,rfl⟩
    rw [← he]
    rcases le_total (g • w).im Y with h|h
    · exact hmax (show g • w ∈ truncatedFundamentalDomain Y from ⟨hg,h⟩)
    · exact (hsmall _ (le_trans (le_max_left _ _) h)).le
  have hmf (w : ℍ) : F w ≤ F z := by
    have h := hmG w
    rw [hG,hG] at h
    nlinarith [hpos z]
  by_contra! hh
  have hiter (n : ℕ) : ∃ w : ℍ, w.im = (p:ℝ)^n * z.im ∧ F z ≤ F w := by
    induction n with
    | zero => exact ⟨z,by simp,le_rfl⟩
    | succ n ih =>
      obtain ⟨w,hw,hw'⟩ := ih
      exact ⟨U w,by rw [hu,hw,pow_succ',mul_assoc],hw'.trans (hh w (fun x => (hmf x).trans hw'))⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (A / z.im) (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  obtain ⟨w,hw,hw'⟩ := hiter n
  have h := hsmall w (by rw [hw]; exact ((div_lt_iff₀ z.im_pos).mp hn).le)
  rw [hG,hG] at h
  exact h.not_ge (pow_le_pow_left₀ (hpos z).le hw' 2)


set_option maxHeartbeats 800000 in
lemma strict_trace {p : ℕ} (hp : p.Prime) (U : ℍ → ℍ) (V : ℕ → ℍ → ℍ)
    (hu : ∀ z, (U z).im = p * z.im) (hv : ∀ j z, (V j z).im = z.im / p)
    (c : ℂ) (he : ∀ z : ℍ, c * ModularForm.discriminant z =
        (p:ℂ)^11 * ModularForm.discriminant (U z) +
        ∑ j ∈ range p, (p:ℂ)⁻¹ * ModularForm.discriminant (V j z)) :
    c.re^2 < (p:ℝ)^12 + 2 * (p:ℝ)^11 + (p:ℝ)^10 := by
  let F := fun z : ℍ => ‖ModularForm.discriminant z‖ * z.im^6
  obtain ⟨z,hmax,hd⟩ := strict_peak hp U hu
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hz : 0 < F z :=
    mul_pos (norm_pos_iff.mpr (ModularForm.discriminant_ne_zero z)) (pow_pos z.im_pos _)
  have hi : ‖(p:ℂ)^11 * ModularForm.discriminant (U z)‖ * z.im^6 < (p:ℝ)^5 * F z := by
    apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left hd (pow_pos hp' 5))
    dsimp only
    rw [norm_mul,norm_pow,Complex.norm_natCast,hu]
    ring
  have hj (j : ℕ) : ‖(p:ℂ)⁻¹ * ModularForm.discriminant (V j z)‖ * z.im^6 ≤ (p:ℝ)^5 * F z := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hmax (V j z)) (pow_pos hp' 5).le)
    apply le_of_eq
    dsimp only
    rw [norm_mul,norm_inv,Complex.norm_natCast,hv]
    field_simp
  have h : ‖c‖ < ((p:ℝ)+1)*(p:ℝ)^5 := by
    apply lt_of_mul_lt_mul_right _ hz.le
    calc
      _ = ‖c * ModularForm.discriminant z‖ * z.im^6 := by unfold F; rw [norm_mul,mul_assoc]
      _ ≤ (‖(p:ℂ)^11 * ModularForm.discriminant (U z)‖ +
          ∑ j ∈ range p, ‖(p:ℂ)⁻¹ * ModularForm.discriminant (V j z)‖) * z.im^6 := by
        rw [he]
        exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
          (add_le_add le_rfl (norm_sum_le _ _))) (pow_pos z.im_pos _).le
      _ < (p:ℝ)^5 * F z + ∑ _j ∈ range p, (p:ℝ)^5 * F z := by
        rw [add_mul,Finset.sum_mul]
        exact add_lt_add_of_lt_of_le hi (sum_le_sum fun j _ => hj j)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring
  have hr := pow_lt_pow_left₀ ((Complex.abs_re_le_norm c).trans_lt h) (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at hr
  exact hr.trans_eq (by ring)

section Hecke

-- Hecke correspondence adapted from @bigdegenenergy, section 4 of
-- reductions/RamanujanTau.ramanujan_petersson.R1.H2.R1.H2.R1.H2.R1.lean
-- The auxiliary constructions are local here.
open Function Complex ModularForm SlashInvariantForm MatrixGroups Filter
open UpperHalfPlane hiding I
open scoped Real Topology ModularForm Manifold ComplexOrder ComplexConjugate

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
lemma hecke_relation :
    let c := fun n : ℕ => (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n
    ∀ p : ℕ, Nat.Prime p →
      (c p).re^2 < (p:ℝ)^12 + 2 * (p:ℝ)^11 + (p:ℝ)^10 ∧
      ∀ m : ℕ, c (p^(m+2)) = c p * c (p^(m+1)) - (p:ℂ)^11 * c (p^m) := by
  let discCoeff := fun n : ℕ => (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n
  let gInf (p : ℕ) (hp : (p : ℝ) ≠ 0) : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1] (by simp [hp])

  let gFin (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, (j : ℝ); 0, (p : ℝ)] (by simp [hp])

  have gInf_det (p : ℕ) (hp : (p : ℝ) ≠ 0) : (gInf p hp).det.val = (p : ℝ) := by
    simp [gInf]

  have gFin_det (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) : (gFin p hp j).det.val = (p : ℝ) := by
    simp [gFin]

  have gInf_one_zero (p : ℕ) (hp : (p : ℝ) ≠ 0) : (gInf p hp) 1 0 = 0 := by
    simp [gInf]

  have gFin_one_zero (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) : (gFin p hp j) 1 0 = 0 := by
    simp [gFin]

  have delta_slash_SL (γ : SL(2, ℤ)) :
      (ModularForm.discriminant ∣[(12 : ℤ)] (γ : GL (Fin 2) ℝ)) = ModularForm.discriminant :=
    CuspForm.discriminant.slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩

  let TpDeltaFun (p : ℕ) (hp : (p : ℝ) ≠ 0) : ℍ → ℂ :=
    (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hp) +
      ∑ j ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j)

  have sl_mat_val (γ : SL(2, ℤ)) :
      ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) := rfl

  let Tpow (p : ℕ) : SL(2, ℤ) := ⟨!![1, (p : ℤ); 0, 1], by simp⟩

  have gInf_mul_T (p : ℕ) (hp : (p : ℝ) ≠ 0) :
      gInf p hp * (ModularGroup.T : GL (Fin 2) ℝ) =
        (Tpow p : GL (Fin 2) ℝ) * gInf p hp := by
    apply Units.ext
    simp only [Units.val_mul, sl_mat_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gInf, Tpow, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]

  have gFin_mul_T_succ (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) :
      gFin p hp j * (ModularGroup.T : GL (Fin 2) ℝ) = gFin p hp (j + 1) := by
    apply Units.ext
    simp only [Units.val_mul, sl_mat_val]
    ext i j'
    fin_cases i <;> fin_cases j' <;>
      simp [gFin, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
    ring

  have gFin_mul_T_wrap (p : ℕ) (hp_pos : 0 < p) (hp : (p : ℝ) ≠ 0) :
      gFin p hp (p - 1) * (ModularGroup.T : GL (Fin 2) ℝ) =
        (ModularGroup.T : GL (Fin 2) ℝ) * gFin p hp 0 := by
    have hp1 : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
      rw [Nat.cast_sub hp_pos, Nat.cast_one]
      ring
    apply Units.ext
    simp only [Units.val_mul, sl_mat_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gFin, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
    linarith

  have TpDeltaFun_T_invariant (p : ℕ) (hp_pos : 0 < p) (hp : (p : ℝ) ≠ 0) :
      (TpDeltaFun p hp ∣[(12 : ℤ)] ModularGroup.T) = TpDeltaFun p hp := by
    unfold TpDeltaFun
    rw [SL_slash, SlashAction.add_slash, SlashAction.sum_slash]
    congr 1
    · rw [← SlashAction.slash_mul, gInf_mul_T p hp, SlashAction.slash_mul, delta_slash_SL]
    · have hterm : ∀ j ∈ Finset.range p,
          (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j) ∣[(12 : ℤ)]
            (ModularGroup.T : GL (Fin 2) ℝ) =
          ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp ((j + 1) % p) := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [← SlashAction.slash_mul]
        by_cases hlt : j + 1 < p
        · rw [Nat.mod_eq_of_lt hlt, gFin_mul_T_succ p hp j]
        · have hjeq : j = p - 1 := by omega
          have hmod : (j + 1) % p = 0 := by
            rw [hjeq, Nat.sub_add_cancel hp_pos, Nat.mod_self]
          rw [hmod, hjeq, gFin_mul_T_wrap p hp_pos hp, SlashAction.slash_mul, delta_slash_SL]
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_bij (fun j _ => (j + 1) % p) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j _
        exact Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        by_cases ha' : a + 1 < p <;> by_cases hb' : b + 1 < p
        · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hab
          omega
        · have hbe : b + 1 = p := by omega
          rw [Nat.mod_eq_of_lt ha', hbe, Nat.mod_self] at hab
          omega
        · have hae : a + 1 = p := by omega
          rw [hae, Nat.mod_self, Nat.mod_eq_of_lt hb'] at hab
          omega
        · omega
      · intro y hy
        rw [Finset.mem_range] at hy
        by_cases hy0 : y = 0
        · refine ⟨p - 1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [Nat.sub_add_cancel hp_pos, Nat.mod_self, hy0]
        · refine ⟨y - 1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hy]

  have gInf_mul_S (p : ℕ) (hp : (p : ℝ) ≠ 0) :
      gInf p hp * (ModularGroup.S : GL (Fin 2) ℝ) =
        (ModularGroup.S : GL (Fin 2) ℝ) * gFin p hp 0 := by
    apply Units.ext
    simp only [Units.val_mul, sl_mat_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gInf, gFin, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]

  have gFin_zero_mul_S (p : ℕ) (hp : (p : ℝ) ≠ 0) :
      gFin p hp 0 * (ModularGroup.S : GL (Fin 2) ℝ) =
        (ModularGroup.S : GL (Fin 2) ℝ) * gInf p hp := by
    apply Units.ext
    simp only [Units.val_mul, sl_mat_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gInf, gFin, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]

  let invNeg (p j : ℕ) : ℕ := ((-(j : ZMod p))⁻¹).val

  have invNeg_mem_Ico {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
      invNeg p j ∈ Finset.Ico 1 p := by
    have : Fact p.Prime := ⟨hp⟩
    rw [Finset.mem_Ico] at hj ⊢
    have hne : (j : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hinv_ne : (-(j : ZMod p))⁻¹ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hne)
    have hval_ne : invNeg p j ≠ 0 := by
      intro h0
      apply hinv_ne
      rw [← ZMod.natCast_zmod_val (-(j : ZMod p))⁻¹]
      change ((invNeg p j : ℕ) : ZMod p) = 0
      rw [h0, Nat.cast_zero]
    exact ⟨by omega, ZMod.val_lt _⟩

  have invNeg_invNeg {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
      invNeg p (invNeg p j) = j := by
    have : Fact p.Prime := ⟨hp⟩
    rw [Finset.mem_Ico] at hj
    dsimp [invNeg]
    rw [ZMod.natCast_zmod_val, inv_neg, inv_inv, neg_neg, ZMod.val_natCast, Nat.mod_eq_of_lt hj.2]

  have dvd_mul_invNeg_add_one {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
      p ∣ j * invNeg p j + 1 := by
    have : Fact p.Prime := ⟨hp⟩
    rw [Finset.mem_Ico] at hj
    have hne : (j : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    dsimp [invNeg]
    rw [ZMod.natCast_zmod_val, inv_neg, mul_neg, mul_inv_cancel₀ hne]
    ring

  have gFin_mul_S_nonzero {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0)
      {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
      ∃ γ : SL(2, ℤ),
        gFin p hpR j * (ModularGroup.S : GL (Fin 2) ℝ) =
          (γ : GL (Fin 2) ℝ) * gFin p hpR (invNeg p j) := by
    obtain ⟨q, hq⟩ := dvd_mul_invNeg_add_one hp hj
    have hdet : (j : ℤ) * (-(invNeg p j : ℤ)) - (-(q : ℤ)) * (p : ℤ) = 1 := by
      have hqZ : (j : ℤ) * (invNeg p j : ℤ) + 1 = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
      linarith
    let γ : SL(2, ℤ) := ⟨!![(j : ℤ), -(q : ℤ); (p : ℤ), -(invNeg p j : ℤ)], by
      simpa [Matrix.det_fin_two] using hdet⟩
    refine ⟨γ, ?_⟩
    have hqR : (j : ℝ) * (invNeg p j : ℝ) + -(q : ℝ) * (p : ℝ) = -1 := by
      have hqR' : (j : ℝ) * (invNeg p j : ℝ) + 1 = (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
      linarith
    apply Units.ext
    simp only [Units.val_mul, sl_mat_val]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [gFin, γ, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    · linarith
    · ring

  have range_eq_insert_Ico {p : ℕ} (hp_pos : 0 < p) :
      Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega

  have TpDeltaFun_S_invariant {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) :
      (TpDeltaFun p hpR ∣[(12 : ℤ)] ModularGroup.S) = TpDeltaFun p hpR := by
    have hp_pos : 0 < p := hp.pos
    have hsplit : TpDeltaFun p hpR =
        ((ModularForm.discriminant ∣[(12 : ℤ)] gInf p hpR) +
          (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR 0)) +
        ∑ j ∈ Finset.Ico 1 p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) := by
      dsimp [TpDeltaFun]
      rw [range_eq_insert_Ico hp_pos, Finset.sum_insert (by simp), add_assoc]
    rw [hsplit, SL_slash, SlashAction.add_slash, SlashAction.add_slash, SlashAction.sum_slash]
    congr 1
    · rw [← SlashAction.slash_mul, ← SlashAction.slash_mul,
        gInf_mul_S p hpR, gFin_zero_mul_S p hpR,
        SlashAction.slash_mul, SlashAction.slash_mul, delta_slash_SL, add_comm]
    · have hterm : ∀ j ∈ Finset.Ico 1 p,
          (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) ∣[(12 : ℤ)]
            (ModularGroup.S : GL (Fin 2) ℝ) =
          ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR (invNeg p j) := by
        intro j hj
        obtain ⟨γ, hγ⟩ := gFin_mul_S_nonzero hp hpR hj
        rw [← SlashAction.slash_mul, hγ, SlashAction.slash_mul, delta_slash_SL]
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_bij (fun j _ => invNeg p j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj
        exact invNeg_mem_Ico hp hj
      · intro a ha b hb hab
        have := congrArg (invNeg p) hab
        rwa [invNeg_invNeg hp ha, invNeg_invNeg hp hb] at this
      · intro y hy
        exact ⟨invNeg p y, invNeg_mem_Ico hp hy, invNeg_invNeg hp hy⟩

  have TpDeltaFun_holo (p : ℕ) (hp : (p : ℝ) ≠ 0) :
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (TpDeltaFun p hp) := by
    dsimp [TpDeltaFun]
    have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hp) :=
      CuspForm.discriminant.holo'.slash 12 (gInf p hp)
    have h2 : ∀ s : Finset ℕ,
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
          (∑ j ∈ s, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sum_empty]
        change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun _ : ℍ => (0 : ℂ))
        exact mdifferentiable_const
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (CuspForm.discriminant.holo'.slash 12 (gFin p hp a)).add ih
    exact h1.add (h2 (Finset.range p))

  have TpDeltaFun_isZeroAtImInfty (p : ℕ) (hp : (p : ℝ) ≠ 0) :
      IsZeroAtImInfty (TpDeltaFun p hp) := by
    dsimp [TpDeltaFun]
    have h1 : IsZeroAtImInfty (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hp) :=
      ModularForm.discriminant_isZeroAtImInfty.slash 12 (gInf_one_zero p hp)
    have h2 : ∀ s : Finset ℕ,
        IsZeroAtImInfty (∑ j ∈ s, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sum_empty]
        exact tendsto_const_nhds
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have ha0 : IsZeroAtImInfty (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp a) :=
          ModularForm.discriminant_isZeroAtImInfty.slash 12 (gFin_one_zero p hp a)
        simpa [IsZeroAtImInfty, ZeroAtFilter] using ha0.add ih
    simpa [IsZeroAtImInfty, ZeroAtFilter] using h1.add (h2 (Finset.range p))

  let TpDelta {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) : CuspForm 𝒮ℒ 12 := {
    toFun := TpDeltaFun p hpR
    slash_action_eq' A hA := by
      obtain ⟨A, rfl⟩ := hA
      exact slash_action_generators_SL2Z (TpDeltaFun_S_invariant hp hpR)
        (TpDeltaFun_T_invariant p hp.pos hpR) A
    holo' := TpDeltaFun_holo p hpR
    zero_at_cusps' hc := by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
      intro γ _
      rw [slash_action_generators_SL2Z (TpDeltaFun_S_invariant hp hpR)
        (TpDeltaFun_T_invariant p hp.pos hpR)]
      exact TpDeltaFun_isZeroAtImInfty p hpR }

  have TpDelta_eq_smul {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) :
      ∃ c : ℂ, TpDelta hp hpR = c • CuspForm.discriminant := by
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
      (CuspForm.discriminantEquiv (TpDelta hp hpR))
    refine ⟨c, ?_⟩
    ext z
    have hz : (CuspForm.discriminantEquiv (TpDelta hp hpR)) z = c := congrFun hc z
    rw [CuspForm.discriminantEquiv_apply, div_eq_iff (ModularForm.discriminant_ne_zero z)] at hz
    simpa [mul_comm] using hz

  have gInf_slash_apply {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (τ : ℍ) :
      (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hpR) τ =
        (p : ℂ) ^ 11 * ModularForm.discriminant (gInf p hpR • τ) := by
    have hdet : 0 < (gInf p hpR).det.val := by
      rw [gInf_det p hpR]; exact Nat.cast_pos.mpr hp_pos
    rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet, ContinuousAlgEquiv.refl_apply,
      gInf_det p hpR, abs_of_pos (Nat.cast_pos.mpr hp_pos)]
    have hdenom : UpperHalfPlane.denom (gInf p hpR) τ = 1 := by
      simp [UpperHalfPlane.denom, gInf]
    rw [hdenom]
    norm_num
    ring

  have gFin_slash_apply {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (j : ℕ) (τ : ℍ) :
      (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ =
        (p : ℂ)⁻¹ * ModularForm.discriminant (gFin p hpR j • τ) := by
    have hdet : 0 < (gFin p hpR j).det.val := by
      rw [gFin_det p hpR j]; exact Nat.cast_pos.mpr hp_pos
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
    rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet, ContinuousAlgEquiv.refl_apply,
      gFin_det p hpR j, abs_of_pos (Nat.cast_pos.mpr hp_pos)]
    have hdenom : UpperHalfPlane.denom (gFin p hpR j) τ = (p : ℂ) := by
      simp [UpperHalfPlane.denom, gFin]
    rw [hdenom]
    have h11 : ((p : ℝ) : ℂ) ^ ((12 : ℤ) - 1) = (p : ℂ) ^ (11 : ℕ) := by norm_num
    have h12 : (p : ℂ) ^ (-(12 : ℤ)) = ((p : ℂ) ^ (12 : ℕ))⁻¹ := by norm_num
    rw [h11, h12]
    field_simp [hpC]

  have qParam_gInf {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (τ : ℍ) :
      Periodic.qParam 1 (↑(gInf p hpR • τ) : ℂ) = Periodic.qParam 1 τ ^ p := by
    have hdet : 0 < (gInf p hpR).det.val := by
      rw [gInf_det p hpR]; exact Nat.cast_pos.mpr hp_pos
    have hcoe : (↑(gInf p hpR • τ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
      rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, gInf]
    rw [Periodic.qParam, Periodic.qParam, hcoe, ← Complex.exp_nat_mul]
    congr 1
    simp
    ring

  have qParam_gFin {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (j : ℕ) (τ : ℍ) :
      Periodic.qParam 1 (↑(gFin p hpR j • τ) : ℂ) =
        Complex.exp (2 * π * Complex.I / (p : ℂ)) ^ j * Periodic.qParam (p : ℝ) τ := by
    have hdet : 0 < (gFin p hpR j).det.val := by
      rw [gFin_det p hpR j]; exact Nat.cast_pos.mpr hp_pos
    have hcoe : (↑(gFin p hpR j • τ) : ℂ) = ((τ : ℂ) + (j : ℂ)) / (p : ℂ) := by
      rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, gFin]
    rw [Periodic.qParam, Periodic.qParam, hcoe, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_one, div_one, Complex.ofReal_natCast]
    ring

  have qParam_pow_p {p : ℕ} (hp_pos : 0 < p) (τ : ℍ) :
      Periodic.qParam (p : ℝ) τ ^ p = Periodic.qParam 1 τ := by
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
    rw [Periodic.qParam, Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    simp only [Complex.ofReal_one, div_one, Complex.ofReal_natCast]
    field_simp [hpC]

  have root_of_unity_sum {p : ℕ} (hp_pos : 0 < p) (n : ℕ) :
      (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, (Complex.exp (2 * π * Complex.I / (p : ℂ)) ^ n) ^ j =
        if p ∣ n then 1 else 0 := by
    set ζ : ℂ := Complex.exp (2 * π * Complex.I / (p : ℂ))
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
    have hζp : (ζ ^ n) ^ p = 1 := by
      dsimp [ζ]
      rw [← pow_mul, ← Complex.exp_nat_mul]
      have hexp : ((n * p : ℕ) : ℂ) * (2 * ↑π * Complex.I / (p : ℂ)) = (n : ℂ) * (2 * ↑π * Complex.I) := by
        push_cast
        field_simp [hpC]
      rw [hexp, Complex.exp_eq_one_iff]
      exact ⟨(n : ℤ), by push_cast; rfl⟩
    by_cases hdvd : p ∣ n
    · rw [if_pos hdvd]
      obtain ⟨k, rfl⟩ := hdvd
      have hζn : ζ ^ (p * k) = 1 := by
        dsimp [ζ]
        rw [← Complex.exp_nat_mul]
        have hexp : ((p * k : ℕ) : ℂ) * (2 * ↑π * Complex.I / (p : ℂ)) = (k : ℂ) * (2 * ↑π * Complex.I) := by
          push_cast
          field_simp [hpC]
        rw [hexp, Complex.exp_eq_one_iff]
        exact ⟨(k : ℤ), by push_cast; rfl⟩
      simp [hζn, hpC]
    · rw [if_neg hdvd]
      have hne : ζ ^ n ≠ 1 := by
        intro h1
        dsimp [ζ] at h1
        rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have h2pi : (2 : ℂ) * ↑π * Complex.I ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hrat : (n : ℂ) / (p : ℂ) = (k : ℂ) := by
          apply mul_right_cancel₀ h2pi
          calc (n : ℂ) / (p : ℂ) * (2 * ↑π * Complex.I)
              = (n : ℂ) * (2 * ↑π * Complex.I / (p : ℂ)) := by ring
            _ = (k : ℂ) * (2 * ↑π * Complex.I) := hk
        have hmulC : (n : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hpC).mp hrat
        have hmulZ : (n : ℤ) = k * (p : ℤ) := by
          have : ((n : ℤ) : ℂ) = ((k * (p : ℤ) : ℤ) : ℂ) := by push_cast; exact hmulC
          exact Int.cast_injective this
        have hdvdZ : (p : ℤ) ∣ (n : ℤ) := ⟨k, by linarith⟩
        exact hdvd (Int.ofNat_dvd.mp hdvdZ)
      rw [geom_sum_eq hne, hζp, sub_self, zero_div, mul_zero]

  have TpDelta_hasSum {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) (τ : ℍ) :
      HasSum
        (fun k : ℕ =>
          ((if p ∣ k then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (k / p)
            else 0) + (qExpansion 1 ModularForm.discriminant).coeff (p * k)) •
            Periodic.qParam 1 τ ^ k)
        (TpDelta hp hpR τ) := by
    set a : ℕ → ℂ := fun n => (qExpansion 1 ModularForm.discriminant).coeff n
    have hΔ : ∀ z : ℍ, HasSum (fun n : ℕ => a n * Periodic.qParam 1 z ^ n)
        (ModularForm.discriminant z) :=
      fun z => ModularForm.hasSum_qExpansion one_pos one_mem_strictPeriods_SL (f := CuspForm.discriminant) z
    have h1 : HasSum
        (fun k : ℕ =>
          (if p ∣ k then (p : ℂ) ^ 11 * a (k / p) else 0) * Periodic.qParam 1 τ ^ k)
        ((ModularForm.discriminant ∣[(12 : ℤ)] gInf p hpR) τ) := by
      have hinf := (hΔ (gInf p hpR • τ)).mul_left ((p : ℂ) ^ 11)
      rw [← gInf_slash_apply hp.pos hpR τ] at hinf
      have hinj : Function.Injective (fun n : ℕ => p * n) :=
        mul_right_injective₀ hp.ne_zero
      rw [← hinj.hasSum_iff]
      · have hcomp : ((fun k : ℕ =>
            (if p ∣ k then (p : ℂ) ^ 11 * a (k / p) else 0) * Periodic.qParam 1 τ ^ k) ∘
            (fun n : ℕ => p * n)) =
            (fun n : ℕ => (p : ℂ) ^ 11 * (a n * Periodic.qParam 1 (↑(gInf p hpR • τ) : ℂ) ^ n)) := by
          funext n
          simp only [Function.comp_apply, if_pos (dvd_mul_right p n), Nat.mul_div_right n hp.pos,
            qParam_gInf hp.pos hpR τ, pow_mul]
          ring
        rw [hcomp]
        exact hinf
      · intro x hx
        have hndvd : ¬ p ∣ x := by
          intro ⟨k, hk⟩
          exact hx ⟨k, hk.symm⟩
        simp [hndvd]
    have h2 : HasSum
        (fun k : ℕ => a (p * k) * Periodic.qParam 1 τ ^ k)
        (∑ j ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ) := by
      have hfin : ∀ j ∈ Finset.range p,
          HasSum
            (fun n : ℕ =>
              ((p : ℂ)⁻¹ * (Complex.exp (2 * π * Complex.I / (p : ℂ)) ^ n) ^ j) *
                (a n * Periodic.qParam (p : ℝ) τ ^ n))
            ((ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ) := by
        intro j _
        have hj := (hΔ (gFin p hpR j • τ)).mul_left ((p : ℂ)⁻¹)
        rw [← gFin_slash_apply hp.pos hpR j τ] at hj
        have heq :
            (fun n : ℕ =>
              ((p : ℂ)⁻¹ * (Complex.exp (2 * π * Complex.I / (p : ℂ)) ^ n) ^ j) *
                (a n * Periodic.qParam (p : ℝ) τ ^ n)) =
            (fun n : ℕ => (p : ℂ)⁻¹ * (a n * Periodic.qParam 1 (↑(gFin p hpR j • τ) : ℂ) ^ n)) := by
          funext n
          rw [qParam_gFin hp.pos hpR j τ, mul_pow, ← pow_mul, ← pow_mul, mul_comm n j]
          ring
        rw [heq]
        exact hj
      have hsum := hasSum_sum hfin
      have hsum' : HasSum
          (fun n : ℕ => (if p ∣ n then a n * Periodic.qParam (p : ℝ) τ ^ n else 0))
          (∑ j ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ) := by
        convert hsum using 1
        ext n
        rw [← Finset.sum_mul, ← Finset.mul_sum, root_of_unity_sum hp.pos n]
        split_ifs <;> simp
      have hinj : Function.Injective (fun k : ℕ => p * k) :=
        mul_right_injective₀ hp.ne_zero
      rw [← hinj.hasSum_iff] at hsum'
      · have hcomp : ((fun n : ℕ => if p ∣ n then a n * Periodic.qParam (p : ℝ) τ ^ n else 0) ∘
            (fun k : ℕ => p * k)) =
            (fun k : ℕ => a (p * k) * Periodic.qParam 1 τ ^ k) := by
          funext k
          simp only [Function.comp_apply, if_pos (dvd_mul_right p k), pow_mul, qParam_pow_p hp.pos τ]
        rw [← hcomp]
        exact hsum'
      · intro x hx
        have hndvd : ¬ p ∣ x := by
          intro ⟨k, hk⟩
          exact hx ⟨k, hk.symm⟩
        simp [hndvd]
    have hadd := h1.add h2
    convert hadd using 1
    · funext k
      dsimp [a]
      simp only [add_mul]
    · change (TpDeltaFun p hpR) τ = _
      simp [TpDeltaFun]

  intro _coeff p hp
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨c, hc⟩ := TpDelta_eq_smul hp hpR
  have hcoeff : ∀ k : ℕ,
      (if p ∣ k then (p : ℂ) ^ 11 * discCoeff (k / p) else 0) + discCoeff (p * k) =
      c * discCoeff k := by
    intro k
    have h1 := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (f := TpDelta hp hpR) (TpDelta_hasSum hp hpR) k
    rw [hc, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL] at h1
    simpa [discCoeff, PowerSeries.coeff_smul, smul_eq_mul, CuspForm.coe_discriminant] using h1
  have hc_eq : c = discCoeff p := by
    have h1 := hcoeff 1
    have hndvd : ¬ p ∣ 1 := fun h => hp.not_dvd_one h
    rw [if_neg hndvd, zero_add, mul_one] at h1
    have h1' : discCoeff 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one
    rw [h1', mul_one] at h1
    exact h1.symm
  constructor
  · change (discCoeff p).re^2 < _
    rw [← hc_eq]
    apply strict_trace hp (fun z => gInf p hpR • z) (fun j z => gFin p hpR j • z)
    · intro z
      have hdet : 0 < (gInf p hpR).det.val := by
        rw [gInf_det p hpR]; exact Nat.cast_pos.mpr hp.pos
      have hcoe : (↑(gInf p hpR • z) : ℂ) = (p : ℂ) * (z : ℂ) := by
        rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
        simp [UpperHalfPlane.num, UpperHalfPlane.denom, gInf]
      simpa using congrArg Complex.im hcoe
    · intro j z
      have hdet : 0 < (gFin p hpR j).det.val := by
        rw [gFin_det p hpR j]; exact Nat.cast_pos.mpr hp.pos
      have hcoe : (↑(gFin p hpR j • z) : ℂ) = ((z : ℂ) + (j : ℂ)) / (p : ℂ) := by
        rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
        simp [UpperHalfPlane.num, UpperHalfPlane.denom, gFin]
      rw [show (p:ℂ) = ((p:ℝ):ℂ) by simp, ← Complex.ofReal_natCast j] at hcoe
      simpa only [Complex.div_ofReal_im,Complex.add_im,Complex.ofReal_im,add_zero] using!
        congrArg Complex.im hcoe
    · intro z
      have htz : TpDeltaFun p hpR z = c * ModularForm.discriminant z := by
        change (TpDelta hp hpR) z = _
        rw [hc,FunLike.coe_smul,CuspForm.coe_discriminant]
        rfl
      rw [← htz]
      simp [TpDeltaFun,gInf_slash_apply hp.pos hpR,gFin_slash_apply hp.pos hpR]
  · intro m
    have hpow := hcoeff (p ^ (m + 1))
    have hdvd : p ∣ p ^ (m + 1) := dvd_pow_self p (Nat.succ_ne_zero m)
    have hdiv : p ^ (m + 1) / p = p ^ m := by
      rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    have hmul : p * p ^ (m + 1) = p ^ (m + 2) := by
      rw [← pow_succ']
    rw [if_pos hdvd, hdiv, hmul, hc_eq] at hpow
    linear_combination hpow

end Hecke

end HeckeBound
section Reduction

/-- Decimate the prime-power recurrence and normalize by the determinant. -/
lemma decimate {a : ℕ → ℝ} {t P : ℝ} (hP : 0 < P)
    (h0 : a 0 = 1) (h1 : a 1 = t)
    (hr : ∀ n, a (n+2) = t*a (n+1) - P*a n) :
    let z := fun k : ℕ => a (2*k) / P^k
    let q := (t^2 - 2*P) / P
    z 0 = 1 ∧ z 1 = q + 1 ∧ ∀ k, z (k+2) = q*z (k+1) - z k := by
  intro z q
  have hrec (n : ℕ) :
      a (n+4) = (t^2 - 2*P)*a (n+2) - P^2*a n := by
    rw [show n+4 = (n+2)+2 by omega,hr (n+2),hr (n+1),hr n]
    ring
  refine ⟨by simp [z,h0],?_,?_⟩
  · have h2 := hr 0
    norm_num [h0,h1] at h2
    norm_num [z,q,h2]
    field_simp
    ring
  intro k
  dsimp [z,q]
  rw [show 2*(k+2) = 2*k+4 by omega,show 2*(k+1) = 2*k+2 by omega,hrec,pow_add,pow_succ]
  field_simp
  ring


lemma growing_even {z : ℕ → ℝ} {q : ℝ}
    (h0 : z 0 = 1) (h1 : z 1 = q + 1)
    (hr : ∀ k, z (k+2) = q*z (k+1) - z k)
    (hq : 2 < q) (k : ℕ) :
    (q-1)^k ≤ z k ∧ (q-1)*z k ≤ z (k+1) := by
  induction k with
  | zero => rw [h0,h1,pow_zero]; constructor <;> linarith
  | succ k ih =>
    have hq' : 0 < q-1 := by linarith
    refine ⟨?_,?_⟩
    · rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih.1 hq'.le).trans ih.2
    rw [hr k]
    have hpos : 0 < z k := lt_of_lt_of_le (by positivity) ih.1
    nlinarith [ih.2]


/-- Positive combinations preserve a one-sided upper bound on the
damped sums of three consecutive scales. -/
lemma filter_add {x y z : ℕ → ℝ} {L a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : ∀ k, z k = a * x k + b * y k)
    (hx : ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ K : ℕ,
      ∑ k ∈ Finset.range K, r^k * (L * x (k+1) - x k - x (k+2)) ≤ C)
    (hy : ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ K : ℕ,
      ∑ k ∈ Finset.range K, r^k * (L * y (k+1) - y k - y (k+2)) ≤ C) :
    ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ K : ℕ,
      ∑ k ∈ Finset.range K, r^k * (L * z (k+1) - z k - z (k+2)) ≤ C := by
  intro r hr hr'
  obtain ⟨A,hA⟩ := hx r hr hr'
  obtain ⟨B,hB⟩ := hy r hr hr'
  refine ⟨a*A+b*B, fun K => ?_⟩
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (hA K) ha)
    (mul_le_mul_of_nonneg_left (hB K) hb))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro k _
  rw [hz,hz,hz]
  ring

/-- The damping r=1/(q-1) would give a uniformly positive contribution
from every scale if the two characteristic roots were real and unequal. -/
lemma scale_test {z : ℕ → ℝ} {q L : ℝ}
    (h0 : z 0 = 1) (h1 : z 1 = q + 1)
    (hr : ∀ k, z (k+2) = q*z (k+1) - z k) (hL : q < L)
    (hz : ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ K : ℕ,
      ∑ k ∈ Finset.range K, r^k * (L * z (k+1) - z k - z (k+2)) ≤ C) :
    q ≤ 2 := by
  by_contra! hq
  let r := (q-1)⁻¹
  have hp : 1 < q-1 := by linarith
  have hp' : 0 < q-1 := by linarith
  have hr0 : 0 < r := inv_pos.mpr hp'
  obtain ⟨C,hC⟩ := hz r hr0 (inv_lt_one_of_one_lt₀ hp)
  obtain ⟨K,hK⟩ := exists_nat_gt (C / (L-q))
  have hd : 0 < L-q := sub_pos.mpr hL
  apply ((div_lt_iff₀ hd).mp hK).not_ge
  calc
    _ = ∑ _k ∈ range K, (L-q) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ _ := le_trans (sum_le_sum (fun k _ => ?_)) (hC K)
  have h := growing_even h0 h1 hr hq k
  have hs : 1 ≤ r^k * z (k+1) := by
    have hu : (q-1)^k ≤ z (k+1) := by
      have hpos : 0 < z k := lt_of_lt_of_le (by positivity) h.1
      nlinarith [h.1,h.2]
    rw [show r^k = ((q-1)^k)⁻¹ by simp [r],inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
    exact hu
  rw [hr]
  nlinarith only [mul_le_mul_of_nonneg_left hs hd.le]


lemma small_sigma {p : ℕ} (hp : p.Prime) {L : ℝ} (hL : 0 ≤ L) :
    let x := fun k : ℕ => (ArithmeticFunction.sigma 5 (p^(2*k)) : ℝ) / ((p:ℝ)^11)^k
    ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ K : ℕ,
      ∑ k ∈ Finset.range K, r^k * (L * x (k+1) - x k - x (k+2)) ≤ C := by
  intro x r hr hr'
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpos : (0:ℝ) < p := by linarith
  have hbd (k : ℕ) : x k ≤ 2*(k:ℝ)+1 := by
    dsimp [x]
    rw [ArithmeticFunction.sigma_apply_prime_pow hp,div_le_iff₀ (by positivity)]
    push_cast
    calc
      _ ≤ ∑ _j ∈ range (2*k+1), ((p:ℝ)^11)^k := by
        apply sum_le_sum
        intro j hj
        rw [← pow_mul]
        exact pow_le_pow_right₀ hp1 (by rw [mem_range] at hj; omega)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring
  have hnonneg (k : ℕ) : 0 ≤ x k := by dsimp [x]; positivity
  have hs : Summable (fun k : ℕ => r^k * (L*(2*(k:ℝ)+3))) := by
    have hlin := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=r)
      (by rwa [Real.norm_of_nonneg hr.le])
    have hc := summable_geometric_of_lt_one hr.le hr'
    have he : (fun k : ℕ => r^k * (L*(2*(k:ℝ)+3))) =
        fun k : ℕ => (L*2)*((k:ℝ)^1*r^k) + (L*3)*r^k := by
      funext k
      ring
    rw [he]
    exact (hlin.mul_left (L*2)).add (hc.mul_left (L*3))
  refine ⟨_,fun K => le_trans ?_ (hs.sum_le_tsum (range K) (fun _ _ => by positivity))⟩
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (pow_pos hr _).le
  have hb := hbd (k+1)
  push_cast at hb
  linarith [mul_le_mul_of_nonneg_left hb hL,hnonneg k,hnonneg (k+2)]


open UpperHalfPlane ModularForm EisensteinSeries
open scoped ModularForm

lemma e12_coeff {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 (E (k:=12) (by decide))).coeff n =
      (65520 / 691 : ℂ) * (ArithmeticFunction.sigma 11 n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨6, rfl⟩,if_neg hn]
  have hb : bernoulli 12 = -691 / 2730 := by decide +kernel
  norm_num [hb]

lemma e6_coeff {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 E₆).coeff n = (-504 : ℂ) * (ArithmeticFunction.sigma 5 n : ℂ) := by
  change (qExpansion 1 (E (k:=6) (by decide))).coeff n = _
  rw [E_qExpansion_coeff _ ⟨3,rfl⟩,if_neg hn]
  norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]


lemma e6_expand :
    qExpansion 1 E₆ =
      1 - (504 : ℂ) • (PowerSeries.mk fun n => (ArithmeticFunction.sigma 5 n : ℂ)) := by
  apply PowerSeries.ext
  intro n
  rw [map_sub,PowerSeries.coeff_one,PowerSeries.coeff_smul,PowerSeries.coeff_mk,smul_eq_mul]
  by_cases hn : n = 0
  · subst n
    change (qExpansion 1 (E (k:=6) (by decide))).coeff 0 = _
    simp [E_qExpansion_coeff_zero _ ⟨3,rfl⟩]
  rw [if_neg hn,e6_coeff hn]
  ring

lemma e6_square {n : ℕ} (hn : n ≠ 0) :
    ((qExpansion 1 E₆) * (qExpansion 1 E₆)).coeff n =
      -1008 * (ArithmeticFunction.sigma 5 n : ℂ) +
        254016 * ∑ i ∈ range (n+1), (ArithmeticFunction.sigma 5 i : ℂ) *
          (ArithmeticFunction.sigma 5 (n-i) : ℂ) := by
  let S := PowerSeries.mk fun i => (ArithmeticFunction.sigma 5 i : ℂ)
  have hc : (S*S).coeff n =
      ∑ i ∈ range (n+1), (ArithmeticFunction.sigma 5 i : ℂ) *
        (ArithmeticFunction.sigma 5 (n-i) : ℂ) := by
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => S.coeff i * S.coeff j)]
    simp [S]
  rw [e6_expand]
  change ((1 - (504:ℂ) • S) * (1 - (504:ℂ) • S)).coeff n = _
  rw [sub_mul,one_mul,mul_sub,mul_one, smul_mul_assoc,mul_smul_comm,
    map_sub,map_sub,map_sub,PowerSeries.coeff_one,if_neg hn]
  simp only [PowerSeries.coeff_smul,smul_eq_mul,hc,show S.coeff n =
    (ArithmeticFunction.sigma 5 n : ℂ) from PowerSeries.coeff_mk _ _]
  ring


lemma discriminant_formula :
    qExpansion 1 (E (k:=12) (by decide)) - qExpansion 1 E₆ * qExpansion 1 E₆ =
      (762048/691 : ℂ) • qExpansion 1 ModularForm.discriminant := by
  let f₀ : ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range 12 := E (k:=12) (by decide)
  let f₁ : ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range 12 := E₆.mul E₆
  let f := f₀ - f₁
  have hq : qExpansion 1 f = qExpansion 1 (E (k:=12) (by decide)) -
      qExpansion 1 E₆ * qExpansion 1 E₆ := by
    unfold f
    rw [FunLike.coe_sub,ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL]
    unfold f₀ f₁
    rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
  have h0 : (qExpansion 1 f).coeff 0 = 0 := by
    have h6 : (qExpansion 1 E₆).coeff 0 = 1 := E_qExpansion_coeff_zero (k:=6) (by decide) ⟨3,rfl⟩
    rw [hq,map_sub,E_qExpansion_coeff_zero _ ⟨6,rfl⟩,PowerSeries.coeff_mul]
    simp [h6]
  obtain ⟨c,hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (toCuspForm f h0)
  have he : c • qExpansion 1 ModularForm.discriminant =
      qExpansion 1 (E (k:=12) (by decide)) - qExpansion 1 E₆ * qExpansion 1 E₆ := by
    rw [← hq,← CuspForm.coe_discriminant,
      ← ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,← FunLike.coe_smul,hc]
    rfl
  have hc' := congrArg (PowerSeries.coeff 1) he
  rw [PowerSeries.coeff_smul,ModularForm.discriminant_qExpansion_coeff_one,smul_eq_mul,
      mul_one,map_sub,e12_coeff one_ne_zero,e6_square one_ne_zero] at hc'
  norm_num [Finset.sum_range_succ] at hc'
  rw [← he,hc']


lemma convolution_identity {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 ModularForm.discriminant).coeff n =
      (((65 * (ArithmeticFunction.sigma 11 n : ℝ) + 691 * (ArithmeticFunction.sigma 5 n : ℝ) -
      174132 * ∑ i ∈ Finset.range (n+1), (ArithmeticFunction.sigma 5 i : ℝ) *
        (ArithmeticFunction.sigma 5 (n-i) : ℝ)) / 756 : ℝ) : ℂ) := by
  have h := congrArg (PowerSeries.coeff n) discriminant_formula
  rw [map_sub,e12_coeff hn,e6_square hn,PowerSeries.coeff_smul,smul_eq_mul] at h
  push_cast
  linear_combination (-691/762048 : ℂ) * h

lemma trace_identity {n : ℕ} (hn : n ≠ 0) :
    ((qExpansion 1 ModularForm.discriminant).coeff n).re =
      (65 * (ArithmeticFunction.sigma 11 n : ℝ) + 691 * (ArithmeticFunction.sigma 5 n : ℝ) -
      174132 * ∑ i ∈ Finset.range (n+1), (ArithmeticFunction.sigma 5 i : ℝ) *
        (ArithmeticFunction.sigma 5 (n-i) : ℝ)) / 756 := by
  rw [convolution_identity hn,Complex.ofReal_re]


/-- A compatible pair with period greater than n has at most one hit.
For a residue above n the truncated subtraction makes its weight zero. -/
lemma one_residue {n d e : ℕ} (hd : 0 < d) (he : 0 < e) (hl : n < Nat.lcm d e) :
  let S := fun (n d e : ℕ) => (Finset.range (n+1)).filter (fun i => d ∣ i ∧ e ∣ n-i)
  let w := fun (n i d e : ℕ) => ((i/d:ℕ):ℝ)^5 * (((n-i)/e:ℕ):ℝ)^5
  (∑ i ∈ S n d e, w n i d e) =
    if h : 0 ≡ n [MOD Nat.gcd d e] then
      let a := (Nat.chineseRemainder' h).val
      ((a/d:ℕ):ℝ)^5 * (((n-a)/e:ℕ):ℝ)^5
    else 0 := by
  intro S w
  by_cases h : 0 ≡ n [MOD Nat.gcd d e]
  · rw [dif_pos h]
    let a := (Nat.chineseRemainder' h).val
    change _ = w n a d e
    have ha : a < Nat.lcm d e := Nat.chineseRemainder'_lt_lcm h hd.ne' he.ne'
    have had : a ≡ 0 [MOD d] := (Nat.chineseRemainder' h).property.1
    have hae : a ≡ n [MOD e] := (Nat.chineseRemainder' h).property.2
    have hi (i : ℕ) (hi : i ∈ S n d e) : i = a := by
      unfold S at hi
      rw [mem_filter,mem_range] at hi
      have hdi := (Nat.modEq_zero_iff_dvd.mpr hi.2.1).trans had.symm
      have hei := ((Nat.modEq_iff_dvd' (show i ≤ n by omega)).mpr hi.2.2).trans hae.symm
      rcases lt_trichotomy i a with hia|hia|hia
      · have := Nat.le_of_dvd (by omega : 0 < a-i)
          (Nat.lcm_dvd ((Nat.modEq_iff_dvd' hia.le).mp hdi) ((Nat.modEq_iff_dvd' hia.le).mp hei))
        omega
      · exact hia
      · have := Nat.le_of_dvd (by omega : 0 < i-a)
          (Nat.lcm_dvd ((Nat.modEq_iff_dvd' hia.le).mp hdi.symm)
            ((Nat.modEq_iff_dvd' hia.le).mp hei.symm))
        omega
    by_cases han : a ≤ n
    · have heq : S n d e = {a} := by
        ext i
        rw [mem_singleton]
        refine ⟨hi i, ?_⟩
        rintro rfl
        unfold S
        rw [mem_filter,mem_range]
        exact ⟨by omega,Nat.modEq_zero_iff_dvd.mp had,(Nat.modEq_iff_dvd' han).mp hae⟩
      rw [heq,sum_singleton]
    · have heq : S n d e = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hj
        have := hi i hj
        unfold S at hj
        rw [mem_filter,mem_range] at hj
        omega
      rw [heq,sum_empty]
      simp [w,Nat.sub_eq_zero_of_le (le_of_not_ge han)]
  · unfold S
    rw [dif_neg h,no_points h,sum_empty]


lemma sigma_window {i n : ℕ} (hi : i ≤ n) :
    (ArithmeticFunction.sigma 5 i : ℝ) =
      ∑ d ∈ Icc 1 n, if d ∣ i then ((i/d:ℕ):ℝ)^5 else 0 := by
  by_cases hz : i = 0
  · simp [hz]
  rw [ArithmeticFunction.sigma_eq_sum_div]
  push_cast
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  rw [Nat.mem_divisors,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hz),
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h.1).trans hi⟩,h.1⟩,fun h => ⟨h.2,hz⟩⟩


lemma divisor_lattice (n : ℕ) :
    let S := fun (n d e : ℕ) => (Finset.range (n+1)).filter (fun i => d ∣ i ∧ e ∣ n-i)
    let w := fun (n i d e : ℕ) => ((i/d:ℕ):ℝ)^5 * (((n-i)/e:ℕ):ℝ)^5
    (∑ i ∈ Finset.range (n+1), (ArithmeticFunction.sigma 5 i : ℝ) *
        (ArithmeticFunction.sigma 5 (n-i) : ℝ)) =
      ∑ d ∈ Icc 1 n, ∑ e ∈ Icc 1 n, ∑ i ∈ S n d e, w n i d e := by
  intro S w
  simp only [S,sum_filter]
  rw [show (∑ d ∈ Icc 1 n, ∑ e ∈ Icc 1 n, ∑ i ∈ range (n+1),
      if d ∣ i ∧ e ∣ n-i then w n i d e else 0) =
      ∑ i ∈ range (n+1), ∑ d ∈ Icc 1 n, ∑ e ∈ Icc 1 n,
        if d ∣ i ∧ e ∣ n-i then w n i d e else 0 by
    rw [sum_comm (s := range (n+1))]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [sigma_window (show i ≤ n by omega),sigma_window (show n-i ≤ n by omega),sum_mul]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases hd : d ∣ i <;> by_cases he : e ∣ n-i <;> simp [w,hd,he]


lemma lattice_split (n : ℕ) :
  let S := fun (n d e : ℕ) => (Finset.range (n+1)).filter (fun i => d ∣ i ∧ e ∣ n-i)
  let w := fun (n i d e : ℕ) => ((i/d:ℕ):ℝ)^5 * (((n-i)/e:ℕ):ℝ)^5
  let A := fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n,
      if Nat.lcm d e ≤ n then ∑ i ∈ S n d e, w n i d e else 0
  let B := fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n,
      if n < Nat.lcm d e then
        if h : 0 ≡ n [MOD Nat.gcd d e] then
          let a := (Nat.chineseRemainder' h).val
          ((a/d:ℕ):ℝ)^5 * (((n-a)/e:ℕ):ℝ)^5
        else 0
      else 0
  (∑ i ∈ Finset.range (n+1), (ArithmeticFunction.sigma 5 i : ℝ) *
        (ArithmeticFunction.sigma 5 (n-i) : ℝ)) = A n + B n := by
  intro S w A B
  rw [divisor_lattice]
  unfold A B
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  rcases le_or_gt (Nat.lcm d e) n with h|h
  · rw [if_pos h,if_neg (not_lt.mpr h),add_zero]
  · rw [if_neg (not_le.mpr h),if_pos h,zero_add]
    exact one_residue (mem_Icc.mp hd).1 (mem_Icc.mp he).1 h


set_option maxHeartbeats 600000 in
lemma centered_identity {p : ℕ} (hp : p.Prime) :
  let S := fun (n d e : ℕ) => (Finset.range (n+1)).filter (fun i => d ∣ i ∧ e ∣ n-i)
  let w := fun (n i d e : ℕ) => ((i/d:ℕ):ℝ)^5 * (((n-i)/e:ℕ):ℝ)^5
  let D := fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n,
      if Nat.lcm d e ≤ n ∧ Nat.gcd d e ∣ n then
        (n:ℝ)^11 * (Nat.gcd d e:ℝ) / (2772 * ((d:ℝ)*e)^6) else 0
  let A := fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n,
      if Nat.lcm d e ≤ n then ∑ i ∈ S n d e, w n i d e else 0
  let B := fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n,
      if n < Nat.lcm d e then
        if h : 0 ≡ n [MOD Nat.gcd d e] then
          let a := (Nat.chineseRemainder' h).val
          ((a/d:ℕ):ℝ)^5 * (((n-a)/e:ℕ):ℝ)^5
        else 0
      else 0
  let X := fun k : ℕ =>
      let n := p^(2*k)
      (D n - A n) / ((p:ℝ)^11)^k
  let Y := fun k : ℕ =>
      let n := p^(2*k)
      (65 * (ArithmeticFunction.sigma 11 n : ℝ) / 174132 - D n - B n) / ((p:ℝ)^11)^k
  let T := fun k : ℕ => (ArithmeticFunction.sigma 5 (p^(2*k)) : ℝ) / ((p:ℝ)^11)^k
  let z := fun k : ℕ =>
      ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff (p^(2*k))).re / ((p:ℝ)^11)^k
  ∀ k, z k = (174132 / 756) * (X k + Y k) + (691 / 756) * T k := by
  intro S w D A B X Y T z k
  let n := p^(2*k)
  have hn : n ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hc : (∑ i ∈ Finset.range (n+1), (ArithmeticFunction.sigma 5 i : ℝ) *
        (ArithmeticFunction.sigma 5 (n-i) : ℝ)) = A n + B n := lattice_split n
  change ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n).re / ((p:ℝ)^11)^k = _
  rw [trace_identity hn,hc]
  change _ = (174132 / 756) * ((D n - A n) / ((p:ℝ)^11)^k +
    (65 * (ArithmeticFunction.sigma 11 n : ℝ) / 174132 - D n - B n) / ((p:ℝ)^11)^k) +
    (691 / 756) * ((ArithmeticFunction.sigma 5 n : ℝ) / ((p:ℝ)^11)^k)
  ring


lemma real_recurrence {p : ℕ} (hp : p.Prime)
    (hc :
    let c := fun n : ℕ => (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n
    ∀ p : ℕ, Nat.Prime p →
      (c p).re^2 < (p:ℝ)^12 + 2 * (p:ℝ)^11 + (p:ℝ)^10 ∧
      ∀ m : ℕ, c (p^(m+2)) = c p * c (p^(m+1)) - (p:ℂ)^11 * c (p^m)) :
    let a := fun k : ℕ => ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff (p^k)).re
    a 0 = 1 ∧ a 1 = ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re ∧
    ∀ k, a (k+2) = a 1 * a (k+1) - (p:ℝ)^11 * a k := by
  intro a
  refine ⟨by simp [a,ModularForm.discriminant_qExpansion_coeff_one],by simp [a],?_⟩
  intro k
  have h := congrArg Complex.re ((hc p hp).2 k)
  have hi : ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).im = 0 := by
    rw [convolution_identity hp.ne_zero,Complex.ofReal_im]
  have hpC : (p:ℂ)^11 = (((p:ℝ)^11:ℝ):ℂ) := by push_cast; rfl
  simp only [Complex.sub_re,Complex.mul_re,hi,zero_mul,sub_zero,hpC,Complex.ofReal_re,Complex.ofReal_im] at h
  simpa only [a,pow_one] using h


set_option maxHeartbeats 800000 in
lemma trace_from_windows (h₁ : H1) (h₂ : H2)
    (hc :
    let c := fun n : ℕ => (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n
    ∀ p : ℕ, Nat.Prime p →
      (c p).re^2 < (p:ℝ)^12 + 2 * (p:ℝ)^11 + (p:ℝ)^10 ∧
      ∀ m : ℕ, c (p^(m+2)) = c p * c (p^(m+1)) - (p:ℂ)^11 * c (p^m)) :
    ∀ p : ℕ, p.Prime →
      ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re ^ 2 ≤
        4 * (p:ℝ)^11 := by
  intro p hp
  let a := fun k : ℕ => ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff (p^k)).re
  let P := (p:ℝ)^11
  let q := (a 1 ^ 2 - 2*P) / P
  let L := ((p:ℝ) + (p:ℝ)⁻¹)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hP : 0 < P := pow_pos hp' _
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨ha0,ha1,har⟩ := real_recurrence hp hc
  obtain ⟨h0,h1,hr⟩ := decimate (a := a) (t := a 1) hP ha0 rfl har
  have ht : a 1 ^ 2 < (p:ℝ)^12 + 2 * (p:ℝ)^11 + (p:ℝ)^10 := by
    change a 1 = _ at ha1
    rw [ha1]
    exact (hc p hp).1
  have hq : q < L := by
    unfold q
    apply (div_lt_iff₀ hP).mpr
    apply lt_of_lt_of_eq (sub_lt_sub_right ht (2*P))
    unfold L P
    field_simp
    ring
  let S := fun (n d e : ℕ) => (Finset.range (n+1)).filter (fun i => d ∣ i ∧ e ∣ n-i)
  let w := fun (n i d e : ℕ) => ((i/d:ℕ):ℝ)^5 * (((n-i)/e:ℕ):ℝ)^5
  let D := fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n,
      if Nat.lcm d e ≤ n ∧ Nat.gcd d e ∣ n then
        (n:ℝ)^11 * (Nat.gcd d e:ℝ) / (2772 * ((d:ℝ)*e)^6) else 0
  let A := fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n,
      if Nat.lcm d e ≤ n then ∑ i ∈ S n d e, w n i d e else 0
  let B := fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, ∑ e ∈ Finset.Icc 1 n,
      if n < Nat.lcm d e then
        if h : 0 ≡ n [MOD Nat.gcd d e] then
          let a := (Nat.chineseRemainder' h).val
          ((a/d:ℕ):ℝ)^5 * (((n-a)/e:ℕ):ℝ)^5
        else 0
      else 0
  let X := fun k : ℕ =>
      let n := p^(2*k)
      (D n - A n) / ((p:ℝ)^11)^k
  let Y := fun k : ℕ =>
      let n := p^(2*k)
      (65 * (ArithmeticFunction.sigma 11 n : ℝ) / 174132 - D n - B n) / ((p:ℝ)^11)^k
  let T := fun k : ℕ => (ArithmeticFunction.sigma 5 (p^(2*k)) : ℝ) / ((p:ℝ)^11)^k
  let z := fun k : ℕ => a (2*k) / P^k
  have hx : ∀ r : ℝ, 0 < r → r < 1 → ∃ C : ℝ, ∀ K : ℕ,
      ∑ k ∈ Finset.range K, r^k * (L * X (k+1) - X k - X (k+2)) ≤ C := by
    let F := fun (n l x : ℝ) =>
          n^5 * (x^6/6 - x^5*l/2 + 5*x^4*l^2/12 - x^2*l^4/12 + l^6/252)
          - n^4 * (5*x^7/7 - 5*x^6*l/2 + 5*x^5*l^2/2 - 5*x^3*l^4/6 + 5*x*l^6/42)
          + n^3 * (5*x^8/4 - 5*x^7*l + 35*x^6*l^2/6 - 35*x^4*l^4/12 + 5*x^2*l^6/6 - l^8/24)
          - n^2 * (10*x^9/9 - 5*x^8*l + 20*x^7*l^2/3 - 14*x^5*l^4/3 + 20*x^3*l^6/9 - x*l^8/3)
          + n * (x^10/2 - 5*x^9*l/2 + 15*x^8*l^2/4 - 7*x^6*l^4/2 + 5*x^4*l^6/2 - 3*x^2*l^8/4 + 5*l^10/132)
          - (x^11/11 - x^10*l/2 + 5*x^9*l^2/6 - x^7*l^4 + x^5*l^6 - x^3*l^8/2 + 5*x*l^10/66)
    let W := fun (v x : ℝ) =>
          (x^6/6 - x^5/2 + 5*x^4/12 - x^2/12 + 1/252)
          - v * (5*x^7/7 - 5*x^6/2 + 5*x^5/2 - 5*x^3/6 + 5*x/42)
          + v^2 * (5*x^8/4 - 5*x^7 + 35*x^6/6 - 35*x^4/12 + 5*x^2/6 - 1/24)
          - v^3 * (10*x^9/9 - 5*x^8 + 20*x^7/3 - 14*x^5/3 + 20*x^3/9 - x/3)
          + v^4 * (x^10/2 - 5*x^9/2 + 15*x^8/4 - 7*x^6/2 + 5*x^4/2 - 3*x^2/4 + 5/132)
          - v^5 * (x^11/11 - x^10/2 + 5*x^9/6 - x^7 + x^5 - x^3/2 + 5*x/66)
    have heq := dense_to_residues (F:=F) (W:=W) beta_differences beta_rescale hp
    change X = _ at heq
    rw [heq]
    exact h₁ p hp
  have hadd := filter_add (x:=X) (y:=Y) (z:=fun k => X k + Y k) (L:=L)
    (a:=1) (b:=1) (by norm_num) (by norm_num) (fun k => by rw [one_mul,one_mul])
    hx (h₂ p hp)
  have hz := filter_add (x:=fun k => X k + Y k) (y:=T) (z:=z) (L:=L)
    (a:=174132/756) (b:=691/756) (by norm_num) (by norm_num) (centered_identity hp)
    hadd (small_sigma hp hL)
  have hq2 : q ≤ 2 := scale_test (z:=z) h0 h1 hr hq hz
  have h := (div_le_iff₀ hP).mp hq2
  change a 1 ^ 2 - 2*P ≤ 2*P at h
  rw [← ha1]
  change a 1 ^ 2 ≤ 4 * P
  linarith

end Reduction

theorem main : H1 → H2 → OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂
  exact from_prime (trace_from_windows h₁ h₂ hecke_relation)

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R2
