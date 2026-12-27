import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1
-- SPDX-License-Identifier: Apache-2.0
-- Byun and Poznanović, arXiv:2604.14639; the registered Glasby–Paseman unit-weight branch.
-- The exact row comparison uses the monotonic cross multiplication also present
-- in the merged high-power unit reduction (credit @damred).
-- Critical and small-window comparisons use explicit modular certificates
-- whose ordinary arithmetic predicates are proved below by the Lean kernel.

namespace Astra2.GPUnit

/-- An elementary parity-pair inequality. The coupled induction avoids
explicit summation over even terms. -/
theorem even_diff_coupled (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (p : ℕ) :
    let F := (1+t)^p+(1-t)^p
    let G := (1+t)^p-(1-t)^p
    0 ≤ G ∧ G ≤ (p:ℝ)*t*F ∧ 2*(F-2) ≤ ((p:ℝ)-1)*t*G := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    let F := (1+t)^p+(1-t)^p
    let G := (1+t)^p-(1-t)^p
    change 0 ≤ G ∧ G ≤ (p:ℝ)*t*F ∧ 2*(F-2) ≤ ((p:ℝ)-1)*t*G at ih
    have hF : (1+t)^(p+1)+(1-t)^(p+1) = F+t*G := by
      dsimp [F,G]; simp only [pow_succ]; ring
    have hG : (1+t)^(p+1)-(1-t)^(p+1) = G+t*F := by
      dsimp [F,G]; simp only [pow_succ]; ring
    have Fpos : 0 ≤ F := by dsimp [F]; positivity
    have Gpos := ih.1
    change 0 ≤ (1+t)^(p+1)-(1-t)^(p+1) ∧
      (1+t)^(p+1)-(1-t)^(p+1) ≤ (((p+1:ℕ):ℝ))*t*((1+t)^(p+1)+(1-t)^(p+1)) ∧
      2*((1+t)^(p+1)+(1-t)^(p+1)-2) ≤
        ((((p+1:ℕ):ℝ))-1)*t*((1+t)^(p+1)-(1-t)^(p+1))
    rw [hF,hG]
    push_cast
    refine ⟨by positivity, ?_, ?_⟩
    · calc
        G+t*F ≤ ((p:ℝ)+1)*t*F := by linarith [ih.2.1]
        _ ≤ ((p:ℝ)+1)*t*(F+t*G) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_add_of_nonneg_right (by positivity)
    · have h := mul_le_mul_of_nonneg_left ih.2.1 h0
      nlinarith [ih.2.2]

theorem even_diff_pointwise (t : ℝ) (h0 : -1 ≤ t) (h1 : t ≤ 1) (p : ℕ) :
    2*((1+t)^p+(1-t)^p-2) ≤
      ((p:ℝ)-1)*t*((1+t)^p-(1-t)^p) := by
  by_cases hn : 0 ≤ t
  · exact (even_diff_coupled t hn h1 p).2.2
  · have hh := (even_diff_coupled (-t) (by linarith) (by linarith) p).2.2
    change 2*((1+(-t))^p+(1-(-t))^p-2) ≤
      ((p:ℝ)-1)*(-t)*((1+(-t))^p-(1-(-t))^p) at hh
    rw [show 1+(-t)=1-t by ring, show 1-(-t)=1+t by ring] at hh
    linarith [hh]

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

def massWeight (n p i : ℕ) : ℝ := ((n.choose i:ℕ):ℝ)^p
def birthWeight (n p i : ℕ) : ℝ := (((n-i:ℕ):ℝ)^p)*massWeight n p i
def deathWeight (n p i : ℕ) : ℝ := ((i:ℝ)^p)*massWeight n p i

theorem birth_death_balance (n p i : ℕ) :
    birthWeight n p i = deathWeight n p (i+1) := by
  unfold birthWeight deathWeight massWeight
  rw [← mul_pow, ← mul_pow]
  apply congrArg (fun z : ℝ => z^p)
  exact_mod_cast (by
    rw [Nat.mul_comm (n-i), Nat.mul_comm (i+1)]
    exact (Nat.choose_succ_right_eq n i).symm)

theorem stationary_second_moment (n p : ℕ) (hp : 0 < p) :
    (∑ i ∈ range (n+1), (2*(i:ℝ)-n)*(deathWeight n p i-birthWeight n p i)) =
      ∑ i ∈ range (n+1), (deathWeight n p i+birthWeight n p i) := by
  have H :
      (∑ i ∈ range n, (2*(i:ℝ)-n+1)*birthWeight n p i) =
      ∑ i ∈ range n, (2*((i+1:ℕ):ℝ)-n-1)*deathWeight n p (i+1) := by
    apply sum_congr rfl
    intro i hi
    rw [birth_death_balance]
    push_cast
    ring
  have HB :
      (∑ i ∈ range (n+1), (2*(i:ℝ)-n+1)*birthWeight n p i) =
      ∑ i ∈ range n, (2*(i:ℝ)-n+1)*birthWeight n p i := by
    rw [sum_range_succ]
    simp [birthWeight, hp.ne']
  have HA :
      (∑ i ∈ range (n+1), (2*(i:ℝ)-n-1)*deathWeight n p i) =
      ∑ i ∈ range n, (2*((i+1:ℕ):ℝ)-n-1)*deathWeight n p (i+1) := by
    rw [sum_range_succ']
    simp [deathWeight, hp.ne']
  have hzero :
      ∑ i ∈ range (n+1), ((2*(i:ℝ)-n-1)*deathWeight n p i-
                           (2*(i:ℝ)-n+1)*birthWeight n p i) = 0 := by
    rw [sum_sub_distrib, HA, HB, H, sub_self]
  calc
    _ = (∑ i ∈ range (n+1), ((2*(i:ℝ)-n-1)*deathWeight n p i-
                            (2*(i:ℝ)-n+1)*birthWeight n p i)) +
        ∑ i ∈ range (n+1), (deathWeight n p i+birthWeight n p i) := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro i hi
          ring
    _ = _ := by rw [hzero,zero_add]

theorem birth_previous (a p i : ℕ) :
    birthWeight (a+1) p i = ((a+1:ℕ):ℝ)^p * massWeight a p i := by
  unfold birthWeight massWeight
  rw [← mul_pow, ← mul_pow]
  apply congrArg (fun z : ℝ => z^p)
  exact_mod_cast (by
    rw [Nat.mul_comm (a+1-i), Nat.mul_comm (a+1)]
    exact (Nat.choose_mul_succ_eq a i).symm)

theorem death_previous (a p i : ℕ) :
    deathWeight (a+1) p (i+1) = ((a+1:ℕ):ℝ)^p * massWeight a p i := by
  unfold deathWeight massWeight
  rw [← mul_pow, ← mul_pow]
  apply congrArg (fun z : ℝ => z^p)
  exact_mod_cast (by
    rw [Nat.mul_comm (i+1)]
    exact (Nat.add_one_mul_choose_eq a i).symm)

theorem rate_total (a p : ℕ) (hp : 0 < p) :
    (∑ i ∈ range (a+2), (deathWeight (a+1) p i+birthWeight (a+1) p i)) =
    2*((a+1:ℕ):ℝ)^p*(∑ i ∈ range (a+1), massWeight a p i) := by
  rw [sum_add_distrib]
  have HB :
      (∑ i ∈ range (a+2), birthWeight (a+1) p i) =
      ((a+1:ℕ):ℝ)^p*(∑ i ∈ range (a+1),massWeight a p i) := by
    rw [sum_range_succ]
    simp only [birthWeight, Nat.sub_self, Nat.cast_zero, zero_pow hp.ne', zero_mul, add_zero]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    exact birth_previous a p i
  have HA :
      (∑ i ∈ range (a+2), deathWeight (a+1) p i) =
      ((a+1:ℕ):ℝ)^p*(∑ i ∈ range (a+1),massWeight a p i) := by
    rw [sum_range_succ']
    simp only [deathWeight, Nat.cast_zero, zero_pow hp.ne', zero_mul, add_zero]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    exact death_previous a p i
  rw [HA,HB]
  ring

end Astra2.GPUnit

namespace Astra2.GPUnit

theorem scaled_even_diff (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hn : 0 < u+v) (p : ℕ) :
    2*(u+v)*(u^p+v^p-2*((u+v)/2)^p) ≤ ((p:ℝ)-1)*(u-v)*(u^p-v^p) := by
  let n := u+v
  let t := (u-v)/n
  have hn' : 0 < n := hn
  have ht0 : -1 ≤ t := by
    apply (le_div_iff₀ hn').2
    dsimp [n]; linarith
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ hn').2
    dsimp [n]; linarith
  have hU : (n/2)*(1+t)=u := by
    dsimp [t,n]
    field_simp [hn.ne']
    ring
  have hV : (n/2)*(1-t)=v := by
    dsimp [t,n]
    field_simp [hn.ne']
    ring
  have hUp : (n/2)^p*(1+t)^p=u^p := by rw [← mul_pow,hU]
  have hVp : (n/2)^p*(1-t)^p=v^p := by rw [← mul_pow,hV]
  have ht : n*t=u-v := by dsimp [t]; field_simp [hn'.ne']
  have H := mul_le_mul_of_nonneg_left (even_diff_pointwise t ht0 ht1 p)
    (show 0 ≤ n*(n/2)^p by positivity)
  change 2*n*(u^p+v^p-2*(n/2)^p) ≤ ((p:ℝ)-1)*(u-v)*(u^p-v^p)
  calc
    _ = (n*(n/2)^p)*(2*((1+t)^p+(1-t)^p-2)) := by
      rw [← hUp,← hVp]
      ring
    _ ≤ (n*(n/2)^p)*(((p:ℝ)-1)*t*((1+t)^p-(1-t)^p)) := H
    _ = _ := by
      rw [← hUp,← hVp,← ht]
      ring

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem denominator_power_lower (a p : ℕ) (hp : 0 < p) :
    (2:ℝ)^p*(1-((p:ℝ)-1)/(2*((a+1:ℕ):ℝ)))*
      (∑ i ∈ range (a+1), massWeight a p i)
      ≤ ∑ i ∈ range (a+2), massWeight (a+1) p i := by
  let N := a+1
  let R : ℝ := N
  let S := ∑ i ∈ range (N+1), (deathWeight N p i+birthWeight N p i)
  let D0 := ∑ i ∈ range N, massWeight a p i
  let D1 := ∑ i ∈ range (N+1), massWeight N p i
  have hR : 0 < R := by dsimp [R,N]; positivity
  have hpoint (i : ℕ) (hi : i ∈ range (N+1)) :
      2*R*(deathWeight N p i+birthWeight N p i-2*(R/2)^p*massWeight N p i)
      ≤ ((p:ℝ)-1)*((2*(i:ℝ)-R)*(deathWeight N p i-birthWeight N p i)) := by
    let u : ℝ := i
    let v : ℝ := ((N-i:ℕ):ℝ)
    have hile : i ≤ N := by have H := mem_range.mp hi; omega
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hv : 0 ≤ v := by dsimp [v]; positivity
    have huv : u+v=R := by dsimp [u,v,R]; rw [Nat.cast_sub hile]; ring
    have hdiff : u-v=2*u-R := by linarith
    have hn : 0 < u+v := by rw [huv]; exact hR
    have H := scaled_even_diff u v hu hv hn p
    rw [huv,hdiff] at H
    have HW : 0 ≤ massWeight N p i := by dsimp [massWeight]; positivity
    have HH := mul_le_mul_of_nonneg_left H HW
    dsimp [u,v] at HH
    unfold deathWeight birthWeight
    calc
      _ = massWeight N p i * (2*R*((i:ℝ)^p+((N-i:ℕ):ℝ)^p-2*(R/2)^p)) := by ring
      _ ≤ massWeight N p i * (((p:ℝ)-1)*(2*(i:ℝ)-R)*((i:ℝ)^p-((N-i:ℕ):ℝ)^p)) := HH
      _ = _ := by ring
  have Hsum :
      2*R*(S-2*(R/2)^p*D1) ≤ ((p:ℝ)-1)*S := by
    calc
      _ = 2*R*(∑ i ∈ range (N+1), (deathWeight N p i+birthWeight N p i-
                                       2*(R/2)^p*massWeight N p i)) := by
        dsimp [S,D1]
        rw [sum_sub_distrib, ← mul_sum]
      _ = ∑ i ∈ range (N+1), 2*R*(deathWeight N p i+birthWeight N p i-
                                      2*(R/2)^p*massWeight N p i) := by rw [mul_sum]
      _ ≤ ∑ i ∈ range (N+1), ((p:ℝ)-1)*((2*(i:ℝ)-R)*
                               (deathWeight N p i-birthWeight N p i)) :=
        sum_le_sum hpoint
      _ = _ := by
        rw [← mul_sum]
        dsimp [R,S]
        rw [stationary_second_moment N p hp]
  have hS : S=2*R^p*D0 := by dsimp [S,R,D0,N]; exact rate_total a p hp
  let B := (R/2)^p
  have hPow : R^p=(2:ℝ)^p*B := by dsimp [B]; rw [←mul_pow]; congr 1; ring
  rw [hS,hPow] at Hsum
  have Hsum2 : 2*R*(2*(2:ℝ)^p*B*D0-2*B*D1) ≤ ((p:ℝ)-1)*(2*(2:ℝ)^p*B*D0) := by
    calc
      _ = 2*R*(2*((2:ℝ)^p*B)*D0-2*(R/2)^p*D1) := by dsimp [B]; ring
      _ ≤ ((p:ℝ)-1)*(2*((2:ℝ)^p*B)*D0) := Hsum
      _ = _ := by ring
  have hB : 0 < B := by dsimp [B]; positivity
  have hcore :
      2*R*((2:ℝ)^p*D0-D1) ≤ ((p:ℝ)-1)*(2:ℝ)^p*D0 := by
    apply (mul_le_mul_iff_right₀ (show 0<2*B by positivity)).mp
    calc
      _ = 2*R*(2*(2:ℝ)^p*B*D0-2*B*D1) := by ring
      _ ≤ ((p:ℝ)-1)*(2*(2:ℝ)^p*B*D0) := Hsum2
      _ = _ := by ring
  change (2:ℝ)^p*(1-((p:ℝ)-1)/(2*R))*D0 ≤ D1
  apply (mul_le_mul_iff_right₀ (show 0<2*R by positivity)).mp
  have he : 2*R*((2:ℝ)^p*(1-((p:ℝ)-1)/(2*R))*D0) =
      2*R*((2:ℝ)^p*D0)-((p:ℝ)-1)*((2:ℝ)^p*D0) := by
    field_simp [hR.ne'] <;> ring
  rw [he]
  linarith [hcore]

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem growth_distance (A : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (r : ℕ) (h : ∀ i < r, q*A i ≤ A (i+1)) (i : ℕ) (hi : i ≤ r) :
    q^(r-i)*A i ≤ A r := by
  induction r with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp
  | succ r ih =>
    by_cases hEq : i = r+1
    · subst i; simp
    · have hle : i ≤ r := by omega
      have H := ih (fun j hj => h j (by omega)) hle
      calc
        q^(r+1-i)*A i = q*(q^(r-i)*A i) := by
          rw [show r+1-i=(r-i)+1 by omega,pow_succ]
          ring
        _ ≤ q*A r := mul_le_mul_of_nonneg_left H hq
        _ ≤ A (r+1) := h r (by omega)

theorem geom_eighth_le (r : ℕ) :
    (∑ i ∈ range r, (1/8:ℝ)^i) ≤ 8/7 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [sum_range_succ']
    simp only [pow_succ,pow_zero,← sum_mul]
    nlinarith [ih]

theorem weighted_tail_le (A : ℕ → ℝ) (r : ℕ)
    (hA : ∀ i ≤ r, 0 ≤ A i)
    (hGrow : ∀ i < r, 16*A i ≤ A (i+1)) :
    (∑ i ∈ range r, ((r-i:ℕ):ℝ)*A (i+1)) ≤ (8/7:ℝ)*A r := by
  have HAr := hA r le_rfl
  rw [← sum_range_reflect]
  have hpt (j : ℕ) (hj : j ∈ range r) :
      ((r-(r-1-j):ℕ):ℝ)*A (r-1-j+1) ≤ (1/8:ℝ)^j*A r := by
    have hjr : j < r := mem_range.mp hj
    rw [show r-(r-1-j)=j+1 by omega, show r-1-j+1=r-j by omega]
    have H := growth_distance A 16 (by positivity) r hGrow (r-j) (by omega)
    rw [show r-(r-j)=j by omega] at H
    have Hdiv : A (r-j) ≤ (1/16:ℝ)^j*A r := by
      apply (mul_le_mul_iff_right₀ (show 0<(16:ℝ)^j by positivity)).mp
      calc
        _ ≤ A r := H
        _ = _ := by
          rw [← mul_assoc,← mul_pow]
          norm_num
    have Hnat : j+1 ≤ 2^j := Nat.succ_le_iff.mpr Nat.lt_two_pow_self
    have Hj : ((j+1:ℕ):ℝ) ≤ (2:ℝ)^j := by exact_mod_cast Hnat
    calc
      _ ≤ ((j+1:ℕ):ℝ)*((1/16:ℝ)^j*A r) := mul_le_mul_of_nonneg_left Hdiv (by positivity)
      _ ≤ (2:ℝ)^j*((1/16:ℝ)^j*A r) := mul_le_mul_of_nonneg_right Hj (by positivity)
      _ = _ := by rw [←mul_assoc,←mul_pow];norm_num
  calc
    _ ≤ ∑ j ∈ range r, (1/8:ℝ)^j*A r := sum_le_sum hpt
    _ = (∑ j ∈ range r,(1/8:ℝ)^j)*A r := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (geom_eighth_le r) (hA r le_rfl)

end Astra2.GPUnit

namespace Astra2.GPUnit


theorem prefix_local_gap (r p i : ℕ) (hi : i < r) :
    let T : ℝ := (2*(r:ℝ)+1)/(r+1)
    massWeight (3*r+1) p (i+1)-T^p*massWeight (3*r+1) p i ≤
      (3*(p:ℝ)/(2*(r+1)))*((r-i:ℕ):ℝ)*massWeight (3*r+1) p (i+1) := by
  let N : ℝ := (r:ℝ)+1
  let B : ℝ := 3*(r:ℝ)+1-i
  let J : ℝ := (i:ℝ)+1
  let T : ℝ := (2*(r:ℝ)+1)/N
  let z : ℝ := T*J/B
  have hn : 0 < N := by dsimp [N]; positivity
  have hiR : (i:ℝ) < r := by exact_mod_cast hi
  have hB : 0 < B := by dsimp [B]; linarith
  have hJ : 0 < J := by dsimp [J]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hrDiff : 0 ≤ (r:ℝ)-i := by linarith
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hdiff : N*B*(1-z)=(3*(r:ℝ)+2)*((r:ℝ)-i) := by
    dsimp [z,T]
    field_simp [hn.ne',hB.ne']
    dsimp [N,B,J]
    ring
  have hz1 : z ≤ 1 := by
    have H : 0 ≤ N*B*(1-z) := by rw [hdiff]; positivity
    have H0 := nonneg_of_mul_nonneg_right H (show 0<N*B by positivity)
    linarith
  have hlin : 3*(r:ℝ)+2 ≤ (3/2:ℝ)*B := by
    dsimp [B]
    have hi' : (i:ℝ)+1 ≤ r := by exact_mod_cast hi
    linarith
  have hgap : 1-z ≤ 3*((r:ℝ)-i)/(2*N) := by
    apply (mul_le_mul_iff_right₀ (show 0<N*B by positivity)).mp
    rw [hdiff]
    calc
      _ ≤ ((3/2:ℝ)*B)*((r:ℝ)-i) := mul_le_mul_of_nonneg_right hlin hrDiff
      _ = _ := by field_simp [hn.ne'] <;> ring
  have hiM : i ≤ 3*r+1 := by omega
  have hnat : ((3*r+1-i:ℕ):ℝ)=B := by
    dsimp [B]
    rw [Nat.cast_sub hiM]
    push_cast
    ring
  have hch : ((3*r+1).choose (i+1):ℝ)*J =
      ((3*r+1).choose i:ℝ)*B := by
    rw [← hnat]
    dsimp [J]
    exact_mod_cast (Nat.choose_succ_right_eq (3*r+1) i)
  have hcz : T*((3*r+1).choose i:ℝ)=z*((3*r+1).choose (i+1):ℝ) := by
    apply (mul_right_cancel₀ hB.ne')
    dsimp [z]
    calc
      _ = T*(((3*r+1).choose i:ℝ)*B) := by ring
      _ = T*(((3*r+1).choose (i+1):ℝ)*J) := by rw [hch]
      _ = _ := by field_simp [hB.ne'] <;> ring
  have he : T^p*massWeight (3*r+1) p i =
      z^p*massWeight (3*r+1) p (i+1) := by
    unfold massWeight
    rw [←mul_pow,←mul_pow,hcz]
  have hbern0 := one_add_mul_le_pow (a := z-1) (by linarith : -2 ≤ z-1) p
  have hbern : 1-z^p ≤ (p:ℝ)*(1-z) := by
    rw [show 1+(z-1)=z by ring] at hbern0
    linarith
  have hA : 0 ≤ massWeight (3*r+1) p (i+1) := by unfold massWeight; positivity
  change massWeight (3*r+1) p (i+1)-T^p*massWeight (3*r+1) p i ≤
      (3*(p:ℝ)/(2*N))*((r-i:ℕ):ℝ)*massWeight (3*r+1) p (i+1)
  rw [Nat.cast_sub hi.le]
  calc
    _ = (1-z^p)*massWeight (3*r+1) p (i+1) := by rw [he]; ring
    _ ≤ ((p:ℝ)*(1-z))*massWeight (3*r+1) p (i+1) :=
      mul_le_mul_of_nonneg_right hbern hA
    _ ≤ ((p:ℝ)*(3*((r:ℝ)-i)/(2*N)))*massWeight (3*r+1) p (i+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap (by positivity)) hA
    _ = _ := by ring

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem critical_choose_growth (r i : ℕ) (hi : i < r) :
    2*(3*r+1).choose i ≤ (3*r+1).choose (i+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
  rw [Nat.choose_succ_right_eq]
  calc
    (2*(3*r+1).choose i)*(i+1) =
        (3*r+1).choose i*(2*(i+1)) := by ring
    _ ≤ (3*r+1).choose i*(3*r+1-i) := by gcongr; omega

theorem critical_power_growth16 (r p i : ℕ) (hp : 4 ≤ p) (hi : i < r) :
    16*massWeight (3*r+1) p i ≤ massWeight (3*r+1) p (i+1) := by
  have h : (2*(3*r+1).choose i:ℝ) ≤ ((3*r+1).choose (i+1):ℝ) := by
    exact_mod_cast critical_choose_growth r i hi
  unfold massWeight
  have H := pow_le_pow_left₀ (show (0:ℝ) ≤ 2*((3*r+1).choose i:ℝ) by positivity) h p
  rw [mul_pow] at H
  have h16 : (16:ℝ) ≤ (2:ℝ)^p := by
    calc
      (16:ℝ) = (2:ℝ)^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hp
  exact (mul_le_mul_of_nonneg_right h16 (by positivity)).trans H

theorem critical_endpoint_power (r p : ℕ) :
    massWeight (3*r+1) p (r+1) =
      (((2*(r:ℝ)+1)/(r+1))^p)*massWeight (3*r+1) p r := by
  have H := Nat.choose_succ_right_eq (3*r+1) r
  have Hn : 3*r+1-r=2*r+1 := by omega
  rw [Hn] at H
  have hR : 0 < (r:ℝ)+1 := by positivity
  have hC : ((3*r+1).choose (r+1):ℝ)*((r:ℝ)+1) =
      ((3*r+1).choose r:ℝ)*(2*(r:ℝ)+1) := by exact_mod_cast H
  have hB : ((3*r+1).choose (r+1):ℝ) =
      ((2*(r:ℝ)+1)/(r+1))*((3*r+1).choose r:ℝ) := by
    apply (mul_right_cancel₀ hR.ne')
    rw [hC]
    field_simp [hR.ne'] <;> ring
  unfold massWeight
  rw [hB,mul_pow]

theorem prefix_ge_critical_weight (r p : ℕ) :
    massWeight (3*r+1) p r ≤ ∑ i ∈ range (r+1), massWeight (3*r+1) p i :=
  single_le_sum (f:=massWeight (3*r+1) p) (fun i _ => by unfold massWeight; positivity) (mem_range.mpr (by omega))

theorem prefix_ge_r_power (r p : ℕ) (hr : 1 ≤ r) :
    ((r:ℝ)+1)^p ≤ ∑ i ∈ range (r+1), massWeight (3*r+1) p i := by
  have H : massWeight (3*r+1) p 1 ≤ ∑ i ∈ range (r+1), massWeight (3*r+1) p i :=
    single_le_sum (f:=massWeight (3*r+1) p) (fun i _ => by unfold massWeight; positivity) (mem_range.mpr (by omega))
  apply le_trans _ H
  unfold massWeight
  rw [Nat.choose_one_right]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  linarith [show (0:ℝ)≤r by positivity]

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem critical_prefix_upper (r p : ℕ) (hr : 1 ≤ r) (hp : 4 ≤ p) :
    let T : ℝ := (2*(r:ℝ)+1)/(r+1)
    let N : ℝ := (r:ℝ)+1
    (∑ i ∈ range (r+2), massWeight (3*r+1) p i) ≤
      (T^p+12*(p:ℝ)/(7*N)+1/N^p)*
        (∑ i ∈ range (r+1), massWeight (3*r+1) p i) := by
  let W := massWeight (3*r+1) p
  let N : ℝ := (r:ℝ)+1
  let T : ℝ := (2*(r:ℝ)+1)/N
  let P0 := ∑ i ∈ range (r+1), W i
  let P1 := ∑ i ∈ range (r+2), W i
  have hn : 0 < N := by dsimp [N]; positivity
  have hA (i : ℕ) : 0 ≤ W i := by dsimp [W,massWeight]; positivity
  have hG (i : ℕ) (hi : i < r) : 16*W i ≤ W (i+1) := critical_power_growth16 r p i hp hi
  have Htail := weighted_tail_le W r (fun i _ => hA i) hG
  have hb : W r ≤ P0 := prefix_ge_critical_weight r p
  have hP : N^p ≤ P0 := prefix_ge_r_power r p hr
  have hOne : 1 ≤ P0/N^p := (le_div_iff₀ (by positivity)).mpr (by simpa using hP)
  have he : W (r+1)=T^p*W r := critical_endpoint_power r p
  have HP0 : P0=(∑ i ∈ range r, W i)+W r := by dsimp [P0]; rw [sum_range_succ]
  have HP1 : P1=1+(∑ i ∈ range r, W (i+1))+W (r+1) := by
    dsimp [P1]
    rw [sum_range_succ', sum_range_succ]
    have h0 : W 0=1 := by simp [W,massWeight]
    rw [h0]
    ring
  have hid : P1-T^p*P0=1+∑ i ∈ range r, (W (i+1)-T^p*W i) := by
    rw [HP0,HP1,he,sum_sub_distrib,←mul_sum]
    ring
  have hsum : (∑ i ∈ range r, (W (i+1)-T^p*W i)) ≤
      (3*(p:ℝ)/(2*N))*∑ i ∈ range r, ((r-i:ℕ):ℝ)*W (i+1) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have H := prefix_local_gap r p i (mem_range.mp hi)
    change W (i+1)-T^p*W i ≤ (3*(p:ℝ)/(2*N))*((r-i:ℕ):ℝ)*W (i+1) at H
    simpa only [mul_assoc] using H
  have hcoeff : 0 ≤ 3*(p:ℝ)/(2*N) := by positivity
  have hsum2 : (∑ i ∈ range r, (W (i+1)-T^p*W i)) ≤
      12*(p:ℝ)/(7*N)*P0 := by
    calc
      _ ≤ (3*(p:ℝ)/(2*N))*∑ i ∈ range r, ((r-i:ℕ):ℝ)*W (i+1) := hsum
      _ ≤ (3*(p:ℝ)/(2*N))*((8/7:ℝ)*W r) := mul_le_mul_of_nonneg_left Htail hcoeff
      _ = (12*(p:ℝ)/(7*N))*W r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  change P1 ≤ (T^p+12*(p:ℝ)/(7*N)+1/N^p)*P0
  calc
    P1 = T^p*P0+(P1-T^p*P0) := by ring
    _ = T^p*P0+(1+∑ i ∈ range r, (W (i+1)-T^p*W i)) := by rw [hid]
    _ ≤ T^p*P0+(P0/N^p+(12*(p:ℝ)/(7*N))*P0) := by
      linarith [add_le_add hOne hsum2]
    _ = _ := by ring

end Astra2.GPUnit

namespace Astra2.GPUnit


theorem bernoulli_quadratic (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (p : ℕ) :
    (1-x)^p ≤ 1-(p:ℝ)*x+((p:ℝ)*((p:ℝ)-1)/2)*x^2 := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    rw [pow_succ]
    push_cast
    have hc : 0 ≤ (p:ℝ)*((p:ℝ)-1)/2 := by
      by_cases h : p=0
      · simp [h]
      · have hp : (1:ℝ) ≤ p := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
        positivity
    calc
      _ ≤ (1-(p:ℝ)*x+((p:ℝ)*((p:ℝ)-1)/2)*x^2)*(1-x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      _ ≤ _ := by nlinarith [mul_nonneg hc (pow_nonneg hx 3)]

theorem critical_T_upper (n : ℝ) (hn : 1 ≤ n) (p : ℕ) :
    (2-1/n)^p ≤ (2:ℝ)^p*(1-(p:ℝ)/(2*n)+((p:ℝ)*((p:ℝ)-1))/(8*n^2)) := by
  have hn0 : 0 < n := by linarith
  have hx : 0 ≤ 1/(2*n) := by positivity
  have hx1 : 1/(2*n)≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have H := bernoulli_quadratic (1/(2*n)) hx hx1 p
  have Hmul := mul_le_mul_of_nonneg_left H (show 0≤(2:ℝ)^p by positivity)
  have hT : 2-1/n=2*(1-1/(2*n)) := by field_simp [hn0.ne'] <;> ring
  rw [hT,mul_pow]
  calc
    _ ≤ (2:ℝ)^p*(1-(p:ℝ)*(1/(2*n))+((p:ℝ)*((p:ℝ)-1)/2)*(1/(2*n))^2) := Hmul
    _ = _ := by ring

theorem power_margin (p : ℕ) (hp : 6 ≤ p) :
    2*(p:ℝ)+1 < (2:ℝ)^p/4 := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    rw [pow_succ]
    push_cast
    have H : (6:ℝ) ≤ p := by exact_mod_cast hp
    linarith [ih]

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

def prefixMass (m p r : ℕ) : ℝ := ∑ i ∈ range (r+1), massWeight m p i
noncomputable def unitRatio (m p r : ℕ) : ℝ := prefixMass m p r / prefixMass r p r

theorem prefixMass_pos (m p r : ℕ) : 0 < prefixMass m p r := by
  have H : massWeight m p 0 ≤ prefixMass m p r :=
    single_le_sum (f:=massWeight m p) (fun i _ => by unfold massWeight; positivity) (mem_range.mpr (by omega))
  have h0 : massWeight m p 0=1 := by simp [massWeight]
  linarith

theorem prefixMass_succ (m p r : ℕ) :
    prefixMass m p (r+1)=prefixMass m p r+massWeight m p (r+1) := by
  unfold prefixMass
  rw [sum_range_succ]

/-- Row numerator comparison, the same binomial cross multiplication as the
merged high-power unit reduction (credit @damred). -/
theorem row_growth_mono (m M p r : ℕ) (hm : m ≤ M) :
    massWeight m p (r+1)*prefixMass M p r ≤ massWeight M p (r+1)*prefixMass m p r := by
  unfold prefixMass
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  have hir : i ≤ r+1 := by have H := mem_range.mp hi; omega
  have z : 0 < (r+1).choose i := Nat.choose_pos hir
  have ch : (m-i).choose (r+1-i) ≤ (M-i).choose (r+1-i) :=
    Nat.choose_le_choose _ (by omega)
  have hn : m.choose (r+1)*M.choose i ≤ M.choose (r+1)*m.choose i := by
    apply Nat.le_of_mul_le_mul_right _ z
    calc
      m.choose (r+1)*M.choose i*(r+1).choose i =
          (m.choose (r+1)*(r+1).choose i)*M.choose i := by ring
      _ = (m.choose i*(m-i).choose (r+1-i))*M.choose i := by rw [Nat.choose_mul hir]
      _ ≤ (m.choose i*(M-i).choose (r+1-i))*M.choose i := by gcongr
      _ = (M.choose (r+1)*(r+1).choose i)*m.choose i := by rw [Nat.choose_mul hir];ring
      _ = _ := by ring
  unfold massWeight
  rw [←mul_pow,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast hn

theorem row_growth_ratio_mono (m M p r : ℕ) (hm : m ≤ M) :
    prefixMass m p (r+1)/prefixMass m p r ≤ prefixMass M p (r+1)/prefixMass M p r := by
  rw [div_le_div_iff₀ (prefixMass_pos m p r) (prefixMass_pos M p r),
    prefixMass_succ m p r,prefixMass_succ M p r]
  nlinarith [row_growth_mono m M p r hm]

theorem unitRatio_rise_iff (m p r : ℕ) :
    unitRatio m p r < unitRatio m p (r+1) ↔
      prefixMass (r+1) p (r+1)/prefixMass r p r <
        prefixMass m p (r+1)/prefixMass m p r := by
  unfold unitRatio
  rw [div_lt_div_iff₀ (prefixMass_pos r p r) (prefixMass_pos (r+1) p (r+1)),
    div_lt_div_iff₀ (prefixMass_pos r p r) (prefixMass_pos m p r)]
  rw [mul_comm (prefixMass m p r) (prefixMass (r+1) p (r+1))]

theorem unitRatio_fall_iff (m p r : ℕ) :
    unitRatio m p (r+1) < unitRatio m p r ↔
      prefixMass m p (r+1)/prefixMass m p r <
        prefixMass (r+1) p (r+1)/prefixMass r p r := by
  unfold unitRatio
  rw [div_lt_div_iff₀ (prefixMass_pos (r+1) p (r+1)) (prefixMass_pos r p r),
    div_lt_div_iff₀ (prefixMass_pos m p r) (prefixMass_pos r p r)]
  rw [mul_comm (prefixMass m p r) (prefixMass (r+1) p (r+1))]

theorem ratio_fall_mono (m M p r : ℕ) (hm : m ≤ M)
    (h : unitRatio M p (r+1) < unitRatio M p r) :
    unitRatio m p (r+1) < unitRatio m p r :=
  (unitRatio_fall_iff m p r).mpr ((row_growth_ratio_mono m M p r hm).trans_lt ((unitRatio_fall_iff M p r).mp h))

theorem ratio_rise_mono (m M p r : ℕ) (hm : m ≤ M)
    (h : unitRatio m p r < unitRatio m p (r+1)) :
    unitRatio M p r < unitRatio M p (r+1) :=
  (unitRatio_rise_iff M p r).mpr (((unitRatio_rise_iff m p r).mp h).trans_le (row_growth_ratio_mono m M p r hm))

theorem row_two_growth (m p i : ℕ) (hm : 3*i+2 ≤ m) :
    (2:ℝ)^p*massWeight m p i ≤ massWeight m p (i+1) := by
  have H : 2*m.choose i ≤ m.choose (i+1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
    rw [Nat.choose_succ_right_eq]
    calc
      (2*m.choose i)*(i+1)=m.choose i*(2*(i+1)) := by ring
      _ ≤ _ := by gcongr;omega
  unfold massWeight
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast H

theorem prefix_geom_strict (m p r : ℕ) (hm : 3*r ≤ m) :
    ((2:ℝ)^p-1)*prefixMass m p r < (2:ℝ)^p*massWeight m p r := by
  induction r with
  | zero => simp [prefixMass,massWeight]
  | succ r ih =>
    have H := ih (by omega)
    have Hg := row_two_growth m p r (by omega)
    rw [prefixMass_succ]
    nlinarith

theorem physical_prefix_ascent (m p r : ℕ) (hm : 3*r+2 ≤ m) :
    (2:ℝ)^p*prefixMass m p r < prefixMass m p (r+1) := by
  have H := prefix_geom_strict m p r (by omega)
  have Hg := row_two_growth m p r hm
  rw [prefixMass_succ]
  linarith

theorem pascal_power_doubling (r p : ℕ) (hp : 0<p) :
    prefixMass (r+1) p (r+1) ≤ (2:ℝ)^p*prefixMass r p r := by
  have h2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      2*(a+b)^p ≤ (2:ℝ)^p*(a^p+b^p) := by
    have H := add_pow_le ha hb p
    have Hpow : (2:ℝ)^p = 2*(2:ℝ)^(p-1) := by
      conv_lhs => rw [show p=(p-1)+1 by omega,pow_succ,mul_comm]
    rw [Hpow]
    nlinarith
  have step (i : ℕ) :
      2*massWeight (r+1) p (i+1) ≤ (2:ℝ)^p*(massWeight r p i+massWeight r p (i+1)) := by
    unfold massWeight
    rw [Nat.choose_succ_succ']
    push_cast
    exact h2 _ _ (by positivity) (by positivity)
  have H := sum_le_sum (s:=range (r+1)) (fun i _ => step i)
  rw [←mul_sum,←mul_sum,sum_add_distrib] at H
  have full : prefixMass (r+1) p (r+1) =
      (∑ i ∈ range (r+1),massWeight (r+1) p (i+1))+1 := by
    unfold prefixMass
    rw [sum_range_succ']
    simp [massWeight]
  have flank : (∑ i ∈ range (r+1),massWeight r p (i+1))+1 =
      prefixMass r p r := by
    have E := sum_range_succ' (massWeight r p) (r+1)
    rw [sum_range_succ] at E
    simpa [massWeight,prefixMass,zero_pow hp.ne'] using E.symm
  have hp2 : (2:ℝ) ≤ 2^p := by
    have h := pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (show 1≤p by omega)
    simpa using h
  change (2:ℝ)*_ ≤ 2^p*(prefixMass r p r+_) at H
  rw [full]
  nlinarith [congrArg (fun z : ℝ => (2:ℝ)^p*z) flank]

theorem unitRatio_ascent (m p r : ℕ) (hm : 3*r+2 ≤ m) (hp : 0<p) :
    unitRatio m p r < unitRatio m p (r+1) := by
  unfold unitRatio
  rw [div_lt_div_iff₀ (prefixMass_pos r p r) (prefixMass_pos (r+1) p (r+1))]
  have H := physical_prefix_ascent m p r hm
  have D := pascal_power_doubling r p hp
  calc
    _ ≤ prefixMass m p r*((2:ℝ)^p*prefixMass r p r) :=
      mul_le_mul_of_nonneg_left D (prefixMass_pos m p r).le
    _ = ((2:ℝ)^p*prefixMass m p r)*prefixMass r p r := by ring
    _ < _ := mul_lt_mul_of_pos_right H (prefixMass_pos r p r)

end Astra2.GPUnit

namespace Astra2.GPUnit


theorem strict_three_window (f : ℕ → ℝ) (c t : ℕ)
    (ht0 : c ≤ t+1) (ht1 : t ≤ c+1)
    (hUp : ∀ i, c ≤ i+1 → i < t → f i < f (i+1))
    (hDn : ∀ i, t ≤ i → i ≤ c → f (i+1) < f i) :
    ∀ j, c ≤ j+1 → j ≤ c+1 → j ≠ t → f j < f t := by
  intro j hj0 hj1 hn
  rcases lt_or_gt_of_ne hn with h | h
  · by_cases he : j+1=t
    · simpa [he] using hUp j hj0 h
    · have h2 : j+2=t := by omega
      have A := hUp j hj0 h
      have B := hUp (j+1) (by omega) (by omega)
      exact h2 ▸ A.trans B
  · by_cases he : t+1=j
    · simpa [he] using hDn t le_rfl (by omega)
    · have h2 : t+2=j := by omega
      have A := hDn t le_rfl (by omega)
      have B := hDn (t+1) (by omega) (by omega)
      exact h2 ▸ B.trans A

end Astra2.GPUnit

namespace Astra2.GPUnit
theorem critical_coeff_cmp_dynamic (n : ℝ) (hn : 100 ≤ n) (p : ℕ)
    (hp4 : 4 ≤ p) (hcut : (p:ℝ)*((p:ℝ)-1)/2 ≤ n) :
    (2-1/n)^p+12*(p:ℝ)/(7*n)+1/n^p <
      (2:ℝ)^p*(1-((p:ℝ)-1)/(2*n)) := by
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hpn : (1:ℝ) ≤ p := by exact_mod_cast (show 1≤p by omega)
  have hT := critical_T_upper n hn1 p
  have hnPow : n ≤ n^p := by
    simpa using pow_le_pow_right₀ hn1 (show 1≤p by omega)
  have hInv : 1/n^p ≤ 1/n := one_div_le_one_div_of_le hn0 hnPow
  have hSmall : 1/n^p ≤ 1/(100*n) := by
    apply one_div_le_one_div_of_le (by positivity)
    have H := pow_le_pow_right₀ hn1 (show 2≤p by omega)
    have Hn : 100*n ≤ n^2 := by nlinarith [mul_nonneg (show 0≤n-100 by linarith) hn0.le]
    exact Hn.trans H
  by_cases hp6 : 6 ≤ p
  · have hc := hcut
    have hgap : (2:ℝ)^p/(4*n) ≤
        (2:ℝ)^p*(1-((p:ℝ)-1)/(2*n))-
        (2:ℝ)^p*(1-(p:ℝ)/(2*n)+((p:ℝ)*((p:ℝ)-1))/(8*n^2)) := by
      apply (mul_le_mul_iff_right₀ (show 0<8*n^2 by positivity)).mp
      field_simp [hn0.ne']
      nlinarith [mul_nonneg (show 0≤ n-(p:ℝ)*((p:ℝ)-1)/2 by linarith) (show 0≤(2:ℝ)^p by positivity)]
    have hM : (2*(p:ℝ)+1)/n < (2:ℝ)^p/(4*n) := by
      have H := div_lt_div_of_pos_right (power_margin p hp6) hn0
      calc
        _ < ((2:ℝ)^p/4)/n := H
        _ = _ := by ring
    have hP : 12*(p:ℝ)/(7*n)+1/n^p ≤ (2*(p:ℝ)+1)/n := by
      have H : 12*(p:ℝ)/(7*n) ≤ 2*(p:ℝ)/n := by
        apply (mul_le_mul_iff_right₀ hn0).mp
        field_simp [hn0.ne']
        linarith
      calc
        _ ≤ 2*(p:ℝ)/n+1/n := add_le_add H hInv
        _ = _ := by ring
    linarith
  · have Hcase : p=4 ∨ p=5 := by omega
    rcases Hcase with rfl|rfl <;> norm_num at hT hSmall ⊢
    all_goals
      have hx : 1/n ≤ 1/100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      apply (mul_lt_mul_iff_right₀ hn0).mp
      field_simp [hn0.ne'] at hT hSmall ⊢
      all_goals nlinarith

theorem critical_descent_dynamic (r p : ℕ) (hr : 99 ≤ r)
    (hp4 : 4 ≤ p) (hcut : p*(p-1)≤2*(r+1)) :
    unitRatio (3*r+1) p (r+1) < unitRatio (3*r+1) p r := by
  let N : ℝ := (r:ℝ)+1
  let T : ℝ := (2*(r:ℝ)+1)/N
  let A := T^p+12*(p:ℝ)/(7*N)+1/N^p
  let B := (2:ℝ)^p*(1-((p:ℝ)-1)/(2*N))
  let P0 := prefixMass (3*r+1) p r
  let P1 := prefixMass (3*r+1) p (r+1)
  let D0 := prefixMass r p r
  let D1 := prefixMass (r+1) p (r+1)
  have hN : 100 ≤ N := by dsimp [N]; exact_mod_cast (show 100≤r+1 by omega)
  have hT : T=2-1/N := by
    dsimp [T]
    have hn0 : N ≠ 0 := by linarith
    field_simp [hn0]
    dsimp [N]
    ring
  have hA : P1 ≤ A*P0 := by
    exact critical_prefix_upper r p (by omega) hp4
  have hB : B*D0 ≤ D1 := by
    simpa [B,D0,D1,prefixMass,N,Nat.cast_add] using denominator_power_lower r p (by omega)
  have hcmp : A<B := by
    dsimp [A,B]
    rw [hT]
    apply critical_coeff_cmp_dynamic N hN p hp4
    have Hc : ((p*(p-1):ℕ):ℝ) ≤ ((2*(r+1):ℕ):ℝ) := by exact_mod_cast hcut
    push_cast [Nat.cast_sub (show 1≤p by omega)] at Hc
    dsimp [N]
    linarith
  have hd0 : 0<D0 := prefixMass_pos r p r
  have hd1 : 0<D1 := prefixMass_pos (r+1) p (r+1)
  have hp0 : 0<P0 := prefixMass_pos (3*r+1) p r
  change P1/D1 < P0/D0
  rw [div_lt_div_iff₀ hd1 hd0]
  calc
    _ ≤ (A*P0)*D0 := mul_le_mul_of_nonneg_right hA hd0.le
    _ = A*(P0*D0) := by ring
    _ < B*(P0*D0) := mul_lt_mul_of_pos_right hcmp (mul_pos hp0 hd0)
    _ = (B*D0)*P0 := by ring
    _ ≤ D1*P0 := mul_le_mul_of_nonneg_right hB hp0.le
    _ = _ := by ring


end Astra2.GPUnit

namespace Astra2.GPUnit


theorem power_margin600 (p : ℕ) (hp : 15 ≤ p) :
    2*(p:ℝ)+1 < (2:ℝ)^p/600 := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    rw [pow_succ]
    push_cast
    have H : (15:ℝ) ≤ p := by exact_mod_cast hp
    linarith [ih]

end Astra2.GPUnit

namespace Astra2.GPUnit
open Finset
open scoped BigOperators

noncomputable def localT (m r : ℕ) : ℝ := ((m:ℝ)-r)/((r:ℝ)+1)
noncomputable def localA (m r i : ℕ) : ℝ :=
    ((m:ℝ)+1)*((r:ℝ)-i)/(((r:ℝ)+1)*((m:ℝ)-i))

theorem localA_range (m r i : ℕ) (hm : r < m) (hi : i≤r) :
    0≤localA m r i ∧ localA m r i≤1 := by
  let M := (m:ℝ)
  let R := (r:ℝ)
  let I := (i:ℝ)
  have hM : R<M := by dsimp [R,M]; exact_mod_cast hm
  have hI : I≤R := by dsimp [I,R]; exact_mod_cast hi
  have hI0 : 0≤I := by dsimp [I]; positivity
  have hR0 : 0≤R := by dsimp [R]; positivity
  have hD : 0<(R+1)*(M-I) := mul_pos (by linarith) (by linarith)
  change 0≤(M+1)*(R-I)/((R+1)*(M-I)) ∧ _≤1
  constructor
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hD.le
  · apply (div_le_iff₀ hD).mpr
    nlinarith [mul_nonneg (show 0≤M-R by linarith) (show 0≤I+1 by linarith)]

theorem local_gap_formula (m r p i : ℕ) (hm : r < m) (hi : i≤r) :
    massWeight m p (i+1)-(localT m r)^p*massWeight m p i =
      (1-(1-localA m r i)^p)*massWeight m p (i+1) := by
  let M := (m:ℝ)
  let R := (r:ℝ)
  let I := (i:ℝ)
  have hM : R<M := by dsimp [R,M]; exact_mod_cast hm
  have hI : I≤R := by dsimp [I,R]; exact_mod_cast hi
  have hI0 : 0≤I := by dsimp [I]; positivity
  have hR0 : 0≤R := by dsimp [R]; positivity
  have hD : 0<M-I := by linarith
  have hR1 : 0<R+1 := by linarith
  have H := Nat.choose_succ_right_eq m i
  have hc : (m.choose (i+1):ℝ)*(I+1)=(m.choose i:ℝ)*(M-I) := by
    dsimp [I,M]
    have HH := congrArg (fun z : ℕ => (z:ℝ)) H
    push_cast [Nat.cast_sub (show i ≤ m by omega)] at HH
    exact HH
  have hA : 1-localA m r i=(M-R)*(I+1)/((R+1)*(M-I)) := by
    unfold localA
    change 1-(M+1)*(R-I)/((R+1)*(M-I))=_
    field_simp [hD.ne',hR1.ne']
    ring
  have hc' : localT m r*(m.choose i:ℝ)=(1-localA m r i)*(m.choose (i+1):ℝ) := by
    unfold localT
    change (M-R)/(R+1)*(m.choose i:ℝ)=_
    rw [hA]
    field_simp [hD.ne',hR1.ne']
    nlinarith [congrArg (fun z:ℝ => (M-R)*z) hc]
  have hPow := congrArg (fun z:ℝ => z^p) hc'
  rw [mul_pow,mul_pow] at hPow
  unfold massWeight
  rw [hPow]
  ring

theorem local_gap_nonneg (m r p i : ℕ) (hm : r < m) (hi : i≤r) :
    0 ≤ massWeight m p (i+1)-(localT m r)^p*massWeight m p i := by
  rw [local_gap_formula m r p i hm hi]
  have hA := localA_range m r i hm hi
  have hP : (1-localA m r i)^p≤1 := by
    simpa using pow_le_pow_left₀ (show 0≤1-localA m r i by linarith [hA.2])
      (show 1-localA m r i≤1 by linarith [hA.1]) p
  exact mul_nonneg (by linarith) (by unfold massWeight; positivity)

theorem local_gap_lower (m r p i : ℕ) (hm : r < m) (hi : i≤r) :
    ((p:ℝ)*localA m r i-(p:ℝ)*((p:ℝ)-1)/2*(localA m r i)^2)*
      massWeight m p (i+1) ≤
      massWeight m p (i+1)-(localT m r)^p*massWeight m p i := by
  rw [local_gap_formula m r p i hm hi]
  have hA := localA_range m r i hm hi
  have H := bernoulli_quadratic (localA m r i) hA.1 hA.2 p
  exact mul_le_mul_of_nonneg_right (by linarith) (by unfold massWeight; positivity)

theorem local_gap_upper (m r p i : ℕ) (hm : r < m) (hi : i≤r) :
    massWeight m p (i+1)-(localT m r)^p*massWeight m p i ≤
      (p:ℝ)*localA m r i*massWeight m p (i+1) := by
  rw [local_gap_formula m r p i hm hi]
  have hA := localA_range m r i hm hi
  have H := one_add_mul_le_pow (a := -localA m r i) (by linarith [hA.2] : -2 ≤ -localA m r i) p
  rw [show 1+-localA m r i=1-localA m r i by ring] at H
  exact mul_le_mul_of_nonneg_right (by linarith) (by unfold massWeight; positivity)

theorem local_prefix_identity (m r p : ℕ) (hm : r < m) :
    prefixMass m p (r+1)-(localT m r)^p*prefixMass m p r =
      1+∑ i ∈ range r, (massWeight m p (i+1)-(localT m r)^p*massWeight m p i) := by
  unfold prefixMass
  rw [sum_range_succ',sum_range_succ (n:=r),sum_range_succ (n:=r),sum_sub_distrib,←mul_sum]
  have h0 : massWeight m p 0=1 := by simp [massWeight]
  rw [h0]
  have h := local_gap_formula m r p r hm le_rfl
  have hA : localA m r r=0 := by simp [localA]
  simp [hA] at h
  linarith

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem earlier_localA_upper (r i : ℕ) (hr : 0<r) (hi : i<r) :
    localA (3*r) r i ≤ 3*((r:ℝ)-i)/(2*((r:ℝ)+1)) := by
  let R := (r:ℝ)
  let I := (i:ℝ)
  have hR : 0<R := by dsimp [R]; exact_mod_cast hr
  have hI : I+1≤R := by dsimp [I,R]; exact_mod_cast hi
  have hD : 0<3*R-I := by linarith
  have hN : 0<R+1 := by linarith
  unfold localA
  push_cast
  change (3*R+1)*(R-I)/((R+1)*(3*R-I)) ≤ 3*(R-I)/(2*(R+1))
  apply (div_le_div_iff₀ (mul_pos hN hD) (show 0<2*(R+1) by positivity)).mpr
  have H := mul_nonneg (show 0≤3*(3*R-I)-2*(3*R+1) by linarith)
      (mul_nonneg (show 0≤R-I by linarith) hN.le)
  nlinarith

theorem earlier_prefix_upper (r p : ℕ) (hr : 1≤r) (hp : 4≤p) :
    prefixMass (3*r) p (r+1) ≤
      ((localT (3*r) r)^p+12*(p:ℝ)/(7*((r:ℝ)+1))+1/((r:ℝ)+1)^p)*
        prefixMass (3*r) p r := by
  let W := massWeight (3*r) p
  let N := (r:ℝ)+1
  let T := localT (3*r) r
  let P := prefixMass (3*r) p r
  have hN : 0<N := by dsimp [N]; positivity
  have hW (i : ℕ) : 0≤W i := by dsimp [W,massWeight]; positivity
  have hGrow (i : ℕ) (hi : i<r) : 16*W i ≤ W (i+1) := by
    have H := row_two_growth (3*r) p i (by omega)
    have h16 : (16:ℝ)≤(2:ℝ)^p := by
      calc
        _ = (2:ℝ)^4 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hp
    exact (mul_le_mul_of_nonneg_right h16 (hW i)).trans H
  have hTail := weighted_tail_le W r (fun i _ => hW i) hGrow
  have hb : W r≤P := single_le_sum (f:=W) (fun i _ => hW i) (mem_range.mpr (by omega))
  have hP : N^p≤P := by
    have h : W 1≤P := single_le_sum (f:=W) (fun i _ => hW i) (mem_range.mpr (by omega))
    apply le_trans _ h
    unfold W massWeight
    rw [Nat.choose_one_right]
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    dsimp [N]
    have hR : (1:ℝ)≤r := by exact_mod_cast hr
    linarith
  have HI := local_prefix_identity (3*r) r p (by omega)
  have HS : (∑ i ∈ range r, (W (i+1)-T^p*W i)) ≤
      (3*(p:ℝ)/(2*N))*∑ i ∈ range r, ((r-i:ℕ):ℝ)*W (i+1) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    have HU := local_gap_upper (3*r) r p i (by omega) h.le
    rw [Nat.cast_sub h.le]
    calc
      _ ≤ (p:ℝ)*localA (3*r) r i*W (i+1) := HU
      _ ≤ ((p:ℝ)*(3*((r:ℝ)-i)/(2*N)))*W (i+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (earlier_localA_upper r i (by omega) h) (by positivity)) (hW _)
      _ = _ := by ring
  have HG : (∑ i ∈ range r, (W (i+1)-T^p*W i)) ≤ 12*(p:ℝ)/(7*N)*P := by
    calc
      _ ≤ (3*(p:ℝ)/(2*N))*∑ i ∈ range r, ((r-i:ℕ):ℝ)*W (i+1) := HS
      _ ≤ (3*(p:ℝ)/(2*N))*((8/7:ℝ)*W r) := mul_le_mul_of_nonneg_left hTail (by positivity)
      _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have HOne : 1≤P/N^p := (le_div_iff₀ (by positivity)).mpr (by simpa using hP)
  change prefixMass (3*r) p (r+1) ≤ (T^p+12*(p:ℝ)/(7*N)+1/N^p)*P
  change prefixMass (3*r) p (r+1)-T^p*P =
      1+∑ i ∈ range r, (W (i+1)-T^p*W i) at HI
  calc
    _ = T^p*P+(prefixMass (3*r) p (r+1)-T^p*P) := by ring
    _ = T^p*P+(1+∑ i ∈ range r, (W (i+1)-T^p*W i)) := by rw [HI]
    _ ≤ T^p*P+(P/N^p+(12*(p:ℝ)/(7*N))*P) := by linarith [add_le_add HOne HG]
    _ = _ := by ring

end Astra2.GPUnit

namespace Astra2.GPUnit


theorem earlier_power_margin (p : ℕ) (hp : 4≤p) :
    12*(p:ℝ)/7+1 < (2:ℝ)^p/2 := by
  induction p,hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    rw [pow_succ]
    push_cast
    have H : (4:ℝ)≤p := by exact_mod_cast hp
    linarith [ih]

theorem earlier_coeff_cmp_short (N : ℝ) (p : ℕ) (hn : 299≤N)
    (hp4 : 4≤p) (hp300 : p≤300) :
    (2-2/N)^p+12*(p:ℝ)/(7*N)+1/N^p <
      (2:ℝ)^p*(1-((p:ℝ)-1)/(2*N)) := by
  have hn0 : 0<N := by linarith
  have hpR : (p:ℝ)≤300 := by exact_mod_cast hp300
  have hpR0 : (4:ℝ)≤p := by exact_mod_cast hp4
  have hX : 0≤1/N := by positivity
  have hX1 : 1/N≤1 := (div_le_iff₀ hn0).mpr (by linarith)
  have H := bernoulli_quadratic (1/N) hX hX1 p
  have hE : (2-2/N)^p ≤ (2:ℝ)^p*(1-(p:ℝ)/N+(p:ℝ)*((p:ℝ)-1)/(2*N^2)) := by
    rw [show 2-2/N=2*(1-1/N) by ring,mul_pow]
    calc
      _ ≤ (2:ℝ)^p*(1-(p:ℝ)*(1/N)+(p:ℝ)*((p:ℝ)-1)/2*(1/N)^2) :=
        mul_le_mul_of_nonneg_left H (by positivity)
      _ = _ := by ring
  have hP : (p:ℝ)*((p:ℝ)-1) ≤ (p:ℝ)*N := by
    have hp1 : (p:ℝ)-1≤N := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hp1 (show 0≤(p:ℝ) by positivity)]
  have hG : (2:ℝ)^p/(2*N) ≤
      (2:ℝ)^p*(1-((p:ℝ)-1)/(2*N))-
      (2:ℝ)^p*(1-(p:ℝ)/N+(p:ℝ)*((p:ℝ)-1)/(2*N^2)) := by
    apply (mul_le_mul_iff_right₀ (show 0<2*N^2 by positivity)).mp
    field_simp [hn0.ne']
    nlinarith [mul_le_mul_of_nonneg_left hP (show 0≤(2:ℝ)^p by positivity)]
  have hInv : 1/N^p≤1/N := one_div_le_one_div_of_le hn0 (by
    simpa using pow_le_pow_right₀ (show 1≤N by linarith) (show 1≤p by omega))
  have hM : 12*(p:ℝ)/(7*N)+1/N < (2:ℝ)^p/(2*N) := by
    have H := div_lt_div_of_pos_right (earlier_power_margin p hp4) hn0
    calc
      _ = (12*(p:ℝ)/7+1)/N := by ring
      _ < ((2:ℝ)^p/2)/N := H
      _ = _ := by ring
  linarith

theorem earlier_descent_short (r p : ℕ) (hr : 298≤r) (hp4 : 4≤p) (hp300 : p≤300) :
    unitRatio (3*r) p (r+1)<unitRatio (3*r) p r := by
  let N := (r:ℝ)+1
  have hN : 299≤N := by dsimp [N]; exact_mod_cast (show 299≤r+1 by omega)
  have hN0 : 0<N := by linarith
  have hT : localT (3*r) r = 2-2/N := by
    unfold localT; push_cast
    change (3*(r:ℝ)-r)/N=_
    field_simp [hN0.ne']
    dsimp [N];ring
  have H := earlier_prefix_upper r p (by omega) hp4
  rw [hT] at H
  have hP := (div_le_iff₀ (prefixMass_pos (3*r) p r)).mpr H
  have hB := denominator_power_lower r p (by omega)
  have hD : (2:ℝ)^p*(1-((p:ℝ)-1)/(2*N)) ≤ prefixMass (r+1) p (r+1)/prefixMass r p r :=
    (le_div_iff₀ (prefixMass_pos r p r)).mpr (by
      simpa [N,prefixMass,Nat.cast_add] using hB)
  exact (unitRatio_fall_iff _ _ _).mpr (hP.trans_lt ((earlier_coeff_cmp_short N p hN hp4 hp300).trans_le hD))


end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem stationary_fourth_moment (n p : ℕ) (hp : 0 < p) :
    (∑ i ∈ range (n+1),
      (4*((i:ℝ)-(n:ℝ)/2)^3+4*((i:ℝ)-(n:ℝ)/2))*
        (deathWeight n p i-birthWeight n p i)) =
    ∑ i ∈ range (n+1),
      (6*((i:ℝ)-(n:ℝ)/2)^2+1)*(deathWeight n p i+birthWeight n p i) := by
  let x (i : ℕ) : ℝ := (i:ℝ)-(n:ℝ)/2
  let L (i : ℕ) : ℝ := 4*(x i)^3+4*x i
  let R (i : ℕ) : ℝ := 6*(x i)^2+1
  have H :
      (∑ i ∈ range n, (L i+R i)*birthWeight n p i) =
      ∑ i ∈ range n, (L (i+1)-R (i+1))*deathWeight n p (i+1) := by
    apply sum_congr rfl
    intro i hi
    rw [birth_death_balance]
    dsimp [L,R,x]
    push_cast
    ring
  have HB :
      (∑ i ∈ range (n+1), (L i+R i)*birthWeight n p i) =
      ∑ i ∈ range n, (L i+R i)*birthWeight n p i := by
    rw [sum_range_succ]
    simp [birthWeight,hp.ne']
  have HA :
      (∑ i ∈ range (n+1), (L i-R i)*deathWeight n p i) =
      ∑ i ∈ range n, (L (i+1)-R (i+1))*deathWeight n p (i+1) := by
    rw [sum_range_succ']
    simp [deathWeight,hp.ne']
  have hzero :
      ∑ i ∈ range (n+1), ((L i-R i)*deathWeight n p i-
                           (L i+R i)*birthWeight n p i) = 0 := by
    rw [sum_sub_distrib,HA,HB,H,sub_self]
  change ∑ i ∈ range (n+1), L i*(deathWeight n p i-birthWeight n p i) =
    ∑ i ∈ range (n+1), R i*(deathWeight n p i+birthWeight n p i)
  calc
    _ = (∑ i ∈ range (n+1), ((L i-R i)*deathWeight n p i-
                            (L i+R i)*birthWeight n p i)) +
        ∑ i ∈ range (n+1), R i*(deathWeight n p i+birthWeight n p i) := by
          rw [←sum_add_distrib]
          apply sum_congr rfl
          intro i hi
          ring
    _ = _ := by rw [hzero,zero_add]

end Astra2.GPUnit

namespace Astra2.GPUnit


theorem refined_gap_coupled (t : ℝ) (h0 : 0≤t) (h1 : t≤1) (p : ℕ) :
    let F := (1+t)^p+(1-t)^p
    let G := (1+t)^p-(1-t)^p
    0≤((p:ℝ)-2)*t*F-3*G+4*((p:ℝ)+1)*t ∧
    0≤((p:ℝ)-3)*t*G+2*(p:ℝ)*((p:ℝ)+1)*t^2-4*(F-2) := by
  induction p with
  | zero => norm_num <;> linarith
  | succ p ih =>
    let F := (1+t)^p+(1-t)^p
    let G := (1+t)^p-(1-t)^p
    change 0≤((p:ℝ)-2)*t*F-3*G+4*((p:ℝ)+1)*t ∧
      0≤((p:ℝ)-3)*t*G+2*(p:ℝ)*((p:ℝ)+1)*t^2-4*(F-2) at ih
    have H := (even_diff_coupled t h0 h1 p).2.2
    change 2*(F-2)≤((p:ℝ)-1)*t*G at H
    have hF : (1+t)^(p+1)+(1-t)^(p+1)=F+t*G := by dsimp [F,G]; simp only [pow_succ];ring
    have hG : (1+t)^(p+1)-(1-t)^(p+1)=G+t*F := by dsimp [F,G]; simp only [pow_succ];ring
    change 0≤(((p+1:ℕ):ℝ)-2)*t*((1+t)^(p+1)+(1-t)^(p+1))-3*((1+t)^(p+1)-(1-t)^(p+1))+4*(((p+1:ℕ):ℝ)+1)*t ∧
      0≤(((p+1:ℕ):ℝ)-3)*t*((1+t)^(p+1)-(1-t)^(p+1))+2*((p+1:ℕ):ℝ)*(((p+1:ℕ):ℝ)+1)*t^2-4*((1+t)^(p+1)+(1-t)^(p+1)-2)
    rw [hF,hG]
    push_cast
    constructor
    · have E : ((p:ℝ)+1-2)*t*(F+t*G)-3*(G+t*F)+4*((p:ℝ)+1+1)*t =
          (((p:ℝ)-2)*t*F-3*G+4*((p:ℝ)+1)*t)+
          t*(((p:ℝ)-1)*t*G-2*(F-2)) := by ring
      rw [E]
      exact add_nonneg ih.1 (mul_nonneg h0 (sub_nonneg.mpr H))
    · have E : ((p:ℝ)+1-3)*t*(G+t*F)+2*((p:ℝ)+1)*((p:ℝ)+1+1)*t^2-4*(F+t*G-2) =
          (((p:ℝ)-3)*t*G+2*(p:ℝ)*((p:ℝ)+1)*t^2-4*(F-2))+
          t*(((p:ℝ)-2)*t*F-3*G+4*((p:ℝ)+1)*t) := by ring
      rw [E]
      exact add_nonneg ih.2 (mul_nonneg h0 ih.1)

theorem refined_cubic_lower (t : ℝ) (h0 : 0≤t) (h1 : t≤1) (p : ℕ) :
    let F := (1+t)^p+(1-t)^p
    let G := (1+t)^p-(1-t)^p
    2+(p:ℝ)*((p:ℝ)-1)*t^2 ≤ F ∧
    2*(p:ℝ)*t+(p:ℝ)*((p:ℝ)-1)*((p:ℝ)-2)/3*t^3 ≤ G := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    let F := (1+t)^p+(1-t)^p
    let G := (1+t)^p-(1-t)^p
    change 2+(p:ℝ)*((p:ℝ)-1)*t^2 ≤ F ∧
      2*(p:ℝ)*t+(p:ℝ)*((p:ℝ)-1)*((p:ℝ)-2)/3*t^3 ≤ G at ih
    have hF : (1+t)^(p+1)+(1-t)^(p+1)=F+t*G := by dsimp [F,G]; simp only [pow_succ];ring
    have hG : (1+t)^(p+1)-(1-t)^(p+1)=G+t*F := by dsimp [F,G]; simp only [pow_succ];ring
    have hC : 0≤(p:ℝ)*((p:ℝ)-1)*((p:ℝ)-2)/3 := by
      by_cases hp : p<2
      · interval_cases p <;> norm_num
      · have hp' : (2:ℝ)≤p := by exact_mod_cast (show 2≤p by omega)
        exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) (by norm_num)
    have HG : 2*(p:ℝ)*t≤G := by
      linarith [mul_nonneg hC (pow_nonneg h0 3),ih.2]
    change 2+((p+1:ℕ):ℝ)*(((p+1:ℕ):ℝ)-1)*t^2 ≤ (1+t)^(p+1)+(1-t)^(p+1) ∧
      2*((p+1:ℕ):ℝ)*t+((p+1:ℕ):ℝ)*(((p+1:ℕ):ℝ)-1)*(((p+1:ℕ):ℝ)-2)/3*t^3 ≤ (1+t)^(p+1)-(1-t)^(p+1)
    rw [hF,hG]
    push_cast
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left HG h0,ih.1]
    · nlinarith [mul_le_mul_of_nonneg_left ih.1 h0,ih.2]

noncomputable def refinedC (p : ℕ) : ℝ := ((p:ℝ)-1)*((p:ℝ)-2)/(6*(p:ℝ))
noncomputable def refinedK (p : ℕ) : ℝ := ((p:ℝ)+1)/2*refinedC p

theorem refined_gap_positive (t : ℝ) (h0 : 0≤t) (h1 : t≤1) (p : ℕ) (hp : 15≤p) (k : ℝ) :
    let F := (1+t)^p+(1-t)^p
    let Z := t*((1+t)^p-(1-t)^p)
    2*(F-2)+refinedK p*(2*k*Z-k^2*(F+refinedC p*Z)) ≤ ((p:ℝ)-1)*Z := by
  let F := (1+t)^p+(1-t)^p
  let G := (1+t)^p-(1-t)^p
  let Z := t*G
  let c := refinedC p
  let K := refinedK p
  let Y := F+c*Z
  let R := ((p:ℝ)-1)*Z-2*(F-2)
  have hpR : (15:ℝ)≤p := by exact_mod_cast hp
  have hp0 : 0<(p:ℝ) := by linarith
  have hC : 0≤c := by
    dsimp [c,refinedC]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hK : 0≤K := by dsimp [K,refinedK]; positivity
  have hcEq : c*(p:ℝ)=((p:ℝ)-1)*((p:ℝ)-2)/6 := by dsimp [c,refinedC];field_simp [hp0.ne']
  have hT := even_diff_coupled t h0 h1 p
  change 0≤G ∧ G≤(p:ℝ)*t*F ∧ 2*(F-2)≤((p:ℝ)-1)*t*G at hT
  have hF : 0<F := by dsimp [F]; positivity
  have hZ : 0≤Z := mul_nonneg h0 hT.1
  have hY : 0<Y := by dsimp [Y]; positivity
  have hGap := (refined_gap_coupled t h0 h1 p).2
  change 0≤((p:ℝ)-3)*t*G+2*(p:ℝ)*((p:ℝ)+1)*t^2-4*(F-2) at hGap
  have hR : ((p:ℝ)+1)/2*t*(G-2*(p:ℝ)*t)≤R := by dsimp [R,Z];nlinarith
  have hG := (refined_cubic_lower t h0 h1 p).2
  change 2*(p:ℝ)*t+(p:ℝ)*((p:ℝ)-1)*((p:ℝ)-2)/3*t^3≤G at hG
  have hCZ : c*Z≤c*(p:ℝ)*t^2*F := by
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT.2.1 h0) hC
    dsimp [Z]
    nlinarith
  have hYup : Y≤F*(1+c*(p:ℝ)*t^2) := by dsimp [Y];nlinarith
  have hGlo : 2*(p:ℝ)*t*(1+c*(p:ℝ)*t^2)≤G := by rw [hcEq];nlinarith
  have hFirst : 2*(p:ℝ)*t*Y≤G*F := by
    calc
      _ ≤ 2*(p:ℝ)*t*(F*(1+c*(p:ℝ)*t^2)) := mul_le_mul_of_nonneg_left hYup (by positivity)
      _ = (2*(p:ℝ)*t*(1+c*(p:ℝ)*t^2))*F := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hGlo hF.le
  have hSecond : c*Z*G≤(G-2*(p:ℝ)*t)*Y := by dsimp [Y];nlinarith
  have hRYY : K*Z^2≤R*Y := by
    calc
      _ = ((p:ℝ)+1)/2*t*(c*Z*G) := by dsimp [K,refinedK,c,Z];ring
      _ ≤ ((p:ℝ)+1)/2*t*((G-2*(p:ℝ)*t)*Y) := mul_le_mul_of_nonneg_left hSecond (by positivity)
      _ = (((p:ℝ)+1)/2*t*(G-2*(p:ℝ)*t))*Y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hR hY.le
  have hSquare : (2*k*Z-k^2*Y)*Y≤Z^2 := by nlinarith [sq_nonneg (Z-k*Y)]
  have hFinal : K*(2*k*Z-k^2*Y)≤R := by
    apply (mul_le_mul_iff_right₀ hY).mp
    calc
      _ = K*((2*k*Z-k^2*Y)*Y) := by ring
      _ ≤ K*Z^2 := mul_le_mul_of_nonneg_left hSquare hK
      _ ≤ R*Y := hRYY
      _ = _ := by ring
  change 2*(F-2)+K*(2*k*Z-k^2*Y)≤((p:ℝ)-1)*Z
  dsimp [R] at hFinal
  linarith

theorem refined_gap_pointwise (t : ℝ) (h0 : -1≤t) (h1 : t≤1) (p : ℕ) (hp : 15≤p) (k : ℝ) :
    let F := (1+t)^p+(1-t)^p
    let Z := t*((1+t)^p-(1-t)^p)
    2*(F-2)+refinedK p*(2*k*Z-k^2*(F+refinedC p*Z)) ≤ ((p:ℝ)-1)*Z := by
  by_cases ht : 0≤t
  · exact refined_gap_positive t ht h1 p hp k
  · have H := refined_gap_positive (-t) (by linarith) (by linarith) p hp k
    dsimp only at H ⊢
    rw [show 1+(-t)=1-t by ring,show 1-(-t)=1+t by ring,
      show (-t)*((1-t)^p-(1+t)^p)=t*((1+t)^p-(1-t)^p) by ring,
      add_comm ((1-t)^p) ((1+t)^p)] at H
    exact H

end Astra2.GPUnit

namespace Astra2.GPUnit


theorem scaled_refined_diff (u v : ℝ) (hu : 0≤u) (hv : 0≤v)
    (hn : 0<u+v) (p : ℕ) (hp : 15≤p) (k : ℝ) :
    let n := u+v
    let B := (n/2)^p
    let A := u^p+v^p
    let X := (u-v)/n*(u^p-v^p)
    2*(A-2*B)+refinedK p*(2*k*X-k^2*(A+refinedC p*X)) ≤ ((p:ℝ)-1)*X := by
  let n := u+v
  let t := (u-v)/n
  let B := (n/2)^p
  let F := (1+t)^p+(1-t)^p
  let Z := t*((1+t)^p-(1-t)^p)
  let A := u^p+v^p
  let X := (u-v)/n*(u^p-v^p)
  have hn' : 0<n := hn
  have ht0 : -1≤t := by
    apply (le_div_iff₀ hn').2
    dsimp [n];linarith
  have ht1 : t≤1 := by
    apply (div_le_iff₀ hn').2
    dsimp [n];linarith
  have hU : (n/2)*(1+t)=u := by dsimp [t,n];field_simp [hn.ne'];ring
  have hV : (n/2)*(1-t)=v := by dsimp [t,n];field_simp [hn.ne'];ring
  have hUp : B*(1+t)^p=u^p := by dsimp [B];rw [←mul_pow,hU]
  have hVp : B*(1-t)^p=v^p := by dsimp [B];rw [←mul_pow,hV]
  have hF : B*F=A := by dsimp [F,A];rw [mul_add,hUp,hVp]
  have hZ : B*Z=X := by
    dsimp [Z,X]
    rw [show B*(t*((1+t)^p-(1-t)^p))=t*(B*(1+t)^p-B*(1-t)^p) by ring,hUp,hVp]
  have H := refined_gap_pointwise t ht0 ht1 p hp k
  change 2*(F-2)+refinedK p*(2*k*Z-k^2*(F+refinedC p*Z))≤((p:ℝ)-1)*Z at H
  change 2*(A-2*B)+refinedK p*(2*k*X-k^2*(A+refinedC p*X)) ≤ ((p:ℝ)-1)*X
  calc
    _ = B*(2*(F-2)+refinedK p*(2*k*Z-k^2*(F+refinedC p*Z))) := by rw [←hF,←hZ];ring
    _ ≤ B*(((p:ℝ)-1)*Z) := mul_le_mul_of_nonneg_left H (by dsimp [B];positivity)
    _ = _ := by rw [←hZ];ring

end Astra2.GPUnit

namespace Astra2.GPUnit
open Finset
open scoped BigOperators

theorem denominator_power_refined_core (a p : ℕ) (hp : 15≤p) :
    let R : ℝ := ((a+1:ℕ):ℝ)
    (2:ℝ)^p*(1-((p:ℝ)-1)/(2*R)+refinedK p/(2*R*(R+refinedC p)))*
      (∑ i ∈ range (a+1), massWeight a p i)
      ≤ ∑ i ∈ range (a+2), massWeight (a+1) p i := by
  let N := a+1
  let R : ℝ := N
  let c := refinedC p
  let K := refinedK p
  let k := 1/(R+c)
  let B := (R/2)^p
  let W := massWeight N p
  let A (i : ℕ) := deathWeight N p i+birthWeight N p i
  let X (i : ℕ) := (2*(i:ℝ)-R)/R*(deathWeight N p i-birthWeight N p i)
  let S := ∑ i ∈ range (N+1), A i
  let D0 := ∑ i ∈ range N, massWeight a p i
  let D1 := ∑ i ∈ range (N+1), W i
  have hR : 0<R := by dsimp [R,N];positivity
  have hp0 : 0<p := by omega
  have hpR : (15:ℝ)≤p := by exact_mod_cast hp
  have hc : 0≤c := by
    dsimp [c,refinedC]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hRc : 0<R+c := by positivity
  have hpoint (i : ℕ) (hi : i∈range (N+1)) :
      2*(A i-2*B*W i)+K*(2*k*X i-k^2*(A i+c*X i))≤((p:ℝ)-1)*X i := by
    let u : ℝ := i
    let v : ℝ := ((N-i:ℕ):ℝ)
    have hile : i≤N := by have H := mem_range.mp hi;omega
    have hu : 0≤u := by dsimp [u];positivity
    have hv : 0≤v := by dsimp [v];positivity
    have huv : u+v=R := by dsimp [u,v,R];rw [Nat.cast_sub hile];ring
    have hdiff : u-v=2*u-R := by linarith
    have H := scaled_refined_diff u v hu hv (by rw [huv];exact hR) p hp k
    dsimp only at H
    rw [huv,hdiff] at H
    have HW : 0≤W i := by dsimp [W,massWeight];positivity
    have HH := mul_le_mul_of_nonneg_right H HW
    dsimp [u,v] at HH
    dsimp [A,X,W,B,c,K,deathWeight,birthWeight]
    nlinarith [HH]
  have hX : (∑ i ∈ range (N+1), X i)=S/R := by
    calc
      _ = (1/R)*∑ i ∈ range (N+1), (2*(i:ℝ)-R)*(deathWeight N p i-birthWeight N p i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        dsimp [X]
        ring
      _ = (1/R)*S := by dsimp [R,S,A];rw [stationary_second_moment N p hp0]
      _ = S/R := by ring
  have Hsum0 := sum_le_sum (s:=range (N+1)) hpoint
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum] at Hsum0
  change 2*(S-2*B*D1)+K*(2*k*(∑ i ∈ range (N+1), X i)-k^2*(S+c*(∑ i ∈ range (N+1), X i))) ≤
      ((p:ℝ)-1)*(∑ i ∈ range (N+1), X i) at Hsum0
  rw [hX] at Hsum0
  have hlin : 2*k*(S/R)-k^2*(S+c*(S/R))=S/(R*(R+c)) := by
    dsimp [k]
    field_simp [hR.ne',hRc.ne']
    ring
  rw [hlin] at Hsum0
  let M := (2:ℝ)^p*D0
  have hS : S=2*B*M := by
    have H : S=2*R^p*D0 := by dsimp [S,A,R,D0,N];exact rate_total a p hp0
    have hPow : R^p=(2:ℝ)^p*B := by dsimp [B];rw [←mul_pow];congr 1;ring
    rw [H,hPow]
    dsimp [M]
    ring
  rw [hS] at Hsum0
  have hB : 0<B := by dsimp [B];positivity
  change (2:ℝ)^p*(1-((p:ℝ)-1)/(2*R)+K/(2*R*(R+c)))*D0≤D1
  have hGoal : (1-((p:ℝ)-1)/(2*R)+K/(2*R*(R+c)))*M≤D1 := by
    apply (mul_le_mul_iff_right₀ (show 0<4*B by positivity)).mp
    have E : 4*B*((1-((p:ℝ)-1)/(2*R)+K/(2*R*(R+c)))*M)=
        4*B*M-((p:ℝ)-1)*(2*B*M/R)+K*(2*B*M/(R*(R+c))) := by
      field_simp [hR.ne',hRc.ne']
      ring
    rw [E]
    linarith
  dsimp [M] at hGoal
  nlinarith [hGoal]

theorem refined_correction_bound (R : ℝ) (p : ℕ) (hR : 600≤R) (hp : 15≤p) (hp300 : p≤300) :
    refinedK p/(2*R*(R+refinedC p)) ≥ (p:ℝ)*((p:ℝ)-1)/(32*R^2) := by
  let c := refinedC p
  let K := refinedK p
  have hR0 : 0<R := by linarith
  have hpR : (15:ℝ)≤p := by exact_mod_cast hp
  have hpR300 : (p:ℝ)≤300 := by exact_mod_cast hp300
  have hp0 : 0<(p:ℝ) := by linarith
  have hc : 0≤c := by
    dsimp [c,refinedC]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hc50 : c≤50 := by
    dsimp [c,refinedC]
    apply (div_le_iff₀ (show 0<6*(p:ℝ) by positivity)).mpr
    have H := mul_le_mul_of_nonneg_left hpR300 (show 0≤(p:ℝ) by positivity)
    nlinarith
  have hRc : 0<R+c := by positivity
  have hRatio : 12*(R+c)≤13*R := by linarith
  have hPoly : 13*(p:ℝ)^2≤16*((p:ℝ)+1)*((p:ℝ)-2) := by nlinarith [sq_nonneg ((p:ℝ)-15)]
  have hK : 13*(p:ℝ)*((p:ℝ)-1)≤192*K := by
    have H := mul_le_mul_of_nonneg_right hPoly (show 0≤(p:ℝ)-1 by linarith)
    apply (mul_le_mul_iff_right₀ hp0).mp
    dsimp [K,refinedK,c,refinedC]
    field_simp [hp0.ne']
    nlinarith
  have H1 := mul_le_mul_of_nonneg_left hRatio (show 0≤(p:ℝ)*((p:ℝ)-1) from mul_nonneg (by positivity) (by linarith))
  have H2 := mul_le_mul_of_nonneg_right hK hR0.le
  have H : (p:ℝ)*((p:ℝ)-1)*(R+c)≤16*K*R := by nlinarith
  change (p:ℝ)*((p:ℝ)-1)/(32*R^2)≤K/(2*R*(R+c))
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right H (show 0≤2*R by positivity)]

theorem denominator_power_refined (a p : ℕ) (ha : 599≤a) (hp : 15≤p) (hp300 : p≤300) :
    let R : ℝ := ((a+1:ℕ):ℝ)
    (2:ℝ)^p*(1-((p:ℝ)-1)/(2*R)+(p:ℝ)*((p:ℝ)-1)/(32*R^2))*
      (∑ i ∈ range (a+1), massWeight a p i)
      ≤ ∑ i ∈ range (a+2), massWeight (a+1) p i := by
  let R : ℝ := ((a+1:ℕ):ℝ)
  have hR : 600≤R := by dsimp [R];exact_mod_cast (show 600≤a+1 by omega)
  have H := denominator_power_refined_core a p hp
  have HC := refined_correction_bound R p hR hp hp300
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (sum_nonneg (fun i _ => by dsimp [massWeight];positivity))) H

end Astra2.GPUnit

namespace Astra2.GPUnit

theorem critical_coeff_cmp_moment (n : ℝ) (hn : 600 ≤ n) (p : ℕ)
    (hp : 15 ≤ p) (hcut : 225*(p:ℝ)*((p:ℝ)-1)≤1196*n) :
    (2-1/n)^p+12*(p:ℝ)/(7*n)+1/n^p <
      (2:ℝ)^p*(1-((p:ℝ)-1)/(2*n)+(p:ℝ)*((p:ℝ)-1)/(32*n^2)) := by
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hpn : (15:ℝ)≤p := by exact_mod_cast hp
  have hT := critical_T_upper n hn1 p
  have hnPow : n ≤ n^p := by
    simpa using pow_le_pow_right₀ hn1 (show 1≤p by omega)
  have hInv : 1/n^p ≤ 1/n := one_div_le_one_div_of_le hn0 hnPow
  have hnon : 0 ≤ (16-32/600:ℝ)*n-3*(p:ℝ)*((p:ℝ)-1) := by linarith
  have hgap : (2:ℝ)^p/(600*n) ≤
      (2:ℝ)^p*(1-((p:ℝ)-1)/(2*n)+(p:ℝ)*((p:ℝ)-1)/(32*n^2))-
      (2:ℝ)^p*(1-(p:ℝ)/(2*n)+((p:ℝ)*((p:ℝ)-1))/(8*n^2)) := by
    apply (mul_le_mul_iff_right₀ (show 0<32*n^2 by positivity)).mp
    field_simp [hn0.ne']
    nlinarith [mul_nonneg hnon (show 0≤(2:ℝ)^p by positivity)]
  have hM : (2*(p:ℝ)+1)/n < (2:ℝ)^p/(600*n) := by
    have H := div_lt_div_of_pos_right (power_margin600 p hp) hn0
    calc
      _ < ((2:ℝ)^p/600)/n := H
      _ = _ := by ring
  have hP : 12*(p:ℝ)/(7*n)+1/n^p ≤ (2*(p:ℝ)+1)/n := by
    have H : 12*(p:ℝ)/(7*n) ≤ 2*(p:ℝ)/n := by
      apply (mul_le_mul_iff_right₀ hn0).mp
      field_simp [hn0.ne']
      linarith
    calc
      _ ≤ 2*(p:ℝ)/n+1/n := add_le_add H hInv
      _ = _ := by ring
  linarith

theorem critical_descent_moment (r p : ℕ) (hr : 599 ≤ r)
    (hp4 : 4 ≤ p) (hp300 : p≤300) (hcut : 225*p*(p-1)≤1196*(r+1)) :
    unitRatio (3*r+1) p (r+1) < unitRatio (3*r+1) p r := by
  by_cases hp : 15≤p
  · let N : ℝ := (r:ℝ)+1
    let T : ℝ := (2*(r:ℝ)+1)/N
    let A := T^p+12*(p:ℝ)/(7*N)+1/N^p
    let B := (2:ℝ)^p*(1-((p:ℝ)-1)/(2*N)+(p:ℝ)*((p:ℝ)-1)/(32*N^2))
    let P0 := prefixMass (3*r+1) p r
    let P1 := prefixMass (3*r+1) p (r+1)
    let D0 := prefixMass r p r
    let D1 := prefixMass (r+1) p (r+1)
    have hN : 600 ≤ N := by dsimp [N]; exact_mod_cast (show 600≤r+1 by omega)
    have hT : T=2-1/N := by
      dsimp [T]
      have hn0 : N ≠ 0 := by linarith
      field_simp [hn0]
      dsimp [N]
      ring
    have hA : P1 ≤ A*P0 := by
      exact critical_prefix_upper r p (by omega) hp4
    have hB : B*D0 ≤ D1 := by
      simpa [B,D0,D1,prefixMass,N,Nat.cast_add] using denominator_power_refined r p hr hp hp300
    have hcmp : A<B := by
      dsimp [A,B]
      rw [hT]
      apply critical_coeff_cmp_moment N hN p hp
      have Hc : ((225*p*(p-1):ℕ):ℝ) ≤ ((1196*(r+1):ℕ):ℝ) := by exact_mod_cast hcut
      push_cast [Nat.cast_sub (show 1≤p by omega)] at Hc
      dsimp [N]
      linarith
    have hd0 : 0<D0 := prefixMass_pos r p r
    have hd1 : 0<D1 := prefixMass_pos (r+1) p (r+1)
    have hp0 : 0<P0 := prefixMass_pos (3*r+1) p r
    change P1/D1 < P0/D0
    rw [div_lt_div_iff₀ hd1 hd0]
    calc
      _ ≤ (A*P0)*D0 := mul_le_mul_of_nonneg_right hA hd0.le
      _ = A*(P0*D0) := by ring
      _ < B*(P0*D0) := mul_lt_mul_of_pos_right hcmp (mul_pos hp0 hd0)
      _ = (B*D0)*P0 := by ring
      _ ≤ D1*P0 := mul_le_mul_of_nonneg_right hB hp0.le
      _ = _ := by ring


  · have H : p*(p-1)≤2*(r+1) :=
      (Nat.mul_le_mul (show p≤14 by omega) (show p-1≤13 by omega)).trans (by omega)
    exact critical_descent_dynamic r p (by omega) hp4 H

end Astra2.GPUnit

namespace Astra2.GPUnit


theorem parity_ratio_lower (t : ℝ) (h0 : 0≤t) (h1 : t≤1) (p : ℕ) :
    let F := (1+t)^p+(1-t)^p
    let G := (1+t)^p-(1-t)^p
    (p:ℝ)*t*F ≤ (1+(p:ℝ)*((p:ℝ)-1)/2*t^2)*G := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    let F := (1+t)^p+(1-t)^p
    let G := (1+t)^p-(1-t)^p
    let P := (p:ℝ)*((p:ℝ)-1)/2
    change (p:ℝ)*t*F≤(1+P*t^2)*G at ih
    have H := (even_diff_coupled t h0 h1 p).2.1
    change G≤(p:ℝ)*t*F at H
    have hF : (1+t)^(p+1)+(1-t)^(p+1)=F+t*G := by dsimp [F,G];simp only [pow_succ];ring
    have hG : (1+t)^(p+1)-(1-t)^(p+1)=G+t*F := by dsimp [F,G];simp only [pow_succ];ring
    have hP : 0≤P := by
      by_cases hp : p=0
      · simp [P,hp]
      · have hp' : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
        dsimp [P]
        exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
    have hF0 : 0≤F := by dsimp [F];positivity
    have hRest : 0≤(P+(p:ℝ))*t^3*F-t^2*G := by
      have HH := mul_le_mul_of_nonneg_left H (sq_nonneg t)
      nlinarith [mul_nonneg (mul_nonneg hP (pow_nonneg h0 3)) hF0]
    change ((p+1:ℕ):ℝ)*t*((1+t)^(p+1)+(1-t)^(p+1))≤
      (1+((p+1:ℕ):ℝ)*(((p+1:ℕ):ℝ)-1)/2*t^2)*((1+t)^(p+1)-(1-t)^(p+1))
    rw [hF,hG]
    push_cast
    have E : (1+((p:ℝ)+1)*((p:ℝ)+1-1)/2*t^2)*(G+t*F)-
      ((p:ℝ)+1)*t*(F+t*G)=
      ((1+P*t^2)*G-(p:ℝ)*t*F)+((P+(p:ℝ))*t^3*F-t^2*G) := by dsimp [P];ring
    exact sub_nonneg.mp (by rw [E];exact add_nonneg (sub_nonneg.mpr ih) hRest)

theorem parity_ratio_bounds (t : ℝ) (h0 : -1≤t) (h1 : t≤1) (p : ℕ) :
    let F := (1+t)^p+(1-t)^p
    let Z := t*((1+t)^p-(1-t)^p)
    Z≤(p:ℝ)*t^2*F ∧ (p:ℝ)*t^2*F≤(1+(p:ℝ)*((p:ℝ)-1)/2*t^2)*Z := by
  by_cases ht : 0≤t
  · have H := (even_diff_coupled t ht h1 p).2.1
    have HL := parity_ratio_lower t ht h1 p
    dsimp only at H HL ⊢
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left H ht]
    · nlinarith [mul_le_mul_of_nonneg_left HL ht]
  · have H := (even_diff_coupled (-t) (by linarith) (by linarith) p).2.1
    have HL := parity_ratio_lower (-t) (by linarith) (by linarith) p
    have HH := mul_le_mul_of_nonneg_left H (show 0≤-t by linarith)
    have HH' := mul_le_mul_of_nonneg_left HL (show 0≤-t by linarith)
    dsimp only at HH HH' ⊢
    rw [show 1+(-t)=1-t by ring,show 1-(-t)=1+t by ring] at HH HH'
    constructor <;> nlinarith

theorem scaled_parity_ratio (u v : ℝ) (hu : 0≤u) (hv : 0≤v)
    (hn : 0<u+v) (p : ℕ) :
    let n := u+v
    let z := u-v
    let A := u^p+v^p
    let X := z*(u^p-v^p)
    n*X≤(p:ℝ)*z^2*A ∧
      (p:ℝ)*n*z^2*A≤(n^2+(p:ℝ)*((p:ℝ)-1)/2*z^2)*X := by
  let n := u+v
  let z := u-v
  let t := z/n
  let B := (n/2)^p
  let F := (1+t)^p+(1-t)^p
  let Z := t*((1+t)^p-(1-t)^p)
  let A := u^p+v^p
  let X := z*(u^p-v^p)
  have hn' : 0<n := hn
  have ht0 : -1≤t := by apply (le_div_iff₀ hn').2;dsimp [n,z];linarith
  have ht1 : t≤1 := by apply (div_le_iff₀ hn').2;dsimp [n,z];linarith
  have hU : (n/2)*(1+t)=u := by dsimp [t,n,z];field_simp [hn.ne'];ring
  have hV : (n/2)*(1-t)=v := by dsimp [t,n,z];field_simp [hn.ne'];ring
  have hUp : B*(1+t)^p=u^p := by dsimp [B];rw [←mul_pow,hU]
  have hVp : B*(1-t)^p=v^p := by dsimp [B];rw [←mul_pow,hV]
  have hF : B*F=A := by dsimp [F,A];rw [mul_add,hUp,hVp]
  have hZ : n*B*Z=X := by
    dsimp [Z,X]
    rw [show n*B*(t*((1+t)^p-(1-t)^p))=(n*t)*(B*(1+t)^p-B*(1-t)^p) by ring,hUp,hVp]
    have H : n*t=z := by dsimp [t];field_simp [hn'.ne']
    rw [H]
  have H := parity_ratio_bounds t ht0 ht1 p
  change Z≤(p:ℝ)*t^2*F ∧ (p:ℝ)*t^2*F≤(1+(p:ℝ)*((p:ℝ)-1)/2*t^2)*Z at H
  change n*X≤(p:ℝ)*z^2*A ∧
      (p:ℝ)*n*z^2*A≤(n^2+(p:ℝ)*((p:ℝ)-1)/2*z^2)*X
  constructor
  · calc
      _ = (n^2*B)*Z := by rw [←hZ];ring
      _ ≤ (n^2*B)*((p:ℝ)*t^2*F) := mul_le_mul_of_nonneg_left H.1 (by dsimp [B];positivity)
      _ = _ := by rw [←hF];dsimp [t];field_simp [hn'.ne'] <;> ring
  · calc
      _ = (n^3*B)*((p:ℝ)*t^2*F) := by rw [←hF];dsimp [t];field_simp [hn'.ne'] <;> ring
      _ ≤ (n^3*B)*((1+(p:ℝ)*((p:ℝ)-1)/2*t^2)*Z) :=
        mul_le_mul_of_nonneg_left H.2 (by dsimp [B];positivity)
      _ = _ := by rw [←hZ];dsimp [t];field_simp [hn'.ne'] <;> ring

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem stationary_sixth_moment (n p : ℕ) (hp : 0 < p) :
    (∑ i ∈ range (n+1),
      (6*((i:ℝ)-(n:ℝ)/2)^5+20*((i:ℝ)-(n:ℝ)/2)^3+6*((i:ℝ)-(n:ℝ)/2))*
        (deathWeight n p i-birthWeight n p i)) =
    ∑ i ∈ range (n+1),
      (15*((i:ℝ)-(n:ℝ)/2)^4+15*((i:ℝ)-(n:ℝ)/2)^2+1)*(deathWeight n p i+birthWeight n p i) := by
  let x (i : ℕ) : ℝ := (i:ℝ)-(n:ℝ)/2
  let L (i : ℕ) : ℝ := 6*(x i)^5+20*(x i)^3+6*x i
  let R (i : ℕ) : ℝ := 15*(x i)^4+15*(x i)^2+1
  have H :
      (∑ i ∈ range n, (L i+R i)*birthWeight n p i) =
      ∑ i ∈ range n, (L (i+1)-R (i+1))*deathWeight n p (i+1) := by
    apply sum_congr rfl
    intro i hi
    rw [birth_death_balance]
    dsimp [L,R,x]
    push_cast
    ring
  have HB :
      (∑ i ∈ range (n+1), (L i+R i)*birthWeight n p i) =
      ∑ i ∈ range n, (L i+R i)*birthWeight n p i := by
    rw [sum_range_succ]
    simp [birthWeight,hp.ne']
  have HA :
      (∑ i ∈ range (n+1), (L i-R i)*deathWeight n p i) =
      ∑ i ∈ range n, (L (i+1)-R (i+1))*deathWeight n p (i+1) := by
    rw [sum_range_succ']
    simp [deathWeight,hp.ne']
  have hzero :
      ∑ i ∈ range (n+1), ((L i-R i)*deathWeight n p i-
                           (L i+R i)*birthWeight n p i) = 0 := by
    rw [sum_sub_distrib,HA,HB,H,sub_self]
  change ∑ i ∈ range (n+1), L i*(deathWeight n p i-birthWeight n p i) =
    ∑ i ∈ range (n+1), R i*(deathWeight n p i+birthWeight n p i)
  calc
    _ = (∑ i ∈ range (n+1), ((L i-R i)*deathWeight n p i-
                            (L i+R i)*birthWeight n p i)) +
        ∑ i ∈ range (n+1), R i*(deathWeight n p i+birthWeight n p i) := by
          rw [←sum_add_distrib]
          apply sum_congr rfl
          intro i hi
          ring
    _ = _ := by rw [hzero,zero_add]

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

def unitCenter (n i : ℕ) : ℝ := 2*(i:ℝ)-n
def rateA (n p h : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), (unitCenter n i)^h*(deathWeight n p i+birthWeight n p i)
def rateX (n p h : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), (unitCenter n i)^h*(deathWeight n p i-birthWeight n p i)

theorem rateA_even_nonneg (n p h : ℕ) (H : Even h) : 0≤rateA n p h := by
  apply sum_nonneg
  intro i hi
  exact mul_nonneg (H.pow_nonneg _) (by unfold deathWeight birthWeight massWeight;positivity)

theorem raw_rate_X1 (n p : ℕ) (hp : 0<p) : rateX n p 1=rateA n p 0 := by
  simpa [rateX,rateA,unitCenter] using stationary_second_moment n p hp

theorem raw_rate_X3 (n p : ℕ) (hp : 0<p) :
    rateX n p 3=3*rateA n p 2-2*rateA n p 0 := by
  let L (i : ℕ) : ℝ := 4*((i:ℝ)-(n:ℝ)/2)^3+4*((i:ℝ)-(n:ℝ)/2)
  let R (i : ℕ) : ℝ := 6*((i:ℝ)-(n:ℝ)/2)^2+1
  have HL : 2*(∑ i ∈ range (n+1), L i*(deathWeight n p i-birthWeight n p i))=
        rateX n p 3+4*rateX n p 1 := by
    unfold rateX
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    dsimp [L,unitCenter]
    ring
  have HR : 2*(∑ i ∈ range (n+1), R i*(deathWeight n p i+birthWeight n p i))=
        3*rateA n p 2+2*rateA n p 0 := by
    unfold rateA
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    dsimp [R,unitCenter]
    ring
  dsimp [L] at HL
  rw [stationary_fourth_moment n p hp] at HL
  have H := HL.symm.trans HR
  linarith [raw_rate_X1 n p hp]

theorem raw_rate_X5 (n p : ℕ) (hp : 0<p) :
    rateX n p 5=5*rateA n p 4-20*rateA n p 2+16*rateA n p 0 := by
  let L (i : ℕ) : ℝ := 6*((i:ℝ)-(n:ℝ)/2)^5+20*((i:ℝ)-(n:ℝ)/2)^3+6*((i:ℝ)-(n:ℝ)/2)
  let R (i : ℕ) : ℝ := 15*((i:ℝ)-(n:ℝ)/2)^4+15*((i:ℝ)-(n:ℝ)/2)^2+1
  have HL : 16*(∑ i ∈ range (n+1), L i*(deathWeight n p i-birthWeight n p i))=
        3*rateX n p 5+40*rateX n p 3+48*rateX n p 1 := by
    unfold rateX
    rw [mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    dsimp [L,unitCenter]
    ring
  have HR : 16*(∑ i ∈ range (n+1), R i*(deathWeight n p i+birthWeight n p i))=
        15*rateA n p 4+60*rateA n p 2+16*rateA n p 0 := by
    unfold rateA
    rw [mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    dsimp [R,unitCenter]
    ring
  dsimp [L] at HL
  rw [stationary_sixth_moment n p hp] at HL
  have H := HL.symm.trans HR
  linarith [raw_rate_X1 n p hp,raw_rate_X3 n p hp]

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem raw_rate_ratio_point (n p i : ℕ) (hn : 0<n) (hi : i≤n) :
    let N := (n:ℝ)
    let z := unitCenter n i
    let A := deathWeight n p i+birthWeight n p i
    let X := z*(deathWeight n p i-birthWeight n p i)
    N*X≤(p:ℝ)*z^2*A ∧
      (p:ℝ)*N*z^2*A≤(N^2+(p:ℝ)*((p:ℝ)-1)/2*z^2)*X := by
  let u : ℝ := i
  let v : ℝ := ((n-i:ℕ):ℝ)
  let N := (n:ℝ)
  let z := unitCenter n i
  let W := massWeight n p i
  have hu : 0≤u := by dsimp [u];positivity
  have hv : 0≤v := by dsimp [v];positivity
  have hN : 0<N := by dsimp [N];exact_mod_cast hn
  have huv : u+v=N := by dsimp [u,v,N];rw [Nat.cast_sub hi];ring
  have hz : u-v=z := by dsimp [u,v,z,unitCenter];rw [Nat.cast_sub hi];ring
  have H := scaled_parity_ratio u v hu hv (by rw [huv];exact hN) p
  dsimp only at H
  rw [huv,hz] at H
  have hW : 0≤W := by dsimp [W,massWeight];positivity
  have H1 := mul_le_mul_of_nonneg_right H.1 hW
  have H2 := mul_le_mul_of_nonneg_right H.2 hW
  change N*(z*(deathWeight n p i-birthWeight n p i))≤
      (p:ℝ)*z^2*(deathWeight n p i+birthWeight n p i) ∧
    (p:ℝ)*N*z^2*(deathWeight n p i+birthWeight n p i)≤
      (N^2+(p:ℝ)*((p:ℝ)-1)/2*z^2)*(z*(deathWeight n p i-birthWeight n p i))
  dsimp [u,v,W] at H1 H2
  unfold deathWeight birthWeight
  exact ⟨by nlinarith [H1],by nlinarith [H2]⟩

theorem raw_rate_ratio_sum (n p : ℕ) (hn : 0<n) :
    let N := (n:ℝ)
    let P := (p:ℝ)*((p:ℝ)-1)/2
    N*rateX n p 1≤(p:ℝ)*rateA n p 2 ∧
    (p:ℝ)*N*rateA n p 2≤N^2*rateX n p 1+P*rateX n p 3 ∧
    (p:ℝ)*N*rateA n p 4≤N^2*rateX n p 3+P*rateX n p 5 := by
  let N := (n:ℝ)
  let P := (p:ℝ)*((p:ℝ)-1)/2
  let z := unitCenter n
  let A (i : ℕ) := deathWeight n p i+birthWeight n p i
  let X (i : ℕ) := z i*(deathWeight n p i-birthWeight n p i)
  have H (i : ℕ) (hi : i∈range (n+1)) :
      N*X i≤(p:ℝ)*(z i)^2*A i ∧
      (p:ℝ)*N*(z i)^2*A i≤(N^2+P*(z i)^2)*X i :=
    raw_rate_ratio_point n p i hn (by have HH:=mem_range.mp hi;omega)
  change N*rateX n p 1≤(p:ℝ)*rateA n p 2 ∧
    (p:ℝ)*N*rateA n p 2≤N^2*rateX n p 1+P*rateX n p 3 ∧
    (p:ℝ)*N*rateA n p 4≤N^2*rateX n p 3+P*rateX n p 5
  constructor
  · calc
      _ = ∑ i ∈ range (n+1), N*X i := by
        unfold rateX;rw [mul_sum];apply sum_congr rfl;intro i hi;dsimp [X,z];ring
      _ ≤ ∑ i ∈ range (n+1), (p:ℝ)*(z i)^2*A i := sum_le_sum (fun i hi => (H i hi).1)
      _ = _ := by
        unfold rateA;rw [mul_sum];apply sum_congr rfl;intro i hi;dsimp [A,z];ring
  · constructor
    · calc
        _ = ∑ i ∈ range (n+1), (p:ℝ)*N*(z i)^2*A i := by
          unfold rateA;rw [mul_sum];apply sum_congr rfl;intro i hi;dsimp [A,z];ring
        _ ≤ ∑ i ∈ range (n+1), (N^2+P*(z i)^2)*X i := sum_le_sum (fun i hi => (H i hi).2)
        _ = _ := by
          unfold rateX;rw [mul_sum,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i hi;dsimp [X,z];ring
    · calc
        _ = ∑ i ∈ range (n+1), (z i)^2*((p:ℝ)*N*(z i)^2*A i) := by
          unfold rateA;rw [mul_sum];apply sum_congr rfl;intro i hi;dsimp [A,z];ring
        _ ≤ ∑ i ∈ range (n+1), (z i)^2*((N^2+P*(z i)^2)*X i) :=
          sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (H i hi).2 (sq_nonneg _))
        _ = _ := by
          unfold rateX;rw [mul_sum,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i hi;dsimp [X,z];ring

end Astra2.GPUnit

namespace Astra2.GPUnit


theorem sixth_scalar_bound (N p S A2 A4 X3 X5 c : ℝ)
    (hN : 0<N) (hp : 15≤p) (hpN : 25*p≤N)
    (hS : 0≤S) (hA2 : 0≤A2) (hA4 : 0≤A4)
    (hc : 0≤c) (hcP : c≤p/6)
    (hX3 : X3=3*A2-2*S) (hX5 : X5=5*A4-20*A2+16*S)
    (h1 : N*S≤p*A2)
    (h2 : p*N*A2≤N^2*S+(p*(p-1)/2)*X3)
    (h3 : p*N*A4≤N^2*X3+(p*(p-1)/2)*X5) :
    2*p*N^2*X3-p^2*N*A4-c*p^2*X5≥2*N^3*S := by
  let P := p*(p-1)/2
  have hp0 : 0<p := by linarith
  have hP0 : 0≤P := by dsimp [P];exact div_nonneg (mul_nonneg hp0.le (by linarith)) (by norm_num)
  have hPbound : P≤p^2/2 := by dsimp [P];nlinarith only [hp]
  have hP25 : 50*P≤p*N := by
    dsimp [P]
    nlinarith only [mul_le_mul_of_nonneg_left hpN hp0.le,hp]
  have hpN25 : p≤N/25 := by linarith
  have hp3 : p^3≤(N/25)^3 := pow_le_pow_left₀ hp0.le hpN25 3
  have hp2 : p^2≤(N/25)^2 := pow_le_pow_left₀ hp0.le hpN25 2
  change p*N*A2≤N^2*S+P*X3 at h2
  change p*N*A4≤N^2*X3+P*X5 at h3
  have hA2core : (p*N-3*P)*A2≤N^2*S := by
    rw [hX3] at h2
    nlinarith only [h2,mul_nonneg hP0 hS]
  have hA2coef : (47/50:ℝ)*p*N≤p*N-3*P := by linarith only [hP25]
  have hA2upper : p*A2≤(50/47:ℝ)*N*S := by
    apply (mul_le_mul_iff_right₀ hN).mp
    have H := mul_le_mul_of_nonneg_right hA2coef hA2
    nlinarith only [hA2core,H]
  have hA4core : (p*N-5*P)*A4≤3*N^2*A2+16*P*S := by
    rw [hX3,hX5] at h3
    nlinarith only [h3,mul_nonneg hP0 hA2,mul_nonneg (sq_nonneg N) hS]
  have hA4coef : (9/10:ℝ)*p*N≤p*N-5*P := by linarith only [hP25]
  have hA4base : (9/10:ℝ)*p^2*N*A4≤3*p*N^2*A2+16*P*p*S := by
    have H := (mul_le_mul_of_nonneg_right hA4coef hA4).trans hA4core
    nlinarith only [mul_le_mul_of_nonneg_left H hp0.le]
  have hVA : 3*p*N^2*A2≤(150/47:ℝ)*N^3*S := by
    have H := mul_le_mul_of_nonneg_left hA2upper (show 0≤3*N^2 by positivity)
    nlinarith only [H]
  have hPB : 16*P*p≤(8/15625:ℝ)*N^3 := by
    have H := mul_le_mul_of_nonneg_right hPbound hp0.le
    nlinarith only [H,hp3]
  have hVB : 16*P*p*S≤(8/15625:ℝ)*N^3*S := mul_le_mul_of_nonneg_right hPB hS
  have hV : p^2*A4≤(18/5:ℝ)*N^2*S := by
    apply (mul_le_mul_iff_right₀ hN).mp
    nlinarith only [hA4base,hVA,hVB,mul_nonneg (show 0≤N^3 by positivity) hS]
  have hX5up : X5≤5*A4+16*S := by linarith
  have hcN : c≤N/150 := by linarith
  have hX5a : 5*c*p^2*A4≤18*c*N^2*S := by
    nlinarith only [mul_le_mul_of_nonneg_left hV (show 0≤5*c by positivity)]
  have hX5b : 18*c*N^2*S≤(18/150:ℝ)*N^3*S := by
    nlinarith only [mul_le_mul_of_nonneg_right hcN (show 0≤18*N^2*S by positivity)]
  have hX5c : 16*c*p^2*S≤(16/(150*625):ℝ)*N^3*S := by
    have H := mul_le_mul hcN hp2 (sq_nonneg p) (show 0≤N/150 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right H (show 0≤16*S by positivity)]
  have hX5upper : c*p^2*X5≤(1/8:ℝ)*N^3*S := by
    have H := mul_le_mul_of_nonneg_left hX5up (show 0≤c*p^2 by positivity)
    nlinarith only [H,hX5a,hX5b,hX5c,mul_nonneg (show 0≤N^3 by positivity) hS]
  have hX3low : (146/25:ℝ)*N^3*S≤2*p*N^2*X3 := by
    have H1 := mul_le_mul_of_nonneg_left h1 (show 0≤6*N^2 by positivity)
    have H2 := mul_le_mul_of_nonneg_right hpN25 (show 0≤4*N^2*S by positivity)
    rw [hX3]
    nlinarith only [H1,H2]
  have H := mul_le_mul_of_nonneg_left hV hN.le
  nlinarith only [hX3low,hX5upper,H,mul_nonneg (show 0≤N^3 by positivity) hS]

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem denominator_power_sixth_core (a p : ℕ) (hp : 15≤p) (hpN : 25*p≤a+1) :
    let R : ℝ := ((a+1:ℕ):ℝ)
    (2:ℝ)^p*(1-((p:ℝ)-1)/(2*R)+refinedK p/R^2)*
      (∑ i ∈ range (a+1), massWeight a p i)
      ≤ ∑ i ∈ range (a+2), massWeight (a+1) p i := by
  let N := a+1
  let R : ℝ := N
  let c := refinedC p
  let K := refinedK p
  let B := (R/2)^p
  let z := unitCenter N
  let k (i : ℕ) := (p:ℝ)*(z i)^2/R^2
  let W := massWeight N p
  let A (i : ℕ) := deathWeight N p i+birthWeight N p i
  let X (i : ℕ) := (z i)/R*(deathWeight N p i-birthWeight N p i)
  let S := ∑ i ∈ range (N+1), A i
  let D0 := ∑ i ∈ range N, massWeight a p i
  let D1 := ∑ i ∈ range (N+1), W i
  let Corr := ∑ i ∈ range (N+1), (2*k i*X i-(k i)^2*(A i+c*X i))
  have hR : 0<R := by dsimp [R,N];positivity
  have hp0 : 0<p := by omega
  have hpR : (15:ℝ)≤p := by exact_mod_cast hp
  have hpNR : 25*(p:ℝ)≤R := by dsimp [R,N];exact_mod_cast hpN
  have hc : 0≤c := by
    dsimp [c,refinedC]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hcP : c≤(p:ℝ)/6 := by
    dsimp [c,refinedC]
    apply (div_le_iff₀ (show 0<6*(p:ℝ) by positivity)).mpr
    nlinarith
  have hK : 0≤K := by dsimp [K,refinedK];positivity
  have hS0 : 0≤S := by
    apply sum_nonneg
    intro i hi
    dsimp [A,deathWeight,birthWeight,massWeight]
    positivity
  have hpoint (i : ℕ) (hi : i∈range (N+1)) :
      2*(A i-2*B*W i)+K*(2*k i*X i-(k i)^2*(A i+c*X i))≤((p:ℝ)-1)*X i := by
    let u : ℝ := i
    let v : ℝ := ((N-i:ℕ):ℝ)
    have hile : i≤N := by have H := mem_range.mp hi;omega
    have hu : 0≤u := by dsimp [u];positivity
    have hv : 0≤v := by dsimp [v];positivity
    have huv : u+v=R := by dsimp [u,v,R];rw [Nat.cast_sub hile];ring
    have hdiff : u-v=z i := by dsimp [u,v,z,unitCenter];rw [Nat.cast_sub hile];ring
    have H := scaled_refined_diff u v hu hv (by rw [huv];exact hR) p hp (k i)
    dsimp only at H
    rw [huv,hdiff] at H
    have HW : 0≤W i := by dsimp [W,massWeight];positivity
    have HH := mul_le_mul_of_nonneg_right H HW
    dsimp [u,v] at HH
    dsimp [A,X,W,B,c,K,deathWeight,birthWeight]
    nlinarith [HH]
  have hX : (∑ i ∈ range (N+1), X i)=S/R := by
    calc
      _ = (1/R)*∑ i ∈ range (N+1), (2*(i:ℝ)-R)*(deathWeight N p i-birthWeight N p i) := by
        rw [mul_sum];apply sum_congr rfl;intro i hi
        dsimp [X,z,unitCenter,R];ring
      _ = (1/R)*S := by dsimp [R,S,A];rw [stationary_second_moment N p hp0]
      _ = S/R := by ring
  have hS_eq : rateA N p 0=S := by simp [rateA,S,A]
  have hX1 : rateX N p 1=S := by rw [raw_rate_X1 N p hp0,hS_eq]
  have hX3 : rateX N p 3=3*rateA N p 2-2*S := by rw [raw_rate_X3 N p hp0,hS_eq]
  have hX5 : rateX N p 5=5*rateA N p 4-20*rateA N p 2+16*S := by rw [raw_rate_X5 N p hp0,hS_eq]
  have H := raw_rate_ratio_sum N p (by dsimp [N];omega)
  dsimp only at H
  rw [hX1] at H
  have hA2 : 0≤rateA N p 2 := rateA_even_nonneg N p 2 (by decide)
  have hA4 : 0≤rateA N p 4 := rateA_even_nonneg N p 4 (by decide)
  have hCorrRaw := sixth_scalar_bound R (p:ℝ) S (rateA N p 2) (rateA N p 4)
      (rateX N p 3) (rateX N p 5) c hR hpR hpNR hS0 hA2 hA4 hc hcP
      hX3 hX5 H.1 H.2.1 H.2.2
  have hCorrEq : Corr=2*(p:ℝ)/R^3*rateX N p 3-(p:ℝ)^2/R^4*rateA N p 4-
      c*(p:ℝ)^2/R^5*rateX N p 5 := by
    unfold Corr rateX rateA
    rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    dsimp [k,X,A,z]
    field_simp [hR.ne']
    ring
  have hCorr : 2*S/R^2≤Corr := by
    apply (mul_le_mul_iff_right₀ (show 0<R^5 by positivity)).mp
    have E : Corr*R^5=2*(p:ℝ)*R^2*rateX N p 3-
        (p:ℝ)^2*R*rateA N p 4-c*(p:ℝ)^2*rateX N p 5 := by
      rw [hCorrEq];field_simp [hR.ne'] <;> ring
    have E' : (2*S/R^2)*R^5=2*R^3*S := by field_simp [hR.ne'] <;> ring
    rw [mul_comm (R^5) _,mul_comm (R^5) Corr,E,E']
    exact hCorrRaw
  have Hsum0 := sum_le_sum (s:=range (N+1)) hpoint
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum] at Hsum0
  have Hsum : 2*(S-2*B*D1)+K*Corr≤((p:ℝ)-1)*(S/R) := by
    have E : Corr=(∑ i ∈ range (N+1), (2*k i*X i))-
        ∑ i ∈ range (N+1), (k i)^2*(A i+c*X i) := by
      dsimp [Corr];rw [sum_sub_distrib]
    change 2*(S-2*B*D1)+K*((∑ i ∈ range (N+1), (2*k i*X i))-
      ∑ i ∈ range (N+1), (k i)^2*(A i+c*X i))≤
      ((p:ℝ)-1)*(∑ i ∈ range (N+1), X i) at Hsum0
    rw [←E,hX] at Hsum0
    exact Hsum0
  have Hsum1 : 2*(S-2*B*D1)+K*(2*S/R^2)≤((p:ℝ)-1)*(S/R) := by
    calc
      _ ≤ 2*(S-2*B*D1)+K*Corr := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hCorr hK)
      _ ≤ _ := Hsum
  let M := (2:ℝ)^p*D0
  have hS : S=2*B*M := by
    have HT : S=2*R^p*D0 := by dsimp [S,A,R,D0,N];exact rate_total a p hp0
    have hPow : R^p=(2:ℝ)^p*B := by dsimp [B];rw [←mul_pow];congr 1;ring
    rw [HT,hPow];dsimp [M];ring
  rw [hS] at Hsum1
  have hB : 0<B := by dsimp [B];positivity
  change (2:ℝ)^p*(1-((p:ℝ)-1)/(2*R)+K/R^2)*D0≤D1
  have hGoal : (1-((p:ℝ)-1)/(2*R)+K/R^2)*M≤D1 := by
    apply (mul_le_mul_iff_right₀ (show 0<4*B by positivity)).mp
    have E : 4*B*((1-((p:ℝ)-1)/(2*R)+K/R^2)*M)=
        4*B*M-((p:ℝ)-1)*(2*B*M/R)+K*(2*(2*B*M)/R^2) := by
      field_simp [hR.ne'] <;> ring
    rw [E]
    linarith
  dsimp [M] at hGoal
  nlinarith [hGoal]

theorem refinedK_lower (p : ℕ) (hp : 15≤p) : (p:ℝ)*((p:ℝ)-1)/13≤refinedK p := by
  have hpR : (15:ℝ)≤p := by exact_mod_cast hp
  have hp0 : 0<(p:ℝ) := by linarith
  have HP : 12*(p:ℝ)^2≤13*((p:ℝ)+1)*((p:ℝ)-2) := by nlinarith [sq_nonneg ((p:ℝ)-15)]
  have H := mul_le_mul_of_nonneg_right HP (show 0≤(p:ℝ)-1 by linarith)
  apply (mul_le_mul_iff_right₀ hp0).mp
  dsimp [refinedK,refinedC]
  field_simp [hp0.ne']
  nlinarith

theorem denominator_power_sixth (a p : ℕ) (hp : 15≤p) (hpN : 25*p≤a+1) :
    let R : ℝ := ((a+1:ℕ):ℝ)
    (2:ℝ)^p*(1-((p:ℝ)-1)/(2*R)+(p:ℝ)*((p:ℝ)-1)/(13*R^2))*
      (∑ i ∈ range (a+1), massWeight a p i)
      ≤ ∑ i ∈ range (a+2), massWeight (a+1) p i := by
  let R : ℝ := ((a+1:ℕ):ℝ)
  have hR : 0<R := by dsimp [R];positivity
  have HC := div_le_div_of_nonneg_right (refinedK_lower p hp) (sq_nonneg R)
  have HC' : (p:ℝ)*((p:ℝ)-1)/(13*R^2)≤refinedK p/R^2 := by
    calc
      _ = ((p:ℝ)*((p:ℝ)-1)/13)/R^2 := by ring
      _ ≤ _ := HC
  have H := denominator_power_sixth_core a p hp hpN
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (sum_nonneg (fun i _ => by dsimp [massWeight];positivity))) H

end Astra2.GPUnit

namespace Astra2.GPUnit

theorem critical_coeff_cmp_sixth (n : ℝ) (hn : 600 ≤ n) (p : ℕ)
    (hp : 15 ≤ p) (hcut : 375*(p:ℝ)*((p:ℝ)-1)≤3887*n) :
    (2-1/n)^p+12*(p:ℝ)/(7*n)+1/n^p <
      (2:ℝ)^p*(1-((p:ℝ)-1)/(2*n)+(p:ℝ)*((p:ℝ)-1)/(13*n^2)) := by
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hpn : (15:ℝ)≤p := by exact_mod_cast hp
  have hT := critical_T_upper n hn1 p
  have hnPow : n ≤ n^p := by
    simpa using pow_le_pow_right₀ hn1 (show 1≤p by omega)
  have hInv : 1/n^p ≤ 1/n := one_div_le_one_div_of_le hn0 hnPow
  have hnon : 0 ≤ (52-104/600:ℝ)*n-5*(p:ℝ)*((p:ℝ)-1) := by linarith
  have hgap : (2:ℝ)^p/(600*n) ≤
      (2:ℝ)^p*(1-((p:ℝ)-1)/(2*n)+(p:ℝ)*((p:ℝ)-1)/(13*n^2))-
      (2:ℝ)^p*(1-(p:ℝ)/(2*n)+((p:ℝ)*((p:ℝ)-1))/(8*n^2)) := by
    apply (mul_le_mul_iff_right₀ (show 0<104*n^2 by positivity)).mp
    field_simp [hn0.ne']
    nlinarith [mul_nonneg hnon (show 0≤(2:ℝ)^p by positivity)]
  have hM : (2*(p:ℝ)+1)/n < (2:ℝ)^p/(600*n) := by
    have H := div_lt_div_of_pos_right (power_margin600 p hp) hn0
    calc
      _ < ((2:ℝ)^p/600)/n := H
      _ = _ := by ring
  have hP : 12*(p:ℝ)/(7*n)+1/n^p ≤ (2*(p:ℝ)+1)/n := by
    have H : 12*(p:ℝ)/(7*n) ≤ 2*(p:ℝ)/n := by
      apply (mul_le_mul_iff_right₀ hn0).mp
      field_simp [hn0.ne']
      linarith
    calc
      _ ≤ 2*(p:ℝ)/n+1/n := add_le_add H hInv
      _ = _ := by ring
  linarith

theorem critical_descent_sixth (r p : ℕ) (hr : 599 ≤ r)
    (hp4 : 4 ≤ p) (hpN : 25*p≤r+1) (hcut : 375*p*(p-1)≤3887*(r+1)) :
    unitRatio (3*r+1) p (r+1) < unitRatio (3*r+1) p r := by
  by_cases hp : 15≤p
  · let N : ℝ := (r:ℝ)+1
    let T : ℝ := (2*(r:ℝ)+1)/N
    let A := T^p+12*(p:ℝ)/(7*N)+1/N^p
    let B := (2:ℝ)^p*(1-((p:ℝ)-1)/(2*N)+(p:ℝ)*((p:ℝ)-1)/(13*N^2))
    let P0 := prefixMass (3*r+1) p r
    let P1 := prefixMass (3*r+1) p (r+1)
    let D0 := prefixMass r p r
    let D1 := prefixMass (r+1) p (r+1)
    have hN : 600 ≤ N := by dsimp [N]; exact_mod_cast (show 600≤r+1 by omega)
    have hT : T=2-1/N := by
      dsimp [T]
      have hn0 : N ≠ 0 := by linarith
      field_simp [hn0]
      dsimp [N]
      ring
    have hA : P1 ≤ A*P0 := by
      exact critical_prefix_upper r p (by omega) hp4
    have hB : B*D0 ≤ D1 := by
      simpa [B,D0,D1,prefixMass,N,Nat.cast_add] using denominator_power_sixth r p hp hpN
    have hcmp : A<B := by
      dsimp [A,B]
      rw [hT]
      apply critical_coeff_cmp_sixth N hN p hp
      have Hc : ((375*p*(p-1):ℕ):ℝ) ≤ ((3887*(r+1):ℕ):ℝ) := by exact_mod_cast hcut
      push_cast [Nat.cast_sub (show 1≤p by omega)] at Hc
      dsimp [N]
      linarith
    have hd0 : 0<D0 := prefixMass_pos r p r
    have hd1 : 0<D1 := prefixMass_pos (r+1) p (r+1)
    have hp0 : 0<P0 := prefixMass_pos (3*r+1) p r
    change P1/D1 < P0/D0
    rw [div_lt_div_iff₀ hd1 hd0]
    calc
      _ ≤ (A*P0)*D0 := mul_le_mul_of_nonneg_right hA hd0.le
      _ = A*(P0*D0) := by ring
      _ < B*(P0*D0) := mul_lt_mul_of_pos_right hcmp (mul_pos hp0 hd0)
      _ = (B*D0)*P0 := by ring
      _ ≤ D1*P0 := mul_le_mul_of_nonneg_right hB hp0.le
      _ = _ := by ring


  · have H : p*(p-1)≤2*(r+1) :=
      (Nat.mul_le_mul (show p≤14 by omega) (show p-1≤13 by omega)).trans (by omega)
    exact critical_descent_dynamic r p (by omega) hp4 H

theorem critical_descent_either_moment (r p : ℕ) (hr : 599≤r)
    (hp4 : 4≤p) (hp300 : p≤300)
    (H : 225*p*(p-1)≤1196*(r+1) ∨ (25*p≤r+1 ∧ 375*p*(p-1)≤3887*(r+1))) :
    unitRatio (3*r+1) p (r+1)<unitRatio (3*r+1) p r := by
  rcases H with h|⟨h0,h1⟩
  · exact critical_descent_moment r p hr hp4 hp300 h
  · exact critical_descent_sixth r p hr hp4 h0 h1

end Astra2.GPUnit

namespace Astra2.GPUnit


theorem window_critical_unique_short (m p : ℕ) (hm : 894 ≤ m) (hp4 : 4≤p) (hp300 : p≤300)
    (hCrit : ∀ i, m=3*i+1 → unitRatio m p i ≠ unitRatio m p (i+1)) :
    ∃ t : ℕ, (m+3)/3≤t+1 ∧ t≤(m+3)/3+1 ∧
      ∀ j, (m+3)/3≤j+1 → j≤(m+3)/3+1 → j≠t → unitRatio m p j<unitRatio m p t := by
  let c := (m+3)/3
  let a := (m+1)/3
  have ha0 : c≤a+1 := by dsimp [c,a];omega
  have ha1 : a≤c+1 := by dsimp [c,a];omega
  have ha : 298≤a := by dsimp [a];omega
  have hUp (i : ℕ) (hi : i<a) : unitRatio m p i < unitRatio m p (i+1) :=
    unitRatio_ascent m p i (by dsimp [a] at hi;omega) (by omega)
  have hDn (i : ℕ) (hi : a ≤ i) (hm' : m≤3*i) : unitRatio m p (i+1)<unitRatio m p i :=
    ratio_fall_mono m (3*i) p i hm' (earlier_descent_short i p (by omega) hp4 hp300)
  by_cases he : m=3*a+1
  · have hn := hCrit a he
    rcases lt_or_gt_of_ne hn with h | h
    · have hT0 : c≤(a+1)+1 := by omega
      have hT1 : a+1≤c+1 := by dsimp [c,a] at *;omega
      refine ⟨a+1,hT0,hT1,strict_three_window (unitRatio m p) c (a+1) hT0 hT1 ?_ ?_⟩
      · intro i _ hi
        by_cases hi' : i=a
        · simpa [hi'] using h
        · exact hUp i (by omega)
      · intro i hi _
        exact hDn i (by omega) (by omega)
    · refine ⟨a,ha0,ha1,strict_three_window (unitRatio m p) c a ha0 ha1 ?_ ?_⟩
      · intro i _ hi
        exact hUp i hi
      · intro i hi _
        by_cases hi' : i=a
        · simpa [hi'] using h
        · exact hDn i hi (by omega)
  · refine ⟨a,ha0,ha1,strict_three_window (unitRatio m p) c a ha0 ha1 ?_ ?_⟩
    · intro i _ hi; exact hUp i hi
    · intro i hi _; exact hDn i hi (by dsimp [a] at *;omega)

theorem window_critical_no_tie_max_short (m p r s : ℕ) (hm : 894 ≤ m) (hp4 : 4≤p) (hp300 : p≤300)
    (hr0 : (m+3)/3≤r+1) (hr1 : r≤(m+3)/3+1)
    (hs0 : (m+3)/3 ≤ s+1) (hs1 : s≤(m+3)/3+1)
    (hrs : r<s) (heq : unitRatio m p r=unitRatio m p s)
    (hCrit : ∀ i, m=3*i+1 → unitRatio m p i ≠ unitRatio m p (i+1)) :
    ∃ t : ℕ, (m+3)/3≤t+1 ∧ t≤(m+3)/3+1 ∧ unitRatio m p r < unitRatio m p t := by
  obtain ⟨t,ht0,ht1,hmax⟩ := window_critical_unique_short m p hm hp4 hp300 hCrit
  refine ⟨t,ht0,ht1,?_⟩
  by_cases he : r=t
  · have hsne : s≠t := by omega
    have H := hmax s hs0 hs1 hsne
    rw [←he] at H
    exact False.elim ((ne_of_lt H) heq.symm)
  · exact hmax r hr0 hr1 he

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

def centerCoord (n i : ℕ) : ℝ := 2*(i:ℝ)-n
def cubeMass (n : ℕ) : ℝ := ∑ i ∈ range (n+1), massWeight n 3 i
def cubeMoment (n h : ℕ) : ℝ :=
    ∑ i ∈ range (n+1), massWeight n 3 i*(centerCoord n i)^h

theorem cube_moment_nonneg (n h : ℕ) (hh : Even h) : 0 ≤ cubeMoment n h := by
  apply sum_nonneg
  intro i hi
  apply mul_nonneg (by unfold massWeight; positivity) (hh.pow_nonneg _)

theorem cube_rates_poly (n i : ℕ) (hi : i ≤ n) :
    4*(deathWeight n 3 i+birthWeight n 3 i)=
      massWeight n 3 i*((n:ℝ)^3+3*(n:ℝ)*(centerCoord n i)^2) ∧
    4*(deathWeight n 3 i-birthWeight n 3 i)=
      massWeight n 3 i*(3*(n:ℝ)^2*centerCoord n i+(centerCoord n i)^3) := by
  unfold deathWeight birthWeight centerCoord
  rw [Nat.cast_sub hi]
  constructor <;> ring

theorem cube_rate_sum_poly (n : ℕ) :
    4*(∑ i ∈ range (n+1), (deathWeight n 3 i+birthWeight n 3 i)) =
      (n:ℝ)^3*cubeMass n+3*(n:ℝ)*cubeMoment n 2 := by
  unfold cubeMass cubeMoment
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  calc
    _ = massWeight n 3 i*((n:ℝ)^3+3*(n:ℝ)*(centerCoord n i)^2) :=
      (cube_rates_poly n i (by have H:=mem_range.mp hi;omega)).1
    _ = _ := by ring

theorem cube_second_poly (n : ℕ) :
    (3*(n:ℝ)^2-3*(n:ℝ))*cubeMoment n 2+cubeMoment n 4 =
      (n:ℝ)^3*cubeMass n := by
  have HL :
      4*(∑ i ∈ range (n+1), centerCoord n i*(deathWeight n 3 i-birthWeight n 3 i)) =
        3*(n:ℝ)^2*cubeMoment n 2+cubeMoment n 4 := by
    unfold cubeMoment
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    calc
      _ = centerCoord n i*(4*(deathWeight n 3 i-birthWeight n 3 i)) := by ring
      _ = centerCoord n i*(massWeight n 3 i*(3*(n:ℝ)^2*centerCoord n i+(centerCoord n i)^3)) := by
        rw [(cube_rates_poly n i (by have H:=mem_range.mp hi;omega)).2]
      _ = _ := by ring
  unfold centerCoord at HL
  rw [stationary_second_moment n 3 (by decide),cube_rate_sum_poly] at HL
  linarith

theorem cube_fourth_poly (n : ℕ) :
    (3*(n:ℝ)^2+4-9*(n:ℝ))*cubeMoment n 4+cubeMoment n 6+
      (12*(n:ℝ)^2-3*(n:ℝ)^3-6*(n:ℝ))*cubeMoment n 2 =
        2*(n:ℝ)^3*cubeMass n := by
  let L (i : ℕ) : ℝ := 4*((i:ℝ)-(n:ℝ)/2)^3+4*((i:ℝ)-(n:ℝ)/2)
  let R (i : ℕ) : ℝ := 6*((i:ℝ)-(n:ℝ)/2)^2+1
  have HL :
      8*(∑ i ∈ range (n+1), L i*(deathWeight n 3 i-birthWeight n 3 i)) =
        (3*(n:ℝ)^2+4)*cubeMoment n 4+cubeMoment n 6+12*(n:ℝ)^2*cubeMoment n 2 := by
    unfold cubeMoment
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    calc
      _ = ((centerCoord n i)^3+4*centerCoord n i)*(4*(deathWeight n 3 i-birthWeight n 3 i)) := by
        dsimp [L,centerCoord];ring
      _ = ((centerCoord n i)^3+4*centerCoord n i)*
          (massWeight n 3 i*(3*(n:ℝ)^2*centerCoord n i+(centerCoord n i)^3)) := by
        rw [(cube_rates_poly n i (by have H:=mem_range.mp hi;omega)).2]
      _ = _ := by ring
  have HR :
      8*(∑ i ∈ range (n+1), R i*(deathWeight n 3 i+birthWeight n 3 i)) =
        2*(n:ℝ)^3*cubeMass n+(3*(n:ℝ)^3+6*(n:ℝ))*cubeMoment n 2+
          9*(n:ℝ)*cubeMoment n 4 := by
    unfold cubeMass cubeMoment
    rw [mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    calc
      _ = (3*(centerCoord n i)^2+2)*(4*(deathWeight n 3 i+birthWeight n 3 i)) := by
        dsimp [R,centerCoord]; ring
      _ = (3*(centerCoord n i)^2+2)*
          (massWeight n 3 i*((n:ℝ)^3+3*(n:ℝ)*(centerCoord n i)^2)) := by
        rw [(cube_rates_poly n i (by have H:=mem_range.mp hi;omega)).1]
      _ = _ := by ring
  dsimp [L] at HL
  rw [stationary_fourth_moment n 3 (by decide)] at HL
  have H := HL.symm.trans HR
  linarith

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem cube_second_lower (n : ℕ) (hn : 100 ≤ n) :
    (n:ℝ)*cubeMass n/3 ≤ cubeMoment n 2 := by
  let N := (n:ℝ)
  let D := cubeMass n
  let U := cubeMoment n 2
  let V := cubeMoment n 4
  let W := cubeMoment n 6
  have hnR : 100 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  have hd : 0 ≤ D := by unfold D cubeMass; apply sum_nonneg; intro i hi; unfold massWeight; positivity
  have hu : 0 ≤ U := cube_moment_nonneg n 2 (by decide)
  have hv : 0 ≤ V := cube_moment_nonneg n 4 (by decide)
  have hw : 0 ≤ W := cube_moment_nonneg n 6 (by decide)
  have H2 : (3*N^2-3*N)*U+V=N^3*D := cube_second_poly n
  have H4 : (3*N^2+4-9*N)*V+W+(12*N^2-3*N^3-6*N)*U=2*N^3*D := cube_fourth_poly n
  have hup : U≤(2/5)*N*D := by
    apply (mul_le_mul_iff_right₀ (show 0<N^2 by positivity)).mp
    have H := mul_nonneg (show 0≤N-6 by linarith) hN0.le
    have h := mul_nonneg (show 0≤3*N^2-3*N-5/2*N^2 by nlinarith) hu
    nlinarith
  have hvup : V ≤ N^2*D := by
    apply (mul_le_mul_iff_right₀ (show 0<2*N^2 by positivity)).mp
    have h1 := mul_nonneg (show 0≤N*(N-9)+4 by positivity [show 0≤N-9 by linarith]) hv
    have h2 := mul_nonneg (show 0≤N^3+12*N^2-6*N by
      have hh := mul_nonneg hN0.le (show 0≤12*N-6 by linarith)
      nlinarith [pow_nonneg hN0.le 3]) hu
    have h3 := mul_le_mul_of_nonneg_right hup (show 0≤4*N^3 by positivity)
    have h4 := mul_nonneg (show 0≤(2/5)*N-2 by linarith) (show 0≤N^3*D by positivity)
    nlinarith
  apply (mul_le_mul_iff_right₀ (show 0<3*N^2-3*N by
    have hh := mul_pos hN0 (show 0<N-1 by linarith)
    nlinarith)).mp
  nlinarith

theorem cube_denominator_upper (r : ℕ) (hr : 99 ≤ r) :
    ((r:ℝ)+2)*prefixMass (r+1) 3 (r+1) ≤ 8*((r:ℝ)+1)*prefixMass r 3 r := by
  let N := ((r+1:ℕ):ℝ)
  have hN : 0<N := by dsimp [N]; positivity
  have H := cube_second_lower (r+1) (by omega)
  have R := cube_rate_sum_poly (r+1)
  rw [rate_total r 3 (by decide)] at R
  change N*cubeMass (r+1)/3 ≤ cubeMoment (r+1) 2 at H
  change 4*(2*N^3*cubeMass r)=N^3*cubeMass (r+1)+3*N*cubeMoment (r+1) 2 at R
  have Hm := mul_le_mul_of_nonneg_left H (show 0≤3*N by positivity)
  have C : (N+1)*cubeMass (r+1) ≤ 8*N*cubeMass r := by
    apply (mul_le_mul_iff_right₀ (show 0<N^2 by positivity)).mp
    nlinarith
  simpa [N,cubeMass,massWeight,prefixMass,Nat.cast_add,add_assoc,show (1:ℝ)+1=2 by norm_num] using C
end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem one_denom (r : ℕ) : prefixMass r 1 r = (2:ℝ)^r := by
  unfold prefixMass massWeight
  simp only [pow_one]
  rw [show (2:ℝ)=1+1 by norm_num,add_pow]
  apply sum_congr rfl
  intro i hi
  simp

theorem one_denom_ratio (r : ℕ) :
    prefixMass (r+1) 1 (r+1)=2*prefixMass r 1 r := by
  rw [one_denom,one_denom,pow_succ]
  ring

theorem square_rates_poly (n i : ℕ) (hi : i≤n) :
    2*(deathWeight n 2 i+birthWeight n 2 i)=
      massWeight n 2 i*((n:ℝ)^2+(centerCoord n i)^2) ∧
    deathWeight n 2 i-birthWeight n 2 i=
      massWeight n 2 i*(n:ℝ)*centerCoord n i := by
  unfold deathWeight birthWeight centerCoord
  rw [Nat.cast_sub hi]
  constructor <;> ring

def squareMoment (n : ℕ) : ℝ :=
    ∑ i ∈ range (n+1), massWeight n 2 i*(centerCoord n i)^2

theorem square_rate_sum (n : ℕ) :
    2*(∑ i ∈ range (n+1), (deathWeight n 2 i+birthWeight n 2 i)) =
      (n:ℝ)^2*prefixMass n 2 n+squareMoment n := by
  unfold prefixMass squareMoment
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  calc
    _ = massWeight n 2 i*((n:ℝ)^2+(centerCoord n i)^2) :=
      (square_rates_poly n i (by have h:=mem_range.mp hi;omega)).1
    _ = _ := by ring

theorem square_second_poly (n : ℕ) :
    (2*(n:ℝ)-1)*squareMoment n=(n:ℝ)^2*prefixMass n 2 n := by
  have H : (∑ i ∈ range (n+1), centerCoord n i*(deathWeight n 2 i-birthWeight n 2 i)) =
      (n:ℝ)*squareMoment n := by
    unfold squareMoment
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [(square_rates_poly n i (by have h:=mem_range.mp hi;omega)).2]
    ring
  unfold centerCoord at H
  rw [stationary_second_moment n 2 (by decide)] at H
  have H' := square_rate_sum n
  linarith

theorem square_denom_ratio (r : ℕ) :
    ((r:ℝ)+1)*prefixMass (r+1) 2 (r+1) =
      2*(2*(r:ℝ)+1)*prefixMass r 2 r := by
  let N := ((r+1:ℕ):ℝ)
  let D := prefixMass (r+1) 2 (r+1)
  let E := prefixMass r 2 r
  let U := squareMoment (r+1)
  have hN0 : 0<N := by dsimp [N]; positivity
  have H2 : (2*N-1)*U=N^2*D := square_second_poly (r+1)
  have H := square_rate_sum (r+1)
  rw [rate_total r 2 (by decide)] at H
  change 2*(2*N^2*E)=N^2*D+U at H
  have he : N*D=2*(2*N-1)*E := by
    apply mul_right_cancel₀ (show 2*N≠0 by positivity)
    have hh := congrArg (fun z:ℝ => (2*N-1)*z) H
    nlinarith
  convert he using 1 <;> dsimp [N,D,E] <;> push_cast <;> ring

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem finite_geometric_le (x : ℝ) (hx : 0≤x) (hx1 : x<1) (r : ℕ) :
    (∑ i ∈ range r, x^i) ≤ 1/(1-x) := by
  induction r with
  | zero => simp; linarith
  | succ r ih =>
    rw [sum_range_succ']
    simp only [pow_succ,pow_zero,←sum_mul]
    calc
      _ ≤ 1/(1-x)*x+1 := by simpa [add_comm] using add_le_add_right (mul_le_mul_of_nonneg_right ih hx) 1
      _ = _ := by field_simp [show 1-x≠0 by linarith] <;> ring

theorem finite_weighted_geometric_le (x : ℝ) (hx : 0≤x) (hx1 : x<1) (r : ℕ) :
    (∑ i ∈ range r, ((i:ℝ)+1)*x^i) ≤ 1/(1-x)^2 := by
  induction r with
  | zero => simp; positivity
  | succ r ih =>
    have H := finite_geometric_le x hx hx1 r
    rw [sum_range_succ']
    have hsum : (∑ i ∈ range r, (((i+1:ℕ):ℝ)*x^(i+1)+x^(i+1))) =
        x*((∑ i ∈ range r, ((i:ℝ)+1)*x^i)+∑ i ∈ range r,x^i) := by
      rw [mul_add,mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      push_cast
      rw [pow_succ]
      ring
    have Hsum' : (∑ i ∈ range r, (((i+1:ℕ):ℝ)+1)*x^(i+1)) =
        x*((∑ i ∈ range r, ((i:ℝ)+1)*x^i)+∑ i ∈ range r,x^i) := by
      rw [←hsum]
      apply sum_congr rfl
      intro i hi
      ring
    rw [Hsum']
    norm_num
    calc
      _ ≤ x*(1/(1-x)^2+1/(1-x))+1 :=
        by simpa [add_comm] using add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add ih H) hx) 1
      _ = _ := by field_simp [show 1-x≠0 by linarith] <;> ring

theorem weighted_tail_general (A : ℕ → ℝ) (q : ℝ) (hq : 1<q) (r : ℕ)
    (hA : ∀ i≤r, 0≤A i)
    (hGrow : ∀ i<r, q*A i≤A (i+1)) :
    (∑ i ∈ range r, ((r-i:ℕ):ℝ)*A (i+1)) ≤ 1/(1-1/q)^2*A r := by
  have hq0 : 0<q := by linarith
  have hx0 : 0≤1/q := by positivity
  have hx1 : 1/q<1 := (div_lt_iff₀ hq0).mpr (by linarith)
  rw [←sum_range_reflect]
  have hpt (j : ℕ) (hj : j∈range r) :
      ((r-(r-1-j):ℕ):ℝ)*A (r-1-j+1) ≤ ((j:ℝ)+1)*(1/q)^j*A r := by
    have hjr : j<r := mem_range.mp hj
    rw [show r-(r-1-j)=j+1 by omega,show r-1-j+1=r-j by omega]
    have H := growth_distance A q hq0.le r hGrow (r-j) (by omega)
    rw [show r-(r-j)=j by omega] at H
    have hdiv : A (r-j) ≤ (1/q)^j*A r := by
      apply (mul_le_mul_iff_right₀ (show 0<q^j by positivity)).mp
      calc
        _ ≤ A r := H
        _ = _ := by
          rw [←mul_assoc,←mul_pow]
          field_simp [hq0.ne'] <;> simp
    push_cast
    calc
      _ ≤ ((j:ℝ)+1)*((1/q)^j*A r) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ j ∈ range r, ((j:ℝ)+1)*(1/q)^j*A r := sum_le_sum hpt
    _ = (∑ j ∈ range r, ((j:ℝ)+1)*(1/q)^j)*A r := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (finite_weighted_geometric_le (1/q) hx0 hx1 r) (hA r le_rfl)

end Astra2.GPUnit

namespace Astra2.GPUnit
open Finset
open scoped BigOperators
theorem earlier_prefix_upper_general (r p : ℕ) (hr : 1≤r) (hp : 0<p) :
    prefixMass (3*r) p (r+1) ≤
      ((localT (3*r) r)^p+(3*(p:ℝ)/(2*((r:ℝ)+1)))*(1/(1-1/(2:ℝ)^p)^2)+1/((r:ℝ)+1)^p)*
        prefixMass (3*r) p r := by
  let W := massWeight (3*r) p
  let N := (r:ℝ)+1
  let T := localT (3*r) r
  let Q := (2:ℝ)^p
  let K := 1/(1-1/Q)^2
  let P := prefixMass (3*r) p r
  have hN : 0<N := by dsimp [N]; positivity
  have hW (i : ℕ) : 0≤W i := by dsimp [W,massWeight]; positivity
  have hQ : 1<Q := by
    dsimp [Q]
    exact one_lt_pow₀ (by norm_num) hp.ne'
  have hK : 0≤K := by dsimp [K];positivity
  have hGrow (i : ℕ) (hi : i<r) : Q*W i ≤ W (i+1) :=
    row_two_growth (3*r) p i (by omega)
  have hTail := weighted_tail_general W Q hQ r (fun i _ => hW i) hGrow
  have hb : W r≤P := single_le_sum (f:=W) (fun i _ => hW i) (mem_range.mpr (by omega))
  have hP : N^p≤P := by
    have h : W 1≤P := single_le_sum (f:=W) (fun i _ => hW i) (mem_range.mpr (by omega))
    apply le_trans _ h
    unfold W massWeight
    rw [Nat.choose_one_right]
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    dsimp [N]
    have hR : (1:ℝ)≤r := by exact_mod_cast hr
    linarith
  have HI := local_prefix_identity (3*r) r p (by omega)
  have HS : (∑ i ∈ range r, (W (i+1)-T^p*W i)) ≤
      (3*(p:ℝ)/(2*N))*∑ i ∈ range r, ((r-i:ℕ):ℝ)*W (i+1) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    have HU := local_gap_upper (3*r) r p i (by omega) h.le
    rw [Nat.cast_sub h.le]
    calc
      _ ≤ (p:ℝ)*localA (3*r) r i*W (i+1) := HU
      _ ≤ ((p:ℝ)*(3*((r:ℝ)-i)/(2*N)))*W (i+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (earlier_localA_upper r i (by omega) h) (by positivity)) (hW _)
      _ = _ := by ring
  have HG : (∑ i ∈ range r, (W (i+1)-T^p*W i)) ≤ (3*(p:ℝ)/(2*N))*K*P := by
    calc
      _ ≤ (3*(p:ℝ)/(2*N))*∑ i ∈ range r, ((r-i:ℕ):ℝ)*W (i+1) := HS
      _ ≤ (3*(p:ℝ)/(2*N))*(K*W r) := mul_le_mul_of_nonneg_left hTail (by positivity)
      _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have HOne : 1≤P/N^p := (le_div_iff₀ (by positivity)).mpr (by simpa using hP)
  change prefixMass (3*r) p (r+1) ≤ (T^p+(3*(p:ℝ)/(2*N))*K+1/N^p)*P
  change prefixMass (3*r) p (r+1)-T^p*P =
      1+∑ i ∈ range r, (W (i+1)-T^p*W i) at HI
  calc
    _ = T^p*P+(prefixMass (3*r) p (r+1)-T^p*P) := by ring
    _ = T^p*P+(1+∑ i ∈ range r, (W (i+1)-T^p*W i)) := by rw [HI]
    _ ≤ T^p*P+(P/N^p+((3*(p:ℝ)/(2*N))*K)*P) := by linarith [add_le_add HOne HG]
    _ = _ := by ring


theorem earlier_small_cmp2 (N : ℝ) (hN : 100≤N) :
    (2-2/N)^2+16/(3*N)+1/N^2 < 2*(2*N-1)/N := by
  have hn : 0<N := by linarith
  apply (mul_lt_mul_iff_right₀ (show 0<N^2 by positivity)).mp
  field_simp [hn.ne']
  nlinarith [mul_nonneg (show 0≤N-100 by linarith) hn.le]

theorem earlier_small_cmp3 (N : ℝ) (hN : 100≤N) :
    (2-2/N)^3+288/(49*N)+1/N^3 < 8*(1-1/N) := by
  have hn : 0<N := by linarith
  apply (mul_lt_mul_iff_right₀ (show 0<N^3 by positivity)).mp
  field_simp [hn.ne']
  nlinarith [mul_nonneg (show 0≤N-100 by linarith) (show 0≤N^2 by positivity),
    mul_nonneg (show 0≤N-100 by linarith) hn.le]

theorem earlier_descent_2 (r : ℕ) (hr : 99≤r) :
    unitRatio (3*r) 2 (r+1)<unitRatio (3*r) 2 r := by
  let N := (r:ℝ)+1
  have hN : 100≤N := by dsimp [N];exact_mod_cast (show 100≤r+1 by omega)
  have hN0 : 0<N := by linarith
  have hT : localT (3*r) r=2-2/N := by
    unfold localT;push_cast
    change (3*(r:ℝ)-r)/N=_
    field_simp [hN0.ne']; dsimp [N];ring
  have H := earlier_prefix_upper_general r 2 (by omega) (by decide)
  rw [hT] at H
  have hP := (div_le_iff₀ (prefixMass_pos (3*r) 2 r)).mpr H
  have hP' : prefixMass (3*r) 2 (r+1)/prefixMass (3*r) 2 r ≤
      (2-2/N)^2+16/(3*N)+1/N^2 := by
    apply hP.trans
    apply le_of_eq
    change (2-2/N)^2+(3*(2:ℝ)/(2*N))*(1/(1-1/(2:ℝ)^2)^2)+1/N^2=_
    field_simp [hN0.ne'] <;> ring
  have hD : prefixMass (r+1) 2 (r+1)/prefixMass r 2 r=2*(2*N-1)/N := by
    have H := square_denom_ratio r
    change N*prefixMass (r+1) 2 (r+1)=2*(2*(r:ℝ)+1)*prefixMass r 2 r at H
    field_simp [hN0.ne',(prefixMass_pos r 2 r).ne']
    dsimp [N] at *
    nlinarith
  exact (unitRatio_fall_iff _ _ _).mpr (hP'.trans_lt (by rw [hD];exact earlier_small_cmp2 N hN))

theorem earlier_descent_3 (r : ℕ) (hr : 99≤r) :
    unitRatio (3*r) 3 (r+1)<unitRatio (3*r) 3 r := by
  let N := (r:ℝ)+1
  have hN : 100≤N := by dsimp [N];exact_mod_cast (show 100≤r+1 by omega)
  have hN0 : 0<N := by linarith
  have hT : localT (3*r) r=2-2/N := by
    unfold localT;push_cast
    change (3*(r:ℝ)-r)/N=_
    field_simp [hN0.ne']; dsimp [N];ring
  have H := earlier_prefix_upper_general r 3 (by omega) (by decide)
  rw [hT] at H
  have hP := (div_le_iff₀ (prefixMass_pos (3*r) 3 r)).mpr H
  have hP' : prefixMass (3*r) 3 (r+1)/prefixMass (3*r) 3 r ≤
      (2-2/N)^3+288/(49*N)+1/N^3 := by
    apply hP.trans
    apply le_of_eq
    change (2-2/N)^3+(3*(3:ℝ)/(2*N))*(1/(1-1/(2:ℝ)^3)^2)+1/N^3=_
    field_simp [hN0.ne'] <;> ring
  have hB := denominator_power_lower r 3 (by omega)
  have hD : 8*(1-1/N) ≤ prefixMass (r+1) 3 (r+1)/prefixMass r 3 r := by
    apply (le_div_iff₀ (prefixMass_pos r 3 r)).mpr
    have H : (2:ℝ)^3*(1-((3:ℝ)-1)/(2*N))*prefixMass r 3 r ≤ prefixMass (r+1) 3 (r+1) := by
      simpa [N,prefixMass,Nat.cast_add] using hB
    have E : (2:ℝ)^3*(1-((3:ℝ)-1)/(2*N))=8*(1-1/N) := by field_simp [hN0.ne'] <;> ring
    rw [E] at H
    exact H
  exact (unitRatio_fall_iff _ _ _).mpr (hP'.trans_lt ((earlier_small_cmp3 N hN).trans_le hD))

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem critical_scaled_a_one (r : ℕ) (hr : 99≤r) :
    (149/100:ℝ)≤((r:ℝ)+1)*localA (3*r+1) r (r-1) ∧
    ((r:ℝ)+1)*localA (3*r+1) r (r-1)≤3/2 := by
  let R := (r:ℝ)
  have hR : 99≤R := by dsimp [R];exact_mod_cast hr
  have hn : 0<R+1 := by linarith
  have hD : 0<2*R+2 := by linarith
  have h : ((r:ℝ)+1)*localA (3*r+1) r (r-1)=(3*R+2)/(2*R+2) := by
    unfold localA
    rw [Nat.cast_sub (show 1≤r by omega)]
    push_cast
    change (R+1)*((3*R+1+1)*(R-(R-1))/((R+1)*(3*R+1-(R-1))))=_
    have hE : 3*R+1-(R-1)=2*R+2 := by ring
    rw [hE]
    field_simp [hn.ne',hD.ne'] <;> ring
  rw [h]
  constructor
  · exact (le_div_iff₀ hD).mpr (by linarith)
  · exact (div_le_iff₀ hD).mpr (by linarith)

theorem critical_scaled_a_two (r : ℕ) (hr : 99≤r) :
    (297/100:ℝ)≤((r:ℝ)+1)*localA (3*r+1) r (r-2) ∧
    ((r:ℝ)+1)*localA (3*r+1) r (r-2)≤3 := by
  let R := (r:ℝ)
  have hR : 99≤R := by dsimp [R];exact_mod_cast hr
  have hn : 0<R+1 := by linarith
  have hD : 0<2*R+3 := by linarith
  have h : ((r:ℝ)+1)*localA (3*r+1) r (r-2)=2*(3*R+2)/(2*R+3) := by
    unfold localA
    rw [Nat.cast_sub (show 2≤r by omega)]
    push_cast
    change (R+1)*((3*R+1+1)*(R-(R-2))/((R+1)*(3*R+1-(R-2))))=_
    have hE : 3*R+1-(R-2)=2*R+3 := by ring
    rw [hE]
    field_simp [hn.ne',hD.ne'] <;> ring
  rw [h]
  constructor
  · exact (le_div_iff₀ hD).mpr (by linarith)
  · exact (div_le_iff₀ hD).mpr (by linarith)

theorem critical_scaled_gap_lower (r p i : ℕ) (hr : 99≤r) (hp : 0<p) (hi : i<r)
    (lo up : ℝ) (hup : 0≤up)
    (hAlo : lo≤((r:ℝ)+1)*localA (3*r+1) r i)
    (hAup : ((r:ℝ)+1)*localA (3*r+1) r i≤up) :
    ((p:ℝ)*lo-(p:ℝ)*((p:ℝ)-1)/2*up^2/100)*massWeight (3*r+1) p (i+1) ≤
    ((r:ℝ)+1)*(massWeight (3*r+1) p (i+1)-(localT (3*r+1) r)^p*massWeight (3*r+1) p i) := by
  let N := (r:ℝ)+1
  let A := localA (3*r+1) r i
  let W := massWeight (3*r+1) p (i+1)
  have hN : 100≤N := by dsimp [N];exact_mod_cast (show 100≤r+1 by omega)
  have hN0 : 0<N := by linarith
  have hA0 : 0≤A := (localA_range (3*r+1) r i (by omega) hi.le).1
  have hW : 0≤W := by dsimp [W,massWeight];positivity
  have hP : (1:ℝ)≤p := by exact_mod_cast hp
  have hC : 0≤(p:ℝ)*((p:ℝ)-1)/2 := by positivity
  have hAup' : A≤up/N := (le_div_iff₀ hN0).mpr (by rw [mul_comm]; exact hAup)
  have hS : N*A^2≤up^2/100 := by
    have H := pow_le_pow_left₀ hA0 hAup' 2
    have Hm := mul_le_mul_of_nonneg_left H hN0.le
    have hU : N*(up/N)^2=up^2/N := by field_simp [hN0.ne'] <;> ring
    rw [hU] at Hm
    exact Hm.trans (div_le_div_of_nonneg_left (sq_nonneg up) (by norm_num) hN)
  have H := local_gap_lower (3*r+1) r p i (by omega) hi.le
  change _≤N*(massWeight (3*r+1) p (i+1)-(localT (3*r+1) r)^p*massWeight (3*r+1) p i)
  have hCoeff : (p:ℝ)*lo-(p:ℝ)*((p:ℝ)-1)/2*up^2/100 ≤
      N*((p:ℝ)*A-(p:ℝ)*((p:ℝ)-1)/2*A^2) := by
    have h1 := mul_le_mul_of_nonneg_left hAlo (show 0≤(p:ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hS hC
    change (p:ℝ)*lo ≤ (p:ℝ)*(N*A) at h1
    nlinarith
  calc
    _ ≤ (N*((p:ℝ)*A-(p:ℝ)*((p:ℝ)-1)/2*A^2))*W := mul_le_mul_of_nonneg_right hCoeff hW
    _ = N*(((p:ℝ)*A-(p:ℝ)*((p:ℝ)-1)/2*A^2)*W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H hN0.le

theorem critical_cube_near (r : ℕ) (hr : 99≤r) :
    (3/25:ℝ)*massWeight (3*r+1) 3 r ≤ massWeight (3*r+1) 3 (r-1) := by
  let R := (r:ℝ)
  have hR : 99≤R := by dsimp [R];exact_mod_cast hr
  have hN : 0<2*R+2 := by linarith
  have H := Nat.choose_succ_right_eq (3*r+1) (r-1)
  have h1 : r-1+1=r := by omega
  have h2 : 3*r+1-(r-1)=2*r+2 := by omega
  rw [h1,h2] at H
  have hC : ((3*r+1).choose r:ℝ)*R=((3*r+1).choose (r-1):ℝ)*(2*R+2) := by
    dsimp [R]
    exact_mod_cast H
  have hRatio : (99/200:ℝ)*(2*R+2)≤R := by linarith
  have hBase : (99/200:ℝ)*((3*r+1).choose r:ℝ)≤((3*r+1).choose (r-1):ℝ) := by
    apply (mul_le_mul_iff_right₀ hN).mp
    calc
      _ = ((3*r+1).choose r:ℝ)*((99/200:ℝ)*(2*R+2)) := by ring
      _ ≤ ((3*r+1).choose r:ℝ)*R := mul_le_mul_of_nonneg_left hRatio (by positivity)
      _ = ((3*r+1).choose (r-1):ℝ)*(2*R+2) := hC
      _ = _ := by ring
  unfold massWeight
  have hPow := pow_le_pow_left₀ (show 0≤(99/200:ℝ)*((3*r+1).choose r:ℝ) by positivity) hBase 3
  rw [mul_pow] at hPow
  exact (mul_le_mul_of_nonneg_right (by norm_num : (3/25:ℝ)≤(99/200:ℝ)^3) (by positivity)).trans hPow

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem critical_rise_2 (r : ℕ) (hr : 99≤r) :
    unitRatio (3*r+1) 2 r<unitRatio (3*r+1) 2 (r+1) := by
  let N := (r:ℝ)+1
  let W := massWeight (3*r+1) 2
  let T := localT (3*r+1) r
  let P := prefixMass (3*r+1) 2 r
  let G (i : ℕ) := W (i+1)-T^2*W i
  have hN0 : 0<N := by dsimp [N];positivity
  have hW : 0<W r := by
    dsimp [W,massWeight]
    exact pow_pos (by exact_mod_cast Nat.choose_pos (show r≤3*r+1 by omega)) 2
  have hP : 3*P<4*W r := by
    have H := prefix_geom_strict (3*r+1) 2 r (by omega)
    norm_num at H
    exact H
  have hA := critical_scaled_a_one r hr
  have H := critical_scaled_gap_lower r 2 (r-1) hr (by decide) (by omega)
      (149/100) (3/2) (by norm_num) hA.1 hA.2
  norm_num at H
  rw [show r-1+1=r by omega] at H
  have HH1 : (1183/400:ℝ)*W r≤N*G (r-1) := by
    dsimp [N,W,T,G]; rw [show r-1+1=r by omega]; exact H
  have hG0 (i : ℕ) (hi : i<r) : 0≤G i :=
    local_gap_nonneg (3*r+1) r 2 i (by omega) hi.le
  have hSum : G (r-1)≤∑ i ∈ range r,G i := single_le_sum (f:=G)
      (fun i hi => hG0 i (mem_range.mp hi)) (mem_range.mpr (by omega))
  have hGap : 2*P < N*(1+∑ i ∈ range r,G i) := by
    have HH := mul_le_mul_of_nonneg_left hSum hN0.le
    rw [mul_add,mul_one]
    nlinarith
  have HI := local_prefix_identity (3*r+1) r 2 (by omega)
  change prefixMass (3*r+1) 2 (r+1)-T^2*P=1+∑ i ∈ range r,G i at HI
  have hT : T=2-1/N := by
    dsimp [T,localT];push_cast
    change (3*(r:ℝ)+1-r)/N=_
    field_simp [hN0.ne'];dsimp [N];ring
  have hG : T^2+2/N < prefixMass (3*r+1) 2 (r+1)/P := by
    have hP0 : 0<P := prefixMass_pos _ _ _
    apply (lt_div_iff₀ hP0).mpr
    apply (mul_lt_mul_iff_right₀ hN0).mp
    rw [←HI] at hGap
    have H2 : N*(2/N*P)=2*P := by field_simp [hN0.ne'] <;> ring
    nlinarith
  have hD : prefixMass (r+1) 2 (r+1)/prefixMass r 2 r=2*(2*N-1)/N := by
    have H := square_denom_ratio r
    change N*prefixMass (r+1) 2 (r+1)=2*(2*(r:ℝ)+1)*prefixMass r 2 r at H
    field_simp [hN0.ne',(prefixMass_pos r 2 r).ne']
    dsimp [N] at *
    nlinarith
  have hCmp : 2*(2*N-1)/N ≤ T^2+2/N := by
    rw [hT]
    apply (mul_le_mul_iff_right₀ (show 0<N^2 by positivity)).mp
    field_simp [hN0.ne']
    nlinarith
  exact (unitRatio_rise_iff _ _ _).mpr (by rw [hD];exact hCmp.trans_lt hG)

theorem critical_rise_3 (r : ℕ) (hr : 99≤r) :
    unitRatio (3*r+1) 3 r<unitRatio (3*r+1) 3 (r+1) := by
  let N := (r:ℝ)+1
  let W := massWeight (3*r+1) 3
  let T := localT (3*r+1) r
  let P := prefixMass (3*r+1) 3 r
  let G (i : ℕ) := W (i+1)-T^3*W i
  have hN : 100≤N := by dsimp [N];exact_mod_cast (show 100≤r+1 by omega)
  have hN0 : 0<N := by linarith
  have hW : 0<W r := by
    dsimp [W,massWeight]
    exact pow_pos (by exact_mod_cast Nat.choose_pos (show r≤3*r+1 by omega)) 3
  have hP : 7*P<8*W r := by
    have H := prefix_geom_strict (3*r+1) 3 r (by omega)
    norm_num at H
    exact H
  have hA1 := critical_scaled_a_one r hr
  have hA2 := critical_scaled_a_two r hr
  have H1 := critical_scaled_gap_lower r 3 (r-1) hr (by decide) (by omega)
      (149/100) (3/2) (by norm_num) hA1.1 hA1.2
  have H2 := critical_scaled_gap_lower r 3 (r-2) hr (by decide) (by omega)
      (297/100) 3 (by norm_num) hA2.1 hA2.2
  norm_num at H1 H2
  rw [show r-1+1=r by omega] at H1
  rw [show r-2+1=r-1 by omega] at H2
  have HH1 : (1761/400:ℝ)*W r≤N*G (r-1) := by
    dsimp [N,W,T,G];rw [show r-1+1=r by omega];exact H1
  have HH2 : (216/25:ℝ)*W (r-1)≤N*G (r-2) := by
    dsimp [N,W,T,G];rw [show r-2+1=r-1 by omega];exact H2
  have HW : (3/25:ℝ)*W r≤W (r-1) := critical_cube_near r hr
  have hG0 (i : ℕ) (hi : i<r) : 0≤G i :=
    local_gap_nonneg (3*r+1) r 3 i (by omega) hi.le
  have hSum : G (r-2)+G (r-1)≤∑ i ∈ range r,G i := by
    have he : r=(r-2)+1+1 := by omega
    have hsplit : (∑ i ∈ range r,G i)=(∑ i ∈ range (r-2),G i)+G (r-2)+G (r-1) := by
      conv_lhs => rw [he]
      rw [sum_range_succ,sum_range_succ,show r-2+1=r-1 by omega]
    rw [hsplit]
    have h0 : 0≤∑ i ∈ range (r-2),G i := sum_nonneg (fun i hi => hG0 i (by have HH:=mem_range.mp hi;omega))
    linarith
  have hGap : (47/10:ℝ)*P < N*(1+∑ i ∈ range r,G i) := by
    have HH := mul_le_mul_of_nonneg_left hSum hN0.le
    rw [mul_add,mul_one]
    nlinarith
  have HI := local_prefix_identity (3*r+1) r 3 (by omega)
  change prefixMass (3*r+1) 3 (r+1)-T^3*P=1+∑ i ∈ range r,G i at HI
  have hT : T=2-1/N := by
    dsimp [T,localT];push_cast
    change (3*(r:ℝ)+1-r)/N=_
    field_simp [hN0.ne'];dsimp [N];ring
  have hG : T^3+(47/10)/N < prefixMass (3*r+1) 3 (r+1)/P := by
    have hP0 : 0<P := prefixMass_pos _ _ _
    apply (lt_div_iff₀ hP0).mpr
    apply (mul_lt_mul_iff_right₀ hN0).mp
    rw [←HI] at hGap
    have HH : N*(((47/10:ℝ)/N)*P)=(47/10:ℝ)*P := by field_simp [hN0.ne'] <;> ring
    nlinarith
  have hD : prefixMass (r+1) 3 (r+1)/prefixMass r 3 r≤8*N/(N+1) := by
    have H := cube_denominator_upper r hr
    have HN : (N+1)*prefixMass (r+1) 3 (r+1)≤8*N*prefixMass r 3 r := by
      simpa [N,add_assoc,show (1:ℝ)+1=2 by norm_num] using H
    exact (div_le_div_iff₀ (prefixMass_pos r 3 r) (show 0<N+1 by positivity)).mpr (by simpa [mul_comm] using HN)
  have hCmp : 8*N/(N+1) ≤ T^3+(47/10)/N := by
    rw [hT]
    apply (mul_le_mul_iff_right₀ (show 0<N^3*(N+1) by positivity)).mp
    field_simp [hN0.ne',show N+1≠0 by positivity]
    nlinarith [mul_nonneg (show 0≤N-100 by linarith) (show 0≤N^2 by positivity),
      mul_nonneg (show 0≤N-100 by linarith) hN0.le]
  exact (unitRatio_rise_iff _ _ _).mpr (hD.trans_lt (hCmp.trans_lt hG))

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

noncomputable def oneTail (r j : ℕ) : ℝ :=
    2^j*((3*r-1).choose (r-j):ℝ)/((3*r-1).choose r:ℝ)

theorem oneTail_nonneg (r j : ℕ) : 0 ≤ oneTail r j := by
  unfold oneTail; positivity

theorem oneTail_zero (r : ℕ) (hr : 1 ≤ r) : oneTail r 0=1 := by
  unfold oneTail
  have H : ((3*r-1).choose r:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show r≤3*r-1 by omega)).ne'
  simp [H]

theorem oneTail_recur (r j : ℕ) (hj : j<r) :
    oneTail r (j+1) = (1-3*(j:ℝ)/(2*(r:ℝ)+j))*oneTail r j := by
  let R := (r:ℝ)
  let J := (j:ℝ)
  let B := ((3*r-1).choose r:ℝ)
  have hR : 0<R := by dsimp [R]; exact_mod_cast (show 0<r by omega)
  have hJ : 0≤J := by dsimp [J]; positivity
  have hB : 0<B := by dsimp [B]; exact_mod_cast Nat.choose_pos (show r≤3*r-1 by omega)
  have hD : 0<2*R+J := by linarith
  have h := Nat.choose_succ_right_eq (3*r-1) (r-j-1)
  have h1 : r-j-1+1=r-j := by omega
  have h2 : (3*r-1)-(r-j-1)=2*r+j := by omega
  rw [h1,h2] at h
  have hc : ((3*r-1).choose (r-j):ℝ)*(R-J)=
      ((3*r-1).choose (r-j-1):ℝ)*(2*R+J) := by
    dsimp [R,J]
    have H := congrArg (fun z : ℕ => (z:ℝ)) h
    push_cast [Nat.cast_sub hj.le] at H
    exact H
  have hj' : r-(j+1)=r-j-1 := by omega
  unfold oneTail
  rw [hj',pow_succ]
  change ((2:ℝ)^j*2)*((3*r-1).choose (r-j-1):ℝ)/B =
      (1-3*J/(2*R+J))*((2:ℝ)^j*((3*r-1).choose (r-j):ℝ)/B)
  field_simp [hB.ne',hD.ne']
  nlinarith [congrArg (fun z:ℝ => 2*(2:ℝ)^j*z) hc]

theorem oneTail_baseline (r j : ℕ) (hr : 1 ≤ r) (hj : j≤r) :
    1-3*(j:ℝ)*((j:ℝ)-1)/(4*(r:ℝ)) ≤ oneTail r j := by
  let R := (r:ℝ)
  have hR : 0<R := by dsimp [R]; exact_mod_cast (show 0<r by omega)
  induction j with
  | zero => rw [oneTail_zero r hr]; norm_num
  | succ j ih =>
    have hJ : (j:ℝ)<R := by dsimp [R]; exact_mod_cast (show j<r by omega)
    have hJ0 : 0≤(j:ℝ) := by positivity
    have hA0 : 0≤3*(j:ℝ)/(2*R+j) := by positivity
    have hA1 : 3*(j:ℝ)/(2*R+j)≤1 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hA2 : 3*(j:ℝ)/(2*R+j)≤3*(j:ℝ)/(2*R) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hS0 : 0≤3*(j:ℝ)*((j:ℝ)-1)/(4*R) := by
      by_cases h : j=0
      · simp [h]
      · have hj1 : 1≤(j:ℝ) := by exact_mod_cast (show 1≤j by omega)
        positivity
    rw [oneTail_recur r j (by omega)]
    push_cast
    rw [show (j:ℝ)+1-1=(j:ℝ) by ring]
    change 1-3*((j:ℝ)+1)*(j:ℝ)/(4*R) ≤ (1-3*(j:ℝ)/(2*R+j))*oneTail r j
    calc
      _ = 1-3*(j:ℝ)*((j:ℝ)-1)/(4*R)-3*(j:ℝ)/(2*R) := by ring
      _ ≤ 1-3*(j:ℝ)*((j:ℝ)-1)/(4*R)-3*(j:ℝ)/(2*R+j) := by linarith
      _ ≤ (1-3*(j:ℝ)/(2*R+j))*(1-3*(j:ℝ)*((j:ℝ)-1)/(4*R)) := by
        nlinarith only [mul_nonneg hA0 hS0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)

noncomputable def oneLowerProduct (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => (1-3*(j:ℝ)*x/2)*oneLowerProduct x j

theorem oneTail_smallProduct (r j : ℕ) (hr : 100 ≤ r) (hj : j≤5) :
    oneLowerProduct (1/(r:ℝ)) j ≤ oneTail r j := by
  let R := (r:ℝ)
  have hR : 100≤R := by dsimp [R]; exact_mod_cast hr
  have hR0 : 0<R := by linarith
  induction j with
  | zero => simp [oneLowerProduct,oneTail_zero r (by omega)]
  | succ j ih =>
    have hJ : (j:ℝ)≤4 := by exact_mod_cast (show j≤4 by omega)
    have hJ0 : 0≤(j:ℝ) := by positivity
    have hA : 3*(j:ℝ)/(2*R+j) ≤ 3*(j:ℝ)/(2*R) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hP : 0≤1-3*(j:ℝ)*(1/R)/2 := by
      have hh : 3*(j:ℝ)/(2*R)≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      rw [show 3*(j:ℝ)*(1/R)/2=3*(j:ℝ)/(2*R) by ring]
      linarith
    rw [oneTail_recur r j (by omega),oneLowerProduct]
    calc
      _ ≤ (1-3*(j:ℝ)*(1/R)/2)*oneTail r j := mul_le_mul_of_nonneg_left (ih (by omega)) hP
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (oneTail_nonneg r j)
        rw [show 3*(j:ℝ)*(1/R)/2=3*(j:ℝ)/(2*R) by ring]
        linarith

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem half_geometric (r : ℕ) :
    (∑ j ∈ range (r+1), (1/2:ℝ)^j)=2-(1/2:ℝ)^r := by
  induction r with
  | zero => norm_num
  | succ r ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem half_secondfactorial (r : ℕ) :
    (∑ j ∈ range (r+1), (j:ℝ)*((j:ℝ)-1)*(1/2:ℝ)^j)=
      4-(1/2:ℝ)^r*((r:ℝ)^2+3*(r:ℝ)+4) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    ring

noncomputable def oneBase (r j : ℕ) : ℝ :=
    (1/2:ℝ)^j*(1-3*(j:ℝ)*((j:ℝ)-1)/(4*(r:ℝ)))

theorem oneBase_sum (r : ℕ) (hr : 100≤r) :
    2-3/(r:ℝ) ≤ ∑ j ∈ range (r+1), oneBase r j := by
  have hR : 100≤(r:ℝ) := by exact_mod_cast hr
  have hR0 : 0<(r:ℝ) := by linarith
  have H (j : ℕ) : oneBase r j =
      (1/2:ℝ)^j-3/(4*(r:ℝ))*((j:ℝ)*((j:ℝ)-1)*(1/2:ℝ)^j) := by
    unfold oneBase; ring
  simp_rw [H]
  rw [sum_sub_distrib,←mul_sum,half_geometric,half_secondfactorial]
  have hX : 0≤3*((r:ℝ)^2+3*(r:ℝ)+4)-4*(r:ℝ) := by nlinarith
  apply (mul_le_mul_iff_right₀ (show 0<4*(r:ℝ) by positivity)).mp
  field_simp [hR0.ne']
  nlinarith [mul_nonneg hX (show 0≤(1/2:ℝ)^r by positivity)]

theorem oneBase_actual_lower (r j : ℕ) (hr : 100≤r) (hj : j≤r) :
    oneBase r j ≤ (1/2:ℝ)^j*oneTail r j :=
  mul_le_mul_of_nonneg_left (oneTail_baseline r j (by omega) hj) (by positivity)

theorem oneBase_improved_first (r : ℕ) (hr : 100≤r) :
    (∑ j ∈ range 6, oneBase r j)+3/(r:ℝ)^2 <
      ∑ j ∈ range 6, (1/2:ℝ)^j*oneTail r j := by
  let x := 1/(r:ℝ)
  have hR : 100≤(r:ℝ) := by exact_mod_cast hr
  have hR0 : 0<(r:ℝ) := by linarith
  have hx0 : 0<x := by dsimp [x]; positivity
  have hx1 : x≤1/100 := by dsimp [x]; exact one_div_le_one_div_of_le (by norm_num) hR
  have hA : (∑ j ∈ range 6, (1/2:ℝ)^j*oneLowerProduct x j) ≤
      ∑ j ∈ range 6, (1/2:ℝ)^j*oneTail r j := by
    apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (oneTail_smallProduct r j hr (by have h:=mem_range.mp hj;omega)) (by positivity)
  have hB : (∑ j ∈ range 6, (1/2:ℝ)^j*oneLowerProduct x j) -
      (∑ j ∈ range 6, (1/2:ℝ)^j*(1-3*(j:ℝ)*((j:ℝ)-1)*x/4)) =
      (585/128:ℝ)*x^2-(837/128:ℝ)*x^3+(243/64:ℝ)*x^4 := by
    norm_num [Finset.sum_range_succ,oneLowerProduct]
    ring
  have hB0 : ∑ j ∈ range 6, oneBase r j =
      ∑ j ∈ range 6, (1/2:ℝ)^j*(1-3*(j:ℝ)*((j:ℝ)-1)*x/4) := by
    apply sum_congr rfl
    intro j hj
    unfold oneBase
    dsimp [x]
    ring
  have hx3 : x^3≤x^2/100 := by nlinarith [mul_nonneg (show 0≤1/100-x by linarith) (sq_nonneg x)]
  have hx4 : 0≤x^4 := by positivity
  have hx2 : 0<x^2 := by positivity
  have hC : 3*x^2 < (585/128:ℝ)*x^2-(837/128:ℝ)*x^3+(243/64:ℝ)*x^4 := by
    nlinarith
  have hInv : 3/(r:ℝ)^2=3*x^2 := by dsimp [x]; ring
  rw [hB0,hInv]
  linarith

theorem oneTail_sum_lower (r : ℕ) (hr : 100≤r) :
    2-3/(r:ℝ)+3/(r:ℝ)^2 <
      ∑ j ∈ range (r+1), (1/2:ℝ)^j*oneTail r j := by
  let F (j : ℕ) : ℝ := (1/2:ℝ)^j*oneTail r j
  have hFirst := oneBase_improved_first r hr
  have hTail :
      (∑ j ∈ range (r+1-6), oneBase r (6+j)) ≤ ∑ j ∈ range (r+1-6), F (6+j) := by
    apply sum_le_sum
    intro j hj
    exact oneBase_actual_lower r (6+j) hr (by have h:=mem_range.mp hj;omega)
  have he : 6+(r+1-6)=r+1 := by omega
  have hsplitA := sum_range_add (oneBase r) 6 (r+1-6)
  have hsplitB := sum_range_add F 6 (r+1-6)
  rw [he] at hsplitA hsplitB
  have H := oneBase_sum r hr
  change _ < ∑ j ∈ range (r+1), F j
  rw [hsplitA] at H
  rw [hsplitB]
  change (∑ j ∈ range 6, oneBase r j)+_ < ∑ j ∈ range 6, F j at hFirst
  linarith

theorem oneTail_prefix_ratio (r : ℕ) (hr : 100≤r) :
    (∑ j ∈ range (r+1), (1/2:ℝ)^j*oneTail r j)=
    prefixMass (3*r-1) 1 r/((3*r-1).choose r:ℝ) := by
  have hB : 0<((3*r-1).choose r:ℝ) := by exact_mod_cast Nat.choose_pos (show r≤3*r-1 by omega)
  have h (j : ℕ) : (1/2:ℝ)^j*oneTail r j =
       ((3*r-1).choose (r-j):ℝ)/((3*r-1).choose r:ℝ) := by
    unfold oneTail
    rw [←mul_div_assoc,←mul_assoc,←mul_pow]
    norm_num
  simp_rw [h]
  rw [←sum_div]
  unfold prefixMass massWeight
  simp only [pow_one]
  congr 1
  exact sum_range_reflect (fun j => ((3*r-1).choose j:ℝ)) (r+1) |>.trans (by
    apply sum_congr rfl
    intro j hj
    congr 1)

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem one_down_near (r i : ℕ) (hr : 99≤r) (hi0 : r-3 ≤ i) (hi1 : i<r) :
    (12/25:ℝ)*massWeight (3*r) 1 (i+1) ≤ massWeight (3*r) 1 i := by
  let R := (r:ℝ)
  let I := (i:ℝ)
  have hR : 99≤R := by dsimp [R];exact_mod_cast hr
  have hI0 : R-3≤I := by
    have H : r ≤ i+3 := by omega
    dsimp [R,I]
    have HH : (r:ℝ)≤(i:ℝ)+3 := by exact_mod_cast H
    linarith
  have hI1 : I<R := by dsimp [I,R];exact_mod_cast hi1
  have hB : 0<3*R-I := by linarith
  have H := Nat.choose_succ_right_eq (3*r) i
  have hC : ((3*r).choose (i+1):ℝ)*(I+1)=((3*r).choose i:ℝ)*(3*R-I) := by
    dsimp [I,R]
    have h := congrArg (fun z:ℕ => (z:ℝ)) H
    push_cast [Nat.cast_sub (show i≤3*r by omega)] at h
    exact h
  have hRatio : (12/25:ℝ)*(3*R-I)≤I+1 := by linarith
  unfold massWeight
  simp only [pow_one]
  apply (mul_le_mul_iff_right₀ hB).mp
  calc
    _ = ((3*r).choose (i+1):ℝ)*((12/25:ℝ)*(3*R-I)) := by ring
    _ ≤ ((3*r).choose (i+1):ℝ)*(I+1) := mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = ((3*r).choose i:ℝ)*(3*R-I) := hC
    _ = _ := by ring

theorem one_down_power_near (r j : ℕ) (hr : 99≤r) (hj : j≤3) :
    (12/25:ℝ)^j*massWeight (3*r) 1 r ≤ massWeight (3*r) 1 (r-j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have H := one_down_near r (r-(j+1)) hr (by omega) (by omega)
    rw [show r-(j+1)+1=r-j by omega] at H
    calc
      _ = (12/25:ℝ)*((12/25:ℝ)^j*massWeight (3*r) 1 r) := by rw [pow_succ];ring
      _ ≤ (12/25:ℝ)*massWeight (3*r) 1 (r-j) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
      _ ≤ _ := H

theorem one_localA_lower (r i : ℕ) (hr : 99≤r) (hi0 : r-4 ≤ i) (hi1 : i<r) :
    (7/5:ℝ)*((r:ℝ)-i)/((r:ℝ)+1) ≤ localA (3*r) r i := by
  let R := (r:ℝ)
  let I := (i:ℝ)
  have hR : 99≤R := by dsimp [R];exact_mod_cast hr
  have hI0 : R-4≤I := by
    have H : r ≤ i+4 := by omega
    dsimp [R,I]
    have HH : (r:ℝ)≤(i:ℝ)+4 := by exact_mod_cast H
    linarith
  have hI1 : I<R := by dsimp [I,R];exact_mod_cast hi1
  have hB : 0<3*R-I := by linarith
  have hN : 0<R+1 := by linarith
  unfold localA;push_cast
  change (7/5:ℝ)*(R-I)/(R+1) ≤ (3*R+1)*(R-I)/((R+1)*(3*R-I))
  apply (div_le_div_iff₀ hN (mul_pos hN hB)).mpr
  have H := mul_nonneg (show 0≤3*R+1-(7/5:ℝ)*(3*R-I) by linarith)
      (mul_nonneg (show 0≤R-I by linarith) hN.le)
  nlinarith

theorem one_rise_critical (r : ℕ) (hr : 99≤r) :
    unitRatio (3*r) 1 r<unitRatio (3*r) 1 (r+1) := by
  let N := (r:ℝ)+1
  let W := massWeight (3*r) 1
  let T := localT (3*r) r
  let P := prefixMass (3*r) 1 r
  let G (i : ℕ) := W (i+1)-T*W i
  have hN : 0<N := by dsimp [N];positivity
  have hW : 0<W r := by
    dsimp [W,massWeight]
    simp only [pow_one]
    exact_mod_cast Nat.choose_pos (show r≤3*r by omega)
  have hP : P<2*W r := by
    have H := prefix_geom_strict (3*r) 1 r (by omega)
    norm_num at H
    exact H
  have hG0 (i : ℕ) (hi : i<r) : 0≤G i := by
    have H := local_gap_nonneg (3*r) r 1 i (by omega) hi.le
    simpa [G,W,T] using H
  have hg (j : ℕ) (hj : j<4) :
      (7/5:ℝ)*((j:ℝ)+1)*((12/25:ℝ)^j*W r) ≤ N*G (r-1-j) := by
    let i := r-1-j
    have hi0 : r-4 ≤ i := by dsimp [i];omega
    have hi1 : i<r := by dsimp [i];omega
    have hI : (r:ℝ)-i=(j:ℝ)+1 := by
      have hh : i+j+1=r := by dsimp [i];omega
      have H := congrArg (fun z:ℕ => (z:ℝ)) hh
      push_cast at H
      linarith
    have hE : G i=localA (3*r) r i*W (i+1) := by
      have H := local_gap_formula (3*r) r 1 i (by omega) hi1.le
      norm_num at H
      dsimp [G,T,W]
      linarith only [H]
    have hAR := one_localA_lower r i hr hi0 hi1
    rw [hI] at hAR
    have hA : (7/5:ℝ)*((j:ℝ)+1)≤N*localA (3*r) r i := by
      exact (div_le_iff₀ hN).mp hAR |>.trans_eq (by ring)
    have hB := one_down_power_near r j hr (by omega)
    have he : i+1=r-j := by dsimp [i];omega
    rw [←he] at hB
    change _≤N*G i
    rw [hE]
    calc
      _ ≤ (7/5:ℝ)*((j:ℝ)+1)*W (i+1) := by gcongr
      _ ≤ (N*localA (3*r) r i)*W (i+1) :=
        mul_le_mul_of_nonneg_right hA (by dsimp [W,massWeight];positivity)
      _ = _ := by ring
  have hSum : (∑ j ∈ range 4, (7/5:ℝ)*((j:ℝ)+1)*((12/25:ℝ)^j*W r)) ≤
      N*∑ i ∈ range r, G i := by
    rw [←sum_range_reflect G r]
    rw [mul_sum]
    calc
      _ ≤ ∑ j ∈ range 4, N*G (r-1-j) :=
        sum_le_sum (fun j hj => hg j (mem_range.mp hj))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun j hj _ => mul_nonneg hN.le (hG0 _ (by have H:=mem_range.mp hj;omega)))
  have hConst : (∑ j ∈ range 4, (7/5:ℝ)*((j:ℝ)+1)*((12/25:ℝ)^j*W r)) =
      (7/5:ℝ)*(1+2*(12/25)+3*(12/25)^2+4*(12/25)^3)*W r := by
    norm_num [Finset.sum_range_succ]
    ring
  rw [hConst] at hSum
  have hStrict : 2*P < N*∑ i ∈ range r, G i := by
    norm_num at hSum
    nlinarith
  have HI := local_prefix_identity (3*r) r 1 (by omega)
  simp only [pow_one] at HI
  change prefixMass (3*r) 1 (r+1)-T*P=1+∑ i ∈ range r,G i at HI
  have hT : T=2-2/N := by
    dsimp [T,localT];push_cast
    change (3*(r:ℝ)-r)/N=_
    field_simp [hN.ne'];dsimp [N];ring
  have hR : 2*P < N*(prefixMass (3*r) 1 (r+1)-T*P) := by
    rw [HI,mul_add,mul_one]
    linarith
  have hNum : 2*P<prefixMass (3*r) 1 (r+1) := by
    apply (mul_lt_mul_iff_right₀ hN).mp
    rw [hT] at hR
    have H : N*((2-2/N)*P)=2*N*P-2*P := by field_simp [hN.ne'] <;> ring
    nlinarith
  apply (unitRatio_rise_iff _ _ _).mpr
  have hD : prefixMass (r+1) 1 (r+1)/prefixMass r 1 r=2 := by
    rw [one_denom_ratio]
    field_simp [(prefixMass_pos r 1 r).ne']
  rw [hD]
  exact (lt_div_iff₀ (prefixMass_pos (3*r) 1 r)).mpr (by simpa [P] using hNum)

end Astra2.GPUnit

namespace Astra2.GPUnit


theorem one_fall_critical (r : ℕ) (hr : 100≤r) :
    unitRatio (3*r-1) 1 (r+1)<unitRatio (3*r-1) 1 r := by
  let R := (r:ℝ)
  let m := 3*r-1
  let B := (m.choose r:ℝ)
  let P := prefixMass m 1 r
  let T := localT m r
  have hR : 100≤R := by dsimp [R];exact_mod_cast hr
  have hR0 : 0<R := by linarith
  have hB : 0<B := by dsimp [B,m];exact_mod_cast Nat.choose_pos (show r≤3*r-1 by omega)
  have hP : 0<P := prefixMass_pos m 1 r
  have H := oneTail_sum_lower r hr
  rw [oneTail_prefix_ratio r hr] at H
  change 2-3/R+3/R^2<P/B at H
  have hT : T=2-3/(R+1) := by
    dsimp [T,localT,m]
    rw [Nat.cast_sub (show 1≤3*r by omega)]
    push_cast
    change (3*R-1-R)/(R+1)=_
    field_simp [show R+1≠0 by positivity] <;> ring
  have hCmp : T≤2-3/R+3/R^2 := by
    rw [hT]
    apply (mul_le_mul_iff_right₀ (show 0<R^2*(R+1) by positivity)).mp
    field_simp [hR0.ne',show R+1≠0 by positivity]
    nlinarith
  have hEnd : massWeight m 1 (r+1)=T*B := by
    have H := local_gap_formula m r 1 r (by dsimp [m];omega) le_rfl
    have hA : localA m r r=0 := by simp [localA]
    rw [hA] at H
    norm_num at H
    change massWeight m 1 (r+1)-T*massWeight m 1 r=0 at H
    unfold B
    have he : massWeight m 1 r=(m.choose r:ℝ) := by simp [massWeight]
    rw [he] at H
    linarith
  have hEndP : massWeight m 1 (r+1)<P := by
    rw [hEnd]
    exact (lt_div_iff₀ hB).mp (hCmp.trans_lt H)
  have hNum : prefixMass m 1 (r+1)<2*P := by
    rw [prefixMass_succ]
    change P+massWeight m 1 (r+1)<2*P
    linarith
  apply (unitRatio_fall_iff _ _ _).mpr
  have hD : prefixMass (r+1) 1 (r+1)/prefixMass r 1 r=2 := by
    rw [one_denom_ratio]
    field_simp [(prefixMass_pos r 1 r).ne']
  rw [hD]
  exact (div_lt_iff₀ hP).mpr hNum

end Astra2.GPUnit

namespace Astra2.GPUnit


theorem unique_window_no_tie_max (m p r s : ℕ)
    (hr0 : (m+3)/3≤r+1) (hr1 : r≤(m+3)/3+1)
    (hs0 : (m+3)/3 ≤ s+1) (hs1 : s≤(m+3)/3+1)
    (hrs : r<s) (heq : unitRatio m p r=unitRatio m p s)
    (H : ∃ t : ℕ, (m+3)/3≤t+1 ∧ t≤(m+3)/3+1 ∧
      ∀ j, (m+3)/3≤j+1 → j≤(m+3)/3+1 → j≠t → unitRatio m p j<unitRatio m p t) :
    ∃ t : ℕ, (m+3)/3≤t+1 ∧ t≤(m+3)/3+1 ∧ unitRatio m p r<unitRatio m p t := by
  obtain ⟨t,ht0,ht1,hmax⟩ := H
  refine ⟨t,ht0,ht1,?_⟩
  by_cases he : r=t
  · have hsne : s≠t := by omega
    have H := hmax s hs0 hs1 hsne
    rw [←he] at H
    exact False.elim ((ne_of_lt H) heq.symm)
  · exact hmax r hr0 hr1 he

end Astra2.GPUnit

namespace Astra2.GPUnit


theorem window_small23_unique_short (m p : ℕ) (hm : 894 ≤ m) (hp : p=2 ∨ p=3) :
    ∃ t : ℕ, (m+3)/3≤t+1 ∧ t≤(m+3)/3+1 ∧
      ∀ j, (m+3)/3≤j+1 → j≤(m+3)/3+1 → j≠t → unitRatio m p j<unitRatio m p t := by
  let c := (m+3)/3
  let t := (m+2)/3
  have ht0 : c≤t+1 := by dsimp [c,t];omega
  have ht1 : t≤c+1 := by dsimp [c,t];omega
  refine ⟨t,ht0,ht1,strict_three_window (unitRatio m p) c t ht0 ht1 ?_ ?_⟩
  · intro i hi0 hi
    have hI : 99 ≤ i := by dsimp [c] at hi0;omega
    have hM : 3*i+1 ≤ m := by dsimp [t] at hi;omega
    rcases hp with rfl|rfl
    · exact ratio_rise_mono _ _ _ _ hM (critical_rise_2 i hI)
    · exact ratio_rise_mono _ _ _ _ hM (critical_rise_3 i hI)
  · intro i hi _
    have hI : 99 ≤ i := by dsimp [t] at hi;omega
    have hM : m≤3*i := by dsimp [t] at hi;omega
    rcases hp with rfl|rfl
    · exact ratio_fall_mono _ _ _ _ hM (earlier_descent_2 i hI)
    · exact ratio_fall_mono _ _ _ _ hM (earlier_descent_3 i hI)

end Astra2.GPUnit

namespace Astra2.GPUnit


theorem window_small1_unique_short (m : ℕ) (hm : 894 ≤ m) :
    ∃ t : ℕ, (m+3)/3≤t+1 ∧ t≤(m+3)/3+1 ∧
      ∀ j, (m+3)/3≤j+1 → j≤(m+3)/3+1 → j≠t → unitRatio m 1 j<unitRatio m 1 t := by
  let c := (m+3)/3
  let t := m/3+1
  have ht0 : c≤t+1 := by dsimp [c,t];omega
  have ht1 : t≤c+1 := by dsimp [c,t];omega
  refine ⟨t,ht0,ht1,strict_three_window (unitRatio m 1) c t ht0 ht1 ?_ ?_⟩
  · intro i hi0 hi
    have hI : 99 ≤ i := by dsimp [c] at hi0;omega
    have hM : 3*i ≤ m := by dsimp [t] at hi;omega
    exact ratio_rise_mono _ _ _ _ hM (one_rise_critical i hI)
  · intro i hi _
    have hI : 100 ≤ i := by dsimp [t] at hi;omega
    have hM : m≤3*i-1 := by dsimp [t] at hi;omega
    exact ratio_fall_mono _ _ _ _ hM (one_fall_critical i hI)

end Astra2.GPUnit

namespace Astra2.GPUnit
open Finset
open scoped BigOperators

theorem sum_contiguous_blocks {M : Type*} [AddCommMonoid M]
    (q a : ℕ) (f : ℕ → M) :
    (∑ i ∈ range (q*a), f i) =
      ∑ h ∈ range a, ∑ d ∈ range q, f (d+q*h) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]
    congr 1
    apply sum_congr rfl
    intro i hi
    congr 1
    omega

/-- The actual powered-binomial entry obeys the digit product in ZMod q. -/
theorem lucas_power_entry {q : ℕ} [Fact q.Prime]
    (n a d p : ℕ) (hd : d < q) :
    (n.choose (d+q*a) : ZMod q)^p =
      ((n/q).choose a : ZMod q)^p * ((n%q).choose d : ZMod q)^p := by
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  have h : (n.choose (d+q*a) : ZMod q) =
      (((n%q).choose ((d+q*a)%q) * (n/q).choose ((d+q*a)/q) : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff _ _ q).mpr Choose.choose_modEq_choose_mod_mul_choose_div_nat
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
    Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hd, zero_add] at h
  push_cast at h
  rw [h, mul_pow, mul_comm]

/-- Exclusive-prefix Lucas product: all complete lower-digit blocks and the
last partial block. Precisely the recurrence used by the finite modular audit. -/
theorem lucas_prefix_step {q : ℕ} [Fact q.Prime]
    (n a b p : ℕ) (hb : b < q) :
    (∑ i ∈ range (q*a+b), (n.choose i : ZMod q)^p) =
      (∑ i ∈ range a, ((n/q).choose i : ZMod q)^p) *
        (∑ d ∈ range q, ((n%q).choose d : ZMod q)^p) +
      ((n/q).choose a : ZMod q)^p *
        (∑ d ∈ range b, ((n%q).choose d : ZMod q)^p) := by
  rw [sum_range_add, sum_contiguous_blocks]
  congr 1
  · rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    exact lucas_power_entry n i d p (mem_range.mp hd)
  · rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    rw [show q*a+d=d+q*a by omega]
    exact lucas_power_entry n a d p ((mem_range.mp hd).trans hb)

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

def digitPower (q p n k : ℕ) : ZMod q := ((Nat.fast_choose n k:ℕ):ZMod q)^p
def digitPrefix (q p n k : ℕ) : ZMod q :=
    ∑ i ∈ range k, digitPower q p n i

def entryFast (q p : ℕ) : ℕ → ℕ → ℕ → ZMod q
  | 0, _, _ => 1
  | f+1, n, k =>
    if n < q ∧ k < q then digitPower q p n k
    else digitPower q p (n%q) (k%q) * entryFast q p f (n/q) (k/q)

def prefixFast (q p : ℕ) : ℕ → ℕ → ℕ → ZMod q
  | 0, _, _ => 0
  | f+1, n, k =>
    if n < q ∧ k < q then digitPrefix q p n k
    else prefixFast q p f (n/q) (k/q) * digitPrefix q p (n%q) q +
      entryFast q p f (n/q) (k/q) * digitPrefix q p (n%q) (k%q)

theorem entryFast_correct {q : ℕ} [Fact q.Prime] (p f n k : ℕ)
    (hn : n < q^f) (hk : k < q^f) :
    entryFast q p f n k = (n.choose k : ZMod q)^p := by
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  induction f generalizing n k with
  | zero =>
    simp only [pow_zero] at hn hk
    have h1 : n=0 := by omega
    have h2 : k=0 := by omega
    subst n; subst k
    simp [entryFast]
  | succ f ih =>
    rw [entryFast]
    split_ifs with h
    · simp [digitPower, ← Nat.choose_eq_fast_choose]
    · have hnd : n/q <q^f := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [pow_succ] using hn)
      have hkd : k/q <q^f := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [pow_succ] using hk)
      rw [ih _ _ hnd hkd]
      simp only [digitPower,← Nat.choose_eq_fast_choose]
      have hL : (n.choose k : ZMod q) =
          (((n%q).choose (k%q) * (n/q).choose (k/q) : ℕ) : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff _ _ q).mpr Choose.choose_modEq_choose_mod_mul_choose_div_nat
      rw [hL, Nat.cast_mul, mul_pow]

theorem prefixFast_correct {q : ℕ} [Fact q.Prime] (p f n k : ℕ)
    (hn : n < q^f) (hk : k < q^f) :
    prefixFast q p f n k = ∑ i ∈ range k, (n.choose i : ZMod q)^p := by
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  induction f generalizing n k with
  | zero =>
    simp only [pow_zero] at hk
    have h2 : k=0 := by omega
    subst k
    simp [prefixFast]
  | succ f ih =>
    rw [prefixFast]
    split_ifs with h
    · simp [digitPrefix,digitPower,← Nat.choose_eq_fast_choose]
    · have hnd : n/q <q^f := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [pow_succ] using hn)
      have hkd : k/q <q^f := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [pow_succ] using hk)
      rw [ih _ _ hnd hkd,entryFast_correct p f _ _ hnd hkd]
      simp only [digitPrefix,digitPower,← Nat.choose_eq_fast_choose]
      have H := lucas_prefix_step (q:=q) n (k/q) (k%q) p (Nat.mod_lt _ hq)
      have he : q*(k/q)+k%q=k := by rw [add_comm]; exact Nat.mod_add_div _ _
      rw [he] at H
      exact H.symm

/-- Fermat period in positive powers, including a zero base. -/
theorem power_residue_positive {q : ℕ} [Fact q.Prime]
    (p : ℕ) (hp : 0 < p) (x : ZMod q) :
    x^p = x^((p-1)%(q-1)+1) := by
  by_cases hx : x=0
  · subst x
    simp [zero_pow hp.ne']
  · have he := ZMod.pow_card_sub_one_eq_one hx
    have hp' : p = (p-1)%(q-1)+1+(q-1)*((p-1)/(q-1)) := by
      have h := Nat.mod_add_div (p-1) (q-1)
      omega
    conv_lhs => rw [hp',pow_add,pow_mul,he,one_pow,mul_one]

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

def digitNat (q p n k : ℕ) : ℕ := ((Nat.fast_choose n k % q)^p)%q
def digitPrefixNat (q p n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (digitPrefixNat q p n k + digitNat q p n k)%q

def entryNat (q p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f+1, n, k =>
    if n < q ∧ k < q then digitNat q p n k
    else (digitNat q p (n%q) (k%q) * entryNat q p f (n/q) (k/q))%q

def prefixNat (q p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f+1, n, k =>
    if n < q ∧ k < q then digitPrefixNat q p n k
    else (prefixNat q p f (n/q) (k/q) * digitPrefixNat q p (n%q) q +
      entryNat q p f (n/q) (k/q) * digitPrefixNat q p (n%q) (k%q))%q

theorem digitNat_correct (q p n k : ℕ) :
    (digitNat q p n k : ZMod q)=digitPower q p n k := by
  simp [digitNat,digitPower,ZMod.natCast_mod]

theorem digitPrefixNat_correct (q p n k : ℕ) :
    (digitPrefixNat q p n k : ZMod q)=digitPrefix q p n k := by
  induction k with
  | zero => simp [digitPrefixNat,digitPrefix]
  | succ k ih => simp [digitPrefixNat,digitPrefix,sum_range_succ,ZMod.natCast_mod,
                         ih,digitNat_correct]

theorem entryNat_correct (q p f n k : ℕ) :
    (entryNat q p f n k : ZMod q)=entryFast q p f n k := by
  induction f generalizing n k with
  | zero => simp [entryNat,entryFast]
  | succ f ih =>
    rw [entryNat,entryFast]
    split_ifs
    · exact digitNat_correct _ _ _ _
    · simp [ZMod.natCast_mod,digitNat_correct,ih]

theorem prefixNat_correct (q p f n k : ℕ) :
    (prefixNat q p f n k : ZMod q)=prefixFast q p f n k := by
  induction f generalizing n k with
  | zero => simp [prefixNat,prefixFast]
  | succ f ih =>
    rw [prefixNat,prefixFast]
    split_ifs
    · exact digitPrefixNat_correct _ _ _ _
    · simp [ZMod.natCast_mod,digitPrefixNat_correct,ih,entryNat_correct]

end Astra2.GPUnit

namespace Astra2.GPUnit


def auditPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
   97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,
   191,193,197,199,211,223,227,229]

def powerRepresentative (q p : ℕ) : ℕ := (p-1)%(q-1)+1

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

theorem auditPrimes_prime (q : ℕ) (hq : q ∈ auditPrimes) : q.Prime := by
  have H : auditPrimes.all (fun q => decide q.Prime)=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp H q hq)

end Astra2.GPUnit

namespace Astra2.GPUnit


/-- Linear exact integer Pascal-row recurrence; no external table or oracle. -/
def digitPrefixLoop (q p n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s => s
  | fuel+1, j, b, s =>
      digitPrefixLoop q p n fuel (j+1) (b*(n-j)/(j+1))
        ((s+((b%q)^p)%q)%q)

def digitPrefixLinear (q p n k : ℕ) : ℕ :=
  digitPrefixLoop q p n k 0 1 0

theorem choose_recur_div (n j : ℕ) :
    n.choose (j+1)=n.choose j*(n-j)/(j+1) := by
  rw [←Nat.choose_succ_right_eq]
  exact (Nat.mul_div_left _ (Nat.succ_pos j)).symm

theorem digitPrefixLoop_correct (q p n f j : ℕ) :
    digitPrefixLoop q p n f j (n.choose j) (digitPrefixNat q p n j)=
      digitPrefixNat q p n (j+f) := by
  induction f generalizing j with
  | zero => simp [digitPrefixLoop]
  | succ f ih =>
    rw [digitPrefixLoop,←choose_recur_div]
    have h : (digitPrefixNat q p n j+((n.choose j%q)^p)%q)%q =
        digitPrefixNat q p n (j+1) := by
      rw [digitPrefixNat,digitNat,Nat.choose_eq_fast_choose]
    rw [h,ih]
    congr 1
    omega

theorem digitPrefixLinear_correct (q p n k : ℕ) :
    digitPrefixLinear q p n k=digitPrefixNat q p n k := by
  simpa [digitPrefixLinear,digitPrefixNat] using digitPrefixLoop_correct q p n k 0

def prefixLinear (q p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f+1, n, k =>
    if n < q ∧ k < q then digitPrefixLinear q p n k
    else (prefixLinear q p f (n/q) (k/q) * digitPrefixLinear q p (n%q) q +
      entryNat q p f (n/q) (k/q) * digitPrefixLinear q p (n%q) (k%q))%q

theorem prefixLinear_correct (q p f n k : ℕ) :
    prefixLinear q p f n k = prefixNat q p f n k := by
  induction f generalizing n k with
  | zero => rfl
  | succ f ih =>
    rw [prefixLinear,prefixNat]
    split_ifs
    · exact digitPrefixLinear_correct _ _ _ _
    · rw [ih,digitPrefixLinear_correct,digitPrefixLinear_correct]

end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

def massLinear (q p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, n =>
    if n<q then digitPrefixLinear q p n (n+1)
    else (massLinear q p f (n/q) * digitPrefixLinear q p (n%q) (n%q+1))%q

theorem powered_choose_prefix_extend {q : ℕ} (p n k : ℕ)
    (hp : 0<p) (hk : n+1≤k) :
    (∑ i ∈ range k, (n.choose i : ZMod q)^p) =
    ∑ i ∈ range (n+1), (n.choose i : ZMod q)^p := by
  rw [←Nat.add_sub_of_le hk,sum_range_add]
  have H : (∑ i ∈ range (k-(n+1)), (n.choose (n+1+i) : ZMod q)^p)=0 := by
    apply sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp [zero_pow hp.ne']
  rw [H,add_zero]

theorem mass_lucas_step {q : ℕ} [Fact q.Prime] (n p : ℕ) (hp : 0<p) :
    (∑ i ∈ range (n+1), (n.choose i : ZMod q)^p) =
      (∑ i ∈ range (n/q+1), ((n/q).choose i : ZMod q)^p) *
      (∑ i ∈ range (n%q+1), ((n%q).choose i : ZMod q)^p) := by
  have hq : 0<q := (Fact.out : Nat.Prime q).pos
  have hN : n+1≤q*(n/q+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have hrem := Nat.mod_lt n hq
    have H := Nat.mod_add_div n q
    omega
  have HH := lucas_prefix_step (q:=q) n (n/q+1) 0 p hq
  simp only [add_zero,range_zero,sum_empty,mul_zero] at HH
  rw [powered_choose_prefix_extend p n _ hp hN] at HH
  rw [powered_choose_prefix_extend p (n%q) q hp (by have h:=Nat.mod_lt n hq;omega)] at HH
  exact HH

theorem digitPrefixLinear_zmod {q : ℕ} (p n k : ℕ) :
    (digitPrefixLinear q p n k : ZMod q) =
      ∑ i ∈ range k, (n.choose i : ZMod q)^p := by
  rw [digitPrefixLinear_correct,digitPrefixNat_correct]
  simp [digitPrefix,digitPower,←Nat.choose_eq_fast_choose]

theorem massLinear_correct {q : ℕ} [Fact q.Prime] (p f n : ℕ)
    (hp : 0<p) (hn : n<q^f) :
    (massLinear q p f n : ZMod q)=∑ i ∈ range (n+1), (n.choose i : ZMod q)^p := by
  have hq : 0<q := (Fact.out : Nat.Prime q).pos
  induction f generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have h : n=0 := by omega
    subst n
    simp [massLinear]
  | succ f ih =>
    rw [massLinear]
    split_ifs with h
    · exact digitPrefixLinear_zmod _ _ _
    · have hnd : n/q <q^f := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [pow_succ] using hn)
      rw [ZMod.natCast_mod,Nat.cast_mul,ih _ hnd,digitPrefixLinear_zmod]
      exact (mass_lucas_step n p hp).symm

theorem entryNat_zmod {q : ℕ} [Fact q.Prime] (p f n k : ℕ)
    (hn : n<q^f) (hk : k<q^f) :
    (entryNat q p f n k : ZMod q)=(n.choose k : ZMod q)^p := by
  rw [entryNat_correct,entryFast_correct p f n k hn hk]

def pairCheckMass (q f e m r s : ℕ) : Bool :=
  let nr := prefixLinear q e f m (r+1)
  let ns := prefixLinear q e f m (s+1)
  let dr := massLinear q e f r
  let ds := massLinear q e f s
  decide ((nr*ds)%q ≠ (ns*dr)%q)

def criticalCheckMass (q f e r : ℕ) : Bool :=
  let nr := prefixLinear q e f (3*r+1) (r+1)
  let plus := entryNat q e f (3*r+1) (r+1)
  let dr := massLinear q e f r
  let ds := massLinear q e f (r+1)
  decide ((nr*ds)%q ≠ ((nr+plus)*dr)%q)

theorem mass_linear_retains {q : ℕ} [Fact q.Prime] (f p m r s : ℕ) (hp : 0<p)
    (hm : m<q^f) (hr : r+1<q^f) (hs : s+1<q^f)
    (heq : (∑ i ∈ range (r+1), (m.choose i)^p)*(∑ i ∈ range (s+1), (s.choose i)^p) =
       (∑ i ∈ range (s+1), (m.choose i)^p)*(∑ i ∈ range (r+1), (r.choose i)^p)) :
    pairCheckMass q f ((p-1)%(q-1)+1) m r s=false := by
  let e := (p-1)%(q-1)+1
  have he : 0<e := by dsimp [e];omega
  have H (a b : ℕ) (ha : a<q^f) (hb : b<q^f) :
      (prefixLinear q e f a b : ZMod q)=((∑ i ∈ range b,(a.choose i)^p : ℕ):ZMod q) := by
    rw [prefixLinear_correct,prefixNat_correct,prefixFast_correct e f a b ha hb]
    push_cast
    apply sum_congr rfl
    intro i hi
    exact (power_residue_positive p hp _).symm
  have HD (a : ℕ) (ha : a<q^f) :
      (massLinear q e f a : ZMod q)=((∑ i ∈ range (a+1),(a.choose i)^p : ℕ):ZMod q) := by
    rw [massLinear_correct e f a he ha]
    push_cast
    apply sum_congr rfl
    intro i hi
    exact (power_residue_positive p hp _).symm
  unfold pairCheckMass
  change decide ((prefixLinear q e f m (r+1)*massLinear q e f s)%q ≠
       (prefixLinear q e f m (s+1)*massLinear q e f r)%q)=false
  apply decide_eq_false_iff_not.mpr
  intro hn
  apply hn
  apply (ZMod.natCast_eq_natCast_iff' _ _ q).mp
  push_cast
  rw [H m (r+1) hm hr,H m (s+1) hm hs,HD r (by omega),HD s (by omega)]
  simpa only [Nat.cast_mul] using congrArg (fun z : ℕ => (z:ZMod q)) heq

theorem critical_mass_retains {q : ℕ} [Fact q.Prime] (f p r : ℕ) (hp : 0<p)
    (hm : 3*r+1<q^f) (hr : r+2<q^f)
    (heq : (∑ i ∈ range (r+1), ((3*r+1).choose i)^p)*(∑ i ∈ range (r+2), ((r+1).choose i)^p) =
       (∑ i ∈ range (r+2), ((3*r+1).choose i)^p)*(∑ i ∈ range (r+1), (r.choose i)^p)) :
    criticalCheckMass q f ((p-1)%(q-1)+1) r=false := by
  let e := (p-1)%(q-1)+1
  have he : 0<e := by dsimp [e];omega
  have H (b : ℕ) (hb : b<q^f) :
      (prefixLinear q e f (3*r+1) b : ZMod q)=((∑ i ∈ range b,((3*r+1).choose i)^p : ℕ):ZMod q) := by
    rw [prefixLinear_correct,prefixNat_correct,prefixFast_correct e f (3*r+1) b hm hb]
    push_cast
    apply sum_congr rfl
    intro i hi
    exact (power_residue_positive p hp _).symm
  have HD (a : ℕ) (ha : a<q^f) :
      (massLinear q e f a : ZMod q)=((∑ i ∈ range (a+1),(a.choose i)^p : ℕ):ZMod q) := by
    rw [massLinear_correct e f a he ha]
    push_cast
    apply sum_congr rfl
    intro i hi
    exact (power_residue_positive p hp _).symm
  have HPlus : (entryNat q e f (3*r+1) (r+1):ZMod q)=(((3*r+1).choose (r+1)^p:ℕ):ZMod q) := by
    rw [entryNat_zmod e f _ _ hm (by omega)]
    push_cast
    exact (power_residue_positive p hp _).symm
  unfold criticalCheckMass
  change decide ((prefixLinear q e f (3*r+1) (r+1)*massLinear q e f (r+1))%q ≠
       ((prefixLinear q e f (3*r+1) (r+1)+entryNat q e f (3*r+1) (r+1))*massLinear q e f r)%q)=false
  apply decide_eq_false_iff_not.mpr
  intro hn
  apply hn
  apply (ZMod.natCast_eq_natCast_iff' _ _ q).mp
  push_cast
  rw [H (r+1) (by omega),HPlus,HD r (by omega),HD (r+1) (by omega),←Nat.cast_add,←sum_range_succ]
  simpa only [Nat.cast_mul] using congrArg (fun z : ℕ => (z:ZMod q)) heq

end Astra2.GPUnit

namespace Astra2.GPUnit

def digitTablePrimes : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
def digitTableBlock (q i : Nat) : Nat :=
  match q with
  | 3 => if i<2 then (if i<1 then 0x41002040040 else 0x1002040040) else 0
  | 5 => if i<4 then (if i<2 then (if i<1 then 0x400400c4040101002040040 else 0x2040000040041002040040) else (if i<3 then 0x40040043040001002040040 else 0x20401020400c1002040040)) else 0
  | 7 => if i<6 then (if i<3 then (if i<1 then 0x41001004086040085040044040101002040040 else (if i<2 then 0x3081000005040003040183040181002040040 else 0x410010051800400c20400000400c1002040040)) else (if i<4 then 0x30810000030401050400c5040101002040040 else (if i<5 then 0x41001004084040143040146040181002040040 else 0x30810060c20401420401020400c1002040040))) else 0
  | 11 => if i<10 then (if i<5 then (if i<2 then (if i<1 then 0x410010010060c908a0400c51090401c91c80402401c100a146040145040204040101002040040 else 0x51030810000080c504000308a0400001c604000910100a14404010604024a040181002040040) else (if i<3 then 0x410010010081002440401840c704024a08304010620100810504014a040046040281002040040 else (if i<4 then 0x51030810000022860400040c504024a14404024228100000a0401840402850401c1002040040 else 0x410010010060c20c20400402800401c92800400c10010020420400c2040102040041002040040))) else (if i<7 then (if i<6 then 0x510308100000608a04008a2440402041850401ca1810031c6040105040204040001002040040 else 0x410010010020490c50401c10030401021870402832410060c404024604024a040241002040040) else (if i<8 then 0x510308100000724404024028604018300a04024314100118504008a040046040141002040040 else (if i<9 then 0x4100100100a1472860400c02880401832090401860c100724a040284040285040201002040040 else 0x510308100a1440c20402440c20402040c20401c30810060c20401420401020400c1002040040)))) else 0
  | 13 => if i<12 then (if i<6 then (if i<3 then (if i<1 then 0x400400400401ca0cb08c0402891c42c10052401ca0402422c90402cc0c80403091c10060c60400c5040204040101002040040 else (if i<2 then 0x61440c20400000c40450400070c728100000a00404000710004000028b0400422c10052400401440401ca040181002040040 else 0x400400400400c80c81c60400c42480010072890420402000460402cc2c6040004241003209040200040102040281002040040)) else (if i<4 then 0x61440c20400001031c40400060c010100a14900a0400c11420400472ca04024028100a1420400ca040204040141002040040 else (if i<5 then 0x400400400401ca3071080402890c714100000a2040400cc0890401ca1cc0400c90c10072860402cb0401ca040201002040040 else 0x61440c20400000420400400410810810060c20c204030030004000030004028c0010020400400c2040102040041002040040))) else (if i<9 then (if i<7 then 0x400400400401832821830401c62052c10072811ca0402c81060400c830704014620100c189040105040204040001002040040 else (if i<8 then 0x61440c204000028918a0402c524028100c1830040400c12c20400c81440400c01010092c20402c40401ca0402c1002040040 else 0x4004004004024b0cb28904004b1850010011c604204014004904028510904010b18100a1460401400401020401c1002040040)) else (if i<10 then 0x61440c204000024a04b0400882c810100000400a0402c62800400001050402021410060c00402ca040204040301002040040 else (if i<11 then 0x400400400401830460c70401c630314100524620404008a00604024b2030400463010000090401cb0401ca040241002040040 else 0x61440c20403061440c20402c510308100a1440c20402440c20402040c20401c30810060c20401420401020400c1002040040)))) else 0
  | 17 => if i<16 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then 0x4004004004004024d10e0cf0900403501492c43c100f4001441ce04040530a2cd04020404b40c04010c1852c100204b30a0400480c904024d3080403451c100f406040405040204040101002040040 else 0x81c61440c204000010610d38504000f34e28c2810000102073c004001004e34904000020a08304000408140100000204e04004740e0403d03d00401870c100e1c90400800400ca040181002040040) else (if i<3 then 0x400400400400401021013470ca04018708f1832010060c42890850402c82c310c04004940d0860401501033c10012461d004008e2030400810040400c534100810704018e04014b040281002040040 else 0x81c61440c204000004e28e3400400091441413810000100c218204010034e34e0401021821850401ce28914100810040004040010004038718504010414100204e0402020402ce040041002040040)) else (if i<6 then (if i<5 then 0x4004004004004024d14b04420304030531038334100204240f0ce0402090c51840400003013cb0402c80401c10000061c90403c00ca04000040c04020a20100810f040005040306040001002040040 else 0x81c61440c204000034434b30e0400022cc4074010052ca20724004004534040304000008a20904004a0812810052c204504024f3450400ca24a0402052410073030402000403d00403c1002040040) else (if i<7 then 0x400400400400400003c30070c904008e2c74041c100c18701028504010c1cf40804024d0870040400c728918100c18b30304040c0900400ca24d0401863c100f40b04020e0401cc0402c1002040040 else 0x81c61440c20400004000420420404100103d00010020400400420400c20c204004034f4000400403900100010060c40c204004004204010204004004100100f4000400c20400000400c1002040040))) else (if i<12 then (if i<10 then (if i<9 then 0x400400400400401cc0ca10935004038808620f10100730d20710e04004c1431060403062502c70401093ce20100810b30a04014a3c90403d03cb04000a3010060cd04010504034f040101002040040 else 0x81c61440c204000010210c3450401ca30d2472410081032ca08004018408f38a0400002473d00402000810c100810204e04030430e04018308304038340100730a0403c0040049040181002040040) else (if i<11 then 0x400400400400402851ca3c400a0400042453502c100e1c808120504018918f40704010230f24d0400c50101010060c61d00402493c30401cc2cf0400cf18100d3cc04040e040408040281002040040 else 0x81c61440c204000004524510004008a38d3811410102070c23c20403401051050401023c23ce0400472ca3810093404000404003400403d03ce04034d381002045040002040285040041002040040)) else (if i<14 then (if i<13 then 0x4004004004004008128438b3c304014a0c715018100328b38d20e04024839000f0400ca3c930804038d0c23010073061c904010300a0401cc2c704010d2c100d3c40400c504024d040001002040040 else 0x81c61440c204000034534f40e0402873d00cc0c10032892ca20004024024d3100400003c724a0401cb0812410032820450400cc38504004920904038628100e1d00402400401830403c1002040040) else (if i<15 then 0x4004004004004024d2c62423c90403cc3cb0cf30100810530b00504034528108b04034f2442cf04014e2ca34100f40b3030403c335004018308604034c1010060c804038e0403870402c1002040040 else 0x81c61440c20404081c61440c20403c718510308100e1c61440c20403461440c20403061440c20402c510308100a1440c20402440c20402040c20401c30810060c20401420401020400c1002040040)))) else 0
  | 19 => if i<18 then (if i<9 then (if i<4 then (if i<2 then (if i<1 then 0x4100100100100100a14f1100d109204015240724d1110403063040c61d00401903c838b3c10032c529140e0402c93ce0cd0403d12c428c0404461522c101225020a0402514890403872880401c31c100d406040405040204040101002040040 else 0x920718510308100000e1cf44b38504000400e28d20a04000008e3440d10400040cb3441c10000023c40d204000418544c04000008a3080400103d11810122512860401ce34804030640c04030f48100530704035104004a040181002040040) else (if i<3 then 0x4100100100100100e1c049114d04c0403c748b00700c04048941140518d04024510328224100f44a08308d0400c22481c004024e1c634204044308e34100f4520080401461c00401022820400c120100a14c040108040489040281002040040 else 0x920718510308100000d08e28c0d10400062431902860400003c40d140a04000615134848100530828308504028b1c638804028504d24c04044048e1c10060cf10704010048c04004a14804028e14100a15204014a040306040481002040040)) else (if i<6 then (if i<5 then 0x4100100100100100a1480493850c704010630f2472850403d10ca2451830400903c424d2c100938948a24f0401c938d18904030604938804034204f10100a15011104034928d04004a18c04044818100734a0400d20403500403c1002040040 else 0x92071851030810000081c63873c804000908a0cb00804030638d30510c0400c10121c020100204908100c0403c73ce3420401cd08124204000614d30100408100c04004e34204035024204024430100000804040c040408040241002040040) else (if i<7 then 0x4100100100100100530840948220604020a3cb18c2120403874081c928e04029244a01110100530300718b04038128944d0402853c844c04018e3444010032d22850403cc3490400810c8040244281007351040107040183040401002040040 else (if i<8 then 0x920718510308100000238318240a0400043901c210704035000c2c510604010614d40a1410020440081d10400cf49128c04018318e4480400481ca48100e1cf2120402c718804040808c0401c34410060c50402460403870402c1002040040 else 0x410010010010010060c20400400420402441440c40c20403d14804914800404124504520010114914804800400c20c20400402040c20c20401c30810010020420c20404800400401020420400c1081002042040142040000040041002040040)))) else (if i<13 then (if i<11 then (if i<10 then 0x920718510308100000a48b1403d204034314f44d1110400cb14d30f3850402c204d1ca18100a15234614704005028944804004a11028c0403c511128100e1c020a04030308c04018318804010b1c100b3c60404050403d1040001002040040 else 0x410010010010010032c64871523c50403c218140d20a0401830481d148404038308a2113810000022004830404850c238904020418e3080404861473c10032c328604045148d0403d120c0401424810040870403510400cb040441002040040) else (if i<12 then 0x920718510308100000c2ca0cb10c0402c534638700c0403d12892103c80400c10122c030100204d0810080404922ca2420404890813420401d140920100408100804020a24204028534204030f20100000c04010804014c040341002040040 else 0x4100100100100100408f11004331104038d2841d028604024e48a24414b04044c2c420d0c100000f34101004024830b00d04035030524c04030718238100a14c10704014e3c90403502c804030f14100531204014a0402cf040141002040040)) else (if i<15 then (if i<14 then 0x92071851030810000033c44892c704004e20b14728504024e2420503d204030a25130828100000e14d30604044345024c0403502c038804004f3894410060cb11104044614804018348c04024418100e1ca0400d2040285040201002040040 else 0x4100100100100101148718540904804010b48700b00804014c10511044904024510338234100c18e0830890400c234c2c004004a49124204034308a24100f45200c04024a2c00401023820400c130100d40804040c0401cd040381002040040) else (if i<16 then 0x920718510308100000f1101ca10604038d20448c21204014c0cb28c2c70401c048b0844410012811103ca04040e14430804020438744c0400c308c14101224228504015140c0400cb3480403902810040910401070404520401c1002040040 else (if i<17 then 0x410010010010010060c54460d210a04004e1064021070400004040d044f04028100814b40100d40010f3840401923ce1c904048930144804024c2ce0c101224121204010a2cd0404890cc04018c44100e1c504024604024e040301002040040 else 0x92071851030810122481c61440c20404481c61440c20404081c61440c20403c718510308100e1c61440c20403461440c20403061440c20402c510308100a1440c20402440c20402040c20401c30810060c20401420401020400c1002040040))))) else 0
  | 23 => if i<22 then (if i<11 then (if i<5 then (if i<2 then (if i<1 then 0x4100100100100100100c1921531140d509604019008340b2511150400cd0d610c58a1d40403531cf30058b4c101224a51244641204025530828759104040835624119004020d01628e3c100408b30a00e04009630028d04004c28254c0403123ca2c10060cf00a0400c13890403521880404961c1009406040405040204040101002040040 else 0xb2892071851030810000112540962473850400074912470c800a0400003d650244b0910400153d42c51150c100001638a24348e0400131ce28118404000054904611304001638d1ce34100000b28654904000f1c140704058b1cc4c704051530a24101559054d04034655304014e2040401093810162c304005104050a040181002040040) else (if i<3 then 0x410010010010010010115002d20433025100405414521d43121940401833d41cd05544604030a1cd24614838100334e0914131cf04048328f01334304004c58f0d41d204050540f30720101020109118d0400433cc0040400003c93950400c254b3010115001910402c54470402d139604010428101558b040053040285040281002040040 else (if i<4 then 0xb28920718510308100000a3c91d53491910400112ca3cb49054d04000014255304b58404000f0802d550714100001610b29408904024705515038a0404891561025430405540812c81c101150e3540930403c62d50ce04035208050e04010d0544c100b4440870401421c30402500ca0402cb2410000050404040400cd040481002040040 else 0x4100100100100100100c18150c14b35014f0405510831ca05134b0401cf4c711441520c04058424231140b10100130d24059135604001534129410704038710c20f3080400c35950cf40101225148934504038114a1930402854c33860402c641350100409434904054a3910402042520401ca0c100b45504014d04014e0402c1002040040))) else (if i<8 then (if i<6 then 0xb28920718510308100000e2053cb58e31304000f30b15408c19104000044f1d12c22430403ca04b4892162410060c24c100e20d04055340e4c334504004c10148550e0402004501c51010073cc2d02870401014890ca04000014f34a0404c94081c10122402840402c558e0404890050405833410073c90404830402d1040501002040040 else (if i<7 then 0x4100100100100100101224240c05358534b04014f4d418c58b09604020434558b0891d00403822554c30921c10000013c20512150403c358e10235304020454240454c04058e1442d350100335148538a0400484413d10405562543080404ca20e3c10122423850405151cd04048940604014f1010122520405490401830403c1002040040 else 0xb28920718510308100000f3404c73132840400141c610b2040870400cd2c22450d230a04000a0953c719544100940f34a2415930403d215340a18d04004c4c61001c504044c28904f3810013165524030404440913c90401cf3085890401c35040c100a15440e04004054504008140d0401804c100f4d10403ca040387040141002040040)) else (if i<9 then 0x410010010010010010040860c12922c03520403441872964025860400000cd04a1c320b0401d238014100434101428b20204508804000a21204650904030645340748f04051034c21558100c18824318404048e44d28504020454c59404014321454100941418304039254a04014e29004054844101224c04054e0403d3040201002040040 else (if i<10 then 0xb28920718510308100001514a1d134454d0400130401d524634904014e54f1832880070401481834903cd28100f4d208d30a4450404811802c300e0403065022465040401d61850d44c10033524453110401161842c30403d31c454304008c11244100b44f3130403463440402850ce0400481410060ca040487040489040381002040040 else 0x410010010010010010115155135155800400404955800420420400401020c20420405800401430830810010810020420405805800402440c20c20420402040c40c20400400410165560010020420c20c20401420c20420402040c20400405165560010020420c20400400420400005800400410810155800401420401020400c1002040040)))) else (if i<16 then (if i<13 then (if i<12 then 0xb28920718510308100000b54c10b14a1830403454d214a2002840404541c32002954850403864491914044c100a14438c2d624704050f1820143110403d304f0915890402121443cb2810040903cd00e04050848640d0400cd2c358d04010d28f38101150800a0403111090404084d104028f1c1012253040405040204040101002040040 else 0x410010010010010010053943004952cd1940403162cc51648d14f0401cf0071403c90080402060122430880c101355638a24f1cb0405874821940840404891d32d038604048a08148b30100811044d5490400443065470405564801d204051634f40101150354d0404c945304000045504019338100539604005104050a040181002040040) else (if i<14 then 0xb28920718510308100001420f2475483490401cd5131d12433850403874802843cc2130404d13881010143810122484cb28748a04029618b0d640304050a5043c94c70400864503524410115040d218d0404cc01420404030654f50404044810e3410073cc1910404c950704014e2c30403502810060ce040053040285040281002040040 else (if i<15 then 0x4100100100100100100a1520114c53515080402c018708634f50c04050a14254014f0d50403c439010e34314100941158615201004054d1c450818a0402503120154560404c014439148100941600709304028f29408e0401cf59444b04008d04518101428008704024458304004c58f0400872410040940404040400cd040481002040040 else 0xb2892071851030810000050500113cc00a04050f1c609635440e04035238258608744d04028c4412d03d41010060c254c2d030304009638240328704048919544155104005649158a2410013040d134504034c20d2530403522501130405962461410020463490400c151104058b4070401530c101020404014d04014e0402c1002040040))) else (if i<19 then (if i<17 then 0x4100100100100100100c18f2464c031458604028d4110083435080401cf5532c148941604000900d50b2932410073d028f38044c04024d2880ca5050401834953c244b04038b14449454100d49558428704020324044a04028529448f0400c22514810162d428404004018e04058b0940401c03410142900404830402d1040501002040040 else (if i<18 then 0xb28920718510308100000755114a1c140e0401ce28901110f18304058b0912d635448904040d50818d3131c10115132944c344404059238640e0930400cd1c344558d04045120738614100d48e34038a0405875454d104040848655104041344b28100f4c33850402c54cd0401022530402d01010094070405490401830403c1002040040 else 0x4100100100100100101354610e48709211504010549354e2cf35204010211208611334f04058141438614d4410040830555050c60402033441c150d0400812154cf59404020c28904a2c10060d044e40304020b3450c90405564cf19004054b15558100810c40e04054a3050402d124c04004f4c100c1880403ca040387040141002040040)) else (if i<20 then 0xb28920718510308100001340e15410f0870405820164c704f31304050a1d115340c44e0403d03032040d634100d4913881c30110400c054808754904028540e2c234a0404025954440c100d4903c918404028a1c300504004c1941c504008c44510100f4cf18304014258a0403d33c904004344100940d04054e0403d3040201002040040 else (if i<21 then 0x4100100100100100100b4530c82c114e50c0404414d435628d51004008144b08530a09204048f3502061472810081053005812140400c528440814e04050a0530c039504011208158518100130721331104001434b4830401cf0c04560402c654720100e1c931304014248404008158b0404c214101558f040487040489040381002040040 else 0xb2892071851030810162ca2481c61440c204054a2481c61440c204050a2481c61440c20404c92071851030810122481c61440c20404481c61440c20404081c61440c20403c718510308100e1c61440c20403461440c20403061440c20402c510308100a1440c20402440c20402040c20401c30810060c20401420401020400c1002040040))))) else 0
  | 29 => if i<28 then (if i<14 then (if i<7 then (if i<3 then (if i<1 then 0x400400400400400400400403d61d719815911a0db09c0405944077192504495c46c100b5004142115585901da04051c04f1433874452d90402855c721a18871241804015c60c6411436565c10115c54d60db1d90160405cd55b6084d121504068d0151924c045404034d40505109b4c101565170661625204064140c5c15510406dc08e6d91500407095951933c100e1c250114e0401d42c954d0404892c024c04024909b2c101360e44a0406062090403060080401961c1003406040405040204040101002040040 else (if i<2 then 0xe34c2ca2481c61440c20400001cc34860160468138504000c6426505410170512810000062d86423c60980510400133d624500965a4da0400006007170190923880400130c424d69609654100001809624d4ce6c704000a11a45644d4d804000015c1871965ce04001120341570c18100001749b5925c004000b48268631904000051569671704005771b14a5c100b5184c64d90405832451800401d23893c60406906493810102183d80405cc2070402856d504064120101429a04031104050a040181002040040 else 0x400400400400400400400401d21ce0854cf14a5ce51604054c18230e1c20cd0900c101768120e6811c568d25804021060d7144561d30d504060c3c824c4185066d10402153db50019b0c51810081014d109668018b0403d52d869340811a0405da10e0d45464900406491ca10b01710100a14f30728224d0400150da5d238804058b25a4cb3cc0400163ce0d94c100a15970d4d704000371421204070e59901b0403577163c100340200504028b4d404025319904045938101360a0406c70406dc040281002040040)) else (if i<5 then (if i<4 then 0xe34c2ca2481c61440c204000024d31054e1cd5862d10400021c059c0c920128f60100001668205770549b51904000341904e49801c2110400001081cb11128f7150400032072d800d4d960100d55914b40059a08804040b10d4d76cb10804058b3c84503d44d904064018a3d370468101c3872d154524204070435259c55a0401022072d845504060010331054100c1935dc11a0400c468a24204050a5db51a0406ca41564100b5190880405992480403d609804008c5410183110403190404d8040481002040040 else 0x400400400400400400400403d630648430715258025b0400973892c01965d93d74c100b5194dc41504c2450150400893025d415268e4880406dc39454730f28271a04031b48630538b60d38100748358431360a4c30405503921cd6d84d90400d028c08e3d72d60402561132845ce4010081065075933520402874485891180404d819261568b04019c1445c050100d55c39608704014709c2cd04050a35c10f04059c3032410094cb5860400986dc0404574d104064f14100409704060a04060c040141002040040) else (if i<6 then 0xe34c2ca2481c61440c20400006041590d00c73122c704000a0d00dc20c2db58014100000d58f4005923110480400026546d53105d801804065b49b69105820f25904000261914b11b09b6810074891001cd69128e04004d00504a0582110406dc2184d44da6d70406513446860572810162db4963474000400436d42cf7150401026dc2023c604060128910d1810162d120f21504044548c3400400d028138a04055154e5c10142913510403153ce04028529a0404816410054580402c8040285040201002040040 else 0x4004004004004004004004040851525a38f0c20420520404020c44040c41510114810102072074d24404524c20406ce6895495542144c20405da38d38204d39a38204000e3db69960c2dc0010060cf6ca6dc6cf38d0403dc40f0c23820c20400d044030005204d0403140d45561464810183181c864d38d04069b3d07000420402d40d44c71920405c308134c34101565a38204004004005219204010238204d04029349348100c1920400406c545204068d38204019100100544004070004068d040381002040040))) else (if i<10 then (if i<8 then 0xe34c2ca2481c61440c204000019348218f6115dc0d904001564538750d3156c220100000959a6452421cd59a04010d49870444a38d4d904018340070c55a18a3d804059669924e4974092010142970166822d87150403926c468a5dc21504020445a0c204511a04060468a39b10844100a14e6d41095820407115db2c435104035538d6822d80400d20811d46010162d00042110403894975820405da08f6110405d024d6810040867150401915950403d67080406d260100d55904045a040408040681002040040 else (if i<9 then 0x4004004004004004004004004f48d6573065415d30cb0405d930651c11864a3422410162d13193530d814c1910401dc4950cd3d83415da0404891cc34b44704c5880404ce0525db2d504928100e1c930459261618f0405551c020d3d94d80401d235b04d38350c0403173cd0186ce7010040904891d131204064919660f25904000054425365b0407052893111010081006d00060402cc19070d0401511c52c30400526ce4c10136066c70401193d00406dc1950401545c10115c504054e0403d6040541002040040 else 0xe34c2ca2481c61440c20400004092912cf2d00093ca04001261c61331140c71618101a3512904556d635a0580402963405ce55a5151550401022420483031c155104019469b50019a09a64100b51b3890cc4170050403c504e24224011a04060c14145244b3070403c470630555b5c101769600530364004009624f59b0880404574933031ce04050701c3c838100545a11b1080402883031000405da45871704008320e1c10060da55a04000f1850400d00190406c14410196d50401980403060402c1002040040)) else (if i<12 then (if i<11 then 0x400400400400400400400405da14148829151a1966cc04050500711259044e5983c101b71545615b0d20146d90405562d345c24f44025104030664005434224749504008470b3dc10f5461c10162d500f44469055b0405841d00453da10804048914229b70135c0403d828061471750100f59301735850d04070465405809a04008140421331604001c0c228e24101b70f14730504064f5845520404d834364b0400db11c0c100810245704040e0c40400815580402c228100340e0405460400d0040501002040040 else 0xe34c2ca2481c61440c204000010a24f60015258f60804000331158631960010d44100f59b10d31168a0c73150405836402422150401080406dc14b29054e4dc55a0402cc5546937151524410156421937156833190404d055924f54e4d90400d059b0810092150406413940062936010176822156d46820402872d468a3d804020445058f51a0406022072d168100409804a4d804050015b6820403870062d804029618f5410094dc31904024469904040831104029668101b708040255040151040241002040040) else (if i<13 then 0x400400400400400400400404d869100815528e4cd19004050e5484c02451914d02c10196cb0983194885d21480402024125477030115980403873d86444424951d90406c121914b1135c41410094cb3430171cf20c0403014d814e19521104060c0ce41c01a3840401963146d251b24100d54361470e1520401450ca09b3950405da41c2171dc0402463ce4190c100a15c1c468a04031111308d0405da2d30d60400472d26c100545428e04050449304068d21a0406041810081070405970402d4040401002040040 else 0xe34c2ca2481c61440c20400000400420c20c204070004004101c00101c6dc00100100a1440c20c20420c204204059969b7000400420420400000407007007000420402c510510308308308101b7000420c20420400400c20c20c20c40c204055961969b69b70004071c00101c01c00101b7000400420400402441441440c204065b7007007000401430810810010060c20c40c204069b69b70004065b7007000401c30810010020420c20407000400401020420400c1081002042040142040000040041002040040)))) else (if i<21 then (if i<17 then (if i<15 then 0x400400400400400400400406dc3814804ca0980590030400c70d708549968550a10100e1d00c74dc0c009941a04031858849424254429904004f68a2d60805010d80406174c23d461a4d65c100c19828769504c4090406cc10a35a3d121504068d0085cb30238b04050270a1962043010000086843d110d0403582455c15510401513823d168f0402095951d440100a1402c114e04064051629204020408d5930406d22c750101429444a0401575560403d64080401151c101564604040504065b040001002040040 else (if i<16 then 0xe34c2ca2481c61440c204000059b6823d56c700445a04051b2d15c32114163dc54101020e4c308854115b11104050011a28e4dc30b11a04068d49759b10839b0880402982073100043565410156415c34146823d804009469370424d4d80404577056da6492110403ca4d820d19364100b51a08b41464204020f21568631904048949159a0c80400966da4d820101a3515864d90404d059a64204008114a4190400d370c44100f5863d80403956580403d63d504060f20101a35a0403110403550406c1002040040 else 0x400400400400400400400403064581c44cf6413852c90400c05d324701864f68c7010040863531cb4536ce2980403932d61cf49725a29504028509865669239c1d10400c46cf2115c21c51810013d20024483093d404058c58611a00811a0401d264f68929934f0403431426433886c101c3841c27073920400c86945d23880405da70b10c4130400563ce6523010142816cd4d70402070cb5cd04048905b0840403d801740101a35b0050404d228b0406dc3d904008338101564a0406c70401830405c1002040040)) else (if i<19 then (if i<18 then 0xe34c2ca2481c61440c204000051865540941608f50e0406da09809900614c0db1c100544a39350d48c7080590406414480d33d54116910403060861415ca0db39504038a3d050425909960100a14154f29740c45704014e54161c60b10804070e49941140b3060400836966c259b1410162d23944031c004058155a59c55a04030600115538a0404c72ca04528101360811c11a0404cc1555800403065922c504049468218101a3480880403c861704040845804024154100f5910403190403870403c1002040040 else 0x4004004004004004004004045711b3c055048218d5840402db48d2d670f40e6103010156416044150535923550404427094541932d76c804050a60109055235561a0406046073463d208d3810060d27112505463dc04018c3920065584d90405594d16cf40850904055c4425906913c101769829a2ce20d0404da40758911804070e0d46801540404dc1443942c101225005608704004500351204058b2166d00404cc6505810156445860406c50830402533d10403981410013d704060a040253040701002040040) else (if i<20 then 0xe34c2ca2481c61440c204000014e3563dc31055b51804070468a5db1cb29771568101564948b2974146823c80405dc14a0c94963ce4d804068d58204a5c034631904058d1853943535db68101429361c55b2d43510402875190094982110400d064938d30510804029870804a3c854101768a4d70c94820400c42422cf71504070e4916834190406ca4d25c364100e1cd58f2150401c03534820401d260445504050219c20100340935104064c49104040835a0406d46410040980402c80405da040641002040040 else 0x400400400400400400400404572cc6074d40c204204d0400555972d759760c00c3410196da6da38d30030d3820404172dc41c40f6cf3820403874d24c20524c74c20402935081c615141c0010060d42192092144d20400495540c24c20c204058b30044004d0520402c55851876193410054455971924d204069b28b70004204004f0cf39a64d04048308149148100c1874c204004004004d64d0401024c205204000e34e34101564d04004009830d0401d24c204064c0010183000407000401d20404c1002040040))) else (if i<24 then (if i<22 then 0xe34c2ca2481c61440c20400005c721850050d4d87060406146046023c81db5515c100408b61c0093543d505a0406ca15c61319c61909904070e04e34024434911804029051514a38908920101b70f25031168d44a04058051a11111c21504018340704205a6c50403ce5483194d73810156500d930750004045a5182c43510404d808340b50704004d6994c31c10034152042110401043482400400d02db1ce0402984551410156557150400902ca04058b44804058160100001904045a0404570401c1002040040 else (if i<23 then 0x400400400400400400400400d034865b24345a4cf7140403075d10d801454710f58101a35339b2900086c571104051405b40610d60701a0404d86820c52d53c45c804039a35904548844928100a1430084cf5571d004000448b0c81994d804035540271045c2d30404cc5162440510c100340201458c1cd04054729a60f25904048944528018404054528918b6c100e1c315000604050264f0d204010230e51c04040b5073010020536c704064438f0400001d504045a5c100340504054e040489040301002040040 else 0xe34c2ca2481c61440c204000034615b10831104a4150402c220c41539349618c64100810804718a41504e49804054d58631539365821504018365244a3976c435104031701c5411d055a64100d54e6c325258f55a0404cc40015b50011a04030670340f3944d804031158f54e6c42010020456c36456c20401ca5c059b08804070e4d22d461104050d18548b4410094dc55b10804060f4dc6c20405da19c0c80401d464260101429055a0402126da0404085590401044410013d5040198040559040581002040040)) else (if i<26 then (if i<25 then 0x4004004004004004004004070e18239858068331c11304040d20f4842020c66d940101a3460876115876505d904070b58e4056017106510405da1cb3163da1066150401543c31d464e5061c101225c5050d33166c40400564dc39221a1080406dc61b4c20c14830402065016553482c101c3911c12c06520401c840b05809a04038754421a4c904065c0c25db58101831c24730504070225b28d0403550cd19404061701870100204345704034f69b0403876d804039228101830e04054604004f040341002040040 else 0xe34c2ca2481c61440c20400006420da45644115b1d704014e5dc5ca4007174ca38100d55a0cc3526ce5590550400c83cb0890d01c830804045745759055c11809a0400960832422d209244101361238154e4cd5860406954141cd1ce4d90402852c60830965ca04040b6d50470cc1c10013ca1112d260004055b5c368a3d80402855567062c50404126174d91410060d94ca4d804011568414004070e54f50704044b60428100a1593190407001c60401d259104068168100544804025504070e040601002040040) else (if i<27 then 0x400400400400400400400400817131dc09200424364f04011b1552802451985995010094c35d070c14f0182c804009c38c2570862556980404573d86510500c039904055b15168364a38414100810c2945d10563d304040d6004dc1d521104030668f34108545b04049c24121c68458101429c1c360900d0405ce41709b39504025301168b6030403c63ce3157010013c904468a04000b6cc0120404085cf70904034d4581010060c028e0402592cc0402d43da0400c818101428704059704058b040441002040040 else 0xe34c2ca2481c61440c204070e34c2ca2481c61440c20406cd30b28920718510308101a34c2ca2481c61440c204064c2ca2481c61440c204060c2ca2481c61440c20405cb2892071851030810162ca2481c61440c204054a2481c61440c204050a2481c61440c20404c92071851030810122481c61440c20404481c61440c20404081c61440c20403c718510308100e1c61440c20403461440c20403061440c20402c510308100a1440c20402440c20402040c20401c30810060c20401420401020400c1002040040))))) else 0
  | 31 => if i<30 then (if i<15 then (if i<7 then (if i<3 then (if i<1 then 0x410010010010010010010010102181d919a15b11c0dd09e04020649414164b41325911d04010210e19e0974dc5921dc04008d59739044634f1cb6c100141c65d40045461641a04041a09718a55b60059904020458b3194055827580401044984c629a6c65c10020433c929b38c3d604005241e2806d265504040828661138d15404021d3197926d14c100409b40955c79204008e34318f35104005074f4d271004041c04e14d3c100811820678e0401054d444d04008110f14c04004e5592c10102063ca0402001890401027480400961c1001406040405040204040101002040040 else (if i<2 then 0xf38d30b28920718510308100001735e28d19241d61e3850400170de5864c93c67963ca0400006d448058f78b1956110400160c238a24c6554c368100000b0910da40759234604000340978e44c0d07130400004544c545428d7030400173483803c719e50100001b1c20562046880400174c930550139d0400006cb70a0407550400152dc0ce6933c100001a74b58400b04000309a45d64904078f0561857490406c44c544f2c10074d638a5cf04069a40f1950406dd51741d0406d50d220100c18239404015130304058b69304064e18100409a04021104050a040181002040040 else 0x410010010010010010010010176c041430e5865944d25180401532d35d54c31005db1050403063961840175461c51de04025310551c74008a65b00100b54d4535d30de0586420401c419d39038d4530de0400d15576141065534500406de3ce3514d760140101a35534e3de0da5980403573c07554c314304015269871a79d34904055e3cb31415c14100a1462067402100404481de68b0c50400006cb34c51c04018b34960944101a34f2c305c0402c555669804058b1c571e0403555d924101428249104075655104065c68304065b00101428204014304065c040281002040040)) else (if i<5 then (if i<4 then 0xf38d30b28920718510308100001d58c3c64de68c48d15104001b78e30454e2550c13940400003dc60a5846c73456c904001810339d7131544081810000033c771a4c05c735a04000d78c15c4d91970cf04000054c2c13036d228504078b10a15a4903dc54100000f4985d01950930402d105941d54148a04050a6511d814401d0402963c500339b2c10054983c111514804051758441b2c304068d0db4d20030407046d171820100f5ce31b34b04074269919d04040850b60a0402d10da4c100000f69504025260504050a08f0400dc681011606040309040254040481002040040 else 0x410010010010010010010010102093880dc59c7584d968004049951559540b14018704604068d3881c270309b0406400402c371d1051801461461c100f5d25d849130720730604009d0c938f55055a05b04075e6124d901951a64004074f50f54f41148c1c10034523524ce2070870400410052d14166da04078f40f2442481c604064f51a5194d96810176c169541559b0402881cd2020420400001810816800404d65dd10518100b54f38d20704021159771b04055a55b0870405197806810176da51a04064c1c204068d3060403da6c100951a0407820405db0400c1002040040) else (if i<6 then 0xf38d30b28920718510308100000f1d65103867596174c304001d6d92450585c715449104000075b4cf79c6103cb1c504001d55430a24505e5920810176d92455046cb1c510204054a1846d74d209d54504068d7185c779a48e2890403046da6491544d124101161651348a6571c304060a2006d954d24504040818244d71b4c304055944101d55344101971b5d344d2c90402134900175510401d30da5954d104025031b4cb2410197182060910400c16171c30400003cb2450402d33cb0c100951228904075a64904058b1c50402520810081020402c50400d1040101002040040 else 0x4100100100100100100100101970560268d09765c0dd39c0405122cf5c72966cd60154f0404587113d210f7890d21500404cb5563104440450d36c101224240128238040c19a04075139935d2d101c48404075e21a6d221a1d411e0402dd45749b31454a58100951844b31809d3cc0400d95495824471130402852580854d240804031934425068628101971624c14218d04049654149c60904050a04d75c45804061109839050100d58905c01704020769b29904038760644e04021b60954101428640b04060b4430404d925d04041e1c1015686040251040152040181002040040))) else (if i<11 then (if i<9 then (if i<8 then 0xf38d30b28920718510308100001b24260559925e64074904001e54d24770a41b3496950400005c960e64b24c1c544304009b79d0585c465105e68100d58d6163cb6040995060407425c959405b1dc00b04038700c2c41d304d2d104001e30734610079074101020059141d58e64f0406dc50238074159404005020679401e38a04069819e15b7902010176d60d83c57130406903c130f1c50404d948075c38504009240931b4c100d58379630804039408130a0402d504d79404078e1023c10197145dd0401cb1910405db64b04020a18101225a0402c30402d5040281002040040 else 0x410010010010010010010010000021885c040c4081c63900407930d354d1410803d108304050a68b1de70c10824125804050628b1d760125955d00100a15459e05e69805044204049909155d55459e6980402851cf40e29238675c0406411440c534f40170101568b69b71868a21004035a28e19534944904025415c7966174d104018b3cd39e0d20c10060c43044db31c04059a6491cb68304065c69679d39e04060e5944141410074db64905e04011155661004058b2414180404853554410054821850405081c504008160904011d00100548204044904075e040481002040040) else (if i<10 then 0xf38d30b28920718510308100001e1401816d655b09c6c204000f5544d261e64069951a04068d30718c48d30734c1c20401d64502ca24428920718101429059540f55b69901a04044630734c1cd4d951a0401027175913073481c20403463123481c614018101e3ce51a64069900604064c2d13071811c60404585d645775c6da04060f5502d13071810040880c93d551a0405c92032440c20401027030816c20405481c271b6810102030811c60406905956da04020428500604059a0401810034502c60403156c204008101a04071b6810162c604074204055a0400c1002040040 else 0x4100100100100100100100101568b5111ce0936c708831e04071018861401641d29a39304058b34160445d64834941c0401981c865b70461a4961c101c38459a5c774b3cd4860403846053922c660d78c0403060ca2ce00775649804048b50f55258721b4810176dd4d865034b60d0405dd6c574a19730804060c38a1d21446cb04059065c5813db74101224e54158b3570402881d304f3510402d560f4d21900400072ce00828100951b2c950404005d1c869604015201815904038565d50101971a24f0402816c904030609504074b6c101c39a04014504070e040101002040040)) else (if i<13 then (if i<12 then 0xf38d30b28920718510308100001754d25851240079d3450400174cf1d61840da58e2890400d13491d638a65758655104024c2891c309105c68a0810074cf1d638611b2c71820406cd71858655431b6510405db4c30995c71541030403cf34c2c348a2450c100d59238d30a09d5450404006d924551209104030609125840f3450402830585d344d2410040814006cb1c30406cd30801d64904068d1434913490402844cb2470c101d78e1824490400c179d54504075e5860910400485c714101428610304068c2c304030655104014a08100c182040111040489040181002040040 else 0x4100100100100100100100101224d29e41a11108e50f45804000149a79c24c44a04538804045804a6467954c601d21e04079520959e00a7465576c100d5883d118215d01745a04024769139018c4c750d0405db41a6c751e09755004038814b19a70108b38100e1cf05a6de4cb11704060d1425ce31934b04035679c45d1444cf04008815054458d54100f5d16c864d54404064a24060b0c50402d504418539c04008a31715574100c19030440c04060f30d5120406dd58c0d604015114728101c38661304055261104068d2d40404031c101e3c60403030404d9040281002040040) else (if i<14 then 0xf38d30b28920718510308100001d2550d45d03037446d104001b25858e15058c3cd40b0401d30c60983912427141890403922ca0d244364915c6810156887550802c16080c60401867002c350f15b50a0403560d44c060a54778504004c5d260571a65c2010074c340b2950911dd04028141b3502015cf04055a28238569955304039d2556c908550100344c75409821504040b28d0db2c304020441b4d254304008d15128654100205240059404071b1c66d304070e11560f0404046927410136490880403543c504078f1ca04078818100f5da0405c904058b040481002040040 else 0x4100100100100100100100101971d78078004004079d7800400c20420c20400407800420401020c40c204078004004004049865a65a6dc75e75e0010020400420c20400400420407800400420400420400401020c41440c40c204004061c75c6dc75e00100101d7807800400407800402c61461440c20c20402041441441440c204071e01e00108108101971d79d71d7800402440c204204204000079d79d7800400410810010810060c40c204004071d7800400401020407800400c10830810060c20c20402440c204010204204079e0010060c20400c20400000400c1002040040)))) else (if i<22 then (if i<18 then (if i<16 then 0xf38d30b28920718510308100000f04e6866d228324400304009e2c961435e65c4825dd04015240675664f2c22043c504059738d10204c1436961810102145d305008505e15a0403c575314131254e14804070e6c71932951d23890405582902d85040d82810060c135348444f48b04001d6cd60e28165504058b24548b38d1540406435027090154c100b55b1c03050cf0405c921d0575510402d50d440f1510407195436513c100549d34b1130401055956140404586c77150403857592c10156983ca0402001890403564880402cb6810014060401050406dd040101002040040 else (if i<17 then 0x4100100100100100100100100b55d21609e1925027034dc0404c235164958c19c55d14a04065c0481932834862da5d004001628b5db71931039e1c100b54129a24158d75978604070b75605150f60b5ce0404895d45474d018961e04025c1c22161cf41734101569e28f4065101d90402dd6441c03db39d04040831b29704075504051479029e48b3c10014154802dd0960403da65225c6090403065cd75c1180406561d81472c101971944d69204054849370c04075e5584440403cf09220101d79a39404015130304065c3130401136c100409a0407510403d7040181002040040 else 0xf38d30b28920718510308100001b2c779c5044d140f34904050905851240079a48e18504015228244f2c30503cd2c30400d001e38614305820608100205851238a6554cb28204071d6d30c179d6571c304028505e7592475944910404885d65513cb28244101d79638d31b5cf2c90406dc5040995c71430401d32c914379d3490404044cf38654d14100345038c1026510406cd30400f1c504068d25859534504048179a2994410136574cb2450400c140f2c90401d33cd14304075d6d92410162c349104075655104068d2c30403860810142820401c3040285040281002040040)) else (if i<20 then (if i<19 then 0x4100100100100100100100100000225358049d09365471004058f48315c3873181886940404d929c60a5846d02822d804011a3d06cc3561554596c101428d0494d129678e21a0406d078c4db49831a1920405db18f40645a4ca09c0407432902d574005330100548318005911300e04010655c4c160448a04068d75501114401d0405990566d835a2c100c18025a74c71904005d70a58b6830404d93c840f09e04000a4884d72010014195c76160406905d830404045815b25704040449a4c100d58669504025260504028570f0404c51c101160604060904068d040481002040040 else 0xf38d30b28920718510308100001e6406811cd3070881c204011130b28911e1401852c604035655b69541655b5956c204039469901e74479d71b68100f5d234c4913071850060400533943ce50f2852c60406dd10a24f55b59c6c204059a55059c6da6406810034502c614018501a04031550f55b6816da04078f38d4ce2481c604000d20e50f55b6810156956d644c2c604055d7037440c20401022030811c20404dc6c22071810197030816da04029234c1c60404584d901a04034604068101e3ce51a04064c1c204008100604020718100951a0402420403060400c1002040040) else (if i<21 then 0x410010010010010010010010060d36cc28e40840c2ca39e04068f34f01b5cf40074e41104025459840c6d955d79a79c04038534e18824d4532cf0010060c145519535c05e0020403976d908608145535c04048965d78e18a09d65804005269960935d7816010060c50c415c34b69e0407913d74d134524504010210040c71b4c304068e5861c944f44100345259241459804059a6571cf35104010244934c3900407935c77872410074d71c50500404c94520de04078f79a61c0402831cb0c100810228904075a6490403870c50400cf001008102040245040050040101002040040 else 0xf38d30b28920718510308100001711a4c13020032444c50405836d73de08e25a19d24f04045850074149d3432581910406cf14465550214178e18100f5d009120031d3493da0403441d278e6c24d631d04010260615b45e2d82030400c955b58d7144de2c101020470308e14149504019a58341b2c111304065c6087824d24080405160d950d0ce28101a3530447006d404074c2d621d6490401d329618540904021e38569850101c39b4cf48a04045b2076080403065c541304075664954101d79a40b04060b44304018349d04060368101568604071104078f040181002040040))) else (if i<26 then (if i<24 then (if i<23 then 0x410010010010010010010010020455de5495da2c16c211804010364218464704c7424150401832d925e29b6566d935e04030175e08a2de2510431c101e3c669c1003586925c60402516cd0023897482d60403873820db79200c2900402866136410c72161010162d328f41d15c21204010368d64b24c59404040840e54b01e38a04070354e21138020101a35219b49c14e04079244338b0c50406dd5841854dc04071c79768b4c10020544087590402111056570404d91510cd0403550023c10060da5dd0401cb19104075e70b0400d76c101225a04004304060c040281002040040 else 0xf38d30b28920718510308100001d6571de38a19d71b4d104030244179638a2475941030403d71d648a2173cb28264904004c2070d244905030408100344179651238c11348204044800f2c36995cf2c904025448a2470da58e1850400cd2481c571a64914100b54551348e31b6510403d30de5867594490406dd3450da6174d10404006d96081130c100140f1de38654504021348201b2c30401d344d1444c304050801d65514101020074d1430400c171b65104060c28244904050675544101568a1850405081c50401026490404040810054820404c9040183040481002040040) else (if i<25 then 0x410010010010010010010010034523115dc09c7442851800400411c824839464069b05a0403565dc6c220308704014004025771d61968065a65a6c101429028b40f55b71b55a0407826d641131230604704075e1092850052c614004064d1cd20d38f4156c101e3d059045771b09b04024511d61348d1c604045865874475c6da0402512c62c528518100e1c118c48c34704079c6d67020420400006810811800407820dd6196810074d85d671b04005334e20704030630709b0402c578018100e1c62c60403156c204035655a0404461c10162c60402820403870400c1002040040 else 0xf38d30b28920718510308100000f1897971153584d95430406db44f79a19c0d070c61304025449e5823db5c910060504009620761654e6573cb68101e3c548e4415c505e6460406402d738a0dd2d621504078f48b28d7973870c904048775878274d3183c100d59428511a75b2540405d95ce1d33c130804078f3493171446cb0400cc0c63024c074100d5912952d650a04050d31819755104055a75440f6d104058400350c28101971514339d04074c0c23cb04050a5d070804045609d50101365724f0402816c904068d25504051618101c39a0403c50401d3040101002040040)) else (if i<28 then (if i<27 then 0x410010010010010010010010074db74609259458614451c0404c27422992472006c420904045870178e18245350451004031d0017831141491d700100c18229a0da61005c7420402141410d30c229a6100401832db71448305001e04015a71b6834db70178100141441149061431c04015a5982044d109104065c05060840f3450403082820c724524101224a68a19669e0404481c369c60904058b0c14505180402d61de71e0c101a35d55105804014210535c04065c50401004070658714100c18210304068c2c30406dd35104001700100c182040091040458040181002040040 else 0xf38d30b28920718510308100001b78a6d12151515d24090401d211b5d50850183cb08804068d15b2d740715261630304061201e3040d815c30a18101970e1c540c3c819d11a0405c954c3cd0c908e6d40400d171245c2800d859104015151a54179a6504c100140864078234574a04078e1897954c134b04075e59400c1444cf04031e08d2191dd54101c39429621431d04031348908f1c50400d170075c4c504048074958674100811954d6550401d665844f0404d948878b0406dc2472810074cb61304055261104000075404021e68101e3c6040003040408040281002040040) else (if i<29 then 0x4100100100100100100100100c18871074c24219c5dd19004035a2186922543841c918b0401520c06d220b0ca3c755804054634e1d76074017051c101364745934b58c50424604018024c04969500909704058b78d39a4c235e59c04045c44c48639044e64100548341558254568404008550969d54e5cf0406dd38665069955304018c04d1d904450101020d6d200964c04048c2ce10b68304005070840f31e0400136c804554101970b2583cd0404962cc58e04075e5062520402812927410162da0880403543c50402d534a0400996c100f5da040349040356040481002040040 else 0xf38d30b28920718510308101e3ce34c2ca2481c61440c204074e34c2ca2481c61440c204070e34c2ca2481c61440c20406cd30b28920718510308101a34c2ca2481c61440c204064c2ca2481c61440c204060c2ca2481c61440c20405cb2892071851030810162ca2481c61440c204054a2481c61440c204050a2481c61440c20404c92071851030810122481c61440c20404481c61440c20404081c61440c20403c718510308100e1c61440c20403461440c20403061440c20402c510308100a1440c20402440c20402040c20401c30810060c20401420401020400c1002040040))))) else 0
  | 37 => if i<36 then (if i<18 then (if i<9 then (if i<4 then (if i<2 then (if i<1 then 0x400400400400400400400400400404dc25d21e1df1a01611220e30a404070709b48c8241d94506497c48c100e1c00997933575443435981e20401d739901e6989164df24d2e104058b3025ce40a3960133224200402e33998d000a1124c03167c101831772204f59940245475e0403236437c720e2c589401d04018381e2955d67535cb25c0400e191f40548465f7536c10142973528c72de82479a0402921482994dd05f15904015588800a3c464d4980405620087528874a05c101d8419095239082960408497470924536950408e429364e10d19404091179a90f6984c101224858481419204025a4c305f6910405de85745529004078181c6a03c100f68c50848e0406a044314d0403591ca78c0406507132c101f89324a04089300904045b7480406d61c1020406040405040204040101002040040 else 0x124503ce34c2ca2481c61440c20400002504d015564f69375149e38504000d65d59778e6211858c18c928100001954a58c35851b51f0e419104002371258a7db7d42cf32175a04000090a3460836227c371988004001150a55e84722284525434100001b08360d05d58b22475c0400147dc54090071d09c8c80400002863439235e249649b0400205e381605b79f6c12c10000106c22425e070c3620400202c28e08470193d604000040641b09d8242cc0400183d971256058b10100000c2132461637e30400116158648df4df0400006d454b58f0dd04005185171f55174100e1c68048816df0408d218915e1630403da45c74d0c404041760810530100b60d5db0560402c509c6220406e012008b0403d46116c10020632480407da8dc04070e28d04090300101e3da04085104050a040181002040040) else (if i<3 then 0x400400400400400400400400400402572511a311b41149d5cd1de51e04090f04c5dd01b54734c04c1052c10224473c95d879f5df51384430b0404e01857d57d73064053438180408914917022901802163044870405da3ce3c130d4d968c0427010162ca61220e60e6536d11870401481cf68312320e50e18c0403597d73ce5957de51f5c004082364b0c448c5d12480810095c090d15f5631a108c0400c264f5df0016d14180402044915d804235806004049c48c5d834e3537810162d945245968f5cc04004f5df44614d5c904058b2a479f79324f04002129454a24160100c1852d990a11e04068a00b0de41b04055d4d260e3c90401620cd1641c100a16478414f0400c27d985b04058b64f5c00404e15a10810218db69b0403541a004070e58b04038380102040f04035c0404dc040281002040040 else 0x124503ce34c2ca2481c61440c20400007922406de3993c339245561104002091420782324234c01c4c920100000464f4de7530dc40691422304001d45c3104c360e1dc4d61a204000091a4456997027976d22c204000e1501a46d14061634c988100000b3ce4472c475328371b04000e12051759538d60e08d0401023625a145050a36248b0408d74142d664f1856906c10075993d31e08dc30f39104024a3466d24478242a30401831917125a160830b0401226c17437d58162810020456906d244568a0407cb91b7d654524d04045b05a66468e4880405d665c4895042010162ca01e48274d0408a309e39258a04078f2238802ca0403810036172c100350a54582304024481619104025740989b0403dc3002c101d85838d0403c909b0401d61a204088b08100e1e20408a3040408040481002040040)) else (if i<6 then (if i<5 then 0x400400400400400400400400400404dc19852165b88786458d4c26c604025b28318048674755445589744100c1a274045b54a3e178469508d04019358c4ca59b88555c3c321504005351f8c185b3c164a04e9200403ce2806842227145641a07410183024d93453a304985138f0402874852061cd7570086c40408e435201b5957847566cc04084360751e7240c93992c10116d99108e05050194df0407135450184871205830404081a12a441a7970c90405171de8870dd4cb38102246209c4851838c50402cc79102181b91304055d4d05a01837d70401c611014172140101d8606093053540408942cf50b7e20406e041b5494d90407a068118c7810162d31636240402c64db58804005311919c04088328d6c10142978a304090c6d804005338a04019f1c100e1d204055a0401d6040881002040040 else 0x124503ce34c2ca2481c61440c20400006a46a401a40f38415044645c04001322365a90a2c00406d16da6c100000b5562ca2ca51e51321271b04000581f56019018748849d08c04000092364f65a0012c02d52800406922071a059559758b0406c101a34c04234e66469b00b0400401a38878975978a390028b04000004b55479d0c234334204014234230b00171d08108100205b68f64f68f66400b0400932137420c274308c0408911851857de50a9000405cb59734c08100170101e3c438d31654b54b04079478375349c09c0401d654b30b2802cc0400d939960e3573010197de7d428005c0404ca54b56054b04030645045c6dc04048415069b00101428b30204c04041a90028b0401837433420407d52c10810060cd30b0407d528004045b01b0401db00101a34c04041b04045b040741002040040) else (if i<7 then 0x4004004004004004004004004004055d15b0846e011e0d84133606550407961204161c074534c71049c8810218c14a034221205709d4214880405530ce5da8506428c716349404050a2c168a6e169240318880704055e1506826c019d7863d910100f68048c15c65d35b65d20904004d0c159148c20e5a43960408916485e238d28079511c0403946062227467d92236c10157583a029a4c65d059d0406197a238c49c1ca5460405de6641d18d830354f0401db7d72c03168530c100001204b59454045a04068e92241c6c71170400d47ca11e52409904020e2506813203810122487d209e1d00408e19181ca74d0402576d15d016404020c4992026010014e16506a104019660148a04060c90364c0405ca4c32c100b61a41104024139e0403065e304021e8010157530404df0402850404c1002040040 else (if i<8 then 0x124503ce34c2ca2481c61440c204000065d58f69150a5593e48d32a304001820b3ce48991838d44a0ce3410000156234c921359a78476090a04001460e4417608c98807956110408e48c908624891a4c77152420400902642a370204c2e408d44101371208174360c41b50830b04019275669140f0c27431e20401552ce4882ca7c586409b0403d525e5cd10f2072952c100812019b7e368e4481e304058689665245c81018a04091226468054b10771b0407016902647437842010244821501a48c214804009050d89b69d3620400d428e34339208d0405cd1201a469d34101e3ce64d4547e20400930e19141080405de49d71324804055f7956176c100810f1484ca0400c17c52230403067d35cb04009e8406c10197d88e20402931cb04015561104038908100c19104054a04068d040901002040040 else 0x400400400400400400400400400408912c518c1800420c22073471870403dd5d654f2483880810811c808101020704734e2093c92893c90c204080d30b30b3124d969b5546a004055d79d71b54f3943944d97e004081351350e34e2020e28e400101371b8420608607c07de7e004004091e7639051807c018004055d5dd8e271b71b6997c004054b28428b45759c8a108100f6a07c018718c18590004039a5133470420c206004045b86069b8628600470403c81cd30d38f3881c101f88324a24310590004015848c18718006004038718734e34e34704015879f8218018010060c28420401870401861442890c20407e28606996a004061f65a8018010197c018518704041b8428420406e00407c00403c824808101d84204204064c1870403870420408411c1010207040180040000040841002040040)))) else (if i<13 then (if i<11 then (if i<10 then 0x124503ce34c2ca2481c61440c20400008866c640c00b05d48b3135da04000530071d0457dc4501dc1e28c100001e14f5a189890891a5e31e20403e05e258f4df4dd8149033df04045b69001c0c422234a0d34000406425e26151608461426d120101429571d8469027834d634c0402d019634920930d08c54a0406e056115071b50a38238b0401482d288810e8e42c16c10218df55c01c81d10824d0407544137ca2c17568450403870ce0de00b8146dc04088c3c466450a55f5810137232802db6917510406422db89245d59d0403064482542817c40406408406cb5a210101224848f19f11d04090078e69369104060c3c518a5560402c108649370100b6225cb04504029708c60d04015549579b0404c67d62c100a1552ca0401d854c04060c60804085500100811f0407a20408630406c1002040040 else 0x400400400400400400400400400400d400509470d2532013c38a04190401d24143536085826587e23c428101b8148596c01a04d87c564119104019c54b1e02e37d781c29f4a404065f8062423d515305525b28704041138478a3422104627936810060de81a2927953866505d80402188d129969476354d21f0402d82a275381f19104574c04050f1845a02821645e22c100f6843d13130d791468504035e3c64c11e10dc49704086334368f45b7a291e0405983dd80509c49a4c100000268f1586602040405c21da61552120604030684388749935504071a11424685448100555470b1080210403847604c71630402d83da8106940408011d728424100205e1cb0100407a23c752204055d30321c04048f2c46c101e3e11c80408dc20f04018340d04084e80101574304005604055d0403c1002040040) else (if i<12 then 0x124503ce34c2ca2481c61440c20400006c131758c5d65607d550a01b04001221379d0de75349170234c2c10244884d220718541b0406c130b04078234c5cd0ce65839991a00b04089140f6802ca0242806c170204039f1440de10308101b0402c100b61734c08171275c09d0c20407d551f1607de51349171b04091245c08130b0406c13020402447d581f5547de1030810014c92232542802c101b0400406d17020402c100b04078f1440c275c08d0c20404c99232484d24506c100758c5d65607c541b04044e66468090a01b0402040ce34c2d630b0407d52c100b2952c100e1c616019141b04031839991a41b04070e10309d71b04029d71275c08101a34c2d654b0403c749171b0401552c130204025274308102449d71b0403017020403da00b04021c08101830b0405cb04058b040701002040040 else 0x400400400400400400400400400402d84d578a60554a50841468d4170401204c371661b8de59585810e2010095db15c11e6224d58577062230401cb90a69e6cc70e54051721904005350a05a1230497620525e004014b51f1246c07c824451e1410197c54986c401e48461175e0400615c67cd3946d536489a0404dc5050ce75c60e4415dc04031332440560a0477536c101429d4e078520d71f65604008e8190d745b0864530407613da49c11e5454980400058c689780541e48100352149c0965e335d0408596ca88615440304028541c89735974604020f89f10d60984100e1c651936252404058e4897e358a04048909d5da3d504035f6561cd3c10218d574d5d404049c21f2510403873051cc04088f7d32c100a15630d04004288904050a6620404db1c100b60e04038404065f040441002040040)) else (if i<15 then (if i<14 then 0x124503ce34c2ca2481c61440c204000040d44d08e1e220b54c35629f04000d58f49340439e0c21491504410060df05b91a6c12052138c508d0407800de5ce08909c30505a85d0406e07c524c4d421239e5518400400a40de1146239196038472810137126dc40585150915a75c0400d685d80718771d09c66304058b55c64f5953172c42db0401a34dc60e68f4d46c12c100d6402d44542187d350804012225e0218882c275a0400d48168063c52422cc04075410e4883173421410014dc8c99207e212204065d6967e388480404038788005c08585604080134131018d58100759529a7562c404051d5187d67e20405de39968e1050408524c738f3010218d889b05a04034609c8c80408633a380b0403953916c101575992304078965c0408e418a0402c400102449d04064d040891040801002040040 else 0x4004004004004004004004004004058b4c53dd8c641148808d1cf68f0405884068426647811c64065156c10116c161228b45281271b4c571b04060581f10f1127162d51d28090403596993c57222026517058870404e320721018735351c04230101a34c12324f10f1645a118704004e3646924cd08838859c0402d87875541857de11f20004049c08a61944b06024808100f6924495e11e45a109c0402453582a10833585c904008179d8e471d4c906004064d6122094d44d93c10157558e48d55a049c04040f05880511b4180400009090c40cd61e0403e164e3d960124101f8a109f54b14f0404588d908d54b04010234c49d79804069260d6d51c100d65334311e04021701f44b0400532d62000400e11a108101f88b28b04044e5a004065f45b0405928010197de04048c04060c040641002040040) else (if i<16 then 0x124503ce34c2ca2481c61440c204000011934171531736220b28d18a0400208da28979788130b8142238810157605cd41b6901dc3021a248804008f90a0448994062816932a304086389832161741b3d358a38204012156059a3840de76160e8c100204c3ce1e200464f0c771b0407dc4866d44d259581619104078f69104c0c21606501cb04085669d45c54b9236906c10122427604007a265244a04001845530091a28d60804058b10f6904de48930b0402240ce08d05c09d34101371f58c5cb29f58d04045515e85550b3910403599144de5041e204071c54e11d0df8810197de5182246910402441e05da74d04089154b28338d0408081c071b2c101d8578993c804061e48890a04065f8c25db0402994002c10060dc4910402c219b0400532a30401ce0810102230404480407e20402c1002040040 else (if i<17 then 0x4004004004004004004004004004068d3c224e19a5e159a3210912140400044d66941e355702481979334101b8108856c07d409a5a17cc90a04089a79444129d6a224605d2d004050a2d63d301f5880c159b6600402473847a064e20004301a5810244887a46d38d76e379238f04061b06101149891e1cf7050406e025c11f30b6c176038c0401db3de8c86616a03992c10244a325f1c37dd28180404091719f30705b5c789504089189805b3163d20c90407ca8d53987d428218100811a22261351089f0403ca89d1ce35f29904070e1001906d71e404019f2d42501990c101a34c10218944e04030979715a1080407615606916e104088f2520067810095df4542520408d25df3230400d448679c04020c24d6c102245686204061a71804055d2910407021c10183170406dd0403da040501002040040 else 0x124503ce34c2ca2481c61440c20400000420420c40c20400400420400400410810010810831030810810810239239000400400420400420c20401c40c20409009009239239000400009238a18a38a39009000400403471851051031051051030810060c20c40c40c20420c20400408a38a38a38a38a39000420401020c41441440c20400420409248e40240010010810810020420420c20420c20c20400400400420c20409000400000400400409239000402c51051030810010010060c41440c40c20c20408239000409009000402040c20c20409000400410810248e40010020400420400400401c40c20c20c20401020400409000408228e28e40010020420c20400408a39000420400000400420401c30810810060c40c20400400400401020c20408a40010020400400c2040102040041002040040))))) else (if i<27 then (if i<22 then (if i<20 then (if i<19 then 0x400400400400400400400400400402d81970910d07116d228388218304061360c0c969e58430b5044dd8c100d65241e64e51e80c54b75b1e20408626642c400239c64059a7060407618982248831e454280a70704024c70231f3d97d14803167c100c1913062a10c688b8642090408dc4837d24cd29060155d04091269c2d651369050829c04010f49705b39c3062236c102391734870011651879a0405c64d65052d579788e04089110f5e171105a54f04056201d34249c09940102391f8464420cc2960407d70d97892063520400813153c47c385304055e44d5c234f50101a34c8d01e025504078c15a7156910400000de9037570402493cb34760100d6427d375904061f25754d0405de2ce7cc0407803032c100811324a04000255e04065f74804039180100c1a1040105040204040001002040040 else 0x124503ce34c2ca2481c61440c204000071561b0566906d42a38961a20404a155949129f54c0817e200b28100f68e49d44719154e1d224d19104038909d8551493583d358628d04018308d40934c8576911489020406a191a01c7c510f38525434101d8572ca7c579539971330b0403484d63e48e26583994880404dc4963c524884772091b0402807104c97841c62952c101021d0dc54e8da78e3620405582240c61502626110403066d11d21a190371b0405501e201b7847c58c100409b7c582389b7e30401c58c169d72050804086365244748b90a04038978e65c49628101b81f16169e1080408225997511630402d83da64992304074b29f8e26c102245c49685104041a7431e204040891b50b0404831c06c101b82324804085b48b04030628d04016408100408d0408d104050a0408c1002040040) else (if i<21 then 0x400400400400400400400400400408917d731439c4524de91a8099090408948884cd16004f2488884112c101428076355641165118571430b0400d06da3c53d73127112641cf04018310339944b0479163141a004045f5135222090e28cc0427010197de4163064064573c57e00402cb28236400640a10a48c0407616e31858a11858063800401c47c84110c951a8a108101021f79060d0da48808c04031909d54d1c88985cf0403da30b14675e10f04704034788338f10512324102448430d30415f5cc0402dc50c68f38641e0400d44c838f3837980402087c415f7813c101a34c19d0ce50904000378430241b04068d0c285761e04049641a8838010116e108d39804074f5dd55b0404898163800401888880810014db69b0404844870405de58b0406e41c100d65804065c0404dc0407c1002040040 else 0x124503ce34c2ca2481c61440c20400001d329375a2952e465d79a75604005850475e14888479d44844720101a35184608d38452050a4612230400dc41b2cf4a249c54539184504076181634145254a4da7822400407817437807124dd7234c988100e1d238f49c81935781934c04016366259349330d08c60d0400816c649d2072c111910b04001844d5a17837e02c16c100206365585561f28d39104075444a6a391a3927440403595a158c21329f6dc0402522c07027947c474100206234339758a68a0408833d850b29a79a0404dc09b70275155f04005b61b4484e37c100e1c64172e015a04054b3c659a58a0405de5cd39171d0400a08643d07010137016cb04404061e08c7110404083c851b04058d8962c101e3d838d0407d160c04045b1a20401dc00101e3c50408230404080405c1002040040)) else (if i<24 then (if i<23 then 0x4004004004004004004004004004058b84f2e31842d528d6d231d4610404d812200664d6cc8e27e358b44100409e8db29468f29d6803d408d04064f4883c648d50c7232e47d20406e08472ce4d935b0d22612c70407c91605462a414d3a41a074100811f38884436201d15a5d804058d6000c51804162004840404087da1e208129524288c0407415826a405e89c5e22c100c1884c251115464d4df04010715a7c734291b4640401d660e01a2535d091e04071b2d97428d839664100d6480dd4e085e8c504039304e7db69f0d40409122059095112100403166246552c65c10040812586d43130408e161c5ce7e204015515058a50e04019468185b2410060e02427030404ca89a7c80406e029f35c04041f0446c10239178a304012148f04048938a0408c880101429504025a0401d60401c1002040040 else 0x124503ce34c2ca2481c61440c20400002c171245c4914061503da00b04029789838d0ce3585d630275c6c10095e26178a181f54b0402c171b04075c4911d27532484c990a01b0401d65542806da0246802c13020400cf1440ce10308100b0406c10014d275c08131734c08d0c204065a64f1503ce6585d630b04025758c08171b0402c17020402443da40f6993ce10308101c39962364f6806c100b0400402d63020406c101b04065f1440c234c09d0c20408a32488e26175952c102041b4503c511f54b0402d326428091a00b0402040de75c6d171b0401506c101b6906c101d8607c581654b0404484c990a54b0405de10308d30b04090d31734c08101575c6d141b0407a15d630b0408106c17020408d73430810095cd30b04070130204050a01b04088c08101371b04049b04045b040301002040040) else (if i<25 then 0x4004004004004004004004004004091215481e1c22c029f0852dd59204088a7130e230534075c1e078388100759921f3428465c144750348804028f90a4d67494840092c455304068d38474d85b51c7862475200405dd10f64c00a1124c63d91010177845dd5a484054724d75e04014f14772188391e58879604018380c88871b60e1e33dc04029258305b81218c7536c10197e468878908f8dc59d0402c08244d53d91074a104065f90a08c7d422449804059051c40545b04f90101b80e7c43d14a245a04050961a1d34818d004030646109c4a200e04055361f1106c76410116da0d001c3970407c00dc20b74d04045b7d53c888304028d1ce7c03c100811b8da90604082385308a04020445590c04049a8d32c101371a4110404c67890401835e30408491c10177940407df040285040581002040040 else (if i<26 then 0x124503ce34c2ca2481c61440c204000030804888626428e60825940404081d20b3d03033598e205f04c3410218d340554b31751051f18390a04071f8d970c0c00dd4546d23d60408103da4d75153167446601c00401994884df62391962408d44100811f28b09c30011e01975c04064951b7c308371d09c62204018334a1a179d3583d23db0402806442c12a475e6c12c102041990f2cf1923c61e30405053829061d258685d04050a4c94de2647602cc04011a39844700b05b7c10055408888c510814804062278040920568504081018a2c131001a04011371379734a68100c1857c628d08504059e38711910804060c00b30379f0402da6d23d030100d64e61b05d04072009c6630401833c390b04090a3516c10224588e204084c61c04045b6110406de0010162d60404ca04068d040141002040040 else 0x4004004004004004004004004004091261e7d97c00420c28606a07e004015261759c8a16e108108182108101d86006069b8627228e27220c20401585d65d65d148c34e5133470408104503ce51a65365348c18704058824824f38f55b7228e400101e3ce20204720718018518704004090512391e7c01807c00408105902893ce3ce34c1800407a284286271654f24808101a3471807e07d97de90004074f5546a00420c204704070e20734e20920706004072181a65a6dc6e180101f89c59759c75e90004080d4d97e07c00470406e07e069b69b6a004070b1461c81c11c10060c22020407e00404861448e20c204048920734c3470402c630d1c11c100c1807de7e00406ce2022020403870401800407218a10810102020420403997e00406e004204020180101d8600407c0040000040201002040040)))) else (if i<31 then (if i<29 then (if i<28 then 0x124503ce34c2ca2481c61440c20400000df3e469e49d4ca54e34628d0404d740481f59a00338d1192648c10116d422370205c4078d97101e20408de56050d4457945cb82460804058b28054c0240ce8c17cf4820400cc84788054b2809026d120100408d1852647605cd88071b04048170c0c718520748890a0400d47d329524805c81420b0404a191d3587120816906c100a14991d50b3d218a24d04004628d05654b0a01a204045b7c540690a7d330b0405052130ce8d991a4410162c475378e34475104004b09740091844a0401d68585e260f2230405d87205864458c100b6173501e058a0400c17cf0e169104058b3840c749104081e7615542c101c3843c37a20401c360e08d04045b7a161b0403152402c10000152ca04066191b0408e4608040212081024488040822040863040381002040040 else 0x4004004004004004004004004004068d85c64790e29424264d4d514e04018724d1808100969231486d028100e1e04db6637527da84760b1910403c17d544556278128660854304089149d8193066cd7cb9128e004058291a3e305b54d3a279368100b60e31209f1a26e340738f04044a54281149885b10c45f04000039b81624851f3d380c04048e1476a455d8013992c102244234b4171d82e068504000550b8d02a419f55004060c89805b6630450c90400605c93164c88db50100a14340580d3952040405d54229218137e10403878842947c169204021d39e4d019354101f8a16458c228604040b9023c31630402573994c335304014601076378100351c3921d70407a24182e20404086502dc04091850d6c101c3a11c80402a245804055d40d0402191c100d66404035604055d040681002040040) else (if i<30 then 0x124503ce34c2ca2481c61440c20400002a42a400a5544de7d55a058c0406ce62324a91a6c00402d62ca2c101428069b02402464e65889730b04091f1443c58158215e25cd09c04000092325424a0016c06d06800405988e284645045245b0402c10244916dc49326428b01b0400405a38978871878a390069b04050a2c069938d0c274374204014274271b00130d08108100204b29425429426401b0403188983420c234309c0402578608601443da90004049b45275c0810013010197c479d71141b41b0406193833585cc08c04089141b71b6806dc0403947944de75270100a14414f68004c04039a41b40641b0406e059558c2cc04031e7d528b00100f69b70205c04054a90069b0401833437420401506c10810060dd71b04015068004058b00b04084b00101575c04054b04058b040341002040040 else 0x400400400400400400400400400400001433204804053c382478625004018a5c78019027e41c64897422010035182572a414f79c0de64a2230406172d604509184a4613507ce04058b3027920c93045505038c70407c741b00584632390451e14101c3993062607152570e120904074a01115761265f09049a04035984b35824811f89285c0401e370460d7c891e2236c100b60581356191f4136560403c254e9105a01cb5940408e445c90985636254f04050f2007116a42a15410183243988cf41c35d04074611588615b5e40408632553c47c62a10409076568043de18100555418168a60304086091b14958a04030691a82361204040e51181a6010075a470c5930402c668365104065f69344c0400a43c32c100409630d0405cd49e04018366204058c8010218d904008404065f040601002040040)) else (if i<33 then (if i<32 then 0x124503ce34c2ca2481c61440c204000055872019f60e65c4892246080406d32831852215c78a19031d244100f69129530204c1482d61a408d0405c82c17d628384771564d18a04038719155845011f8d328e8c20402062802e090a2544c38472810204068a15605c729564930b0407917208d75951447c52230403593c82c17de56050d19b04070979564f0ce4912952c10218d789971f4c385550804078a8d33103da75428d0403067d52d63431c071b04024a7d564f4de51f88100350b10f14920b1220400d665d5185d01e304005324c2c130f19104000f0dc08685a4410081033a305f1630403183d33037e20403da2955088e20403481e06586c100351f54e64d04054a3994880400530d86cb0404448806c10055599230405d820b04068d18a0407a308102390a0406cd040891040241002040040 else 0x400400400400400400400400400400532d98d53c74524c93da8188d80402db4c991e1d26102894c98216c10075a12906194d419479d00e71b0403e15d68068127225e12951de04045b71b44754f6a025170e5a00402d16da6d324a12391c0423010014d26a01806806e12957e004078a25735559c44b14b89c04010285314449118540674004054b58e00124f14b8a10810116e388570131488809c04034790a60182119141e0401022890c430d0de04704019684275e0c40e260100759e41141e7c449c04085c1532d55225cf0408103d97e07c43c90407884051903c17810116da51c4883980404df16049d54b0405de10388824f04008601a3128010224577535090408a459c14b04076110f7400406c848808100d64b28b04090588704018345b0404d51c101428904078c04060c040401002040040) else (if i<34 then 0x124503ce34c2ca2481c61440c204000084c00c59d51f5457e28e065d04035e6d20834cc0625d619f1a188101c3916a48472231d71e278248804029c31739129329460f6d474404018309d44128b11e14111030004015b3da40c01b70102160e8c100000b20908c3d30cd65d34c04014f1510481c830d08c71104076159f29579d8163c63cb0401c934a5a10cd0422c16c10197c171911948e5d044a04039f04539a6d10443df04048941b4060ce09e6dc04004e4878067d58056810162c844749e74d58d0406c145d68e35665604058b5861d221d8050402ca44a0199081410081033497957d604051d81476074d0403da79454e65a0408082422cc70100555f50b05f04049b08c54a04078f2cf7db04044a0562c102041c4910408a070c0400812a304089900101c3840403c80407e2040781002040040 else (if i<35 then 0x4004004004004004004004004004008190c4ce5829098c24007d01d30401235176e124038c8e27974873410095c76928463014e070211790a04024e48815a8d034544e4ca71704050a2d63d30478cc4530e30070404187d528805b84414301a58102391a1236a234116209b5d80402413115441642d10e04c504048980d01b24862369d28c04025c4018466922c55e22c10197ce6436d73908da80404030b7108c32637cf15204078f8d92c03d949591e04089e4a066315f55d8410020508973524cf89f0403168c36607cd74e04070e1007c43cb80304049204a90684e9010035136dd8647190403036118d31080403067c52c23060404063150a124101c38651731504074f28256304025764d69c0406c30046c10116d68620403954cf0404dc29104034080100a1500403dd0403da040541002040040 else 0x124503ce34c2ca2481c61440c20409124503ce34c2ca2481c61440c20408d140f38d30b2892071851030810224503ce34c2ca2481c61440c20408503ce34c2ca2481c61440c20408103ce34c2ca2481c61440c20407cf38d30b28920718510308101e3ce34c2ca2481c61440c204074e34c2ca2481c61440c204070e34c2ca2481c61440c20406cd30b28920718510308101a34c2ca2481c61440c204064c2ca2481c61440c204060c2ca2481c61440c20405cb2892071851030810162ca2481c61440c204054a2481c61440c204050a2481c61440c20404c92071851030810122481c61440c20404481c61440c20404081c61440c20403c718510308100e1c61440c20403461440c20403061440c20402c510308100a1440c20402440c20402040c20401c30810060c20401420401020400c1002040040)))))) else 0
  | 41 => if i<40 then (if i<20 then (if i<10 then (if i<5 then (if i<2 then (if i<1 then 0x4004004004004004004004004004004055f2a02612221e31a41651260e70a80407d2868297688a242d95507498c49c10244808470d41829a734c24759c1e604049550d8c92e41df2051c21512e504025995878510775332526710142404064f5827126d520b0643995168c10219530e875e99865b3d58a076204094c1e50da1227e38579e49610409e836308165439148f21f160040a119671267215a45e140f7c10142877899026873d509f69e04028c9233d55840cc26299d04015778675b8dc45b69829c0405c859911731005a0186c10204217a424e9d26029da04041c1592e741791d3990402046160c87da9a77d80401093c794c4c77c85c10020481c09500c46d604005084f68b16719504055f68721288c6d40407e771475e1084c10244951cd40e7d204048b2a64003910402596d83829d00406677644d83c10219426c928e04095c3cc98d0409e875b68c040a1130f2c101428714a04028b9490401577480405d61c1020406040405040204040101002040040 else 0x144d24503ce34c2ca2481c61440c204000029259429fa233909e844939e3850400087555d224d3a77665a68425c52810000045826d98928a134c0e85198d10400289df9d33c56576d239e54015a04000050f50a24021f5cd20a3c66e504000800a7cd39338572100248e2410000048d355498614155a5512180400128a4720a018513646914000400002518e28073030a269e29304001785d89a2186a378c289a0100002090538610c7a30969960400195d68259289e87d514604000085f8df20009961476104002516518e40054b81e5410000277a30d325362040b0400146220a606275504304000028639e88975c16604001978726880b24d88100002181821234c42004004c28e4250622e004091288101735506204044b35f81f2e498102448949738a20304035348d54b50b040183a1f3614550406c369242084100761d4d758604005950b8160406e29207e804029c0e34c102399d640040948758040763a090405909410060da04075104050a040181002040040) else (if i<3 then 0x400400400400400400400400400400402852a720f2e790c4a83d80dda2652204010341f2614c94a481d18471729a3c101e3c56a740931e71d0403864de8d30404207d011165d8c12d985f45732804038735e0259162a35181dda0d69f0403dd0e768a05f1e24874e69036c100001f8cc8a339149a51f3865160401a078b6907095c59964a084a0407e485502818489456350a5da04000f51c9d820a81d15571b5c100156365e8473825a154f3640408d05d645c7534895db2520404085d01a7483640a208c404079c64b41c2604d79027410060e529549461da0b7450407cf65e8494e244278804018320075f55365a1a004021788e9201801d17810122585c869f1c89e504090a0e232874e88604020409f8070cf70d0409036459662a12c100c1a19068594a30405d75a728e2e604035b8c885b10e04099619571e9c10219472c10990403e22982c704020469245404000f3684410096677e104038a9950400002d00403993010264c30404980403dc040281002040040 else (if i<4 then 0x144d24503ce34c2ca2481c61440c20400005c06550cd39ea24a2709491a4110400241574e39144c98215cd74b5590010000197677596901853ce3e82591cb04002798f8426c94cfa0064f41a04b04000029a0585d80455c55518620da040024364149218a001149a26086010000191e68a19669557c65861e60400089e332538a2c169e30d3020400000535d648861961909b966040491a18a1154b1c861c61714100810578c35f6c421804b0600409278e24207cf38d3a56da0403dc14168a3a07207cf4000407c41467460a10998df8010162c721864f99490d0d304009515c7447465a82450408e650458c95b964a110403c861c60662278e6010055c0a111de1447530401da58608c7052530402da4228654e51980407974d75957d54410157e08482627850403820518d14930409120831d11e004046298f2c100101c39e32591a0407179e826004025954510504041018798100d6dc30204038c5a60402da05804025068100e1cb04018b040000040481002040040 else 0x4004004004004004004004004004004055f5a494a2e661b79b71371f4481ca04075385e85e6da4524c51a68c379f10101379d5228d58e46dc0400cc68c0c204018a24c6a87de8461ca0617a11a104015769d3d03cc69971b6151ca60f04024918f0402576975a45994071010285134934116a802074f3156210403c90268e251151371b71f8210401d829886016528720b38d6c00405922406de7668d56199e69c10162ce34448f7422e62c8a270401a52894841440cc3ce3440405e074f39782382180038f0409d51c49164d210345f7010055c93276628582a59800409d350b65c75a5da30f0404de55e0cc2c21469800401d10e382179b0013c10096565586504d44ca0409d31441e21ca4e10408912165d864b65c0407dd69169b02808101f9211a17a765c0406207e251314204015739140d38f04085244e72570101c380a27a2704090b3910c40402da5e07c404030d1010810137a104a04029b34a0400551e70408817010162ca0406c0040967040881002040040))) else (if i<7 then (if i<6 then 0x144d24503ce34c2ca2481c61440c204000042448a8de55362059784d3cb3d804002788e59474b31002092078501f84100001785c8183d33ce2484637a01e604002591091f22199e3159e30c828504000014315e76644770c29251d6280400274e379455755e51604915754101226041471b95c6c424b25b92004055e6a23a54188653847669400407e46c640f1c314e35609950b0403dd1166048df9de71228988101429305121d54028c8258650409cf1c65985c51053a7083040993a203a00567944e570a0406d83d8a136df68a1661810060e41069a24a290f4d10409265246d91dc6860490408e635f28675979d9d304039766309b1cc11b5810157cb29f8ca20779a0402d53640e70157da0408e688d3026c60560406e308c34c1cb4c10157e87e10532c90407103cd8512110409674193d46060403ca015349281017822480a0304000a2113250409126830a20400829c72c102449b1000408278a0040183155040844a0101e3c5040866040661040641002040040 else 0x400400400400400400400400400400400d67809588800d2a055e089115a2a504020e1d84834557853d288ea209d070101c3924096668ca7e06582859db8d104084a2610e50603409577085833d604066139d45b6a82a140682668c14d0408c76105c59485e54df50e8e864100965d4e30010c004664d9e2528040a0772228e0c99143e61e28ca04058b3996da3621535067a26d80409188256487ca41388b9e61c100b68c41856666499a94f91404014481f5cb3103c68571d004070e7c31c211c88b2850a704008d41e99b85160e1e320102041d3c319a41830146004059f6e380609311c8dd0401d881b9915415d85850408a76d97c04645d33010162dc6ca6a22093620405013923137ce4090402856a598f64e1df0407de92265a4c39810264e179281ba0e04048100f12398b04055f9161179e304099e31d4241010264c798109b0405455063570409671289e40401897834c101781236104000b4830400d62920403577810259d5040a1a04078f0401c1002040040) else (if i<8 then 0x144d24503ce34c2ca2481c61440c20400001089d76c922754579d3511de30b0400203920a18165431c674b04570c08100001f3e65040da20779d71201f8d3040021824a163109d734c099606953040a140a15db69974d4552e46991cb0403a708674d3028604062a34479810137946067de38d30264f1648d10408e13e80e299654389259550204005551820780e1030811644910400a501f55926040f15e38d44101175c49655924d99c80e9530401161852689dd71b69e30b04091258695b2cfa185cd30204060e34c41411b24d9144c100f70c2c10176df5591e60409a776181631018a85104040830219d4c16171cb0405cb05a28e48064f9810040861498246993e604014fa1e3a56df3e60406e24144c31cb8a6040a0fa185d611b2c10096585cd3026d10405820609289e604050a02860675304088886554308100a164a1e74b0400838a13d304020475349104090d9234410157de5020406846d10401838a604035d2c101d8d30401d3040102040301002040040 else (if i<9 then 0x4004004004004004004004004004004091250e7845a73054040209580a36560409c36e82d25459466261e81845519c102040091374e00a0836da5c36c51cb0409861616ca78c5e634a796664462040891715a1141335111b8960265570402de08045578b1072e19ca0967410264c36a46197904656842e07650403984044411e48570c76565e104015795f9232415da6d82e44c50408c829e224a079090a734c7810142878225211c11994c801f04018a65858005a6627cd0e304035ba1925e8d628615a31c04008f7608a87128d100f48101378f31f10c8e53d57d804044861a30556201c11004055f84d1cfa200839da0406c04ce09485694c90102449f7916dd5971e804030889278670f5030404de59044d7e55070404a76d67e03c544102245419970889b04035654e5024130404de2462a82590409d97414183c101780a85148804025c5528cc0409931dc6cd0400e165c98100965608a0408d7a060406e230e04020350100a149040060040204040581002040040 else 0x144d24503ce34c2ca2481c61440c204000004a25245a8da4481c824024a2400400157953038e28e28410018620812810000280092116996998a16198820c2040800a1fa08248a081e7a008178000400d634434c2c22ca04081781782104085120949149b4892116914932810264d24501c61d03d01d01c8a000401e80205d67d634c34c2c20400408916a39230c43440e369988204034b30d58d30d10d10330b28101781759781780004a4ca2ca040a0434c3565544d42ca24a0401028820420e36996198a104001065045a4506588418410204194198a38a30cc2c20400144d47544ca06106104040824a4d44d42ca2c20404a20838e26506588410117544ca24a040a0004019781f59fa1f80004089149b69962106104034b08310330b0810178178008210610402440e30c22c204060c3440e38a10408207d67e084100a14e34c2ca0407d42c22ca04050a04204a04034b30308100e1e7a0004024024004000024a04019884100204004090204050a040041002040040)))) else (if i<15 then (if i<12 then (if i<11 then 0x4004004004004004004004004004004058b8274055617a45443973e255a7830400e870969419d9a22460870558423c10244802258431821c896424ba1b1e60405c61587d34416d088714a9568c604038786768101b89809b54480588e0406cb84c60e15260a00d19771a5010015437181c80031024449c03890401052a23e67ce720898a0d38a04086588086055a9d96a848076004044f9225687992052d528964101225715a74aa069da84731004049c4509176061652a39c70401026234532de3575986c40409dd68c85a24d64999b34101d8c54c60e75c37d851a04021805665f21e60239f0409e851675818b9661580402172920519cd0942010162e180a19b8624150406dda169ca5c18960408650482538dc42304069b29224a9c24c10157d15078a418c04048b2902627d10409e898b05031e0400626058de9c102195821f8240401946a82db04055f3903d20408d874f2c10035a49a104079ca2204078f09704039174100c1a50409850403dc040001002040040 else 0x144d24503ce34c2ca2481c61440c20400007c011631c7590120285a070c96604002121292086591428b9144065840010000046c26c415e38d75c7612048d104028e3578483024a4a0011d78505104096738a1a592519d9dd6429e83c504098b54b6c92040016147878248010000048d39644934969a27a28d304078d98f65d9d044115c4934820408e69c87de1e071d71d9c249304078d0c70cd9149a78d18e260102851564f41a0cd92005105a04031b10389e76181f8161850402853e19405e12a18249400408965d839805a0601d96810081165d35048d955f3cb04001460e3cb3d955f19804070e10848219f1857260401174c14c94e331080101d8c40cd99c6176cb0400a128e8070cd90b04055f3d96069465a00401d6a1655491498100e1c824518a7180400ce3494c928b0407639e85a659a0409c77a844100101781c4965450409174d491a0401025185d80405898a34c101a34e4820409c75d304028506004075e14101d8d10409910400000409c1002040040) else (if i<13 then 0x4004004004004004004004004004004010299784b1c17117979de2a75981890405093db8840605c095700235231c10100b6909014c03a08a302808a4288d304004a2665dd55999069d55752124304038750985d7192a35db99f3915d20408641cc19fa101426c34996d378102399c8090836269df4813145d50409218dca1e1260177cf2ce3e104096764a7de20a6d865c40631a04034f28268e9e5790155a278c101428d0e731809c22044419d04060561770b30204a351a1f040810709a0771025962014f04068789f68089028e52790101225f8910c114062740504059f0242672147d33540405e06e351220a5d80e00404016449a21612d56c10183185cb75834e1060400213842c558a7e504038726390b1d67100400e26c63d05842c101a34a60710c8970408071a428e02604068d1488549870408d82149e57010162e39dd78c04022055848e0407637248c80406000a844100204430a0405512d604076348d04041f64101e3e80407d80409670408c1002040040 else (if i<14 then 0x144d24503ce34c2ca2481c61440c204000049412858e15a8a7083a2645b45a0400059a401578e3c5713253a1124d84101c3a78db44c0e20c28e209229e1cb0407a181e818a16799252883314a2004070e5825840cc3924274d80cc11604005a6018a69d29c72df8661d70c10000191e608199d7032df2db9050403a61cc2a394128041408b2800401028a481f6a43d85e078e1a604028f84871a7a81244143ce9410162d411634b1881186a20e20404184d290f3a79a71de5150401d859105134b4144e368a0402583d80432277cd1402410040a619a45b25b1889d30407a34e570885f2c90460408918ca3161906174d10401939e3a1651c5c7a0100e1c510284a7de3980409c19556929a481804050a5165591c906804099d89e7de58c44100d6e46c63df686040a0f3a39532930409673976e3649040942184a0928100a1591e07d504045e2932e20402da7c616504099d9c798100c18f7c004046164504030668304005e58100f72004008b0406610406c1002040040 else 0x4004004004004004004004004004004058b51148f4135888c82522649c71a10409cf31a31aa271c824c35691b79f70100810330928d28b5154910e38230c204082389444e5d62051a104a60a1ca04028581255656381f4507831a17a704001079561738b98b2872a514e701027a279a730d10108b65c0614ca04002209079d80581f59558824a04035b79b4913975228d51c60c00409516a39985ce71f4523ce3c10060de7668c81428a588740f04064e2ca0441440e35544dc04058b65c6d226424a2409a704002294a4d69239a589f10101a3500852289c728d3800400c108b2239095c93270400d67d64ca25210538004041e8413d07830019c101174205c7666196210403c728992791634a04048948f4114954840401c54dc4d445008102194a1ca60f4840409a79986da74204045d9985e59a70400a388712410101c39140f40f0404cb9986dc04035b0207dc04001370108100760a0610401504e104018318f0402c110101b8a10400c004078f0402c1002040040))) else (if i<17 then (if i<16 then 0x144d24503ce34c2ca2481c61440c204000064981618a26091a40f15e31051304000219f54309961c30b3d305a79408101f91220c40614934c40f3a50171e604065c6cb9285862805d61081cb8a60400d66887cf38d99c3254c981f8d304068fa187124685952e248832344100c19d3511c69648d15436881cb0406d97530da280a036900289c204078f3a775c49610308168830b04085c3234418246991e671b2c100965819f78e11d4c169e8a60408d11c67cd3238a18105130402592685848d32689d550204014f38d99631050422798100001f78c2cfa1819f8d10407cf99654368a85154b040a1411b2cf9811448d30402991e670c9407cd44101a36695564981f351040709a163109d735104010219f79411d85104058285759565d4c10219648d142774b04035d70a8d34910407e44911cb3e6040663649a0308100d6c98903d30407dc2893660400007cd30b0406842072c10224509c204015974b04050a85104014f4c100e1e6040326040102040501002040040 else 0x4004004004004004004004004004004089126175784b66578250b25415924604014d8d82e808698d5e532051c1989c100359a70965f46130d8e27e44428d10409e590678b1a57985113208dc09504050a0cf00a24c9127531d41426100400cc04970a4e21487c55897583010219407c64d44841401e155a5c3040a1a1521cb7009966c94d046104091280f34c19a0031013109980400c90655a13e421688b14438100810116660d1df74e98460804020b1443269c204a1e658d04096772298200b60100581c04024a61b4e42212c15d150102398301aa142827045200409d33c788505f4de22404070e18b8cf4e78218c50400078631d118d1c364100c1a48c554d65a7890400cd4d729d0ce3220409129955a825a1d20403948630c468a98100e1ca95665e90704025141c12320b0404de65610b6d70400665090d83c100964a00415e0404a62466630402da9c309d0406d50034c100f71978a0408212e804068d9df0402086c1027a1604095a040204040981002040040) else (if i<18 then 0x144d24503ce34c2ca2481c61440c204000094180c40e5cf4655569a10120200400091c258e1649535e03a061448228102850a69819b9129238605e17e78d30406575915947a29101a61d94126980402041a718a24015e65d5402289a20407c4a248924db4ca8c21db10e1810224472e234c7259051cf1d121a0406896c60609501dea187134800404894979e64a40e389950a2110409974dd9604223563a74d25810040a26147581096619a84680406d29e688101f79f59a20904076378a00a6950196220a104059d99d65e2607a280c0c100811941884a38a4971660401c389e9df550203055040183a093a05a804040b0409d88076df69c2279410259e285c2869e670504040054b7dd9601c504045d18b2a39c306504061090b30b2602c1027a1fa079c875504032695d8a61a604018334475f34304068e9e23a084100b6a299c6c90405ce1a692804025910e3560400da0e344100358d5c004076489a0401022860408e4881027a1804079304050a040841002040040 else (if i<19 then 0x400400400400400400400400400400400009cb6cf84301390a18f2902511d504050691e3e55c741a0c0292a013083c10076083423186e51058e21db4091cb0401259013836065cb6c055d3e09c90400d69d129c6cd69e912a0e1d52880402008e51cb08970e49932615a1c10162e449c0839c10971a85403860404526808d31958d91086a800a04078f3195131cf58825774d0850403cb25e5dd859a253cba274010102161841c178299f0db8d904041b3ce4092a38999d52d40402da5204247e52c719a7440409419d95ca64f68899a30100d6e73050a344f2241580400c144f4a530672211e0401575403457a638f51a04074d18b6839952593810096534988a028b90304040a58680224f2a804058b4e085d1a25dd0401c03d42cc06044101d8d56110d78cd0406881da3648530401d81125853df04014b3c999e9c10178191e08570401e641e01204055f15961b04052205c98100e1d50210408043e50402049a40401588c10137a20404200403dc0405c1002040040 else 0x144d24503ce34c2ca2481c61440c2040000a00a00a000420c40c20420c2042040a2800108310308100102802802800100a1440c40c41440c20c20c20c40c20409279a7a00a27a00a00a27a000420407639259a59259a59a59a7a000400409269e69e69669e89e800102800100a1440c20c20420400420c20c20401c40c41441461c61440c40c2040967a00a27a27a00a000400420400410280010280010810810010239a79a59a7a00a000420400402c61c61461440c20c20400401020c40c20420c20400400407a49669669e69e69e8001027a000420c20400420420408a59239259259a7a000403061441440c20c20420408a69e69e69e802800100a1461461441440c20409a7a27a00042042040000a00a279a7a0004014310308108108101f9259a7a27a00040040a000400420401020420420400400410010810010060c40c2040040927a00040040000040a000401430830810060c40c2040a00042040000040040a280010060c20400c20400000400c1002040040))))) else (if i<30 then (if i<25 then (if i<22 then (if i<21 then 0x400400400400400400400400400400403876c55e83de41d45c99d9439a196804044b95e4c60da44d74f2c688e7671010239943268917db59720728889c1e60401cc2d295660894d7e291f7105a504000074190b2876905c78c5a027070405ce1dc0a10475111cd8d84d520101f9120a724a4a086318071a7620400c80ce1de2d665d6d186496104068da126990650a80032a14a00400580c5a069413272d59a530101e3d201489b0d679808e24d04088a6da1800585e08d35ce04076370b8a0a0645b69898f0407d314258339285109340100b68930686658191135a04031a0d79496d41ce7520408919633520246194580404d744952474046350102040920f2df0c46d604050574b00f55c91504048911762225f41704055c9dfa0069e4c101175aa227dd3190407103dc26251104030620b04d25b0408e058f8257010055d105865d04069896839e04048951245f040a1748f2c100810714a0406875890400553e3040555901020406040105040967040101002040040 else 0x144d24503ce34c2ca2481c61440c20400002821889d224e8e13d088194c94504018b7e794128e3e87951556a43e684101224d7ca8e570c71b18538a7998d104048a25125d64f92604a1967cb19a040993a04a1e76678c50a3cd21194604061472646802400981b4d185d8810060c799651395c6d70e70e821804041f1843102063e89122114000403879df20725951d72510871304059d9e37a652489978c38d0c102851d8428810e43480159550403c314438920c2cc54b92504020430e48e8289944cf18a0406e67661e89960602cd58100359885c4e366379618b04041c8018660493960680409e824598d46134c7a60409a37871640d869e241027a0718e9c834c42004088828e3206e332004050a6924687960490401144a49643e898101984185c9618e804065961d54b08b0402da59f36249604058162088928100761324d3250400a608b7d504099344d30304064a6a34c102851d6400404a84d804045d6220400db1810060da0409d1040661040181002040040) else (if i<23 then 0x400400400400400400400400400400405e094848b1d45c60138c35e66d91e204000174e90c6906429c14d189d0517010183025ca7238091c892354d01e8d30409238885073d33464022885906e804099336569656319f1496848941cc04058c9a115e5603dd35832282840101a3431d90c461559e9190625160406995c16d11582a164916084a0400000cf8e26d99092a52c175a04014835529924b7a142065850101781220d2a474050955b6470401c59e68565cd3037a24190408e65de50c806640a207670402a19093825434141c03810157e660d41259b4045850409d37627ce6096803630401021e82cd0c19254600402c795192045741a34100409c6c14d81c89e504055779404e6684c60408913db703a1c3de04071d1dc4d41de2c101831a5cc69264804078615d45562604089164b9014dd0406df3c08a41010162c012391204015101ba240408108db69704011c6a84410183277e104076011504066159b0400127c10264c304095804078f040281002040040 else (if i<24 then 0x144d24503ce34c2ca2481c61440c20400005c57a240615e51871b7cd99c49104030180e48205a64f9a56d105839208100c19f8d93d34889e671b68a0191cb04060e36448884f1498a14471a554b0400d632554308161c2a14551448d10402285848e79961852624142a34c10259d7164a270810193e86081e604075b4550dc28e34372038d3020400810176da7941030816089e604004d91411b7d565820c40f98102040fa165431de89201f54b0407cf4d20196081c615c49104030676144115c8248d34820408881c674b3c591220c2c10204144c30a13e65848d3040a2860615e3a55438a604038778e95b2c181f8d10406cd98115c28011d4c100811b6889d51447530406e4a187120997530402da42798160695304075b7e38a15cd4410060c205a6493660408e18109d55130409930c21a56cb0403d76c93430810219550dc6d10401cfa2774b04058b3e89e60402d220798101175c3020403d736604060c9530407db44100e1cb04098b040102040481002040040 else 0x40040040040040040040040040040040055327a1a6c038b20b3033095ce34a0405a459959971b4935228da7662cc9c101428901b70171d5151c60cc9cc0c204085e75a32779d68c34a0619214e10400819e424a24c9e68e296834a95c0406a60095d67d139140240d1249c101020718728b5061e704f49b6210408d01ca34c69d6998a189f82104099385371b3447e28e075c3800404828999e48c319445210310101a34a2406de4022d92ce1440404e55d67c41440cc2481e704096704f39781d8218006dc0402434542d971b02868c3c10244a074241960f7420c00409269de40d3915117dc04045d51d3d85ce2cc0c00406683441c82ce0017010157e285e7d64d44ca04059f10300e0261a10408e674f4114a048f0404904ca4d41850810137a14e190448f0408d140d6daa020407e46d85da6dc04041b69d3d83c101984614414404015e6d89a704008110d3270407079c108101f92104a0407a21ca0409e83440408813c10162ca040380040204040881002040040))) else (if i<27 then (if i<26 then 0x144d24503ce34c2ca2481c61440c20400004254db2d065b58e1053e385d8580405893a269c4c10867e80e805158c281027a168250084554505542dd8a01e60408144e74d805a55d2c25101c200504078f28c2a38991643e80628177030402570925cd38c38592238609458101d8d10459a518f3a06d96c49200407903046066d328e8161a694004070e5c334c5103851243e608b04045c0d54e775945a7126992410224487c63e309785f2c6086040651658a269534932a39e80402da14d90d5c28d96012a104008b50b6c7a032219859410157e779c9614617cb3d10402446c22cd90f4650620403875c0551a247dea1304011b6636cb7da8905410117481db7c620779a0405863a576280b55a0402da5820604250550408902124d25db4c102244844f19882204048b28c8516910408108993ca3a504001221c92084101781e3a59280406d86915860405e06010090400544072c101f91b1000403997a00404081960405670c101e3c504096604050a040641002040040 else 0x400400400400400400400400400400408e61637c33460dd1c14dc7864a75e504059570b4604967c640d74961025b3c100359a61f1a294c8620283483db8d10408020521ce4c970094a3e45807560405e02a41d140280e7d591e04f59e0409488184687d311f3413129c348100f7205a68218e69c36652c652804079c20269e02322170a5228ca0401d854a30b60485352228e55804015165e05201438b94e6da9010285229852201229079529d704001381f5e39289de0e249b04058b8d66955e888b28520404085958841b5459dd9088c10015485a27ca00851f1a004064c2104c40189cf20e04078f5d21db7cb79f74504092520600a88f7187c10000185e83d72093620407058650a4600089040a1401e7c849d90c040510288a001e098101b8945e35500dd04050205b99c64b04070e4e13e53080401203a629e9c10096656df8100406520d12940408102851070401254434c10081123610403247430402854590401d43410259d50405da0403dc0401c1002040040) else (if i<28 then 0x144d24503ce34c2ca2481c61440c20400001007c629c76742040fa2415c28b0401222c75e18985c524a84f65d19f00100001f3e13df80e96434c34355f8d304028d308116310889a007cd3a00530406612947a286278e28e62824a72004022482436694641104b1d716414100001f8d18604114066220e28d10408961144060924c18105155020401576141034c12cc2cc22741104025e89889e3a530d5c75d668100e1c89c20e83cb90505305804049e14421244718518a8600403870d32686149144c928004050824a38a68869e1d76010035a69c826092824572604082469e7c07db96129a04045d8574c180e81f3cb04072311d10811699c1410259e389e3106993e604095f1a531ea245260404de3081e09202450406663669643642c10239a7a0928041a0407db6a482496604091220988b8980407171c34c100100c19050a2600406e0042518040a1491a65a04030b8a344101175e50204005e1d10405e004504060e80101d8d3040713040000040301002040040 else (if i<29 then 0x4004004004004004004004004004004030620e78f8500899ca1a608f95d4d60408c148589b608a096cd5cf20679a1010162e47c746014f1c86586c76051cb0405c40d05a748078f7e23450a02a204081014c88b28735178c1519c149404084071a24d5801c421b5490553810178109c85156a80147cc15a7650409828c68923186d19814d65e10402592d15951a744e3d27cf8050406d76446a708a5883cb96434100a14886322455b80d4de58c04058479d6c826284111b44804070e0500156a728615aa0f0406276566127940da09c64101c39d80da077a034745804044861aa0658908f9db04078f4660cb91c45235a04065a1c23a04de3df1c10081207c334f5971e80409148d31df2566c30409e88269e33065e404074544c5569dd4410096569113a325004090d3133645930407e43d25a10920408cc40376570101e3e54c31230401546de35f04025995141e0404a77dc9810264d608a04079e3460402856dd0400285c100a149040120040967040581002040040 else 0x144d24503ce34c2ca2481c61440c204000006181758d10d59f79f80082180004029a45a8c330b30b28100128b0818410102072289de5545542ca4d42c20c2040240a08a1f81fa1f7a7a0025224004035b9049238828a104025225224a0400967e05d65ce5e07d63565d884100761759579d79551579579fa0004024929371b49b9239238820400404de54c34c0c49040cc5542c20409228e46e48e41241038e28410122524522522400616218a104044492391b6996198a18210401022c20420cc5544d42ca04021d51d79579d5132812810117547542cc2cc0e388204029961941962104a04a04055f8216196198a18820407cb08330b51d513281020419621821040a00040952248448a082400404de7d65544ca04a0409220831038e208101225224024a04a0402440cc0c28820407639040cc2ca04024921120928100a1659238a10404998828a10406610420610409228c30810137a7a00040800800040000821040953281002040040342040661040041002040040)))) else (if i<35 then (if i<32 then (if i<31 then 0x4004004004004004004004004004004048979700b6cf48c6c33563a420d4430409d17477e52a10663503115c27c07010224681d33c40660833ce00239b1e604088205741c68a66436898241f4860408107d998d31a4c97cf5662a521d0402c35817942e78469587ce4d15c101a3645108626976161d469c3890402d77045c531d3d354b6cd38a0403dc7d840f69f4a08530178e00408cb81e09838969d5e10c248100b68c8cf31f0636e88525db0407a51c66a7a1654c9d76e404055f2675573e53575985670402e5a0d88045526215078100964e00d40b91076481a04041c15a5d18cd4c074c0400550439603938a30980408527e73df2631578c10055c10164a786241504055a3e65499522960401d87565e120f6c804088351c4d48244c10102164e014795f0407103c94000d10409e89983a890d0406d52de0241010055e45020c704042068c01004050a6dd71904016504f2c10122649a104062872204035ba1404081a38100c1a50405c504078f040001002040040 else 0x144d24503ce34c2ca2481c61440c20400007d564799655926038d91a78e9e6040a0c95b24d3103e879d36606042708100a1498100175867de38d3100048d104090922774d44780e49154511d851040a141083020407cd0e29946171e604075b44780e3515540869530c72c101e3d326240f9a592861c8248d30402067cd0c79944c31de51348204015758c8e24001030818245130401048e70a13e859564779d4c101830b3c51234477a26088510404487de5185db69960e9e604096774b3d30603a59289c204080b289a1e32554b912441027a165596089dd8571cb04039b7d551871258c9530402048e774d4416991e604039b7cd91a4005db2c100b6903c57946176cb0402d1a0368a3846cb040a141238901a554b0400836881c67cf98100f71b69e7613d30408de7615cd30b0409935d611d3510405d81a54c308102041428e3660402280c26d104076345551304048b9234c101e3ce48204095f3d304089154b04090d98101d8d10407910401020409c1002040040) else (if i<33 then 0x4004004004004004004004004004004055f6802a07221d214c713a0b71e30904020399a4c82c184a1949a8762a0f9c100760e89c15829c79f65855d5e88d30403e798961228e05785e5986ce9830409676a534920b68a59a3d69e479904078e08736619e00370b95e81834102850a3a09e85061e831d49a5d504021e8276d108919d95544e3e10403dc0509644530851833c5a1a04079b58e7c26d980542034c201018309a235497c568245e80e0404e54915a7a1e7668e754c04028588c08a7c225962049c04036118911e95365d5c41c101831f70449050f8118c504019785c3998d7318797040204a0759428ca005200401df1db89e49f3164010157d349e1c234e10604035399c55b2960a50403062176289153db0408853200019122c101c3910d45df2540405565604558e60400d638b9086a40409204046983c102194d44721f04031379b85d04076304922304016396844100e1c430a04069b8560409128de0404cc48101e3e80406180402040408c1002040040 else (if i<34 then 0x144d24503ce34c2ca2481c61440c204000049000572411840b3d030e8c48da0406e71880d73a7a1e3152d501269e2810219554593d475375c92368125e1cb040751412418a163930e32942c362004091229e2a18175596c97581240d504046290d559686691541a23114a0100b68a85749135656574974490504010c5914c30657128a650b2800408106574d25e13440e39557660406835654535e172541465818101f91b2dd9a81029d34494c90403a096436285141121f5560400555dc31c61a5596282210408e71e740e2681de98288101f90080c55f35f2c9a1304082452619a28c82206504066129a62249c5133d10406d29e378c3862e40c100000204388b7de3980401852a37a649441804010230a24d92204304012171865881644100965064594c4650402544e79537130408108176d326204078b3d15a084100a15a2218160404887136c90403dc5e798604080640798100760f7c00400d26850400815a804020d54100f72004004b04050a0406c1002040040 else 0x4004004004004004004004004004004078f61b71f81d6a836800900e2d44e10404441e21e251371d79b7255ce2cc3c100a14435044e4526dc7de0e39a30c20406cf39c7e20813d24e104a94a34a0401d898b2092239a52899164e190404079f44814492732798098b51d3c101c38d30da008239047dc3854ca040a1b91620711f1038e28c824a0408103501c625254721692398004034845a5e591b34a61971b70100b6a89c72a5a0289f89475c0407ce4501c41440e320718f0402047dc6d225724a2400c40404648537192ca1c624c9c100f7199e48585e075a6c004001455e8461e25227c40400812811248c34526c00406a07666192e600110100205c6c004a6196210406a179d0a80901ca04050a4d65d86566670400686a369b79d08100760a34a95c66704054a2575134020407630d14020c404018a2649de9c101985e75c75c04059e0d138f0407e458d30f0402463c108102194a0610401091a10400d64dc0402c19c101b8a10409800403dc0402c1002040040))) else (if i<37 then (if i<36 then 0x144d24503ce34c2ca2481c61440c20400006405e144d3a072671b46128e49304071031c98f42798169b7e332585700100001734935761c81f6da6c91571e60406924612046cb1d1a005db71806604081031e1e07e01e63663d9083a180402875c70e284a71d4e53166886810000171cb55428b2a17466061cb0405680cd74b6e598160e9e89c20409124e36588a63d03d080e28b04089a2a129a41479f22720780101020981046109221a0660450402453ce9d03e69649556580409e83d91de5241648d14800407420c47443923a78c414100000a2dd7a2482524a110404c981046346129a5a004028578c72039238d0d304019806005a0661de68101f90b29a78e81f3510402282600663df55104028525960e9ce29a04010b54b2891494c10020420d55843a004086798f7cf4110404898215d35c50401d631c98100102194e9d55180409466195450409e82607e00406c21872c101e3d09c20409e688b0401d805a0407dc60100e1e6040466040000040501002040040 else 0x4004004004004004004004004004004091229b5dd9d41a305d1a6919a130c60408dc1917819c28894c554031405310102851868450e7035d80811097028d104060f3835278987e58647ca1cea150402853003d96159942682e73508db0404272519d578f0c05c88046137c10137a26286dc6a80247433d45c304012540339205d81054335046104035b35e71b84c9a39277202980403c085c0a03a358894e5137410040852413da80819599f2a30403d56da88824d31560e9de0407e41801091e56010054cf0402131428d215e2c151a5c10117576806c799e11c0e00407cf2c344504c60d8c704045d55a0976c634e4050403548e56221260e8481013780a1d12565a78904098a1085427113e20404897451988919190407d728c55601998100b69794b20d1e404075b68e99c38b0407637a13c86140406d1a0a4257010264e261c74d04071a3919c804048994100e04071b1834c100359978a04014672804028550c040563401027a1604069a040967040981002040040) else (if i<38 then 0x144d24503ce34c2ca2481c61440c20400009605811479c611924a69f5c05e0040466a0466106084f4ca84a48e40084100964f7e13e36886996da8c41a78d30407440c80c53d34656e415781e5980401d859e59a66274d49678a08b34904018c44d3e802100989a5414dd94102850a3a54508175a07967a821a04040c78a3c501578c5862934800400d634861709431551d8986910406de6a47214633c63a74915410219459205dc1c248a1435430402c15544081e696618a86204050a3e366328f9144dd50a0403490091405431492dfa010157ca4cb0946143077a604034696162059b8e80560403870cd21a42281f18b0401e88077209633841810060c81cc8df9e670504032748875f5dc0c504020459140012804604070a7c61c621f2c10076216106633960400207e78a67660402da90475b2680401d71cc80928100b69258c2e2040195766a0304000055f7950406086a344100810d5c004089049a040408025040487241027a18040153040661040841002040040 else (if i<39 then 0x4004004004004004004004004004004015754862434215b2a480091e9448d50404043d590e70c55f20b55d1c99e370100409b8023009873d06da3200891cb04020a2437c15847283c159e0db5090409930987c81d520c19d1e1a1a9630403d87a05594097c420139d95190101378e9468217196865de21c38604018e5873662a458c82436800a04005560b1854594a08533662050400113e40a50214950a72896c10060de38c24f6ce2500d471204095481f86801960f05839704096712146581a2c719a5e70401545e58c78573231517c10204047e60213cd5210980401979e588f7e53c99cd04068d2df48a8c269b81a0406220057c839f09274100359c6d57dd28b9030403de482446a2276804035b8d65d394950e0407d310900130244101225751b01421e0405db6875021530409e850629b94c0405166a00e410101e3d611d7940401ca8121d904078f0144d00404c639c98101d8d502104089d4a50401022470409132010137a20407a004078f0405c1002040040 else 0x144d24503ce34c2ca2481c61440c2040a144d24503ce34c2ca2481c61440c20409d349140f38d30b2892071851030810264d24503ce34c2ca2481c61440c20409524503ce34c2ca2481c61440c20409124503ce34c2ca2481c61440c20408d140f38d30b2892071851030810224503ce34c2ca2481c61440c20408503ce34c2ca2481c61440c20408103ce34c2ca2481c61440c20407cf38d30b28920718510308101e3ce34c2ca2481c61440c204074e34c2ca2481c61440c204070e34c2ca2481c61440c20406cd30b28920718510308101a34c2ca2481c61440c204064c2ca2481c61440c204060c2ca2481c61440c20405cb2892071851030810162ca2481c61440c204054a2481c61440c204050a2481c61440c20404c92071851030810122481c61440c20404481c61440c20404081c61440c20403c718510308100e1c61440c20403461440c20403061440c20402c510308100a1440c20402440c20402040c20401c30810060c20401420401020400c1002040040)))))) else 0
  | 43 => if i<42 then (if i<21 then (if i<10 then (if i<5 then (if i<2 then (if i<1 then 0x410010010010010010010010010010010162e12a22632241e51a61671280e90aa0402d33a798e55e18190d65741f2651290406e36de25d72494c8042501c959e1e80408d02d38678048562a53c11834cb9c1027a5291a1e0004764454986003426040a6758e326946a5f14c21e4d85a5040a9548428290116498a08662676404055e7d09487108048936970658c102040e46a98d3c17d04816690e204040e01164d00f742384a1c3610402042a16e93dc7aa0cb9046200401293151a35c56517592e47c10020683c60237d120950519e0400525a435e15a8918dc51d04058b1cf56398a412aa48dc0402d281a9a8a4c10e7086c101b8da1944964e42c365a0408ca42179f89c2030190409e930474178461b4d8040a4c0046532e47e75c102a5622667a058e45604055242409c1129d504081008e59716a4d4040424245446a804c100812051c8116520401113c55c921104008142a1918d004005a849a143c10162cf4a218e0402e652990d0406e30d160c0408ea10d2c1027a410ca040a47949040a957480405561c1020406040405040204040101002040040 else 0x1551349140f38d30b2892071851030810000204c25a291a0858696e02c531e3850400014e79953d40d501e3cb1666d10ca04000058d0a07ca25d4066125d35817d10400118ce8688980089266c354c3a468100001e1e44e711f2027139c42c21650400199503185c87907161a60d544704000088a4670571e37d501b1177160400238983604c41a7aa06911809c100002778788b1da7533db28c78f04000e8426093025572257d01a40400001e50548237d0016a8795004000b7a364174690f01b0d7a4100001b1094265a90c2280a9904000b98e04d85604d85b18b0400006c63605cd510a8616a04000a7645514233804c68010000058cb1e26653a465804002608e144982807a520400004e94886e76919ce0400068921ce90d7ca30102a558054aa660394c040403a9d88374594e0400d7a9b1856604d204019a70ca05aa96010040a352a6909a00407d136a4e696a04020494600870b04020f2635076410122646dd4e90403c258b75004045e98e2240407273933c101e3c60a704035d8160408e7487040544941025a1a0406d104050a040181002040040) else (if i<3 then 0x410010010010010010010010010010010204000971e71dd55165b9a89259aa5240405c629a6440c15db7e1a6188c7074910403872e65985d350419b5d662092089704020c40c10519b8e57528aa98b59a1410239e964e8c819b02a5047dd70c4000400c186575245975275c1e2920602040a149010862046516431dc30418504006188d7555cf68401656528b0c100b6d30d3a5986995060d882a6104008535850c21d560a1d7960430403dd79c6d37a2a87718a26a240405626980cb0d355984c524a0101225f3d1414a8724a21e7c90400d90e6a088c81245156570404df2861ea68414d8a18210409c6a6814d38629534b84101830e3049d184172041104041351f10581f7611960402049c042508d3ea0ea0409226845135e702770101d9286209018655510404532cd2c058e7830406e30081055545970401043e508414670100a15b4cf90f2cc0400aa8971cf38c04050a7d44d10560400d552a8a090101e3e451f24504004e7831c90409124081ea04021a59430101022302a0408d74e8040a1440004015708101022804009604035c040281002040040 else (if i<4 then 0x1551349140f38d30b2892071851030810000082d72a68940e56c664082784a3110400294851105e929e4d63270e0a1a0a70400008250851248d664b7e63687d45ea04001806140a443748a6509c14a1a66010000038495487a04da9807890c8a8704002864ea5a64f11720f45911822504000015f64e8155cda1a3d111e14c04000101d9545cd26674f59b8ea68100001b8135488d22665874cf8d904002654699c4c57db4640214d60404890c601a2c275354aa1358b0404437448501a49dc4940e128100e1c99ce228a9902a54719204069d7ce44282874e048a0f04068d3c4a5874f26416aa450409a244b05c6caa9204440101021a74c9e90df4873ce040a6374e4d25d15280a00401d92286cd9d86e056904021220a48c05f22890100969111e4c358b4240401d20855c85032e90401027121c691e86004061d65b4670c238100560a0208942500409cfa9215f78504081009e9500cf04069d9059a94810158229e354a0405645df20b040a14a998160403035e96410117a34da0407e368c0409687650409d51c100a15804012a0408e7040481002040040 else 0x410010010010010010010010010010010162c78435990c87c08920218e9885a0c0407c54c0a9d5e152280f1915d259b25004060c2a68914124e65500a77521888890409dba405d05919557893614e230a3c100409c1168d081816a3284209d83080405cf4906de7544a485b8df3c13070400d798f2069e986a7da6108cf16a040360866a9614e8dea84a4d4578810162d61df9cf1189297a10d8293040317028a8850f9901d97e809c0403dd5a70da5cb02269c25920a04070d90321c95206a8694aa3410137e73c530a4a671d0872150407e470889f1cb3508e99c604050a4943645502692d24570407c67646d046899401110101226a4271ea38b79c6190404206569665de11284e04048981e2c66971a28120404cb50c417542412a010081232df7529224c50403199137604ea0db04010258d3d0a0479f040356008a9a8215010285198a47218e90401dfa9190d316040a6a9688876a7040103a1b90a60101f95d3a37a004060a8a626304091288e21104009314f68100001c44b0403a7203040968aa604012094101831e0405a40403dd040881002040040))) else (if i<7 then (if i<6 then 0x1551349140f38d30b289207185103081000002a5e82816540059269618511f5160400047e181551016040c88d3010e302a0400006dd7db68a24b1e75d64a860810c04000170c8a181502749a7078a405c441000027a469a89196da3d14cf39000204001574d8c0a9514d55424b1e23420408104a89d74c38ce9192690164910404185cc3a480b4c88d85d96da1410183229266dd21e38366159e3a404029098378991910c8aaa5424504099348e36301b19c4410ea99604080879a3e54123a95097e144101179355140080b1c60a285604035425f6e39675df86040c040081851426a1d7079e696404076540f9503e555d20490102851032234210c3a902a04019349a71b75c60828c04060c8925097e78e5545040a991249a55571e2a8100e1e290fa9574d3ea04084b85d6615810c50405602e145049134c0402a816540c2caa8101f95a16054a96404085e2514e9a240403dd49a6555cc0409607d4aa65810040a29018510407e6a2a69604048915b6850406a248e90100765b18504094171104081000204078d08101225104064c040a6a0405c1002040040 else 0x4100100100100100100100100100100100e1c600635455c55c5956e285a8269c204051f95e75779745761230d1aa00734704056085b6944d24da50d1ce55434c1800403e09a57a475675c8a18a98e9a801c10162c530630518700734738f2439e604040530d39550e3c90892071800650402042915d87de7e591d79f99f9820406218a9aa376391d9001cd3872010162cc1aaa4510b49961f96682604080d50d3126522cc18092a180040a6a14b16989b69455434e20704074f20120f54e2090c224220101c38d51b55655c8e494108804095350d1c01c81ce54e3c80409934915d02832483881c00408226d53ce3c824f20e20100159d8dc75e91d925925040a022011c80a70883870400819667d87d848c3470409001872020e708100101830531351334e20204009350e1ce2010a604060c4cd30d18096604049b71b55434e2010076609a59820650409810a70ca2420408102505d87e504095265365f94100c1870429a50400c19660660408669e09c20408133461c101f95f7a5040a801c004050a2480409401c1002066040282040866040041002040040) else (if i<8 then 0x1551349140f38d30b2892071851030810000163690624a518ba1d320a22a5c62a0400235996090d72260e55d94e64644da04000021a1679830859cf0a74125df5850400099c44174641655c77697037a6381000022954148a249e14a49dc8ca3e50408aa828aa07d1648a637caa9d7c704068d7c01cf8c09d96c32c7296aa40402585ea56160a94d4a57c671660100561a0440031515a90214828120400a51a712198e68a9d640254c040a146d26656e08944186d01cf04000442431828d10ca651899c100159256914d255a687451200402df6e77945c22800e815904030608a45d1177a04585d104064e6a14d5520a178da2c10035c08831414c9314aa90405d5712923291226350040285459704406a0f5ca0402551c3660a007a65810239c111061a2518d604095c795a5f41c1ca04058b5c94504da4500409d61827d438da4100560076584944b0408a901a769a1104010254b165a19040a43a192c280101c38a70c7e704008c3e560f0404df52068c0402c99d048101429c798040a0c464040a147070400929410137ce0400c504025a040001002040040 else (if i<9 then 0x41001001001001001001001001001001025a1d94aa81a9a78914d2d3a6a0159450402866e695550c9d1983a831147cf34c0407e53c49010165cc5243ce5929d269c0403212e19669cc21051685d21346658101e3d730e7a98464508152820612c00400155c11471825d95d61a60d97420400d789e7c946731031c1962cf5d6040125996865086114a9a6641052410178656a554a182608106594a83040a689223519cc40e28c35104904068d3861491dc61490f692685040326aa248e49d94f2e68825c101c3a97a694faa60c49d76280403d28a60c18415d938f91c04091209865d4a28df103083040a042070ea0046576d30c100159e59a78338c0562cc04065a6d9925699466191040764a12742a671243a404058c42002a51f25f841027a532046555c184c040364a05a2a69ea490407e585d2095136dc0403d24009c4146841012264a138d3a6a0403115573081ea0401834d550c0510407c511f8db14100562875b01604082000b8280407e57618240401180e6a810122699640403dc1d70405602c004005208102a5570408d10405e1040a41002040040 else 0x1551349140f38d30b28920718510308100001b9ea6501572a600258810b1580e40400108d24546cd4237c014d5265a844b0400009dd3596144c23a020f04996109604002638aa22a500c52aa68d8162c764102449e3619135406a191a24b1665c704025738a48920d25d51b1a18cb4e504005632a92048e92919852a64ca450407440d5163109a500536900073c10076615c670b4c68894482c04d80407511268a762a7525c01cc7aa0404890cf26778f5dc1c375f02704035a36a44426310015b3a84010224675880a950792394c2ce04020260b5cea1850b941a1a04000059232a80704930614c040a4caa4a461637c89872810224433c22a058d9e34d20402e47952ca0251993e904050aa244e560f6d136004061d88da2278d81c44101785205f6e3308a5104026300ca608d61a00400d728f2ca91eaa9040a225c21c940f48101988938a8070ca04079d94ea1b68c040056a1f9a85da04068b4956a63810020573425100403296086e70409e901e96a04070b79060101428020f0403c278504070e2a50402601c100a1590401d604058b040941002040040)))) else (if i<15 then (if i<12 then (if i<11 then 0x4100100100100100100100100100100100a14d7c21da7aa25d322189a44a0611104076202695744e00952656501f5e31ce0406e30e1a503c414a7101c111f2c04830406d47527156cf15b06881635a7a9281022463a199e230a16a34015a8540080400c562321b6895057576613034c704028548804c3c40930e208014f48c0407e69c800a7021a539a52165f1010158058de82554b7c06c345531d0405c391119701fa4270d4e41570401029946e54a96481a684b7520404230aa2c148d7ea65b44c54100a14730f5a18d971d1d35220409d95e122095d4a5a8540d0401d96d02531a578e7238a80401157e65451906ea2625010162ce9c659484e4de9a70403626c8556250a4750f0400812d64459939588da0403a630a08950f60d24100c19d8988d310f0a40406dd0944645a061304018391320910b75e04060218888d4d418100408e7d449e4d904018d74e4c92050406625a98cd4a00403974435022c101e3cd0048d804048d20025b0400d704b1560407cc0c04010178541290400d90a10409e97a604065994100e1e30408aa0404df040741002040040 else 0x1551349140f38d30b2892071851030810000275df6c672465b40058620718840c04000b3492103ea1c92e66d03d74db1850400000a99555165510492ca95a71e3a40401810c59648c081015b5cc38a822a81015810322aa659e69985d64920418204062130e0d960d3e540f5d30c594204060c2289e965b8d83555df6d002a0403e182891926951c7a696175c4410224460a918289766158125f8560404438ce4051cf11a3e5919851040a144c30a234f124043a9a28c04045f50430185d34f10c068a810020491607e1a5e38da0510c0406e40614678df84c2072640402db8e591955d7116585d6040054248a1d7114e978e581025a1822876584c20a1850400040d955440fa81a240402db4123962e144d3d1040aa055d65869661a14100a1470e395a1470c504010699619c91955104076464e40f2ca96404086749a3eaa6814100c18e0c53555d6040a4080b1e79960409936c61607240403de76568a30100c18e2a0a2a04076279a70c04068da1d7110402441a158101785d491040aa08aa04020418204012508102852a0407a4040285040341002040040) else (if i<13 then 0x410010010010010010010010010010010000025417912406482c709e3873578960400db9481db8866a425c7c908b2409a004000041c786160853984941748649721040a8f6498a886a44d29242260c1142c101988a9c1626a8a61f2d724d1d392604005319601e76014a5de4d54477250407e56401961e20aa55e0ce01929104001044819f1c49c57d67513c87410040978c69980d51264446d32460404cb76a69718fa208e885e5680403873657cd6805999148a63a904099b2583e17815249dc0d16c101f95a3288879cea801269d30407c236639b34b9992c45230405e158632518f5405d140904018a8dd80b32528578b7c100f74e994a49a0a9cc38f0400115e461995f31629804005611488049f1d38d9040a4e2d650e7812e60c10060d4198a1362826a0401477044c668819404045e1488e41c151504032471151024a78102850b2230e554e0400633521165640407e50e1a0178a04098b4a68d068101429585989204028651270404078f4c120504050d0d29c102449e2500409644dc0400561880402101c100f76204078c04068d040601002040040 else (if i<14 then 0x1551349140f38d30b28920718510308100002a18d1c10257d981f9a07d982798204001571655c5905de76402a91e7577a50409689c30892071801c12029e681f9820409812070480a78609e695f98204094100d7237640259237577a57de9419a5040a5849140a2503d640a2481ce3470403dd91e96479d72389c6da50e20204062181a6536a181a50e20f3881c100e1c6347180aa47985d16177a50403cb16aa45aa479d9009419820404df982243a228689e681f9a504011744b16a1801c634c1801c100f75c5905d654f2481c10070401c30a70e88a181a50e3470405607de95f9a09e60892020408e47a5040aa48ea9001c10015905d140f5902892070402012022483d6764025040285aa98dd5d161f7a5040863aa9a040e81030810040a785b69981f98204048614c1801c10250404df6607de61f9a50403030812070401c102a54f59550e34704090f3953c92020401d94cd1c600704039c59d9001c10122483ce20704049e6177a50404081c198204062506694100e1ce34704074e2020404892070409009410117a5040a020407e50400c1002040040 else 0x410010010010010010010010010010010035c28a644144d2d354a68f5d865156a04032984b2861503049dc79c7612c75d6040a9536338308a2e159a8a15984183680407039830420c72699d70432e01689010035cc8925802cf9239d2a081dd5400407234cb2648e574d75c6038c0a4204058b8228db41871a72061c1c59640405892866d938c720a248cd8a384101b8e132174828c51048219679c04060d3df9e50861145861c50610400d76238a0168a8114d8828aa0407607a996794f127a659d124100a1415cc2c3a818620a9a8304098f4d119605678e925768040764828a674965d975c6dc04024f34c39044f1d75607010198978a07a231c1ea5560404dd7836191033866c504058b24159a70184c10c0406040866da4a77e75c100c1a951639002339604068f3423689223210408914d575e2079e80402569a291969b5c100c182008308411040941a9a14719104015870c2d6045040a430a99c7a8100765d21872404061705638304030644f38c040a8021344101580b34c04056814904068d5400400460810076490402c50400d7040101002040040))) else (if i<18 then (if i<16 then 0x1551349140f38d30b28920718510308100002095b4841a04632d37d2a04a4170504000112695b8952ce92944d5038d2798040912a1118b2a07d66ca3541c354015104099d80b9e1a172108e568b3a290fa41027a439469de99635429e55d5c0487040a6764401d7046a661f3c430f2e50406622e784ca9515850364901c3d60407dd70b01c8492e53260962d238100f7590a450b1e32a481220a3600401a24c56c35448222967457e40408e78668110d546452a8690d90406982675876915815048176810224418d642658796405b69004049412095738364b0897d20404df3e57d0913349aa48ea0403172025514015e35193c10060e19974c35c90162ca040496402595a63a0050b0407e55818d20e094e92704075d16054f95c7ca30100f7449970a92a024c0405985193297d01670409686415d634730b0406c10de18e554281021995a130dd20f040a1d66570d32a04050a916765712040163aa020d40101e3ea4d511a040aa571151904089164a4640403031a480101988b1ce040a159d604025a1650400181c100f769040a11040158040181002040040 else (if i<17 then 0x410010010010010010010010010010010137cf05a42410709520a4df6e16a94e40401683165678559cb3c17d775aa822d204078f4c274f38a2c179b30649a1c3817040a075923463093907528a762924d40101581222a62280a50e9d630a4406080404a22cf1db68d4487d911f85228704048969f61ca2439b8e090e12a2c504099e7e21c27c130971f66a3d534100b6d308c8988253506016a55a30403c119d66638b19112604e443040a6a8c63487cc5077188a048e0409143c318b6225182e198550101784c08e55910955651760604050c85c3a56c09d018c4040404897db50fa667e755c6e104025f6a151c75872580354100204d6d63a326059a28b0404a064559718d6ea41a0400d749681d88e01a78f0405c03621ce49c0277010035c496a0cb086811040345a1a3a224451e04025a7d238f66049304091ea541c93d088100f7600a94d64980408049de51960c0408913a271a42904045c5a82989c102246656075904060439e09f040a6aa2376a0402c279228100811e9a004095802804078f2e60402e294102199d0409560402db040281002040040 else 0x1551349140f38d30b2892071851030810000087a0a2482248788d25f5134872510400297a69679914c8a130de75f9e99640403069832e181551c1c9a684c38d80ea0409c28971c614788da2405c45954a30102852a1c314d8e50810cb4e9a059420401985099207cf1009e6a056d00020401022a5919124996188a2a1e234c0406e48e509d2237e15985df9e6581029a9a8aa04991424b9a29205450405d924595528c9e34cf3a901604035c6c616071105c7936c671104064788d3ea6a234275f3d730101020a4a89dc78e9233903d10401935456d77e771881f52a0408e7a5e74d5575862071850404e34d209d70c06860314101c3a43ea69c920a1d96404028614124840f95a8aa0404088d882248e9018560404dd34f5d62d322890101c3832e66cb1e71240408675c261458639604078fa9a3ce59502a04082071e3a48e29010219a860d3d11850408cc9e301b68504068d3cb2a0a2a04029551619c44101e3d16555cc0403e1a469910405e132799604054aa951410137e75d60400d528c04028594204054008102040c040aaa040764040481002040040)) else (if i<19 then 0x4100100100100100100100100100100101d920591094a5c95701b6072422277cc0402656689c12197924066a57801227d90408103a17534945469c955c2c03901890408479a818c152264426aa109a10280100764f003a4d75590098ea8f25caa60402825127440d755818d55104d6250402047136571880173195cf0098ea04030a2e908b05808f05f9935d06c1027a497002246500a056788c60404091c4c10da31988c82370899c04025a82a9026e9787a814205980400557848991542887246ea781029a878d230a4898e4267a2304070d14e11d3925265d039f0405e1a4018f8842aa95f7970406d5798061880a6610e4c100764849b99e2e45533d00402136477e02023006270402db9221932a3641a8b04074265154f35c412a010239ca99d6d04d19050400c84c968118f4e20406e368314654f1460405e849a0de5d8741025a1b1c905f85a0400d06de3c61560400d790b4a24ce0409946e03162810162c358034f0402589c07d504028555e9510409c135ea410060d62d204078484304050a3080407941c101428d0408e4040a14040881002040040 else (if i<20 then 0x1551349140f38d30b2892071851030810000027958660d769089e46450e5449160400047aaa606829130df19c5aa05520f0403068535461607c07057d905736864c0400d0a9a7647872866208a55063a94810060df01e5617527983c13494028e5040523a180c81d92670666dd6487870402db3505c768aa919d00200445d104054511869d3a0a111db5472436410224676656a645429e24e14d9ce0403e6a4378598f49a05f6405050408e70df9a90e43e158648ea9a04068521b10766558660d41c2c101c3833e2a593919237c81e904085e4d61cc61a28f6d51580402db4001ca9d05c2900aa40404e5a045810037915059c10096827a13017a311f86004008b49724894174ca4a0404082e61db7a35068500404cc79355c3181e2a8100a1661ca9500de42a040514a9b0c8a821100401831982074da2ca040a650a2245aa9801011787649a520a7040a654033d246404030669f6558580406db54c78fa4100560da876cb04000134fa5a0407e58647850404214233810035c97d9040187a11040a951470401919410137d204044c04078f0405c1002040040 else 0x410010010010010010010010010010010060c2042040040040aa9aa9a29a80042040040042040a80a80040a800420c20c204050a2ca2481c61c61461440c20c2040040a2a02a001083081081081001083081002040aa9a800420c20c20420400400403461461c61441441440c20400420400000400420400420420c40c40c20408a69e69e89e8a6aa689e8a6a00100a1461461440c2040aa9a80a80040040a80a80a800420400420400400000420420c40c20c20c40c2040a2a00102a00100102aa6a0010060c2040a80aa9a29aa9a800409a9a80a80a80aa9a29a80040000aa9a80a80040040a80040928a689e69e8a6a001001025a27a29a80042042042040927a29a80aa9a800420400000420c40c40c20c20409a8a6a02a00108100100a1461441440c40c20409a9aa9aa9a29a80040102040a80040a8004004108102a0010010060c20c20c20420402441440c20420401020c20420420400c102a0010810020420420c2040a29a8004004000004204204004100108100a1440c2040a80a80040102040040143081002040040142040000040041002040040))))) else (if i<31 then (if i<26 then (if i<23 then (if i<22 then 0x1551349140f38d30b289207185103081000016a929130df44440599d9419809ea0402270534a50632d060134f58774e129040a6a1ca8092103e12a6007a407a63c50401442510e81204874c364b4130cb9c100968354b78596120f8a53019a97070400d40cb3679873c57e688d0872650401021627246e37c009e9a22667640403040df2a741c3286cc4d604828101224b3a07031625462222a5a8b04030ca588017d009da5f9878cc04078f25d5c98d66248283c462004046250b9d994c8282458893810020683c60081216173289cf0407933c154458126329165004045e6a270e4429e944b2910403900a720a2660e45aa481027a60266a249d6a056da040543a17699716a841d904005621089315f20b4d804029279a16a1d97a658101e3c250639018e45604061a7059d6a5b19804056049e9a53066990402941003012076810224423964832d204081f857a5b69104078f01a856a1004066609584a3c10219a295518e040a4a7073200409121e400c04080d4892c1027a410ca0403d52240403873e50406161c100c1a70404050409e9040001002040040 else 0x410010010010010010010010010010010162c07846248981489013d4a85a579c50405e24279953ca9129da2cf55faa00ca0408e7448a1b68519a357a63a2484ca9c0401c884c91d8c255d0433a12113e46810158139d9a9639e28454c8187d64c80405cf6c525550568c02554a4a4a070404084647473221d649c196a97716040227a1ea562585a08d94dc9c21810117a26458091586d1359aa83de0405c45cb845212aa864b4605890407e57801df4d03283633c795004065712a8085c384b9d7a9610102244155a84b98e4d43020d40404a93a664d8415e33129e20402047ca0db49c5518a9a030408877e65d35015a445e3410285199935e71643625d804038299a8e46e211d9920409e95805e12686d29ce0407148c84da11b25f84100f75a0d602764394c0404639da56142821f0401d905d20982769b04074d2e65df96654101c3844e93846a00408d35c974512a0404894df65194b0402e680f7806410081142c94e904051a191a9d04058b0db5640400e940b3c101e3c60a704058a3570402db1a60409849410178530406d10406e3040a41002040040) else (if i<24 then 0x1551349140f38d30b28920718510308100001b7488d83630271069a892389e26404084b1e284c2cd8df6dd9420571dd4910400d74c37a07db68a32279d7e78df8560403aa9a2aa9a136dd95a2923a979a1410204120a2368a9514468a9679964820403469a2a9f7a689730b8514cf5c20406e34db696614a873e584c9c41850402903e555d7e77070d96088e2a8100b6e34c36494595402284c810c0407e91a68aa99164e58b292a2a0401d961a6615926a2349926a2404010020a82816089e9916491410000161881c36618e290f3a40402580cb34274d2696585160409e95103d71dd7243ce34c04080840f5df7a68977e13010239e900842658b9a24910402903c47de38d3cb99604070e5920988155c70ea0402c021e38d26481c44102244da05049a6555104054020a3015df3ea0402db8c09e65955d6040a9321e9a89e644101784c51099134c0401567930cb28c04020468f39001604058921e9a890101b8cea5e2450406db2e68a40401d96e38aa04034608430101022302a04071e685040056482040057081020405040096040891040941002040040 else (if i<25 then 0x410010010010010010010010010010010178690604c42252c28ce98d0a60585910405df2d85e3a989106de5247408d50a7040a147e40440e39176a8458a9a8d86c30402170e324f21615b9616487176e660101e3d21583190c139524e0564157a60403037ea3c0aa00138a90087875e504048911e90458b2530d171a35e14c04058c36a8882d56677905d22834c10264e3a0a32a68901d36976129404022a66876778149631f6225170403dd8e06803d82299dca5358b0406d391211ea0a358390a8c8c101e3d111641b74c79f2669db04009c6800d216874e06515e0400000a2a0e4e19d72c51280400c865326494b58351174101f94c25aaa88c794534e04085f9491052840584e00406e325484478214a56904061a9226947c160d24100e1d00dda1800b424040a1b00370d66a8840408e758c0423c930d0401472cd0d94937c10015884871625d00401138cba585c504068d6cc4e86cf0408cc4dfa664810000290c754a040a434087e204050a7c53160402076c96410117a34da04025c4e104058b0080400951c100409504012a040306040741002040040 else 0x1551349140f38d30b28920718510308100002758971f28f8c4996a1e81a8536cc0401635689da50aa1a70b0a272176225004018316174c2cd31f39316a8158634a404094ba2a4da51909d52a98f05d20a3c10137ce84898ea466531a22a505da650405239a87607d662a0a71006cd08704050a98f59839060f1092d398f16a04058f3933e34897e414a1207162c10040a24e60d62df0059686c68da0403c35da7137e436368199d8910400001e1a1152054c516a5920a040a15a5f90d117188a876c380100c18e8577a0a111c6866958040a4021c2ce85d7e22841a704060c5167468a70e359d7160408856605cc2df84870ba410137d511835518971e6990404cc4d61c68a960a98e04076434f8a741309e8120406cf18e2914e661a14101e3db0d764e8224c504039f503927683a920407e53851c66603ce0406684db4829e66410198a77a0a0212904015e4e536181604020424c1a12670408e88953266010142920d97a004035a0a96ca04035c32069104075212568100001c44b04071996a0404892c70409a0941025a0f0405a4040810040341002040040))) else (if i<28 then (if i<27 then 0x41001001001001001001001001001001000002a492d32c05456d73cb9a7a0d61604025e0c10207e36283497c92954c802a0409938e59e38924d545c30b1dd09d6610401579d70420ce92029242659431c44102a5514db9a4a081854125185d9a40040927114a4615b00802a7e174d882040993467a0d26411910f7ea05649104029558b25e6849c7897594493a0100d7062069a84e964e9013047c9040413a614665a12c366188c06804058b3103e47015c23689aa9960406c05593a438c2180e338c701010228aa694aa9545258b3170405e925e69251208a30d76104058b01b70621352a2892090404de20774825e0e641424102a55156a51f7555e7a6a040443127966a2701038c0405e12db6643c70c554504066641b658a262e60c1025a0d3e52a0a0d3ea040a856966a25c1aa804050a80b9a796482104028d16540c34e0c101c3836084c88e40404d70492e1824040a147e79aa04c0400a48d808658102245c79685104070f34b6d70401831dc6c504029b2cf90100765b1850407e145c04070ea4004058d08102851c04064c040183040601002040040 else 0x1551349140f38d30b28920718510308100002a91e9410073953ce20f3953c92020408d12d244b4994cd30602a18d31334704050a2430a79a59009419822483ce2020402019a506608940f2481ce2020401c10162c530600718531334738d1c12070404dc8e28689e181a8689e695f7a5040a143953ce5544cd31349161f9820405cb29141744b29161f9a07e694101f9647a5900a863544da5133470404dc8eaa63a8634c1801c120204070e2029c329140a2483ce20704074e55c8ea90096479d9009410285136a16da6609e6941025040a29a04a4530b29161f7a504078f38d1ce20f2480a7982040146347040a8616a1809410096a16e28606a1a279a50405a47a57de6123060070406e3aa914c4da50e34704075230b2840ca1030810040894175953ce2020405a48dd90094100704070e54f38d50e207040a830819a504094100766069961f7a50403a07d98279820408105de9640250405cb48c1809410239e681f9a50406cd5133470408669412020405070481c101f95f7a504051f9820408e79a50401801c101a3470402820403870400c1002040040) else (if i<29 then 0x410010010010010010010010010010010244a87c31a731f4d82aa42404700d46a0403aa30922478a9880225126056824da04058b0d5022869a829111294943d73a80403282921aa15da5e05c19215e0e638101428111e0aa28e2c5526a4942274804054e12795b68c11ea22789a5c6870402db2553866a29892e36df896aa404050825c1a572a3e70543a74575410239e53091482966c316629a35b04038031678119e4a2503257aa1040306a883c33482a70081501cf040689a149c85932827db9e418100c18215981852024a568a4d0403587101d15291a7a85a1404005649a4c7646a8141759c04041c41724b3008c9a06881018320a5d6df357692a29040804a0782120f6254d0040a6a7964c031635f5ca0404daa0159d5527e75c10219a1905a2a6518d604046aa1f2c17519a304025a9988217a571d040319a655cc4931010264e625156814b04092aa176a69510404df3029c72990406912e72938010183108877e704094815a9de040285404a4c0406caa1448101429c7980407977090404084260406d294100a15f0400c5040993040101002040040 else (if i<30 then 0x1551349140f38d30b289207185103081000020a1834f441a133d766130b2a04050401da1659144db2e131440c2e66cb34c04078f95a3d7581020a180c22867073d1040aa54268a18103144121c364e4265810219838e554a4828a14469830a2342040a54581a2aa654125130e301648204035c44d322a95141a180de4cf5d604004e36875985d7cf955509a6890101224595a2aa9a23689265980ea0405df6dd20468a1881061417240409689c40ea0574cfa952926850401e48286144053637cf2c0581027a593965406d77de9965450408c789e9a8752a2a7de25104030684c2c79d759208102a0405450409e389e24b1cfa810117a60ea9962cd09834c0409607e15952894677110403060983689260e33a40403de68aaa95097ca30102199118261458184c0403d54598634cf1240404891415d62ca4910403e8a9a59e75c3010102237ca95502a0409c91479e38aa0404088e590185104036799649a141027a59390016040168752a050407e50a9a24040850983a810122699640407909960406623420407120810285160408d104060c040181002040040 else 0x410010010010010010010010010010010264c33cc99da0f70d49401d6526056a40407ca8881ca45f88f4df91c5434e544b04096806249e75968954359d3d79a20d7040590a2418c15e4533834c66630c764101e3db29e6c1a94941a5f38c1a72e604088e1490638a70147643ea0543250408e71a4a8381c181262990a8ca450407441579c95506c994c4dd0a6781027a615e84c22a864022a9c769504009931544ca168c321c5508830402042a98c539d96a51085f0270409c035b0a06c13515817c574101580b95745501e4113e189f0401db1527a75a68992011530402db1822152e4a87129a2104024d69466188421f0608c100b6cd04e19b943761452040263a4745220284e62904086620c74ba474c93600409cf29f12909302770101178270f4db108a510403a98424072979cd04066255a597a220c404022105771e5d86c10204227590d544a04019125d32aa4c0401d91e914375a040a681070a13810204256e65100404d7a0d9460403dd6e812a0408ea4a060101428020f04019e3e804035c6080408601c10000140401d6040662040281002040040)))) else (if i<36 then (if i<33 then (if i<32 then 0x1551349140f38d30b28920718510308100000868c46480188b95004491e95c7910402583d44c5a827d62dd3278422961ce0406625ca4a48d85dc0cf1800de1e73aa0402942c086888390fa650a368d26928101d90b4017a339054f05f90f5897650402486d001348185295f86950b9870409686d160d4051e145d49464f48c0400d85e30212227aa4df64c50ea410076499c10c88d908ea510ea8500406c598e0dd19220478f2631160404083e1a1e19a2a499b80b75204021428d64fa4354a92672160101b8e5a8226902192339a64b04092291a0546615a90e87600409e90209dd41c8d314c2c50407d220fa5960e0df56764101b8e63437a04e6020a270401083e25541ce81728f04076468f5205a94038da0406d718841731122890101429e8d93a968f0a404038da0f4a55cd55a0401d93e979d8a940f04020e28c9912ca9c100204d9dc7aa7d90403e75c83430850407e51994e90e00400e78530942c10219a86d78d80406e70490120405e13029d60406a67604010178541290401d700c04050aa8704081994100764a0408aa04070e040481002040040 else 0x410010010010010010010010010010010081006d33e53d78a464978e41149020c04000b24d3144e30299d731761051c18504086692070c2cd38a95d7de3830437890401850c541148aa9a9505092cf922a8100409d6449c040830b0ea98b28610004074e9220985cc2a028944da2a28204070e4872068636e66d344915002a04030a2d35e249d1ea04920c4117010096a58650a979355d4a880a3170406479d14de8188cd09866405c0404df80510f9225cc10629a28c04086515575276144f10c0450c100c18e2a5922a9f3d0828a6104050904c9d13514e9966909040560a2a00b1ea02061759704050c5d62c004c29fa8f5c102448249da2090e2881050404e390e4933ce79c82404005685f8db4255513d1040a4a54d450392412a0102244f2c0a5e2470c504078b58658125461c0409687525156582090403dc18e0de7e0a01027a464532d35560404e00164871960409932e180506404005759ea4e3010239df6c5a2a0401001081a10400d79c719104072498b58101785d491040a092c30401021000403e50810056030407a4040968040881002040040) else (if i<34 then 0x1551349140f38d30b2892071851030810000025696ce58d7ce44d4837a57d52960406911e48cc4c460ea5152a1a8aa19a00400561925279965476911cea9511f1cc04066878e81a858aa6a4621a41c9142c101021b3529985099825a2510296147040a6768a81349514aa049268980e50400d78ca11f4008233858151d92910404c40e59ce86406348941c7a54010000168942664634897d298392704029c0e14540e53145dc8e6745040a143a16c280f96874daa63a904075c0df5a801d1608d8a9c48100a1655c809d4a455440719a0409e15a84038224858a964a04060c05c5a824095091e76404038048c3e590b9804a538101832842234238178e40f04011334030b5d191a9980407642e660f8549c88d90400904c82847d11e2a8101e3e96c274836826a04061d21b32a4e59d9040056a006da3066580400e40619209e63c100158d4008171ce0404150058892240400d738120484a04085e94e4646810198978c08920400017a05a904015852608504012a8119c102449e2500408c06910404088e50403501c100c18b04078c0405600405c1002040040 else (if i<35 then 0x41001001001001001001001001001001029aa91698dd7987987de5d14163c82420404c90881ce20e54e3d675e92a0257a504050a2d24585d65d161e95f65879d90004094f20734631230b103129169a8094100d7237647639250257a57e09c324804052375e7d961f8270a79a59000470408e781a4d438d38718c34e20e2020401c3129a8530518c18095e7e5981017862a440e89e16d550e1c83c804029e61e75641671d9001aa90004038702400631245865879f9a50405209819a065f9a70c29c29810035d640a45244b1461c10a604009761e94096695f65f8260407648e26e1a039e67e694004048c49981f8269e099f98102448c14b30d18c1871870402829819660890a67e50408e708324f24f59d7a50401809259820c908100100f76375761779f982040a1761f95f9810880403dd5de75e9001c80407924d265879f98102a54f2072020470402010890e89c20401d97d94d438704031b55c54e1c101d9250422070400c11c804804040824f2420402977a494100e1ce347040a809400409689e60401c0941002048040a02040408040041002040040 else 0x1551349140f38d30b2892071851030810000162c774da2498316554a49141852a04080842696181545985661a6550275d60403873e540510c2e15926993906205450407c53555d65514c82a541268582890101581501b5c289e24811a16590f5c20407234db74d30e5868607079c41820408e74944db4185166147180c596404099140c8a465b2c73cb2a02ca30101830e90f2e18e50a901b5c73d104050b3681473cb368a9a65b5cc04010206182249a71e6a23428aa0406e7a5e69c789a4620419c9010264cf95a66175f5132040ea0409974d52a54260de2484050400009c40c56d7598513491040aa08a18e59260de81544101179320a30878e9015d60402d960879d2079c468504070e4180ea05c46710c04015048e9230167a65810020497e1a406e339604040622874d24b84c04035c7a0a2749118504050ea659dc6da58101830829238a4910407935456dd7110409933eaa5e2450400851000a2a8101179a1607240405c15c22aa040a1424b28c04095268f44101580b34c040960a2404078f5c20405c60810122640402c5040056040001002040040))) else (if i<39 then (if i<37 then 0x4100100100100100100100100100100101f95a7e981242a3a02101223463096450403de6e48d98028e028f8a67c542a79804045e21c456540063a0e4582c780b41c0400a27ca65f6296a23d170d42794fa410158257281d02188681db48a1181a60404868cd443095a8b660405350525040891a197c99d288f2dc19635c3d60405586484e29d44a32a401789b7c100c18a7a75ce2a63678d57dd80d040a8994878b7434908c4a151090401587994e215e6824a81a90d904014d72960986a11905c3564c10035c7a5c5806cca808d24dd0401a321772a8415c902439b0402db2e19cb7c52c744b2830409d89e1245195a9e0a8781025a1b5a5a4e948a9424a04010f5633d091e65608b04078f7884624e198f9270404571147d90cc25f841005606a190ea2e024c0403d051999839da060409e968261989c86204042aa180080428c101e3e958144058f0403e6a8b09e76a04078f8126512120406c32806134010239cc81e11a0401e91d23d40409e984532404048c3dc80101988b1ce04055f1970409684c80402981c101b8c4040a11040a95040a41002040040 else (if i<38 then 0x1551349140f38d30b28920718510308100001b35f5697a198e0439460a70df2a4040a4f02180704d7d03297247a14542d20400d74c274f38a26a71f40a59e1827d6040a4ca24a45a821c99dc31109c44d40100764b063280098388689a812222a50405cf8df9d03c2a602436492e710704050a9291413497d269d64496a2c50407c51078a764c0445da50379880102449a26a54b4d80032df1a65ca04061b8091632ce4c899d5ca36a04025a85369f21b8d60687a048e04058939a76254ba245c21e86410219911d36960464914d656704035a14a9d01a17469e17690403067187e44d676531348c04005159d4185dc60f50660100c1921094675aa81c30b0408a81181c682764a91a04018320496809622278f04041215b2d238481c44100205428f2d328681104062301da5292964f04070e4c60818a96da04060080ba409642c10035da3497e27980409873c69c100c04070e4657e15e904035a52664b9c101580b95a75904065a40070e04058b35232a0400c584228100811e9a004051a0850402db5c70409e2941007650040956040912040941002040040 else 0x4100100100100100100100100100100101d9015d575975f12452a0d938f41b65104078d6103d14259c74a8628a677e196404058b59e99140518e9225d605c9dc1c30404043c451559411aaa678e0e6a8a301029a957595cf9226995df9d14188c0040a299455514002c72ca314a9f102040306a596a54050d30c130a4a234c0400d865b4e339e8a055758e1875c10076691a90088d320a9617e36280405027615a66d9a427596aa0570403dd7881d76e65861247067110406273218d38db191043796841027a4021e768a9a1466dd79c0408d756541471424534e6430400810e390944f400a689e80405dd08170c35da01466a0100764466938c10841b8e4040a1559a4936da10f1ea04045e0ce1847e33968560403855532ca54d60d2410198822a51607271240405096446555e77d70404df3ea7e06170830404a4a2a68518724101020a68f34f105040418a2405c6c50400565103e406a04084b28c70644101e3cd5595cc04038b0e619c04068d8871960400162e01410137e75d60400838e10401838c004058008101f961040aaa040489040741002040040)) else (if i<40 then 0x1551349140f38d30b2892071851030810000277624e540395701b78d3d641c90c0404ea2e79801e198726a4c83c2a5c7d90404892de6903d14018958685cca408640402a4147a63a9d504603aa109500280100560ea821e34db31360070c1992c70404dc0c594c2df8642d26961921e504035c1268224536c49176614898ea0404e3895448a52a1b3401da59d48101d91905d9562c27d21d97895690403101d96c48542e128d5286d104035c58c1a83c184a494160598040307a582c2587a2a4db4833c10239c480f24b4ca9234c614a04035d95c4a45514e559d7ce0405e1a4095c1227115903d60407c8aa43420639687d568101d9132408284224d54500409216c25549e15e32e704070e1478d635f568a8b0409c76e37d96cc61a1410204027955cc3d19050408cb0214229de68b0408101db75c347a27040a8e90154530b40101a3405167914da04075d4951a89d604035c3e1a1824e04091369f22928102851c11a34f04002969689804078faa1a1104088e689a410060d62d204079a32a0408e7a650401d41c100f7600408e40401d9040341002040040 else (if i<41 then 0x4100100100100100100100100100100100765b31586678712530856861e5e821604061085550b15d5252a6362a144a620f04068d74f44205c76968681a0988920e104099a01b6115c31826e38644e166948101c3aa2e91e6a8aa6305ea832a71880409d770159b681444aa465b5c66c704045e044a0d8106c97cb6e61c45d10403165c0a665c5a1429e62692a50100e1dc38288365c4a64567d719f04016191f3e878a1ea4442a332804068d19571951e25b99628ea9a0408c40590857920d395a75188100206109570186430d46598404059379b3074d1046498a1504008185128791025fa040c90401523d6a1351184300f18101e3e218362318135d7e004069740b65a31388858a0401585656452037d18500405a345c6a11a52e60c100e1d176015b39e42a040454a5a1cc0c0a5d04028521a28ba868a30407943014cf5563410158098927468670408612e928d324040a14005a833d80403aa91b258a4101e3da3046cb04045f4d189304035c81d5c504059d3243810035c97d904098f15c0404899260404d1941025a1b04044c04045e040601002040040 else 0x1551349140f38d30b28920718510308102a5544d24503ce34c2ca2481c61440c2040a544d24503ce34c2ca2481c61440c2040a144d24503ce34c2ca2481c61440c20409d349140f38d30b2892071851030810264d24503ce34c2ca2481c61440c20409524503ce34c2ca2481c61440c20409124503ce34c2ca2481c61440c20408d140f38d30b2892071851030810224503ce34c2ca2481c61440c20408503ce34c2ca2481c61440c20408103ce34c2ca2481c61440c20407cf38d30b28920718510308101e3ce34c2ca2481c61440c204074e34c2ca2481c61440c204070e34c2ca2481c61440c20406cd30b28920718510308101a34c2ca2481c61440c204064c2ca2481c61440c204060c2ca2481c61440c20405cb2892071851030810162ca2481c61440c204054a2481c61440c204050a2481c61440c20404c92071851030810122481c61440c20404481c61440c20404081c61440c20403c718510308100e1c61440c20403461440c20403061440c20402c510308100a1440c20402440c20402040c20401c30810060c20401420401020400c1002040040)))))) else 0
  | _ => 0
def digitTableLookup (q e n k : Nat) : Nat :=
  let v := n*n/4+2*n
  let h := (n+1)/2
  let a := digitTableBlock q (e-1)
  let g (j : Nat) := (a / 2^(6*(v+j))) % 64
  if k=0 then 0 else if n+1≤k then g (h+1)
  else if k≤h then g k else (g (h+1)+q-g (n+1-k))%q
end Astra2.GPUnit

namespace Astra2.GPUnit

open Finset
open scoped BigOperators

def digitRaw (q e n j : ℕ) : ℕ :=
  ((digitTableBlock q (e-1)) / 2^(6*(n*n/4+2*n+j)))%64

theorem digitPrefixNat_mod_half (q e n k : ℕ) :
    digitPrefixNat q e n k % q=digitPrefixNat q e n k := by
  cases k <;> simp [digitPrefixNat,Nat.mod_mod]

theorem digitPrefixNat_extend_half (q e n k : ℕ) (he : 0<e) (hk : n+1≤k) :
    digitPrefixNat q e n k=digitPrefixNat q e n (n+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=n
    · simp [h]
    · have hlt : n<k := by omega
      have hD : digitNat q e n k=0 := by
        unfold digitNat
        rw [←Nat.choose_eq_fast_choose,Nat.choose_eq_zero_of_lt hlt]
        simp [zero_pow he.ne']
      rw [digitPrefixNat,hD,add_zero,digitPrefixNat_mod_half,ih (by omega)]

theorem digitPrefixNat_lt_half (q p n k : ℕ) (hq : 0<q) :
    digitPrefixNat q p n k<q := by
  cases k
  · exact hq
  · exact Nat.mod_lt _ hq

theorem digitPrefixNat_zmod_half (q p n k : ℕ) :
    (digitPrefixNat q p n k : ZMod q)=∑ i ∈ range k, (n.choose i : ZMod q)^p := by
  rw [←digitPrefixLinear_correct]
  exact digitPrefixLinear_zmod _ _ _

theorem full_digit_symm_zmod (q p n k : ℕ) (hk : k≤n+1) :
    (digitPrefixNat q p n (n+1):ZMod q)=
      (digitPrefixNat q p n k:ZMod q)+(digitPrefixNat q p n (n+1-k):ZMod q) := by
  simp only [digitPrefixNat_zmod_half]
  let F (i : ℕ) : ZMod q := (n.choose i : ZMod q)^p
  change (∑ i ∈ range (n+1),F i)=(∑ i ∈ range k,F i)+∑ i ∈ range (n+1-k),F i
  have he : n+1=k+(n+1-k) := by omega
  conv_lhs => rw [he,sum_range_add]
  congr 1
  calc
    _ = ∑ i ∈ range (n+1-k), F (k+(n+1-k-1-i)) := by
      simpa only [Nat.add_comm] using (sum_range_reflect (fun i => F (k+i)) (n+1-k)).symm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [show k+(n+1-k-1-i)=n-i by omega]
      dsimp [F]
      rw [Nat.choose_symm (by omega)]

theorem digitPrefixNat_from_symm (q p n k : ℕ) (hq : 0<q) (hk : k≤n+1) :
    digitPrefixNat q p n k=
      (digitPrefixNat q p n (n+1)+q-digitPrefixNat q p n (n+1-k))%q := by
  let a := digitPrefixNat q p n k
  let b := digitPrefixNat q p n (n+1-k)
  let d := digitPrefixNat q p n (n+1)
  have ha : a<q := digitPrefixNat_lt_half _ _ _ _ hq
  have hb : b<q := digitPrefixNat_lt_half _ _ _ _ hq
  have H := full_digit_symm_zmod q p n k hk
  change (d:ZMod q)=(a:ZMod q)+(b:ZMod q) at H
  have hsub : b≤d+q := by omega
  have Hcast : (a:ZMod q)=((d+q-b:ℕ):ZMod q) := by
    rw [Nat.cast_sub hsub,Nat.cast_add,H]
    simp
  have Hmod := (ZMod.natCast_eq_natCast_iff' _ _ q).mp Hcast
  simpa only [Nat.mod_eq_of_lt ha] using Hmod

theorem digitPrefixNat_midpoint (q p n : ℕ) (hq : 0<q) :
    let h := (n+1)/2
    digitPrefixNat q p n (n+1) =
      (2*digitPrefixNat q p n h+(if (n+1)%2=0 then 0 else digitNat q p n h))%q := by
  let h := (n+1)/2
  have hh : h≤n+1 := by dsimp [h];omega
  have H := full_digit_symm_zmod q p n h hh
  have hD : digitPrefixNat q p n (n+1)<q := digitPrefixNat_lt_half _ _ _ _ hq
  have HC : (digitPrefixNat q p n (n+1):ZMod q) =
      ((2*digitPrefixNat q p n h+(if (n+1)%2=0 then 0 else digitNat q p n h):ℕ):ZMod q) := by
    by_cases he : (n+1)%2=0
    · have hEq : n+1-h=h := by dsimp [h];omega
      rw [hEq] at H
      rw [if_pos he,Nat.cast_add,Nat.cast_mul]
      simp only [Nat.cast_zero,add_zero]
      rw [H]
      ring
    · have hEq : n+1-h=h+1 := by dsimp [h];omega
      have HS : (digitPrefixNat q p n (h+1):ZMod q)=(digitPrefixNat q p n h:ZMod q)+(digitNat q p n h:ZMod q) := by
        rw [digitPrefixNat,ZMod.natCast_mod,Nat.cast_add]
      rw [hEq,HS] at H
      rw [if_neg he,Nat.cast_add,Nat.cast_mul,H]
      ring
  have Hmod := (ZMod.natCast_eq_natCast_iff' _ _ q).mp HC
  simpa only [Nat.mod_eq_of_lt hD] using Hmod

def digitTableRowOK (q e n : ℕ) : Bool :=
  let h := (n+1)/2
  decide (digitRaw q e n 0=0) &&
  (List.range h).all (fun k => decide (digitRaw q e n (k+1)=
    (digitRaw q e n k+digitNat q e n k)%q)) &&
  decide (digitRaw q e n (h+1)=(2*digitRaw q e n h+
      (if (n+1)%2=0 then 0 else digitNat q e n h))%q)

def digitTableOK (q : ℕ) : Bool :=
  (List.range' 1 (q-1)).all (fun e => (List.range q).all (digitTableRowOK q e))

theorem digitRaw_half_correct (q e n k : ℕ) (H : digitTableRowOK q e n=true)
    (hk : k≤(n+1)/2) :
    digitRaw q e n k=digitPrefixNat q e n k := by
  unfold digitTableRowOK at H
  have H' : decide (digitRaw q e n 0=0)=true ∧
      (List.range ((n+1)/2)).all (fun k => decide (digitRaw q e n (k+1)=
        (digitRaw q e n k+digitNat q e n k)%q))=true := by
    simp only [Bool.and_eq_true] at H
    exact H.1
  induction k with
  | zero => exact of_decide_eq_true H'.1
  | succ k ih =>
    have Hk := of_decide_eq_true (List.all_eq_true.mp H'.2 k (List.mem_range.mpr (by omega)))
    rw [Hk,digitPrefixNat,ih (by omega)]

theorem digitRaw_full_correct (q e n : ℕ) (hq : 0<q) (H : digitTableRowOK q e n=true) :
    digitRaw q e n ((n+1)/2+1)=digitPrefixNat q e n (n+1) := by
  let h := (n+1)/2
  have H' : decide (digitRaw q e n (h+1)=(2*digitRaw q e n h+
      (if (n+1)%2=0 then 0 else digitNat q e n h))%q)=true := by
    unfold digitTableRowOK at H
    simp only [Bool.and_eq_true] at H
    exact H.2
  have Hraw := digitRaw_half_correct q e n h H le_rfl
  rw [of_decide_eq_true H',Hraw]
  exact (digitPrefixNat_midpoint q e n hq).symm

theorem digitTable_correct (q e n k : ℕ) (H : digitTableOK q=true)
    (he : 0<e) (heq : e<q) (hn : n<q) :
    digitTableLookup q e n k=digitPrefixLinear q e n k := by
  have hq : 0<q := by omega
  unfold digitTableOK at H
  have heMem : e∈List.range' 1 (q-1) := List.mem_range'_1.mpr (by omega)
  have heOK := List.all_eq_true.mp H e heMem
  have hnOK := List.all_eq_true.mp heOK n (List.mem_range.mpr hn)
  let h := (n+1)/2
  rw [digitPrefixLinear_correct]
  change (if k=0 then 0 else if n+1≤k then digitRaw q e n (h+1)
      else if k≤h then digitRaw q e n k else
      (digitRaw q e n (h+1)+q-digitRaw q e n (n+1-k))%q)=_
  split_ifs with h0 hfull hc
  · subst k
    rfl
  · rw [digitRaw_full_correct q e n hq hnOK]
    exact (digitPrefixNat_extend_half q e n k he hfull).symm
  · exact digitRaw_half_correct q e n k hnOK hc
  · have hOther : n+1-k≤h := by dsimp [h] at *;omega
    rw [digitRaw_full_correct q e n hq hnOK,digitRaw_half_correct q e n (n+1-k) hnOK hOther]
    exact (digitPrefixNat_from_symm q e n k hq (by omega)).symm

end Astra2.GPUnit

namespace Astra2.GPUnit


def digitAccess (q p n k : ℕ) : ℕ :=
  if digitTablePrimes.contains q && decide (0<p ∧ p<q ∧ n<q)
  then digitTableLookup q p n k
  else digitPrefixLinear q p n k

theorem digitAccess_correct (hcert : ∀ q∈digitTablePrimes,digitTableOK q=true)
    (q p n k : ℕ) : digitAccess q p n k=digitPrefixLinear q p n k := by
  unfold digitAccess
  split_ifs with h
  · have H : digitTablePrimes.contains q=true ∧ decide (0<p ∧ p<q ∧ n<q)=true := by
      simpa [Bool.and_eq_true] using h
    obtain ⟨hp0,hpq,hn⟩ := of_decide_eq_true H.2
    exact digitTable_correct q p n k (hcert q (List.contains_iff_mem.mp H.1)) hp0 hpq hn
  · rfl

def prefixAccess (q p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f+1, n, k =>
    if n < q ∧ k < q then digitAccess q p n k
    else (prefixAccess q p f (n/q) (k/q) * digitAccess q p (n%q) q +
      entryNat q p f (n/q) (k/q) * digitAccess q p (n%q) (k%q))%q

theorem prefixAccess_correct (hcert : ∀ q∈digitTablePrimes,digitTableOK q=true)
    (q p f n k : ℕ) : prefixAccess q p f n k=prefixLinear q p f n k := by
  induction f generalizing n k with
  | zero => rfl
  | succ f ih =>
    rw [prefixAccess,prefixLinear]
    split_ifs
    · exact digitAccess_correct hcert _ _ _ _
    · rw [ih,digitAccess_correct hcert,digitAccess_correct hcert]

def massAccess (q p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, n =>
    if n<q then digitAccess q p n (n+1)
    else (massAccess q p f (n/q)*digitAccess q p (n%q) (n%q+1))%q

theorem massAccess_correct (hcert : ∀ q∈digitTablePrimes,digitTableOK q=true)
    (q p f n : ℕ) : massAccess q p f n=massLinear q p f n := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    rw [massAccess,massLinear]
    split_ifs
    · exact digitAccess_correct hcert _ _ _ _
    · rw [ih,digitAccess_correct hcert]

def criticalCheckAccess (q f e r : ℕ) : Bool :=
  let nr := prefixAccess q e f (3*r+1) (r+1)
  let plus := entryNat q e f (3*r+1) (r+1)
  let dr := massAccess q e f r
  let ds := massAccess q e f (r+1)
  decide ((nr*ds)%q ≠ ((nr+plus)*dr)%q)

def pairCheckAccess (q f e m r s : ℕ) : Bool :=
  let nr := prefixAccess q e f m (r+1)
  let ns := prefixAccess q e f m (s+1)
  let dr := massAccess q e f r
  let ds := massAccess q e f s
  decide ((nr*ds)%q ≠ (ns*dr)%q)

theorem criticalCheckAccess_correct (hcert : ∀ q∈digitTablePrimes,digitTableOK q=true)
    (q f e r : ℕ) : criticalCheckAccess q f e r=criticalCheckMass q f e r := by
  unfold criticalCheckAccess criticalCheckMass
  simp only [prefixAccess_correct hcert,massAccess_correct hcert]

theorem pairCheckAccess_correct (hcert : ∀ q∈digitTablePrimes,digitTableOK q=true)
    (q f e m r s : ℕ) : pairCheckAccess q f e m r s=pairCheckMass q f e m r s := by
  unfold pairCheckAccess pairCheckMass
  simp only [prefixAccess_correct hcert,massAccess_correct hcert]

end Astra2.GPUnit

namespace Astra2.GPUnit


theorem digitPrefixNat_lt (q p n k : ℕ) (hq : 0<q) :
    digitPrefixNat q p n k<q := by
  cases k
  · exact hq
  · exact Nat.mod_lt _ hq

theorem digitNat_lt (q p n k : ℕ) (hq : 0<q) : digitNat q p n k<q := by
  exact Nat.mod_lt _ hq

def digitEntryAccess (q p n k : ℕ) : ℕ :=
  if digitTablePrimes.contains q && decide (0<p ∧ p<q ∧ n<q)
  then (digitAccess q p n (k+1)+q-digitAccess q p n k)%q
  else digitNat q p n k

theorem digitEntryAccess_correct (hcert : ∀ q∈digitTablePrimes,digitTableOK q=true)
    (q p n k : ℕ) : digitEntryAccess q p n k=digitNat q p n k := by
  unfold digitEntryAccess
  split_ifs with h
  · have H : digitTablePrimes.contains q=true ∧ decide (0<p ∧ p<q ∧ n<q)=true := by
      simpa [Bool.and_eq_true] using h
    obtain ⟨hp0,hpq,hn⟩ := of_decide_eq_true H.2
    have hq : 0<q := by omega
    rw [digitAccess_correct hcert,digitAccess_correct hcert,digitPrefixLinear_correct,digitPrefixLinear_correct]
    let a := digitPrefixNat q p n k
    let b := digitNat q p n k
    have ha : a<q := digitPrefixNat_lt q p n k hq
    have hb : b<q := digitNat_lt q p n k hq
    have ha' : a≤(a+b)%q+q := by omega
    rw [digitPrefixNat]
    change (((a+b)%q+q-a)%q)=b
    have Hcast : ((((a+b)%q+q-a:ℕ):ZMod q))=(b:ZMod q) := by
      rw [Nat.cast_sub ha']
      simp [ZMod.natCast_mod]
    have Hmod := (ZMod.natCast_eq_natCast_iff' _ _ q).mp Hcast
    simpa [Nat.mod_eq_of_lt hb] using Hmod
  · rfl

/-- Prefix and cutoff entry computed in one Lucas descent. -/
def prefixEntryAccess (q p : ℕ) : ℕ → ℕ → ℕ → ℕ×ℕ
  | 0, _, _ => (0,1)
  | f+1, n, k =>
    if n<q ∧ k<q then (digitAccess q p n k,digitEntryAccess q p n k)
    else
      let z := prefixEntryAccess q p f (n/q) (k/q)
      ((z.1*digitAccess q p (n%q) q+z.2*digitAccess q p (n%q) (k%q))%q,
       (z.2*digitEntryAccess q p (n%q) (k%q))%q)

theorem prefixEntryAccess_correct (hcert : ∀ q∈digitTablePrimes,digitTableOK q=true)
    (q p f n k : ℕ) :
    (prefixEntryAccess q p f n k).1=prefixAccess q p f n k ∧
    (prefixEntryAccess q p f n k).2=entryNat q p f n k := by
  induction f generalizing n k with
  | zero => exact ⟨rfl,rfl⟩
  | succ f ih =>
    rw [prefixEntryAccess,prefixAccess,entryNat]
    split_ifs with h
    · exact ⟨rfl,digitEntryAccess_correct hcert _ _ _ _⟩
    · have H := ih (n/q) (k/q)
      dsimp only
      rw [H.1,H.2,digitEntryAccess_correct hcert]
      exact ⟨rfl,by rw [mul_comm]⟩

-- Use a simpler recursive pair with the boundary handled at every digit.
def massPairCombined (q p : ℕ) : ℕ → ℕ → ℕ×ℕ
  | 0, _ => (1,1)
  | f+1, n =>
    if n<q ∨ q≤1 then (massAccess q p (f+1) n,massAccess q p (f+1) (n+1))
    else if n/q=(n+1)/q then
      let z := massAccess q p f (n/q)
      ((z*digitAccess q p (n%q) (n%q+1))%q,
       (z*digitAccess q p ((n+1)%q) ((n+1)%q+1))%q)
    else
      let z := massPairCombined q p f (n/q)
      ((z.1*digitAccess q p (n%q) (n%q+1))%q,
       (z.2*digitAccess q p ((n+1)%q) ((n+1)%q+1))%q)

theorem massPairCombined_correct (q p f n : ℕ) :
    (massPairCombined q p f n).1=massAccess q p f n ∧
    (massPairCombined q p f n).2=massAccess q p f (n+1) := by
  induction f generalizing n with
  | zero => exact ⟨rfl,rfl⟩
  | succ f ih =>
    rw [massPairCombined]
    split_ifs with h hEq
    · exact ⟨rfl,rfl⟩
    · have hn : ¬n<q := by omega
      have hn1 : ¬n+1<q := by omega
      rw [massAccess,massAccess,if_neg hn,if_neg hn1]
      dsimp only
      rw [hEq]
      exact ⟨rfl,rfl⟩
    · have hn : ¬n<q := by omega
      have hn1 : ¬n+1<q := by omega
      have hq : 0<q := by omega
      have hdiff : (n+1)/q=n/q+1 := by
        have h1 := Nat.mod_add_div n q
        have h2 := Nat.mod_add_div (n+1) q
        have h3 := Nat.mod_lt n hq
        have h4 := Nat.mod_lt (n+1) hq
        by_contra he
        have Hmono : n/q≤(n+1)/q := Nat.div_le_div_right (by omega)
        have Hup : (n+1)/q<n/q+2 := (Nat.div_lt_iff_lt_mul hq).mpr (by
          rw [Nat.add_mul]
          have h1 := Nat.mod_add_div n q
          have h1' : n%q+(n/q)*q=n := by simpa [Nat.mul_comm] using h1
          have h3 := Nat.mod_lt n hq
          omega)
        omega
      rw [massAccess,massAccess,if_neg hn,if_neg hn1]
      have H := ih (n/q)
      dsimp only
      rw [H.1,H.2,←hdiff]
      exact ⟨rfl,rfl⟩

def criticalCheckCombined (q f e r : ℕ) : Bool :=
  let z := prefixEntryAccess q e f (3*r+1) (r+1)
  let d := massPairCombined q e f r
  decide ((z.1*d.2)%q ≠ ((z.1+z.2)*d.1)%q)

theorem criticalCheckCombined_correct (hcert : ∀ q∈digitTablePrimes,digitTableOK q=true)
    (q f e r : ℕ) : criticalCheckCombined q f e r=criticalCheckAccess q f e r := by
  unfold criticalCheckCombined criticalCheckAccess
  dsimp only
  rw [(prefixEntryAccess_correct hcert q e f (3*r+1) (r+1)).1,
    (prefixEntryAccess_correct hcert q e f (3*r+1) (r+1)).2,
    (massPairCombined_correct q e f r).1,(massPairCombined_correct q e f r).2]

end Astra2.GPUnit

namespace Astra2.GPUnit
open Finset
open scoped BigOperators
theorem physicalMass_equal_retains
    (hcert : ∀ q∈digitTablePrimes,digitTableOK q=true)
    (m r s p q : ℕ) (hm : m≤134550) (hr : r ≤ m) (hs : s ≤ m)
    (hp : 0<p) (hq : q∈auditPrimes)
    (heq : unitRatio m p r=unitRatio m p s) :
    pairCheckAccess q 18 (powerRepresentative q p) m r s=false := by
  have he := (div_eq_div_iff (prefixMass_pos r p r).ne' (prefixMass_pos s p s).ne').mp heq
  unfold prefixMass massWeight at he
  have he' :
    (∑ i ∈ range (r+1), (m.choose i)^p)*(∑ i ∈ range (s+1), (s.choose i)^p) =
    (∑ i ∈ range (s+1), (m.choose i)^p)*(∑ i ∈ range (r+1), (r.choose i)^p) := by
    exact_mod_cast he
  have hprime := auditPrimes_prime q hq
  letI : Fact q.Prime := ⟨hprime⟩
  have hlarge : 134551<q^18 :=
    lt_of_lt_of_le (by norm_num : 134551<2^18) (Nat.pow_le_pow_left hprime.two_le _)
  rw [pairCheckAccess_correct hcert]
  exact mass_linear_retains 18 p m r s hp (by omega) (by omega) (by omega) he'

theorem criticalMass_equal_retains
    (hcert : ∀ q∈digitTablePrimes,digitTableOK q=true)
    (r p q : ℕ) (hr : r≤44848) (hp : 0<p) (hq : q∈auditPrimes)
    (heq : unitRatio (3*r+1) p r=unitRatio (3*r+1) p (r+1)) :
    criticalCheckCombined q 18 (powerRepresentative q p) r=false := by
  have he := (div_eq_div_iff (prefixMass_pos r p r).ne' (prefixMass_pos (r+1) p (r+1)).ne').mp heq
  unfold prefixMass massWeight at he
  have he' :
    (∑ i ∈ range (r+1), ((3*r+1).choose i)^p)*(∑ i ∈ range (r+2), ((r+1).choose i)^p) =
    (∑ i ∈ range (r+2), ((3*r+1).choose i)^p)*(∑ i ∈ range (r+1), (r.choose i)^p) := by
    exact_mod_cast he
  have hprime := auditPrimes_prime q hq
  letI : Fact q.Prime := ⟨hprime⟩
  have hlarge : 134551<q^18 :=
    lt_of_lt_of_le (by norm_num : 134551<2^18) (Nat.pow_le_pow_left hprime.two_le _)
  rw [criticalCheckCombined_correct hcert,criticalCheckAccess_correct hcert]
  exact critical_mass_retains 18 p r hp (by omega) (by omega) he'

end Astra2.GPUnit

namespace Astra2.GPUnit


def splitProgression (q : Nat) (c : Nat×Nat) : List (Nat×Nat) :=
  let d := q-1
  let L := d / Nat.gcd c.2 d
  let count := min L ((300-c.1)/c.2+1)
  (List.range count).map (fun j => (c.1+c.2*j,c.2*L))

def filterProgressions (q : Nat) (cs : List (Nat×Nat)) (test : Nat → Bool) : List (Nat×Nat) :=
  let ds := cs.flatMap (splitProgression q)
  let es := (ds.map (fun c => powerRepresentative q c.1)).eraseDups
  let bad := es.filter fun e => !test e
  ds.filter fun c => bad.contains (powerRepresentative q c.1)

def sieveProgressions (test : Nat → Nat → Bool) : List Nat → List (Nat×Nat) → List (Nat×Nat)
  | [], cs => cs
  | q::qs, cs => if cs.isEmpty then [] else sieveProgressions test qs (filterProgressions q cs (test q))

theorem progression_period_pos (D d : Nat) (hd : 0<d) :
    0<d/Nat.gcd D d := by
  exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right D d))
    (Nat.gcd_pos_of_pos_right D hd)

theorem progression_period_dvd (D d : Nat) : d ∣ D*(d/Nat.gcd D d) := by
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_left D d
  refine ⟨k,?_⟩
  calc
    D*(d/Nat.gcd D d) = (Nat.gcd D d*k)*(d/Nat.gcd D d) := by
      conv_lhs => lhs;rw [hk]
    _ = (d/Nat.gcd D d*Nat.gcd D d)*k := by ring
    _ = d*k := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right D d)]

theorem progression_rep_add (q a b : Nat) (ha : 0<a) (H : q-1 ∣ b) :
    powerRepresentative q (a+b)=powerRepresentative q a := by
  obtain ⟨k,rfl⟩ := H
  unfold powerRepresentative
  have E : a+(q-1)*k-1=(a-1)+(q-1)*k := by omega
  rw [E,Nat.add_mul_mod_self_left]

def progressionWitness (p : Nat) (cs : List (Nat×Nat)) : Prop :=
  ∃ c ∈ cs, 0<c.1 ∧ 0<c.2 ∧ ∃ t, p=c.1+c.2*t

theorem splitProgression_retains (q a D p t : Nat) (hq : 2≤q) (ha : 0<a) (hD : 0<D)
    (hp : p=a+D*t) (hpmax : p≤300) :
    ∃ c ∈ splitProgression q (a,D), 0<c.1 ∧ 0<c.2 ∧
      (∃ u, p=c.1+c.2*u) ∧ powerRepresentative q p=powerRepresentative q c.1 := by
  let d := q-1
  let L := d/Nat.gcd D d
  let j := t%L
  let u := t/L
  have hd : 0<d := by dsimp [d];omega
  have hL : 0<L := progression_period_pos D d hd
  have hdiv : t=j+L*u := by
    dsimp [j,u]
    exact (Nat.mod_add_div t L).symm
  have hj : j<L := Nat.mod_lt t hL
  have hjt : j≤t := Nat.mod_le _ _
  have hBound : D*j≤300-a := by
    have H := Nat.mul_le_mul_left D hjt
    omega
  have hJ : j < (300-a)/D+1 := Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le hD).mpr (by simpa [Nat.mul_comm] using hBound))
  have hEq : p=a+D*j+(D*L)*u := by rw [hp,hdiv];ring
  have hC : (a+D*j,D*L) ∈ splitProgression q (a,D) := by
    unfold splitProgression
    dsimp only [d,L]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (lt_min hj hJ),rfl⟩
  refine ⟨(a+D*j,D*L),hC,by dsimp;omega,by dsimp;exact Nat.mul_pos hD hL,⟨u,hEq⟩,?_⟩
  dsimp only
  rw [hEq]
  exact progression_rep_add q _ _ (by omega)
    (dvd_mul_of_dvd_left (progression_period_dvd D d) u)

theorem filterProgressions_retains (q p : Nat) (cs : List (Nat×Nat)) (test : Nat → Bool)
    (hq : 2≤q) (hpmax : p≤300) (H : progressionWitness p cs)
    (h : test (powerRepresentative q p)=false) :
    progressionWitness p (filterProgressions q cs test) := by
  rcases H with ⟨⟨a,D⟩,hc,ha,hD,t,ht⟩
  obtain ⟨c,hc',ha',hD',hu,hrep⟩ := splitProgression_retains q a D p t hq ha hD ht hpmax
  let ds := cs.flatMap (splitProgression q)
  have hc'' : c∈ds := List.mem_flatMap.mpr ⟨(a,D),hc,hc'⟩
  refine ⟨c,?_,ha',hD',hu⟩
  unfold filterProgressions
  apply List.mem_filter.mpr
  refine ⟨hc'',?_⟩
  apply List.contains_iff_mem.mpr
  apply List.mem_filter.mpr
  refine ⟨List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c,hc'',rfl⟩),?_⟩
  simp [←hrep,h]

theorem sieveProgressions_retains (test : Nat → Nat → Bool) (qs : List Nat)
    (cs : List (Nat×Nat)) (p : Nat) (hpmax : p≤300)
    (H : progressionWitness p cs) (hQ : ∀ q∈qs,2≤q)
    (h : ∀ q∈qs,test q (powerRepresentative q p)=false) :
    progressionWitness p (sieveProgressions test qs cs) := by
  induction qs generalizing cs with
  | nil => exact H
  | cons q qs ih =>
    rw [sieveProgressions]
    split_ifs with h0
    · have he : cs=[] := List.isEmpty_iff.mp h0
      subst cs
      rcases H with ⟨c,hc,_⟩
      simp at hc
    · exact ih (filterProgressions q cs (test q))
        (filterProgressions_retains q p cs (test q) (hQ q (by simp)) hpmax H (h q (by simp)))
        (fun a ha => hQ a (by simp [ha]))
        (fun a ha => h a (by simp [ha]))

theorem initialProgression (P p : Nat) (hP : 0<P) (hp : P≤p) :
    progressionWitness p [(P,1)] := by
  refine ⟨(P,1),by simp,hP,by change 0<1; decide,⟨p-P,?_⟩⟩
  dsimp
  omega

end Astra2.GPUnit

namespace Astra2.GPUnit
def sixthRowChunk (k : Nat) : Nat :=
  bif Nat.blt k 131 then (bif Nat.blt k 65 then (bif Nat.blt k 32 then (bif Nat.blt k 16 then (bif Nat.blt k 8 then (bif Nat.blt k 4 then (bif Nat.blt k 2 then (bif Nat.blt k 1 then 0x7a00a01403c0000008e000000f403e07c2a00a2800280505115603d342680000005f000000c8872aa41ca0000034d000000538a714e07c53cbe04adf4538a7256024958090a21440981317c2245f0091980246592b else 0x190334588170223340ba620aa12c700cd0ce9a45488a0200440100257203c0780a0c411c238a714e29c0521f0141880781014e058b30c62cc598228450261140780f0a209c06827190098640e10661980504701800000016) else (bif Nat.blt k 3 then 0x86429d0c4320180340b81819a05c0b81704c05c0b8361ef0c1ec3da084f805886d01618c3381102e05c1580e02e0080102c19a32005836004044138190ce0451180200405c6681704e09c548a99144008029c1c2840668cd else 0x349d807abb08e11c238df1be29c6fabc02c1883100f0343180780f01e29c0d01a14e29d750c601eba8b381608e11d398c2a168885780a0c411c050ab01e03c052b81daf640b01602c29c538c2014030060f90143d24580a)) else (bif Nat.blt k 6 then (bif Nat.blt k 5 then 0x1be04c2a0910261507b0a714f0ba178a714e068728130260680981a02604c09a734e6319c380f5787697680f01e04c72b870a837c09a7601e8887c8f901e03d39a734d43d9e2b9218c03c7a04708e11c0781a0349a9354ba else 0x1e1442284501203c04a063b40680d01302614428813028380288091be025913220122f804a870a20247e02b966e2c630c605485d343678193a5e0ce9012768048510a2025342680a2f2c048100126c80d01a14e46c09813) else (bif Nat.blt k 7 then 0x1418805000000aec000001e8029350c60000002a000000044bc1781981282506602603cf084508a11c2a0140351862300a1e8114051cc02003c050450140286f81a1ca0280d00a08e114078450143d00480a0129a05f054 else 0x9fc02831062015234660090140240500a8b91119180a54802939af690218804862012029520095329a0662e7012b5804ae3a30ef5c1c760000000d000000188310092f000000441000000048107820240a00a0143306300f))) else (bif Nat.blt k 12 then (bif Nat.blt k 10 then (bif Nat.blt k 9 then 0xa803c0792b1ca3942a0f43aa198078667063d00780f0141883100a78a3ec63000000f480000001e33031089000000660000000286d3b10147206817b8b2342430cc2f89cc000004e6000002734e71726880000002400000 else 0x1215004ae75cee31edae708a11404b8a01203c078f41ca3947b05179631807b8c03eba80780f2ba574ae854112144228450cc3300f9d51a124866273198574ae8e50a214404854012144660cc1982244488901223804a76) else (bif Nat.blt k 11 then 0x4a0000033057629c538a71ca3947d8fb1f65b448891000001fe800000f5df9bf32840000043e000000470a71cab9c448a403e2244488904a224288510a2a44288e598214633c603c6aa5393d97b7369520510a814428851 else 0x680000014e06917889000001738000002250f80a11c3ed6d80a3d623a40cf301e115788a414802853c2308a028520a401403c2282504029c5581f03e3180788e428238080459f0000000510000001282554809400000)) else (bif Nat.blt k 14 then (bif Nat.blt k 13 then 0x19c3355f04c16633c340cf04e2b4568ad0de295fd3805942406681d0360746681685c07c0b0628ea290520c601eaf8cf8a40000010780000018831062014000002af0000002380a4723ecdfa39468af0079bf14809666000 else 0x145000f85403f28c578620c4fc0050620c43b4050622ae0284898d122fd1b33f481a0580b0169820580b01602c0580b01a1ca068520a40343b4050a4148028521e302c028312244dc1287d1dc3b86fc0d0fb03e3f0138ce) else (bif Nat.blt k 15 then 0x7f012c338cd7861201101414a1585634b0dc3340c04b69518e652ae096dc1b7bc43ba0889f0e602a8840a8560ce0480902303a074110901649d0b18540a83942a0a40a8245a48620c418a5801602c0280d06201415048a5d else 0x75684508be41642c8aa9744b6050d70149eb34d82b6482e76d1e81088a041229879c32fd00b704cc1561b20d310e4e4704204eea8211f502a109ffb6f6de0542a82631209c134809aad0cefb422b21480c00d19a04080852)))) else (bif Nat.blt k 24 then (bif Nat.blt k 20 then (bif Nat.blt k 18 then (bif Nat.blt k 17 then 0x1909a5329a033e2fc642650722a4138c81903206402e04e09c1380300600df3970708f94420ad0a009c13af41c48284f09e10609c13b3504e00c018333c8269b636c04e09c1382704e09c01d00a3ac09813039cc8463a4c0 else 0x2e05c0b84b0c805d30bc60842b1d00a657a775639c1857405db0421dc098548ac600414648c81903252b1c11927784d2513840b063a9804e0b81702e380661bbac23d88347791c0a02b0561ce39a73627cf23b667c618c8) else (bif Nat.blt k 19 then 0xa2024bc00902c29cbc01602c0582880902c0250d92b14e29d29a734e6ce9350c214e29c0600c018188098cc02604c8d0a720829d980a774c18831062026144288130180300605118c9a1342684d4601ee0030060e4338c8 else 0x4e646853caf14e5f4098131849cc660cc0a21440b00902c0240b0168ea3185f0510a2025e88099b218831062a0c59c310620c41883129102604d350542569cc660510c41883126a02c5e00b062942188610510a30a0b9851)) else (bif Nat.blt k 22 then (bif Nat.blt k 21 then 0x354405f0be17cd25b38be94c2fa908be4e63319fb3f987289a4a7345b0d4de81a14e3300d01a034069c581a1989a9389784e69cd398cc4d49a9352732089a80d0c285a98d3501a234144289784e69ce7f8510270f539a73 else 0x18e7551a8f6b637de9b6514e0300600c1b42247d81f1122240d0311122244481a1982f85f0cc8203305f0cc1983301502a1982f85f0cc17c069c801a0353100d01a660e1a78c769d13b1c1b7839e604e62734e69cd398c6) else (bif Nat.blt k 23 then 0x25604c6f8df1bf3f06f9bd37ae0dc526d4da0686301a0340680d01a1be07c630c67b69cc6f8a702604c0600c1ca6146f8131be37c6f8a70180300601a03e37c6f8df4164109b8891124100f8894d09a0662994d09a06f80c else 0xc4188ae9040c43300600c0343186302a18c31a2201a0340300604a094129f404a65e128250cc3de07deb81f16e07c0f81f3925780d01a1843090d8c2718e30610c2436308610df1843400d0df18437c098131be37c6f8e5))) else (bif Nat.blt k 28 then (bif Nat.blt k 26 then (bif Nat.blt k 25 then 0x1be37c4889103e07d3982004022552062113430310620c4d45e68e50a204c700df30a394310130c49cc310cc0c41883127343604c0981f1f607c6f8e51ca33139a731e92aa75c671be6d0098139ba809b6a9120604e33c67 else 0x148290578af11210453c0114ea646f82003e37c6f8620c407c44aa42ba2f9522a414e29c6d0da1b43b4128da17cb9c5f0cc17c188310af80a188312e75ceb8973ae7762b81704c20e31c1b52c9056330660621981886f95d) else (bif Nat.blt k 27 then 0xa14394728251be29c538a714e29c15a995322f8662995332d1f93e25cef887dae71f62f8538a75c029e029ba14e29c539af14829c538a714e188312e01bf0c939a6e0c41881525d5703ec76ab8570290520620c49b9398a4 else 0x880b9e2d8a714e29e7b8a77c429c538256d4f6daab5b1f6a3dad95da3f08d7383554814428a9914ea915205114e3b52b8da548a90728be198330b9a4a59e3ed73aa45da1457c0be17c3305f2e75cef2ca905125637e12259)) else (bif Nat.blt k 30 then (bif Nat.blt k 29 then 0x14ea5853ae702604c680a70340682885114e0694caa454837d4ca9973004c09ba26f133e380cb0a20685381a034068de81a03406812c3e14f23d4982557629e4f8df1beaa46f8df1be1746f8df1be37c6f8df532a915dc32 else 0x1500000008a114078450340686606609429c6300f1560000000f000002250f9548a640000002c0000001702c29d4c8a714e37c53a995483940b01602c2bc0b01602c0680b0130263e93e81a5222440983506a3ed73ae7) else (bif Nat.blt k 31 then 0xd00000003c078df576000000cc000000078664ec3300780f1be0680d4140340680d00f4441980b00f01ef640b0a714e29c0b01601e29c538c618c09453b3014e0580b0161be03c0000001e000000df062fcc6f800 else 0x2c0594b32225637c0b0162cc9b4288fc5acbe9c52d91ca29c0b01602c0680d0358d4128098515fca9c72aa40a214562b8d63400000016000001d98da0cc06800000062000000fb796b9c7d19a02c0580b2fc02c0580b01a))))) else (bif Nat.blt k 48 then (bif Nat.blt k 40 then (bif Nat.blt k 36 then (bif Nat.blt k 34 then (bif Nat.blt k 33 then 0x142900780f7680290480a0151088d8c601e7306f80f01e03c53d0f14e46c53ac518c03d568c601e03c078316a7279e544e8f6318078a718c3180780f6b6b2677b9237a29c539d030a29d7f81a02604db2b386faefc0d013 else 0x768b5c23800000c04000000140295c0f40000019f800000968098130143d00504701e04e8a1d701e03c000008980000001302603d6f80000011c000001e86fc7b4670149a82380a02604c0780a1e8028050135ae3d82380f) else (bif Nat.blt k 35 then 0x1e03d39a738ce3ecf1ac915e9cc578fb374000002c3000000ed2b84b402800000014000000f4014780051401ca37e7d00a8c4028053c95ea340993ae63e769809da3b4c05e14883b476962c7258718a313c770a78472847 else 0x1e11d0fc6743eb147d8fb4ec03d56a7657803c078f91983307b0f61ec9d823d1c07003c07a730c402a24c62014bd43300f01411c630c60703ec7d8f41e83d00506601e3d80000008e000000cc7d2b156d80000003c00000)) else (bif Nat.blt k 38 then (bif Nat.blt k 37 then 0xa2d46a565223a07407d2d2784db8d2897784dba2a81602c058a9bd53b47d17a8fb1f67d0fa30160286d80acca12cea71ce39dc3d07a0f430a6147a40b3ccf54a004755a3ed7504708e87caf98558ad81b143108eab4c2b01 else 0x1f63ecc29851ec3d95e00f236f080780f01e25c4b8971ecb649b8a701eab45381602cc3c8b8fb8f20585381614e5746fb566acd58deb6d1be29c0b0161f237d0fae00c4188310df1bf1106f8a714e3d05a47302c0580b0a7) else (bif Nat.blt k 39 then 0xc49b536a6d18c318078c618c4100780f1849c0630c64e69a8f58471e83d07a00f01e0287a21f014929768c601487c0500a01e03d3800a4d411d3531318c03c0504701411c660cc4e23186346a55aaf007aea11c03c8d80f else 0x14028152083920286100a1846e4f18fb01487c0500a5cac95ed8df626c9a54b132da37d478c6184308660c66d128d3526a4d437c660df0143093500a18cc45d380a1be028052de209490054d20149cc6f8df1be37c6f862))) else (bif Nat.blt k 44 then (bif Nat.blt k 42 then (bif Nat.blt k 41 then 0x148000002760000002380f07011db69171989a8660a718c03c6308e01e03c078a4198330630a418c318238660cc03c0780f04a93012a221f6df06300f64a8510a00f01e3ec7daff22644c430c21843086128f51e0a8610c2 else 0x14f1e4539bd14e290128a41486f538273a23320610c24d49a939a734d49a8610c24d4410821a5148000000a4000000078a414829c000000c4000004a44d49a80780f14e2053b0662f03186300f00000063000000308520a4) else (bif Nat.blt k 43 then 0x14e058078ab18c3180780f14e29c53a8600000065800000928e201602c000000a700000139a731988e46bce09c06d13982a18c3300b000000330000001843186339b000000630000006e8da38134a6d0520a480029da0af5 else 0x18c03c0526a4d402807c0a14e0285200a01431807adf01457c052738a2dca3d00a6e20280545614e29c128c614e3306627618c29c660a714e508538a701e03c0b0162606fd9813702c03c538a78b803c07b302f0318630a7)) else (bif Nat.blt k 46 then (bif Nat.blt k 45 then 0x126fc0481a8a400000432000000520a44528c0000006d0000004870129a0048710140240500a0e03305380a1480280547f52a290520a40121880482504a02412a686a91fc048fc0123190a0c601e03c610c24d4318520c2 else 0x5200f0142906100a18c84e271a301e068e601a01e03c0d01a18c318614d008a03cdf9c076211407ce70142905200a0346e80d00a0340280000014e000000a401498c15000000028000000125f05f01a4080692001a) else (bif Nat.blt k 47 then 0x908901200091ae025898c61981983300f4d0e95c1010022334058a60173526a0090200000011d00000004a7318c3180000002c000003088df49a820091840246600a01218804d2500000005000000d000d2f503400000483 else 0x19a0b01601d0440841382724e0980e807a412157ebce378108210a904e0993b8c819a3200e482038075da81c038071320bf17e2fd378ba04e6c0139d138073599adc15a6b055a2f45e6b00d01a0340261900949a0580b016)))) else (bif Nat.blt k 56 then (bif Nat.blt k 52 then (bif Nat.blt k 50 then (bif Nat.blt k 49 then 0x151250f80a02c05804aa00122384701602c059450da25237c71abb12e0686f81602c058660df034068448892f02281082216a2d4c49be114aa80c01703060c058b50160bc6681c03897e7a88b01b054068923a605c0b818 else 0x1cade59c81f2c4d39a919c3d67adc080a54e239f500a3d67ac051c43891d90da1b8ed1d8c2c675c2da9b4b725d43686d328888b9d73a995ce37d7380a76f11c050da88637c054491c6b2665d0d799372634b801336004ac1) else (bif Nat.blt k 51 then 0x64891dd23a437a831d23b38c2029d34b901482c7d95d014ae0448893c6224100895489694c8da532a646f8320625586d0df7306f44b89737a3405a25d2624c5e0bc17826c4deb28782f06303295482d104bb1a36ec691897 else 0x3ed615685d592af10620c886a9d56a0c8cf19e21a0c7f8ae23c3818fc4f49eaea0151358c00a37f2b5a780a8c133562bc58c2ff9ea2b8992029ff2c503e02a313370142384701f1ca07c4701f1c622444b137071de544e5)) else (bif Nat.blt k 54 then (bif Nat.blt k 53 then 0x9412584a12e13c855fdd05a0b2c51c4d7808c2d86a9047c8f89741943c23d4041956e1662f3217e2fb5090966327f90aa1557b179faa1072e841cf09e8ba27263bd17a32b80fbf996f295fc9eb7f22384701f3d67ad5c01f else 0x32a050638c70f31f2022ca11e3c8790b833a3912a833066fb07201b1c83903c0795cc21ce58eb232971d6aeb84f061759d81a8346340d63a48583e9d20367480f01b0361e53e3da1c0380190e8594b29652ca258c35650e6) else (bif Nat.blt k 55 then 0x8dcb1d52aa836602ccd80b31e63ce92a2568a5cc780b39c02c3e87d0f6b28c32ca568398730fc1f863c05899016080f8048186070e501c09098800bf8038070ff9f84752ca0132740a618c30103b61210e1860209ac008fc else 0x6439852ae801622800a2014488ce91475165d5dd0e62d82e07315017296ce2c658ca3b86930d3a42b0131c10f07481323104c2c4e91d2036a85622ae58eb1d740fc5844b1572ab7b4b298aaca1ccb2965316594b296507f))) else (bif Nat.blt k 60 then (bif Nat.blt k 58 then (bif Nat.blt k 57 then 0x3d4944e08ac15908610b94020cd0242eb0f0895491f558eb1c0827c0202e04145f1582b04cae86e80dc190e684a0503c80b4bc36c058200163986d8100402284c46b3487dddda0d3ca7387e1ca1f864405aca0162f5b580b else 0x4e09c1382714c190c78630505a0132ca5940cc01803006749dc4db36e274401d23a4ee0130b1336098cdaae1582c458bd61622c4130265d909583b0a4bd25525a898390992f42a9eb16184d0778c2b0529bb44eec106a0d) else (bif Nat.blt k 59 then 0x4e09c418270de2c5e794304e4a94d80d04e0406e18f2966e0c1bb831e30dd606337020d6047d04e09e2982704eeb12a02704f1783782704e09c138270e86a44188351d068c70331de09c13a5804e20c37990826034138c3 else 0x83a9e1d7ac630609c580e00a009c0180d01a9d0668d934e1781983904e360230a619e33c650cf05e334668340be0d07540629016cbd2e41fc274140430b60a0509d91ba3766708513e480eb1d67dca985b033536298548aa)) else (bif Nat.blt k 62 then (bif Nat.blt k 61 then 0x5942c41382704e360668cd6b4b406695a05e09c1382704e3346e0ef19abbe7a4f9a11151778d9594b296502704e8f4aa0a81503c47029b176a6c06827182b28158a819aa6c700e000600c01aca19a3344f0331c08b1438ff else 0x19a33441afd04e09c1382704e074039de34e5dc1382704e09c138331e434d650a010601c1c82704eef81997e03a0755d43f05a950668cd19c338168cd19a334668c04b02750f2b269860d65b5a3063c84f0955943ca34aca) else (bif Nat.blt k 63 then 0x1366e04182937c09c13a1d57a3bc7fac758eb4d791be45c3bc7783000e3646c888110a303900700e310620c81903106c0270601081982738a2786c9be3d40cc1ca0729a0e41c807594b28d39a706609c6682704e09c12275 else (bif Nat.blt k 64 then 0x14e29c0600c01891c04a0b012980538a714e98d238a701233004a0b41609c138cd1b200c018cd8ae7ec4188363220c1382704e09ce345e73e715f589d1fd054668cd8580bc17aca62a0bc5d82f05e0bc1782f05e33542284 else 0x51e710d61d07e8610630c60cc1980780f41647934268416318228450121980484587a3a4684a837ae34048c60120689b80f0cc318660cc03437cfe0c618c03c538cc01e03c0782a17c9a13444801803156aad0cc03c1c038))))))) else (bif Nat.blt k 98 then (bif Nat.blt k 81 then (bif Nat.blt k 73 then (bif Nat.blt k 69 then (bif Nat.blt k 67 then (bif Nat.blt k 66 then 0x26e318662684d031863268350e34cd1a8362ecd7ab2661d29e244617a518556aad592755ce0cc19837c660cc018030630c618c3320d8a71be4e46300c018ab55019a55a6b16481a1d8fbcd887e772ecc0d01a64d29e40c5b else 0x72b40e0f8c601e93c3300f93c03d5b2833088f129aad198198660cc01e03c078cc416331ce20b51ab24150cc1983306638965ac518a3ea5586f4deac95926f547a0b1be29d411ac14ee48662684d09a1b38a76ce318660cc) else (bif Nat.blt k 68 then 0x7806c86300f49e93d4c84501e3545f3670126d80484508ac45278be08a114048cc0128f0c621a2fe03d1e1ac35803c078df1be25cd61371be9d8078c618c03c630c6198e706f8df58a93c630c64d0114630c608a2f9ae204 else 0x17d1990448c9c912e25ac9778331373671985f06635d540ea6322c96d2b061d4fb58b0e804d17012b061ec2f6542f85f0be01231804ac57a0de9bd37a58b07d3443a7390e81502a9c51458932a874b161ea9953293527c1f)) else (bif Nat.blt k 71 then (bif Nat.blt k 70 then 0x8a03d340c601e03df3184035244918d06361142281a18c115b4a686d2612388c67c69a0630454283184706618cc9862a6c18c318630c601e31a5a80f0cc199931289392624ca8650cc1a8ab267c6a3df1c9b17c330660be else 0x14e29e6f22f45e2ace43b1762ed00d01a8450819600a841080051ba412094053b101402807a2f45e0282380a1480680d0ab0151800500a58ac6e1b80f01e341411cc6ec0690a04508a9a0228c608a1168f49358b184d58c6) else (bif Nat.blt k 72 then 0x49e0e0050470140285382551ea3c96926318d84deb6137a6f4bb20b37a6f6280a414829c53b5f37a29c050a43ce028520a414e0285200a014a19363a60148240500a78a6f5433b47680293502582829c53b5715629c53b1b else 0x6902906300a14809453a301480966f8479da0282a00f01e02809c2001404d278c601e2ac6300f01e2b888a063dc1510585402603c0981301e03c6351987402a102090141501c1ee01411c0500a02629dd300a6bc0282380f))) else (bif Nat.blt k 77 then (bif Nat.blt k 75 then (bif Nat.blt k 74 then 0x46ad1c538a41492ac538a44a10bc5391a6912f27530c196e21a241e83d0794441f83e6ea0f0a402804c52051026144520131026786ba3604a8d853a6793a425bf0544d40e0a03484da11c23a09375081180a40149a82380a else 0x1e03c7289c1ca8f1cb24f0a803d568c601e03c0788903ef791e01f3e23180823c18c3180780f30a8d51a9da3626c46d2a404a225ff2a414e29c448891123687288903e07c0fa0b50ca194cc1175107d1aa3545e93d9ea2f) else (bif Nat.blt k 76 then 0x148028051d43a8824053d5014028bc8bd01e11c5200a71c6b0da8fb346115d9bf75ce03c228da5cee34d603204a31822aad0203180780f12e9281281f71e2ac6300f3fa318078c611c3b00f81f03e07d1e05401e8f12780f else 0x2655c0981302604c0980a88e6e8052a4548da8050a4014028288910280280980a7bf0385b9ba0151240500a56291c129d43a8e90ea1c748f1862409c0826c4d89b11b47e9eec67586a145b81f374225d09eb04008044889)) else (bif Nat.blt k 79 then (bif Nat.blt k 78 then 0x1ca4e1250b704a0945b82565d05a0b23546adcc2885415c8cd198548c51840504708e02844bf73e80282880a01415028851014114050a403eb161100a862028050130a803c078913b404cb881f0d68fc6b8b712207c48813 else 0x37a6b0dd2093741e8de9520f45454b36337a29c28851532030063636c73b94fa9f40ccec489bd01803218847280a14dd04508a028dd089014224b50450142240f8ae08a1152b9ba374ec40501a0a803c050130a20280d01a) else (bif Nat.blt k 80 then 0x81c6f44e1a301ea9cdf9c301e03c8891137a270d309c1022044081f12e82cde81f3b51b0ae9bd23e2dd05a0b37a29c5387a50c29c538e557e574de99914e29d4f1bd0180300d3d57aa649991a20f40680d3d59e0f55049bd else 0x1989d86300f18c3180d00f01ead64b93b1c6a654c9ac01f03958889934a64192990180307601f03e07e8744a80ee68cb80c0184ee0735946e7d8ea3911125c822845112530dfc0e6206c42280f11207c4700f01e82d05c0e)))) else (bif Nat.blt k 89 then (bif Nat.blt k 85 then (bif Nat.blt k 83 then (bif Nat.blt k 82 then 0x140284889184103e0780a4e67403d31e40c04c0985402604c658130f40a84b8c618c069350c218c318630c618c0280994501404d9889701503c0500a14e4ea0480a0340282396a02604c0500c0140280780f18a0a8630c6 else 0x1e9124053204d4318050c2014028728fa4d40293500a4e63306326a0149cc0500a5ee1e8098130a804c098130d204d2986a24a3e82b8c51f06a8d507a1f0a04d68f80143093980a4e69cc6600a184028050f815c500051f2) else (bif Nat.blt k 84 then 0x70a9a8e487a4d41e8659331229a82b87a1966c80538e81e02a7b1113b4029da07a248b0c68438769081da00a1843086600a2fab0c050cb196330660cc30a83865a731989ce89c6d96d316148e51ca4466b320844c70f980a else 0x10cb0d398f41f45856727e8063e87d2fc5f919c7846797b19e33ac3586330660cc5f80a964b7b1984e4660cc3a0330660cc198330680fa1f43e81aa941f462e448fa9fab1633c628c522564ac9592bec659b41983ed35133)) else (bif Nat.blt k 87 then (bif Nat.blt k 86 then 0x15c2b82a23615cb264a14f49e93d278c618c318630c60a82b8570c618c2b8630c618c318630c618c318820a41482ad182301ecb1562afa58ab15628f0920b1562d0218c9a86326a18cb15628c61843e8ab8c2184b0cabaf9 else 0xa829c538251ae318ac2d74d44dc0526a4d40293526a196029350d7102e14520b42a2291c280a0a82905700a148290050a70ee4413daa758a730a90f815c29c538ae18c318630ae14e29c630a714e29c7b02504a2ac2a054) else (bif Nat.blt k 88 then 0x14e3185a20604a318658ae04a318d1be10a8150e624e4122d0b78b749c1f87c091122290dd0a4374244488a71486e80f81f03e29c0f8a42ae308050c618c2b80515137402927b5f26a6f5430a7168150570e515c1502a0d0 else 0x49229c4891a14e290520a401441104a7f014b5c7a00a4168505b8a714e318631bd374204520a4586290a8ae50b409572a85148290521f4014290f580a16e07c0f80a234bcd72adf14e82d728c618cb9572ae514eb14631bd))) else (bif Nat.blt k 93 then (bif Nat.blt k 91 then (bif Nat.blt k 90 then 0x14edc97a8a71fa29cde8a712e5fc6617f2fe3307d2003983546a8d5364318dd26a18c3185a2f01482905a0b42a482c538a714e204538a403e824520a40801393508e03e238473b403e25c0f80a50a824050c618c3180526a else 0x37a48c6324250cb556c8f41f0cac7b07a0f4244630c60f42443d24349290dd194a1aa1e83d21403e07c488690d21a43486918c3185227337429c521ba14829c488911221e8b997319682c0fa0b37a825059bd37a6e86ba42) else (bif Nat.blt k 92 then 0x7ae8254285803e1f80f9ee1223ea0907a40c664cc89712e3e90214a4081e92781f122244630c60f41e83d07a03e07c0f81f03e07c3d0c618c2d04b9990f4244488911224491309712e8185a20637e528a78d0332664cc891 else 0x2a2910a88f81f0b78539bd1f03e0a91522a407c0f8a714e29c53bb25bcd14de9491f093ca49522a41389ba4926e4dc539601f029c5381f1aa07c0f9ee4db1ec5a1ba412824681cc486b783d0cb50a25c3d1a21221e85a285)) else (bif Nat.blt k 95 then (bif Nat.blt k 94 then 0x82c0242c0093e27c40f8b781091cf88090b4025c415203e5480f81f3e2c756425238e2704e0b71221682c09c1387c4f88893e2168d88914881684ba460fc224d89522a4225140094f40265d9b13745251524746a024a8809 else 0xa21d82887612e25c3d0911222445707a0f41d83b01302604c3d01312e25c9a0764061d84b8d00ec6f5059e916e82d23a4716ea1923a475ce54a2d2574545485b8b716e2dc7d8b716e2dd820fb1ead3505b1782c82d059f1) else (bif Nat.blt k 96 then 0x12e82504a0959a789070ae15c2b87c07a0f4244488f83742302b8570f415c3d07a0f4244488912222443d07a1226e85a057762ec59b1f11a06843d07a1ca04c570130a2de06b8fa29c7c4d0876342684d081302614428851 else (bif Nat.blt k 97 then 0x5bab756e8090260247d07a0f42b8570131682d02b87a0f48182b8b415c04c098fa1f03e1030f8122a285a0b4368444da1c316868428813168a911aaa41f0145688f37321e83d0ae0f41e85701302632c098130261e809897 else 0x5d2f21689ba0000007980000002c798f34822d168c3b876024dd0091682d05a2855e02d1d8aa41f01e87c1b41f01e93e87a1682d07c2dd878b760f0fa34215c3d0570f41e83d2dd3423e03d2dd3420243d0091e63cc7c434)))))) else (bif Nat.blt k 114 then (bif Nat.blt k 106 then (bif Nat.blt k 102 then (bif Nat.blt k 100 then (bif Nat.blt k 99 then 0x40803c078b41682d1218f616890c6300f37e2ac0780f01e2d05a0b448690d2185401e924df83818c0e0afae2000001a800000003c7b07708a000000b4000001fb0b45a23cd68a792b62d05a0b41af0e5428000006e800000 else 0x1ec0f01e2da5a2b449e15f1e6b45688d05a2b4619800000b44000005ac3d82280f0000003b000000b516a0491ecd186807701e125191e101e03c000001ec000002410a803c7b00000003c0000016890d218b41ec1dc078f6) else (bif Nat.blt k 101 then 0xa8238200b71d83a4748e943246101a9a67890901a4840680ca90401da80d0188d11a2345ba131d225d020e31d22d1211971c69ec7aad832e9e4afb756fe1d87aad15a2dfc7a8765acb5a890764f63d971ad70ec124248f6 else 0x1eacc4e1ed09229c7188e0000004700000003c188311c60000003c0000001e05401e03c7b22b2be38c1e141078234078ab0a803c078542b8a687b03c1ea2ac2a00f0921242a00f01e921240e3156cf94f08e01e2acf5838)) else (bif Nat.blt k 104 then (bif Nat.blt k 103 then 0xb0000009a00b01602ca740b01653a3b0c10f91c6504b49410780f0499650780f00b01602c0580b08d18a38c6302a4924588b0d50547b41e1ed1560000003c0000000780f1ea29c000001ea0000000f1567b45380f else 0x40664c3b8570785c8471652d603c22845356058b310720e058b31943281dc0784508a1cc3987c0000003e0000000580b1a802c000000760000007614628c5183e04d0e61cc3990d07c6501f0000000a8000003281cc269ac) else (bif Nat.blt k 105 then 0x3281dc5a22f08a1143322f480114078b42429a1340be0f8114078ab1562d00780f0f81f0f403c11aabc5580f0781dc3300f01e1f0578160cc0583b81601e1dc2a00f01e4508a02a27e41c839660cc1148396601e03c078af else 0x1988dc578cc09a134660cc0f815c660cc0ee2ac6804d29438c5587709a2ac558e75608f11e05709a1343b877358318630770f81343b8770f81dc330660cc318630f618c1f03e0730e61cc3984d3142d02689715e24c499f9))) else (bif Nat.blt k 110 then (bif Nat.blt k 108 then (bif Nat.blt k 107 then 0x2d21242a00f0781240780f1782d02b8e30ee8cc3b85401e3d84700f01e03c2684d18c3182b8770ee03c3b8ab01e03c0787c0f85941e0cc1563180783c0ee03c078e71ce39c738e71ce8dc7c8f90f83e43e0b40ae15c1505c else 0x2102ac1e00a2108c00503c0ec1d83b08d13829c3b08d1681343b0760ec1d83b0773261d81e05401e0f0c98c601e03c76aee1562ac361100ee03c1e1e82dc03c078760ec1dc3b8760ec1dc0783c0ee2380780f0540a89f83c) else (bif Nat.blt k 109 then 0x28003c2487708e11c078650ca1943e0620c4188051fa0ea0a80523b3540285787c1680580b01607c0580b0163540580b0770ee4883b076282504870750ee4fc050750c40280b16902c029350c618c3183b8970ea6588400a else 0x8a2acb306108a03c628000002ac0000001411c8400a0000000780000012424a9d53a1140790708a114330490ca1940000002c0000000f0cc150078000002f8000002104381e06601e0f03300f01e03c0b01602c4206f230)) else (bif Nat.blt k 112 then (bif Nat.blt k 111 then 0x58000002820f4729690920580b0ae15c430a085307a000000530000000b0ae1845f4000000c4000000ae1bc2bc0510e0540a88701602c1891823001429c32865014290a000a0787a07380f01e194309070782bc30845 else 0x32e3140780f25e194b483c3546a83300f0785a53500f01e4381a8ab0ee0d41a86601e0f03b86501e03c8710e0ca1941f0af0ca2f0628c518a0c45a0760ec1d83b0761ea3143b0760f8438000001e80000007a07a0f432800) else (bif Nat.blt k 113 then 0x17c2f91a8762140f4570e515c1500790720e2b8078450e60243b8090e63683300f32841c3980901e024430771561b07b06601e2ac1502a0883083e0f40ea3d03a8de0ea594c98310ec124248c55c22ac1e15c1bc1d4cb076 else 0x3424281f83e21442885065214428850750ea1d43a81f03e2383b88c0000003b800000418050ab1bc000000090000006d102092420831060140246f0090141d43a8000000d4000000a614c300ae000000298000003947290f)))) else (bif Nat.blt k 122 then (bif Nat.blt k 118 then (bif Nat.blt k 116 then (bif Nat.blt k 115 then 0x6a0c46d0000001cc0000011c1dc1881f000000a20000000f08507334207c4490721403c0788921441c000001e6000000660cc0d4238000002300000006a2304600f0781984600f08e1883100a1181d41e80a1bc3780505d else 0x3e0943b10720c4203116420e41c3b90620c2243b0760ec07cb38623d659c1a82504a420310752101dc298490a603c1e0530a603c078311bc3141e0c50621500783c11c0c40780f0a6378841080c41943280f2ce18834835) else (bif Nat.blt k 117 then 0x4a0941282503e224398890e607c3981f04a07c1284104a28c3981f03e2243980906a0243988903e0d4398730e60240f80903e0d44601f1561dc0f83506a1984707704a1dc3302503e1341281f04a07c1293604a0940f81f else 0x3e07c0f81f03e07c128310620c40f81f03e07c0f81f03e2240f88906a0d479835214904570ae10242c8a914228168850f31e60248a8091463cc8584014628c518091480241282504a0d41a83514628c1a81f03e07c0f825)) else (bif Nat.blt k 120 then (bif Nat.blt k 119 then 0x1122240f889112368448311b40c40f88906228c1889109e2440f81f03e07c0f8891122245182514628c518a304a28c128251460945181f03e0c41282504a0941281f03e07c0f81f03e07c0f82504a0941282503e07c0f825 else 0x3e07c0f81a04a0941281602c1844481602c1843086103e1cc398a304a0d41283103e07c0f81f03e07c0b01602c0943086103e07c398730e607c398da1b40c4188da1b43687985a11207c0f81f03e07c0f8891120c4798da) else (bif Nat.blt k 121 then 0x340680503b0760280d01a0340681881a0340680b01602c0940b01f02c0580b0160340681281f03e068050750ea0280b0160340281d81602c0580b01f03e07c0d01f03407c0f81f03e068188310340680d01a03407c0f81f else 0x340580b01602c0580d01a0340680f81f03e07c0f81a0340680d01a02c0580b0160340680d01a0340680d0250340940f81f06207c1281f02c0580b01f02c0281d83b0140580f81f0140ec0f81f03e07c0f83b0c41880501f))) else (bif Nat.blt k 126 then (bif Nat.blt k 124 then (bif Nat.blt k 123 then 0x621cc3981a0e628c3086102c1843083a0c20581d01602c0e80b07303e0940d02503e07c0d01a03e0e8448730e60681d0730740e80d03a03e0683981f0740580b01602c0580b02502c07c0b01602c0680d01a0340680f81f else 0x2c0280b01a02c0580b01a03e0680b01a03e0680d0250340680f81f03e0580d01602c0580d0250340580d01f0340680d025034094128250c22240b0610c20e81d0250740e83981602c0e81d0610740581d01602c0580b016) else (bif Nat.blt k 125 then 0x1e0680780f0340680780f0340280f80f01e0280f80f01407c0f82a0540a80f82503e07c0f81f03e07c0f81f03e0940d01a04a0941281a03402812825014094150250140940d01a0340a80d01604a0680502502c05805016 else 0x2c03c0781a0180300600a0340940500c01807c0500f03407c0780f03407c0d00f01e0680d01602c0580b01602c0580b01601e03c0b01604a0680d01601e03c0b01602c0580b00f02c03c0781602c03c0781f03e07c0780f)) else (bif Nat.blt k 128 then (bif Nat.blt k 127 then 0x260580600c01e030128160180300600f03e0300600c0180a81500c0180300502a0180281502504a0280600c0180940b00c0180300600a02c0300600a02c0580501a0340680b02a0340580b01602c0300600c01803c0780f else 0x600c028030060180180300604c0980c0180300600c0340300600c0340680d02502c0580b01602c07c0500a03e07c1281f03e0280500a0140940f8160140280500a01804c0600a0140280980c0180300600c0140280600c) else (bif Nat.blt k 129 then 0x800c0180400e0100200400600c0180400600c0200300600c0300500600c0280300601401803006014028030060200180300a00c0180300a0140180300c0140280500c0180300600c00c0180700600c0280300600c02805 else (bif Nat.blt k 130 then 0x60180100300400801002004008018020040080100300600c010020040080180400600c018020040080100800e01c0100200400802003006008010030060100180300600c0180300601c0180300e00c0180300600c01803 else 0x80100200e00c0180300600c0180300600c010020040080180200400c01802004020010020040080180300600c01803)))))))) else 0
def sixthCodeChunk1 (k : Nat) : Nat :=
  bif Nat.blt k 1 then 0x1d2e4c88d161c283 else 0
def sixthCodeChunk2 (k : Nat) : Nat :=
  bif Nat.blt k 1 then 0x159d561d583524d48b52154834a5d2934a3528b4a1d2854a0cf9d3e4cf8b3e1cf833a5ce8d3a2ce873a14e832e34b8b2e1cb852e0c98d262c987260c88d22148831a4c6871a14683161c585160c3850e0c283 else 0
def sixthCodeChunk3 (k : Nat) : Nat :=
  bif Nat.blt k 4 then (bif Nat.blt k 2 then (bif Nat.blt k 1 then 0x2e34197160cb87065c28b2e141934a1c9a50a4d283267c5933e1c99f0a4cf8326741932e0c991064c68b26343931a0c98b064c38b261c2930e0c985064558322a4991522c8a90645283227c9913e0c89d1a44e83225c1911a1c88d0a44683222c1910a2c8850634f8b1a7c18d3a0c697063498b1a4c38d260c68b06343851a1c18d0a2c685062d283167c98b3e1c59f062ce83165c18b260c591062c683161c18b0a0c39f161c683 else 0x3e7419f2e4cf970e7cb833e4c69f262cf930e7c9853e4c19f220cf8d167c6873e3419f1634f8b0e7c5853e2c19f0e2cf870a7c3833e1419d561cea9267548b3a7c99d3e2ce9f0e74f833a5c69d2e2ce970e74b853a5c19d2634e9316749873a4c19d222ce91067468b3a3429d1a0ce8b06743833a1459d0a1ce85065d48b2e949974a0cb9f265cf8d2e7c5973e1cb9f065ce872e742973a0cb930e5c9832e44297220cb8d0e5c685) else (bif Nat.blt k 3 then 0x56343ab1a0d58b06ac38356141a94a4d4a50aa5283527c5a93e1d49f06a4e83525c9a92e3549706a4987524c1a9221549106a468552341a9163548b0ea4585522c1a90e0d48526a428b52143a90a0d2a91694f8b4a7c1a53a1529d0694b8d4a5c5a52e1d2970a94b834a4c6a5262d2930e949834a441a51a4d28d16946874a342a51a0d28b069438b4a1c2a50e0d285269428b4a143a50a0cfa90a7d4833e9499f4a14f9d0e7ce85 else 0xad48b567c5ab3e1d59f06ace8556741ab2e0d59306ac883)) else 0
def sixthCodeChunk4 (k : Nat) : Nat :=
  bif Nat.blt k 9 then (bif Nat.blt k 4 then (bif Nat.blt k 2 then (bif Nat.blt k 1 then 0x2234383222c68322146871aace831aac3831aa4e831aa45831a949831a7ce831a7c5831a7c3831a5c8831a5c5831a44b8316acf8316ace8316ac98316ac38316a529316a528316a488516a488316a468516a42831694e831694b871694b8316949831694883169468316943831694283167ce85167ce83167cb83167c983167c687167c683167c38316752931674b831674883167468316743831674283165d283165ce83165c883165c683165c283164c383164c283164468316443831644283163488316343831634283161c2830ead48b0e7c5830e748830e5c2830e34885 else 0x26946872694683269438b26943832694283267d485267cb8d267c683267c5832674f8b2674f832674b87267488526748832674683265ce83265c885265c883265c5832644e832644b85264468326348832634583263438526343832634283262c683261c28322acf8522ace8322acb8322ac68322ac38322a4b8322a458322a43832294b83229498b229498722946832294383227cb83227c98d227c987227c983227c583227c3832274f8722746832274283225cf8b225cf83225c98b225c683225c583224cf87224cb87224c583224c383224c2832234f8b2234f832234583) else (bif Nat.blt k 3 then 0x2e7c6852e7c6832e7c5872e7c5832e7c38b2e7c3852e7c3832e755832e74f8b2e74f872e74f832e749832e748832e746872e746832e742832e4cf8b2e4cf832e4c8852e4c8832e4c6832e4c5832e4c3832e4c28b2e4c2832e4548b2e44f832e44e832e449872e446832e443832e442832e34f8b2e34f872e34f832e34e852e34e832e349872e349832e348832e345872e345832e343832e342872e342832e2c6832e2c3832e1c8852e1498b2e1498726ad48b26ace8326acb8326ac38326ac28326a4f8b26a4b8d26a488b26a488526a488326a458326a428b26a42832694b83 else 0x3a4cb833a4c8853a4c6873a4c6833a4c5833a4c38b3a4c3833a4c2833a452933a449873a449833a446873a446833a445833a443833a442833a349873a349833a348833a345833a3438b3a343833a2cf873a2cf833a2c6833a2c3833a1c8833a14f872eace8b2eace832eac8832eac6832eac3832ea52932ea4f8b2ea4f872ea4f832ea48852ea48832ea46932ea46852ea46832ea45852ea45832ea42832e9498b2e949872e949852e949832e948832e946872e946852e946832e943932e943852e943832e942832e7ce832e7c98b2e7c9872e7c9832e7c8832e7c68b2e7c687)) else (bif Nat.blt k 6 then (bif Nat.blt k 5 then 0x3e5c2833e4ce833e4c8853e4c6873e4c6833e4c3833e452933e44e833e4498d3e449833e446833e442833e34b833e348833e345833e343853e343833e342833e2c9873e2c9833e2c6853e2c3833e2c2833e1c6853e1c2833e146873aacb833aac9873aac9833aac6873aac6833aac38b3aac3853aac3833aa52933aa4f8b3aa48853aa48833aa45833aa43833a94f833a94b833a949873a946873a946833a7cb833a7c98d3a7c98b3a7c9873a7c9833a7c8833a7c6873a7c6833a7c5833a7c38d3a7c3833a5d2833a5cf873a5c8833a5c6853a5c6833a5c5833a5c3833a4cf87 else 0x4a746854a746834a5ce834a5c8834a5c6874a5c6834a5c5834a5c3834a4cf8b4a4c6874a4c6834a4c38b4a4c3854a4c3834a44e834a445834a443834a349854a349834a348834a345834a343854a343834a342874a342834a2c8834a1c8854a1c6854a1c28b4a1c2834a149874a146874a143833eace8d3eace853eace833ea49873ea48853ea48833ea45833ea428b3ea42833e94b8b3e94b853e949873e949833e948833e946873e946853e946833e943833e942833e74b833e748853e748833e746833e743833e742833e5ce833e5c88d3e5c8833e5c6833e5c5833e5c383) else (bif Nat.blt k 7 then 0x527c987527c883527c68b527c687527c683527c583527c38b527c385527c383527528d5274f83527498352748855274583527428b5274283525c983525c683524c687524c683524c583524c385524c2875244e83524468752446835244293524428752442835234e83523498752349855234983523458352343835234283522c885522c685522c383522c2835214f8b521498752145834aacf834aacb834aa4f834aa48854aa48834aa45854aa45834aa428b4a7ce834a7cb8b4a7cb874a7cb834a7c8854a7c6834a7c5854a7c5834a7c3834a74f8b4a74f834a74b834a74883 else (bif Nat.blt k 8 then 0x56a458756a458356a42835694f8b56949835694883569468356943835694283567c883567c685567c683567c58d567c583567c38b567c385567c383567c28b5674f835674883567468756746855674683567438356742875674283565c987565c883565c593565c583565c383564c583564c3835644683564438356442835634f8b5634e835634b835634883563458356343835634283562c383562c283561cf8b561cb83561c2835614f8b52ace8352acb8352ac88352ac383529498b5294987529498352948835294687529468552946835294385529438352942875294283 else 0x5eace855e7d4855e7cb835e748855e2d28356a4f8756a4e8356a488d56a488556a4883)))) else 0
def sixthCodeChunk5 (k : Nat) : Nat :=
  bif Nat.blt k 7 then (bif Nat.blt k 3 then (bif Nat.blt k 1 then 0x22949870a452930e0c8a51a1c1914a3428322945970645287160c8a50e141913eace85227d2931644fa51a0c89f3a5c1913e4c383227c6870644f8d0a0c89f161c1913e1c58322755870644ea50e0c89d3e2c1913a3438322743850644ba93e2c8974a4c3912e7c38b225cf870644b87160c8933e2c1911a7c9832234f87064459f260c69f261c18d3e2c3831a5cf8b0634b9f0e0c5ab3a1418b529498716a5293062d4a51a0c5a94a1c18b524468316a4885062d4851a1c5a5261c18b4a44b83169488d062d2910a0c5a51a1c18b4a34283167c685062cea5261c59d4a1c18b3a44283165d5930e2cba5261c5974a4c18b2e94683165ce8d062cb931a0c597221418b2e34983164ce85062c8a5261c5914a3418b2234987 else (bif Nat.blt k 2 then 0x2e4528d065c89f260cb913e2c197224c6832e44693065c88d0e0cb910e342971a7c5832e34f870a5c69f0e0cb8d261c2971a2c2832e34391065c5a9220cb8b523419716949832e2d28d065c59f0e0cb8b221419716343852e2c685065c38b0a0c9ab3a14393527c88326a4f8b064d49f0e0c9a92234393524468526a488d064d491160c9a92214593524428726a4885064d48b0a0c9a51a1c1934a34283267d59d064cfa9160c99f3a442933e44283267c391064ce9f160c99752441932e7c583265cf87064cb9d1a0c9973a1419322a45832645485164c89d0a0c98d52441931a7c583262d491064c5910a0c8ab4a14191567cb8322ace8d064559d0a0c8ab1a1c191529468322a4f87064529f160c8a53a145914a4c687 else 0x2eac98d065d58d3e0cbab0e1419752ac3832ea4f8d0e5d49f160cba93e1c29752446872ea488d065d4910a0cba91a2c197522c8832ea458d0e5d2a9160cba53a141974a4c6872e9498d0a5d2931a0cba5261c2974a4c3832e94687165d28d0e14ba51a1c1974a342832e94587065d2870a0cba50a343974a1438b2e7d491065cfa91a14b9f4a4c3973e4c8852e7c987165cf8d260cb9f1a441973e345832e7c687065cf8d0a1cb9f1a141973e2c3832e7c585065cf870a0cb9d56345973a949872e7528d0e5cea51a0cb9d3e2c1973a7c3832e7498d065ce910e0cb9d22141973a349872e74691065ce8d0a0cb9d0e3429726a488d2e4cf8b065c99d0a0cb93221419726348832e4c687065c98d0a0cb91522c1972294983)) else (bif Nat.blt k 5 then (bif Nat.blt k 4 then 0x3e44987067c6930e0cf8b3a1419d56a45833aacb8d0a755930e0cea94a4c39d52949833aa52870a7549f160cea93e1c19d52446853aa4885067529f160cea53e1c19d4a4c6873a949870a752930e0cea51a1c29d4a342833a943850674fa5261ce9f4a4c19d3e946833a7d2850674f931a1ce9f1a1c19d3e342833a7c58d0e74f851a1ce97523429d2e949873a5d2930674ba51a0ce97263419d2e446853a5c6930674b8b2214e93524429d26a45833a4cf8b06749910e0ce931a4429d26343833a4c68506749870a0ce91522c39d22a45833a452930e748a5260ce914a3439d22946833a446930e7488d0e0ce910e1419d1aa45833a34f8b067469f0e0ce8b3e3419d0a1cf8b2eacf87165d59d220cbab3a341975674283 else 0x524cf8b06a498d0e0d4931a141a9261c283524528d06a48931a1548d3e2c1a91a4c383522cf8d06a429f0e0d2ab3a141a5527c6874aa4f8b069548b0a0d29f22141a53e1c2834a74f8b0694e9f0e0d29d22341a53a345834a5d59d1a94b910e0d29716441a52e1c2834a4cf8b069498d0e0d2913e345a51a7c5834a3498706946870a0cfab4a4c39f56946873eace910a7d59d220cfab264419f52946873ea52850e7d4910a1cfa9221419f522c2833e94987067d28d0e14fa51a1c19f4a342833e94385067d285261cf9d524429f3aa45833e752930e7cea51a1cf9d223429f3a4428b3e74885067cba5261cf974a3419f2e4c28b3e5c887067cb910a0cf93221419f26343833e4c685067c8a5260cf914a3419f224c683) else (bif Nat.blt k 6 then 0x569498d0aad2930e0d5a5221c1ab4a1c283567d48506acfa50e2d59f2e141ab3e34383567c68516acf8d0a0d59d22345ab3a44283567468706ace8b3e1d59d0e342ab2e94683565cf8b06ac99f160d5913e1c1ab22342835634f8b06ac69f0e0d58d26442ab1a4c383562d49106ac5a50a0d58b22141a9567c28352ace850ea55910e0d4a52e2c1a94a4c687529498d06a52930e2d4a5261c2a94a4c383529498506a528d261d4a51a4c1a94a34385529468706a528d0a0d4a50e141a94a14687527d2930ea4fa51a1d49f4a341a93e94283527ce8506a4f97220d49f2e343a93e4cb8b527c98d06a4f930e0d49f224c3a93e2c8855274f8d06a4e9f160d49d3e1c1a92e94687525d28d06a4ba50e0d49726341a92694283 else 0x3552ace835ead28d06bd58d220d7a94a741af52942835ea4f8b06bd29d160d79f4a741af3aa45835e752930ebcba9221578b4a341af169428356a529306ad4a51a0d5a94a1c1ab527c58356a488d0ead48b0a0d5a552141ab4a7c383))) else 0
def sixthCodeChunk6 (k : Nat) : Nat :=
  bif Nat.blt k 3 then (bif Nat.blt k 1 then 0x3a5d28d0e0ce974a342833a5cf87160ce97261c2833a452930e14e914a4c3833a4528d0e0ce8d3e1c5833a2c9872214bab4a4c3832ead28d262cbab4a1c2832eace8d0e14bab26343832ea528d0a0cba93e1c2832ea45910a0cba9161c6852e7d48b0a0cb9f4a1c2832e752930e0cb9d4a343852e752870a0cb9d3e1c5832e7498d0e0cb9d161c2832e4ce8d0e0cb931a442832e4c3910a0cb91522c2832e452930e0cb911a949872e4428d261cb8b52442832e2d2930e0cb8b4a343832e2d2870a0cb8b3e4c3832e2cf870a0cb8b3a1c28326a4f8d0e0c9a922343832674f8d160c99d3e2c283265c8a9160c98b5244685227d2931a1c89f1a4c3832274f87160c89d2634383225cf8d0e0c8933e1c583222d28d0e0c88b3e4c383222cba51a0c5a94a3428316a498d0a0c59f4a1c28316752930e0c59d4a34383165d28d0e0c5914a4c383164498d0e0c5911a94987 else (bif Nat.blt k 2 then 0x6a748a9160d7ab4aa42835eacba9221579f26343835e7528d0e0d79d2e445835e748a50e0d79752949835e5ce9f160d7971aa458356a4e9f160d5a92e4c68356a488d0e0d5a52e4458356946930e0d59f0e2c28356754a5260d5973e34583565c6930e0d5930e44283564469f0e0d58b524428352ace8d0e0d4ab22149875294e9f0e154a5261c583527d2931a1d49f4a1c283527528d0a0d4974a34383525cfa51a1d4973e4c88552452870a0d491263428352352930e0d48d3e1c583522d29d0a0d48b3e343834aac88d0a1d2a916442834a7d48b0a0d29d22343833eace8d0e14fab22a428b3e954910a0cfa5225c5873e943910a0cf9d4a343833e748a5260cf9d22343833e5c88d0e0cf9716442833e452930e0cf914a343833e4498d0a0cf911a4c3833e2d49d0a0ceab2e4c5853aa528d0a0cea926942833aa488d0e0cea91a7c5833a7d28d261ce974a4c383 else 0x76acfa5260daa55644f8b)) else 0
def sixthCodeChunk7 (k : Nat) : Nat :=
  bif Nat.blt k 1 then 0xbd49d4a4c2835e5c5ab1a141a916ace8d0e0ce974a349870674b933e1c583 else 0
def sixthRowID (r : Nat) : Nat :=
  let v := r-298
  (sixthRowChunk (v/64) / 2^(11*(v%64))) % (2^11)
def sixthCode (r : Nat) : Nat :=
  let v := sixthRowID r
  bif Nat.blt v 9 then (sixthCodeChunk1 ((v-0)/64) / 2^(7*((v-0)%64))) % (2^7) else
  bif Nat.blt v 56 then (sixthCodeChunk2 ((v-9)/64) / 2^(14*((v-9)%64))) % (2^14) else
  bif Nat.blt v 257 then (sixthCodeChunk3 ((v-56)/64) / 2^(21*((v-56)%64))) % (2^21) else
  bif Nat.blt v 779 then (sixthCodeChunk4 ((v-257)/64) / 2^(28*((v-257)%64))) % (2^28) else
  bif Nat.blt v 1184 then (sixthCodeChunk5 ((v-779)/64) / 2^(35*((v-779)%64))) % (2^35) else
  bif Nat.blt v 1314 then (sixthCodeChunk6 ((v-1184)/64) / 2^(42*((v-1184)%64))) % (2^42) else
  bif Nat.blt v 1319 then (sixthCodeChunk7 ((v-1314)/64) / 2^(49*((v-1314)%64))) % (2^49) else
  0
def sixthDecode : Nat → Nat → List Nat
  | 0, _ => []
  | f+1, n => bif Nat.beq n 0 then [] else (n%128)::sixthDecode f (n/128)
def sixthWitnesses (r : Nat) : List Nat := sixthDecode 8 (sixthCode r)
def sixthWitnessP (r : Nat) : Nat :=
  (bif Nat.blt r 4299 then (bif Nat.blt r 2173 then (bif Nat.blt r 1072 then (bif Nat.blt r 665 then (bif Nat.blt r 495 then (bif Nat.blt r 377 then (bif Nat.blt r 324 then (bif Nat.blt r 299 then 25 else 26) else (bif Nat.blt r 350 then 27 else 28)) else (bif Nat.blt r 434 then (bif Nat.blt r 405 then 29 else 30) else (bif Nat.blt r 464 then 31 else 32))) else (bif Nat.blt r 599 then (bif Nat.blt r 560 then (bif Nat.blt r 527 then 33 else 34) else (bif Nat.blt r 594 then 35 else 36)) else (bif Nat.blt r 621 then (bif Nat.blt r 600 then 57 else 58) else (bif Nat.blt r 643 then 59 else 60)))) else (bif Nat.blt r 857 then (bif Nat.blt r 758 then (bif Nat.blt r 711 then (bif Nat.blt r 688 then 61 else 62) else (bif Nat.blt r 734 then 63 else 64)) else (bif Nat.blt r 807 then (bif Nat.blt r 782 then 65 else 66) else (bif Nat.blt r 831 then 67 else 68))) else (bif Nat.blt r 961 then (bif Nat.blt r 908 then (bif Nat.blt r 882 then 69 else 70) else (bif Nat.blt r 934 then 71 else 72)) else (bif Nat.blt r 1016 then (bif Nat.blt r 988 then 73 else 74) else (bif Nat.blt r 1044 then 75 else 76))))) else (bif Nat.blt r 1574 then (bif Nat.blt r 1311 then (bif Nat.blt r 1188 then (bif Nat.blt r 1129 then (bif Nat.blt r 1100 then 77 else 78) else (bif Nat.blt r 1159 then 79 else 80)) else (bif Nat.blt r 1249 then (bif Nat.blt r 1219 then 81 else 82) else (bif Nat.blt r 1280 then 83 else 84))) else (bif Nat.blt r 1440 then (bif Nat.blt r 1375 then (bif Nat.blt r 1343 then 85 else 86) else (bif Nat.blt r 1407 then 87 else 88)) else (bif Nat.blt r 1506 then (bif Nat.blt r 1473 then 89 else 90) else (bif Nat.blt r 1540 then 91 else 92)))) else (bif Nat.blt r 1862 then (bif Nat.blt r 1715 then (bif Nat.blt r 1644 then (bif Nat.blt r 1609 then 93 else 94) else (bif Nat.blt r 1679 then 95 else 96)) else (bif Nat.blt r 1788 then (bif Nat.blt r 1751 then 97 else 98) else (bif Nat.blt r 1825 then 99 else 100))) else (bif Nat.blt r 2015 then (bif Nat.blt r 1938 then (bif Nat.blt r 1900 then 101 else 102) else (bif Nat.blt r 1976 then 103 else 104)) else (bif Nat.blt r 2093 then (bif Nat.blt r 2054 then 105 else 106) else (bif Nat.blt r 2133 then 107 else 108)))))) else (bif Nat.blt r 3499 then (bif Nat.blt r 2869 then (bif Nat.blt r 2509 then (bif Nat.blt r 2338 then (bif Nat.blt r 2255 then (bif Nat.blt r 2214 then 109 else 110) else (bif Nat.blt r 2297 then 111 else 112)) else (bif Nat.blt r 2423 then (bif Nat.blt r 2380 then 113 else 114) else (bif Nat.blt r 2466 then 115 else 116))) else (bif Nat.blt r 2686 then (bif Nat.blt r 2597 then (bif Nat.blt r 2553 then 117 else 118) else (bif Nat.blt r 2641 then 119 else 120)) else (bif Nat.blt r 2777 then (bif Nat.blt r 2731 then 121 else 122) else (bif Nat.blt r 2823 then 123 else 124)))) else (bif Nat.blt r 3253 then (bif Nat.blt r 3058 then (bif Nat.blt r 2963 then (bif Nat.blt r 2915 then 125 else 126) else (bif Nat.blt r 3010 then 127 else 128)) else (bif Nat.blt r 3154 then (bif Nat.blt r 3106 then 129 else 130) else (bif Nat.blt r 3203 then 131 else 132))) else (bif Nat.blt r 3399 then (bif Nat.blt r 3349 then (bif Nat.blt r 3302 then 133 else 134) else (bif Nat.blt r 3374 then 135 else 136)) else (bif Nat.blt r 3449 then (bif Nat.blt r 3424 then 137 else 138) else (bif Nat.blt r 3474 then 139 else 140))))) else (bif Nat.blt r 3899 then (bif Nat.blt r 3699 then (bif Nat.blt r 3599 then (bif Nat.blt r 3549 then (bif Nat.blt r 3524 then 141 else 142) else (bif Nat.blt r 3574 then 143 else 144)) else (bif Nat.blt r 3649 then (bif Nat.blt r 3624 then 145 else 146) else (bif Nat.blt r 3674 then 147 else 148))) else (bif Nat.blt r 3799 then (bif Nat.blt r 3749 then (bif Nat.blt r 3724 then 149 else 150) else (bif Nat.blt r 3774 then 151 else 152)) else (bif Nat.blt r 3849 then (bif Nat.blt r 3824 then 153 else 154) else (bif Nat.blt r 3874 then 155 else 156)))) else (bif Nat.blt r 4099 then (bif Nat.blt r 3999 then (bif Nat.blt r 3949 then (bif Nat.blt r 3924 then 157 else 158) else (bif Nat.blt r 3974 then 159 else 160)) else (bif Nat.blt r 4049 then (bif Nat.blt r 4024 then 161 else 162) else (bif Nat.blt r 4074 then 163 else 164))) else (bif Nat.blt r 4199 then (bif Nat.blt r 4149 then (bif Nat.blt r 4124 then 165 else 166) else (bif Nat.blt r 4174 then 167 else 168)) else (bif Nat.blt r 4249 then (bif Nat.blt r 4224 then 169 else 170) else (bif Nat.blt r 4274 then 171 else 172))))))) else (bif Nat.blt r 5899 then (bif Nat.blt r 5099 then (bif Nat.blt r 4699 then (bif Nat.blt r 4499 then (bif Nat.blt r 4399 then (bif Nat.blt r 4349 then (bif Nat.blt r 4324 then 173 else 174) else (bif Nat.blt r 4374 then 175 else 176)) else (bif Nat.blt r 4449 then (bif Nat.blt r 4424 then 177 else 178) else (bif Nat.blt r 4474 then 179 else 180))) else (bif Nat.blt r 4599 then (bif Nat.blt r 4549 then (bif Nat.blt r 4524 then 181 else 182) else (bif Nat.blt r 4574 then 183 else 184)) else (bif Nat.blt r 4649 then (bif Nat.blt r 4624 then 185 else 186) else (bif Nat.blt r 4674 then 187 else 188)))) else (bif Nat.blt r 4899 then (bif Nat.blt r 4799 then (bif Nat.blt r 4749 then (bif Nat.blt r 4724 then 189 else 190) else (bif Nat.blt r 4774 then 191 else 192)) else (bif Nat.blt r 4849 then (bif Nat.blt r 4824 then 193 else 194) else (bif Nat.blt r 4874 then 195 else 196))) else (bif Nat.blt r 4999 then (bif Nat.blt r 4949 then (bif Nat.blt r 4924 then 197 else 198) else (bif Nat.blt r 4974 then 199 else 200)) else (bif Nat.blt r 5049 then (bif Nat.blt r 5024 then 201 else 202) else (bif Nat.blt r 5074 then 203 else 204))))) else (bif Nat.blt r 5499 then (bif Nat.blt r 5299 then (bif Nat.blt r 5199 then (bif Nat.blt r 5149 then (bif Nat.blt r 5124 then 205 else 206) else (bif Nat.blt r 5174 then 207 else 208)) else (bif Nat.blt r 5249 then (bif Nat.blt r 5224 then 209 else 210) else (bif Nat.blt r 5274 then 211 else 212))) else (bif Nat.blt r 5399 then (bif Nat.blt r 5349 then (bif Nat.blt r 5324 then 213 else 214) else (bif Nat.blt r 5374 then 215 else 216)) else (bif Nat.blt r 5449 then (bif Nat.blt r 5424 then 217 else 218) else (bif Nat.blt r 5474 then 219 else 220)))) else (bif Nat.blt r 5699 then (bif Nat.blt r 5599 then (bif Nat.blt r 5549 then (bif Nat.blt r 5524 then 221 else 222) else (bif Nat.blt r 5574 then 223 else 224)) else (bif Nat.blt r 5649 then (bif Nat.blt r 5624 then 225 else 226) else (bif Nat.blt r 5674 then 227 else 228))) else (bif Nat.blt r 5799 then (bif Nat.blt r 5749 then (bif Nat.blt r 5724 then 229 else 230) else (bif Nat.blt r 5774 then 231 else 232)) else (bif Nat.blt r 5849 then (bif Nat.blt r 5824 then 233 else 234) else (bif Nat.blt r 5874 then 235 else 236)))))) else (bif Nat.blt r 6903 then (bif Nat.blt r 6299 then (bif Nat.blt r 6099 then (bif Nat.blt r 5999 then (bif Nat.blt r 5949 then (bif Nat.blt r 5924 then 237 else 238) else (bif Nat.blt r 5974 then 239 else 240)) else (bif Nat.blt r 6049 then (bif Nat.blt r 6024 then 241 else 242) else (bif Nat.blt r 6074 then 243 else 244))) else (bif Nat.blt r 6199 then (bif Nat.blt r 6149 then (bif Nat.blt r 6124 then 245 else 246) else (bif Nat.blt r 6174 then 247 else 248)) else (bif Nat.blt r 6249 then (bif Nat.blt r 6224 then 249 else 250) else (bif Nat.blt r 6274 then 251 else 252)))) else (bif Nat.blt r 6499 then (bif Nat.blt r 6399 then (bif Nat.blt r 6349 then (bif Nat.blt r 6324 then 253 else 254) else (bif Nat.blt r 6374 then 255 else 256)) else (bif Nat.blt r 6449 then (bif Nat.blt r 6424 then 257 else 258) else (bif Nat.blt r 6474 then 259 else 260))) else (bif Nat.blt r 6698 then (bif Nat.blt r 6597 then (bif Nat.blt r 6546 then 261 else 262) else (bif Nat.blt r 6647 then 263 else 264)) else (bif Nat.blt r 6800 then (bif Nat.blt r 6749 then 265 else 266) else (bif Nat.blt r 6851 then 267 else 268))))) else (bif Nat.blt r 7753 then (bif Nat.blt r 7322 then (bif Nat.blt r 7111 then (bif Nat.blt r 7007 then (bif Nat.blt r 6955 then 269 else 270) else (bif Nat.blt r 7059 then 271 else 272)) else (bif Nat.blt r 7216 then (bif Nat.blt r 7163 then 273 else 274) else (bif Nat.blt r 7269 then 275 else 276))) else (bif Nat.blt r 7536 then (bif Nat.blt r 7429 then (bif Nat.blt r 7375 then 277 else 278) else (bif Nat.blt r 7482 then 279 else 280)) else (bif Nat.blt r 7644 then (bif Nat.blt r 7590 then 281 else 282) else (bif Nat.blt r 7699 then 283 else 284)))) else (bif Nat.blt r 8197 then (bif Nat.blt r 7974 then (bif Nat.blt r 7863 then (bif Nat.blt r 7808 then 285 else 286) else (bif Nat.blt r 7918 then 287 else 288)) else (bif Nat.blt r 8085 then (bif Nat.blt r 8029 then 289 else 290) else (bif Nat.blt r 8141 then 291 else 292))) else (bif Nat.blt r 8424 then (bif Nat.blt r 8310 then (bif Nat.blt r 8254 then 293 else 294) else (bif Nat.blt r 8367 then 295 else 296)) else (bif Nat.blt r 8538 then (bif Nat.blt r 8481 then 297 else 298) else (bif Nat.blt r 8596 then 299 else 300))))))))
end Astra2.GPUnit

namespace Astra2.GPUnit
def smallWitnessBlocks : Array Nat := #[
  0x30703050307070003050305070d070003070511030003000305030b030003050305050703050307051305110307050d03050305070003050700030703050307030b030b030b030b050b03050305030003050305030003050500030b0300030503000300030503000307070d070d030003000307030b03000300050003000305,
  0x7000700070d070d0507070d070d0b000507070b070d0307030d0307030703070700030b030b030d030703130300030d0305030003070713030b0300030703000300030b03000305050d0305030b0b00030b030b0b1f030b03050b17030503000713030003000700030003070517071f0300030503000300030b030003050507,
  0x313051303130313071303130311050703070307050703070307071303070307071f030703110711031103110b2903110311071307130307070d0b290307070d03110307070d03130b29070d030d03110511030d0313070d030d030d050d0511051103070307070d030703070307050d050d03070b1f070d050d030b050d0700,
  0x300030d070d030d0305050d050d0305050d050d050d050d03170300050d0300030005070300030d050d050d0300030703000300030703000305050d03050511050d050d030505350305050b03130305050d05110305070d03170713071307130313050d05070307050d0507030703070b290313030707130313031305170317,
  0x50d03000305050703050300030703000300030b030003050b00030503050b00030503050b1f03050b1f0b1f030b030b0b00030b0305050b030503050b1f030b03050b1f030b030b0500030b1349051d051d030b05070305030b05000305030505000305031703050300071f03050300030d070d050d0300030503000300050d,
  0x30b030b0b00030d030d0d13070d030d0d130d13031d0d13030d050d050d050d050d050d030d050d050d0529050d050d050d030d030d0d13050d030d050d0b1f050d050d03050300051103050300030d0511030d030003050300030003070300051105110b1f050d0511031f030d050b030b030b0b0d030b0300050d03000300,
  0xb29070d070d0511050d070d0700070007130700050d070d0507070007000517070d071f0700070d071307130b1f0b1f0b1f071305170b1f070d0b1f0b1f0b1f05170d2507170d1307170d250517051705170517051713250b1f0d130d130b1f0d130b1f0b1f0b1f0b1f0b000b00070b0b000b000b1f050d070d030b030b030b,
  0xd250313070d0d13070d0307071f03070307070003070307071f030d0307070d03070307070d070d0307050d0307030d0511030d0307050d050d0307050d030d0307070d030d03070700050d0305050d03050305050d070d05070305030d030d0317030d030d070d070d030d03050511030d0305050d050d05110511070d0b29,
  0x307070d030d030d071f030d0307070d03070307070d03070307070d031d0307070007130307070d03070307070d03070b3d07130313030705110305071f050d030503050700030503070700031d0307070003130305072b030503050b29030503050b29030503130d130713031d070d031d03050507030503050b29072b0305,
  0x31703070b1f031703170b1f0317031717000b1f03170b1f071f0317070d03070307071f03070307072503070307071f0307030d070d0317030d070d0b1f0b1f071f071f03070b1f05110307070d03350307070d0b3d0b1f071f071f05110b1f0b1f030d0b1f030d030d070d030d030d070d0307030d070003070307070d030d,
  0x30d030d030d030d030d050d030d030d030d0b3d030d030d0713030d030d0713030d07130725031707130713071307130517071303170525031307130713031303130511071303170b47032507130b1f051107130725031703250b1f072503250b1f03170317072503250b1f0b3d0b1f0317070d03070317070d030703070b1f,
  0xb290d2503110311051111290511051103110311132503110511031d03000511031103000b290b290b290300030503000300030b0300050d050d030d050d050d030d0b3d0b0d030d030d0b290b2903000d1303000300052503000525071303130300030703000300030503000713071307250313071307130305050d050d050d,
  0x30003170b1f0b1f0300030b03000300030b03000317051105110b1f170003110b1f0511051105110511051103000d11030003000d11030003110d11032903000305030003000305030011290b2903290511051105110311132505110511051103110511053d0311031113250311031107251325031113250311031105110311,
  0x700030703070713071303070b1707130317072503170307070003070307050703070307070d031703070713071303070713030703070700030703170517031707251325031703170517031711290517132503170b2903170317170003170b1f0b1f03170b1f0b1f0b1f031f132503170317051703170317030503000317030b,
  0x300030703000307070d071f03070713071f070d070d070d0307070d03070307070d03070307070d030703070713030703070700070d0307070d03070311072f032f03110d110d13070d0d110d13071f07000311070d070d131f132507000b1f0311071f03110311071703110311071f03110713071303170713071303070713,
  0x3070713070003070307053507130307071307130313134903130307070003070307050703070307070d03350307070d070d0307030703000307030703000d250d2503250300030b03000300030b0300071f07000d59070d07000335070d071303350d4f0511031103000511030003000d4903000d110d110d11030003050300,
  0x307030707130307050703070713030b0307030b0300030b0b29030003130713031d0300030b03000300070d0300030705070307030705070307030707130307031307130313030007250300030007130300030707130713030003070300030003050300031d071307130313051d031d03130713031307130725134903130507,
  0x305051d0b1f0305051d052505250b1f0b1f05250b1f0b1f0325050d0b1f0b1f0b1f051d0725050703050b1f050b03050305050703050511050d050d051d05110305030505110305051105250305051105110511031103110b1f050d071f0b1f030b071f050b0b00050b0b3d0b1f050b0713051d050b0b290b000713050b030b,
  0xb1f110d0b1f0b1f07110b1f0b1f0b1f13250507050b0b1f0507050b0b1f0507070b0b000b3d0b1f0b65030b03050305050b03050b3d030b0507030b030b030b0305030b0b1f0529030b0b1f050d03050b1f05000305030505000305030b051d051d030b0b1f05110511071f071f0b1f050005250b1f0b1f051d17590b1f0b1f,
  0x5110b1f0b1f0511110d0b1f0b3d0b1f0529051105110b1f051105110b1f051105110511051105130513071305130529052905170713072b05130513052b07130517052b051705130513051713490513051717430b170b1f051105110b1f05110b1f0b1f0b1f05110b1f0b1f0511051107170507050707170507050705070507,
  0x51d07250525072505000507073d070d070d050707250725050707250743051d05170b3d05250517132505250725072513250507070d070d05070507070d070d070d070d050705070517051705170b1f07170b1f0b1f0b1f0b1f0b170b1f0b170b1f0b1f0b1f11710b1f0b1f05170b1f0b1f05170511071707170b1f07170b1f,
  0x50b0b000b1f050b071f050d050d0b0005000500050005000500051105110b00052505250500050d0b1f05000b1f0b0005000713070d070d05070507070d0500070d050705000507050705251325132b071307130713050b050007250713050707250713051105110713050d0511051d050d050d05110511051d07250725051d,
  0x50b030b0317051703170317050703070317070d0307030705250317030705250317031f0525031703250b1f03170317051103050317051103050305050d03050b1f03130313031f0313031303050313050d03050313050d03050713050d0713051f05130b1f05250513050d050d0511050005110b00050005130b1f050b050d,
  0x313070d030d030d070d030d030d070d0307030d070d03070307071f030d0307070d030d030d0d000317030d070d030d030d071f030d030d070d03070307070d03070307071303070307070d030703170b1f0b1f03170b2903170b29071f0317030707130b290307050b030b0307050b030b0317071f0525030b050b030b030b,
  0x3130305050b03050305050d03130305051d031307130d1d071303130b1f0b1f0313050b03050b29050b03050305050d03050b1f0b290b1f0b1f0b290b1f0305072b030503050d2503050305072b03050d250b0d030d0d250b0d030d0b1f0713030d030d070d0313030d070d0313070d070d0313030d070d030d03130b290313,
  0xd000d25070d070d070d0305070d030503050d11030503050d130305030d070d030d030d070d03170305050d030503050d13030d0305070d030d030d0b29030d030d070d030d030d0d25030d030d070d030d032b0b2b031d030d0b290b29030d0b290b290b290b290b470b47071303130b290713031303130713031303130713,
  0xd250b1f0b1f0b1f0b1f031703170b1f031703170b1f031703170b1f031703170b1f03170325132503250b1f0b1f0b1f0b1f0b1f031f0b3d0d250b1f0b1f0d250b1f0b1f0d250b1f0b1f0b1f0d250d250b1f0b1f0b1f13250b1f0b1f0b1f0b1f0b1f0b1f031d050d050d030d050d050b0305031d051703050305050d0305030d,
  0x50d050d050d030d050d050d050d030d050d0b1f030d050d0b1f070d070d070d030d050d030d070d0b1f070d030d070d0b1f070d070d032f030d070d030d030d070d030d0725071f0725030d070d030d030d070d070d030d071f030d030d0d25031f030d0717030d031f0b1f0325030d0b1f03250d490b1f031f031f0b1f0317,
  0x51d0317030d0b290317030d07170317031d073d031d031d0d3d0b29051d051d051d031d0b29051d051d051d051d051d051d051d032f051d031d031d073d031d0b290b3d031d031d0b3d031d033b051d031d0b3d0b3d0b3d0b3d0d250b3d072507250325031d07250725072507250525072507250b1f0725050d0b1f0b1f0b1f,
  0x1743074307430529050d050d072b0b290d25050d050d030d050d050d030d0743070d030d030d050d031d030d050d073d050d050d050d070d070d0d13070d070d031d031d070d050d070d050d050d070d050d050d031d070d070d0d130517031d031d050d050d031d070d050d050d0743050d050d050d03170d25051d03170317,
  0x30d030d070d070d030d0d13030d030d070d030d071f1349032b030d072b13490d25071f032b13491349071f0d1f0d1f072b0d290d35032b032b131f0b291349071f071f072b1743071f071f0529071f072b071f031d131f051d051d051d051d0529031d051d1743031d072b072b0d610d290d2b072b072b0d61072b072b0d2b,
  0x7250725072b071f07251325132507250725072b07250725071f03250725071f0d2b071f071f0d25071f0b0d030d071f0b0d030d03250b0d030d030d070d0325030d070d071f0d250d250d25030d050d030d070d0d25070d030d070d030d030d070d030d030d070d0725030d070d030d070d050d0d13030d070d030d030d070d,
  0x30d0725030d030d0725030d030d070d030d030d070d030d030d070d030d030d130d030d030d070d030d03250525072503250517072503251325132507250717132507250717072503250b17032507250725072513250717031713250717031703170d25031703171325031703171325031703250d250325072b072507250725,
  0x300030003070300032f13490b1f032f0b1f0b1f03070b1f0b1f13491349032f032f032f032f0b1f03171349136d0b17134917430517032f1349051703250325050d030d0325050d030d03251325030d030d050d0317030d050d0317031707170317031713250317132513251325032513250325032513250325032513250325,
  0x71f0305030507290305071f0b29071f03290b1f0b1f030d071f030d030d050d030d030d050d030d030d050d030d030d0b29030d030d030b0300030d030503000b290b290b290300030703000300031303000b3d0b3d073d0b3d073d0b3d0b3d0b3d0b3d0b3d0b3d032f03000b3d030003000b3d0300032f0b65032f03000307,
  0x71f0b1f071f071f0b3d071f071f0b1f071f0b1f030703000b1f030703000b1f0b1f0b1f0300071f03000300030703000b1f0b1f071f0b1f0b1f0b1f0305050b030503050b1f0b1f0300050b030003000b1f0300031f0b0d030d0300031f03000300031f0300030505070305030d070d071f071f071f071f03050b1f03050305,
  0xd1d031d0b1f031d0b1f0b1f0b1f051d0725051d0b1f051d031d0b1f0725031d071f071f031d031d050b0305071f050703050305050d0305031d0725031d031d0d25031d03050b1f030503050b1f030503050d2503050b1f0b3d0325031f052503250305050703050305050d0b3d0305050d0b1f071f0b1f0b290b290b1f0b1f,
  0xd250b3d0300071d030003000725030003251325031d0300030b03000300030b03000325132503250325051d0b1f031d0b1f031d031d0525031d0b290525031d031d0d1d031d051d051d031d031d051d031d031d0b1f0b1f0b29051d0325031d13250b1f03250b1f0b1f03250b1f031d0b3d0725031d0b3d0b1f0b1f031d0b1f,
  0xb3d0b3d0d2b0b290b290d2b0b1f0b3d0b3d0b290b290d2b0b3d0b3d0b3d0d2b0d250d250b290d250b290b290b290b290d250b290d250b290d250b290b290b29031d0b290d250b290d25071d0d25031d030703000d25030d03000d250d250d25030003070300030003070300033d073d0b3d0d25073d0b3d0d250d250d3d0d3d,
  0xb1f0343174317430343174317430343174317590b1f0b1f17430d350b1f17430d350d35174317431f3d1743137f031303001f3d031f03001f3d0b1f0b1f0300030b03000300030d03000b1f0d350b1f17430d1f0b1f0d1f0b1f0b1f0d430b1f0d1f03000b3d030003000b3d03000b1f0b1f0b1f030003130300030003130300,
  0x115903110311051103110311116103110311051d031103110b290b2903110b29031103110b1f0b1f031d0b29031103110511031d031d0b1f031103110b1f031111290b110311110d110d110d17590b291743110d0b290b1f112917430b1f0b290b290b3d0b1f0b1f0b1f0b290b290b1f0b1f0b1f0b1f0b1f0b1f0b1f0b1f0b3d,
  0x3250b290b2903251171032503250b290349034913251325132513250b291325132513250b2917430b29032513490b290b2913491149031d071d031d031d071d031d0311071d031d031d05110b1f031d0b1103110311
]
def smallWitnessCode (m pair : Nat) : Nat :=
  let v := 3*(m-5)+pair
  ((smallWitnessBlocks[v/64]?.getD 0) / 2^(16*(v%64))) % 65536
def smallWitnessQ1 (m pair : Nat) : Nat := smallWitnessCode m pair /256
def smallWitnessQ2 (m pair : Nat) : Nat := smallWitnessCode m pair %256
end Astra2.GPUnit

namespace Astra2.GPUnit


def shortCriticalRowOK (r : Nat) : Bool :=
  let P := sixthWitnessP r
  let qs := sixthWitnesses r
  decide (4≤P ∧ P≤300 ∧ ((P-1)*(P-2)≤2*(r+1) ∨
    (599≤r ∧ (225*(P-1)*(P-2)≤1196*(r+1) ∨
      (25*(P-1)≤r+1 ∧ 375*(P-1)*(P-2)≤3887*(r+1)))))) &&
  qs.all (fun q => auditPrimes.contains q) &&
  (sieveProgressions (fun q e => criticalCheckCombined q 18 e r) qs [(P,1)]).isEmpty

theorem shortCriticalRow_sound
    (hcert : ∀ q∈digitTablePrimes,digitTableOK q=true)
    (r p : ℕ) (hr0 : 298≤r) (hr1 : r≤8652) (hp4 : 4≤p) (hp300 : p≤300)
    (H : shortCriticalRowOK r=true) :
    unitRatio (3*r+1) p r≠unitRatio (3*r+1) p (r+1) := by
  let P := sixthWitnessP r
  let qs := sixthWitnesses r
  let test (q e:ℕ) := criticalCheckCombined q 18 e r
  have h' : decide (4≤P ∧ P≤300 ∧ ((P-1)*(P-2)≤2*(r+1) ∨
      (599≤r ∧ (225*(P-1)*(P-2)≤1196*(r+1) ∨
        (25*(P-1)≤r+1 ∧ 375*(P-1)*(P-2)≤3887*(r+1))))))=true ∧
      qs.all (fun q => auditPrimes.contains q)=true ∧
      (sieveProgressions test qs [(P,1)]).isEmpty=true := by
    simpa [shortCriticalRowOK,P,qs,test,Bool.and_eq_true,and_assoc] using H
  have hP := of_decide_eq_true h'.1
  by_cases hp : p<P
  · have hb : p≤P-1 := by omega
    have hc : p-1≤P-2 := by omega
    rcases hP.2.2 with hOld|⟨hr599,hNew⟩
    · exact ne_of_gt (critical_descent_dynamic r p (by omega) hp4 ((Nat.mul_le_mul hb hc).trans hOld))
    · apply ne_of_gt
      apply critical_descent_either_moment r p hr599 hp4 hp300
      rcases hNew with hM|⟨hS0,hS1⟩
      · exact Or.inl ((Nat.mul_le_mul (Nat.mul_le_mul_left 225 hb) hc).trans hM)
      · exact Or.inr ⟨(Nat.mul_le_mul_left 25 hb).trans hS0,
          (Nat.mul_le_mul (Nat.mul_le_mul_left 375 hb) hc).trans hS1⟩
  · intro heq
    have hQ (q : ℕ) (hq : q∈qs) : q∈auditPrimes :=
      List.contains_iff_mem.mp (List.all_eq_true.mp h'.2.1 q hq)
    have hret := sieveProgressions_retains test qs [(P,1)] p hp300
      (initialProgression P p (by omega) (by omega))
      (fun q hq => (auditPrimes_prime q (hQ q hq)).two_le)
      (fun q hq => criticalMass_equal_retains hcert r p q (by omega) (by omega) (hQ q hq) heq)
    rw [List.isEmpty_iff.mp h'.2.2] at hret
    rcases hret with ⟨c,hc,_⟩
    simp at hc

end Astra2.GPUnit

namespace Astra2.GPUnit


def shortSmallPairOK (m pair r s : Nat) : Bool :=
  let q1 := smallWitnessQ1 m pair
  let q2 := smallWitnessQ2 m pair
  let qs := if q2=0 then [q1] else [q1,q2]
  qs.all (fun q => auditPrimes.contains q) &&
  (sieveProgressions (fun q e => pairCheckAccess q 18 e m r s) qs [(1,1)]).isEmpty

def shortSmallRowOK (m : Nat) : Bool :=
  let c := (m+3)/3
  shortSmallPairOK m 0 (c-1) c && shortSmallPairOK m 1 (c-1) (c+1) && shortSmallPairOK m 2 c (c+1)

theorem shortSmallPair_sound
    (hcert : ∀ q∈digitTablePrimes,digitTableOK q=true)
    (m pair r s p : ℕ) (hm : m≤893) (hr : r ≤ m) (hs : s ≤ m)
    (hp : 0<p) (hp300 : p≤300) (H : shortSmallPairOK m pair r s=true) :
    unitRatio m p r≠unitRatio m p s := by
  let q1 := smallWitnessQ1 m pair
  let q2 := smallWitnessQ2 m pair
  let qs := if q2=0 then [q1] else [q1,q2]
  let test (q e:ℕ) := pairCheckAccess q 18 e m r s
  have h' : qs.all (fun q => auditPrimes.contains q)=true ∧
      (sieveProgressions test qs [(1,1)]).isEmpty=true := by
    simpa [shortSmallPairOK,q1,q2,qs,test,Bool.and_eq_true] using H
  intro heq
  have hQ (q : ℕ) (hq : q∈qs) : q∈auditPrimes :=
    List.contains_iff_mem.mp (List.all_eq_true.mp h'.1 q hq)
  have hret := sieveProgressions_retains test qs [(1,1)] p hp300
    (initialProgression 1 p (by decide) (by omega))
    (fun q hq => (auditPrimes_prime q (hQ q hq)).two_le)
    (fun q hq => physicalMass_equal_retains hcert m r s p q (by omega) hr hs hp (hQ q hq) heq)
  rw [List.isEmpty_iff.mp h'.2] at hret
  rcases hret with ⟨c,hc,_⟩
  simp at hc

theorem shortSmallRow_sound
    (hcert : ∀ q∈digitTablePrimes,digitTableOK q=true)
    (m r s p : ℕ) (hm0 : 5 ≤ m) (hm : m≤893)
    (hr0 : (m+3)/3≤r+1) (hr1 : r≤(m+3)/3+1)
    (hs0 : (m+3)/3 ≤ s+1) (hs1 : s≤(m+3)/3+1)
    (hrs : r<s) (hp : 0<p) (hp300 : p≤300)
    (hrow : shortSmallRowOK m=true) :
    unitRatio m p r≠unitRatio m p s := by
  let c := (m+3)/3
  have hc : 1≤c := by dsimp [c];omega
  have hr : r ≤ m := by omega
  have hs : s ≤ m := by omega
  have hChecks : shortSmallPairOK m 0 (c-1) c=true ∧
      shortSmallPairOK m 1 (c-1) (c+1)=true ∧ shortSmallPairOK m 2 c (c+1)=true := by
    simpa [shortSmallRowOK,Bool.and_eq_true,c,and_assoc] using hrow
  have hCases : (r=c-1 ∧ s=c) ∨ (r=c-1 ∧ s=c+1) ∨ (r=c ∧ s=c+1) := by
    dsimp [c] at *;omega
  rcases hCases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact shortSmallPair_sound hcert m 0 _ _ p hm hr hs hp hp300 hChecks.1
  · exact shortSmallPair_sound hcert m 1 _ _ p hm hr hs hp hp300 hChecks.2.1
  · exact shortSmallPair_sound hcert m 2 _ _ p hm hr hs hp hp300 hChecks.2.2

end Astra2.GPUnit

namespace Astra2.GPUnit


def shortCriticalBlock (b : Nat) : Bool :=
  let a := 298+64*b
  (List.range' a (min 64 (8653-a))).all shortCriticalRowOK

theorem unitShortCriticalVerified_of_blocks (H : ∀ b : Nat,b<131 → shortCriticalBlock b=true)
    (r : Nat) (h0 : 298≤r) (h1 : r≤8652) : shortCriticalRowOK r=true := by
  let b := (r-298)/64
  have hb : b<131 := by dsimp [b];omega
  have HV := H b hb
  unfold shortCriticalBlock at HV
  dsimp only at HV
  apply List.all_eq_true.mp HV r
  rw [List.mem_range'_1]
  dsimp [b]
  have hdiv := Nat.mod_add_div (r-298) 64
  have hrem := Nat.mod_lt (r-298) (by decide : 0<64)
  rw [Nat.min_def]
  split_ifs <;> omega

def shortSmallBlock (b : Nat) : Bool :=
  let a := 5+32*b
  (List.range' a (min 32 (894-a))).all shortSmallRowOK

theorem unitShortSmallVerified_of_blocks (H : ∀ b : Nat,b<28 → shortSmallBlock b=true)
    (m : Nat) (h0 : 5 ≤ m) (h1 : m≤893) : shortSmallRowOK m=true := by
  let b := (m-5)/32
  have hb : b<28 := by dsimp [b];omega
  have HV := H b hb
  unfold shortSmallBlock at HV
  dsimp only at HV
  apply List.all_eq_true.mp HV m
  rw [List.mem_range'_1]
  dsimp [b]
  have hdiv := Nat.mod_add_div (m-5) 32
  have hrem := Nat.mod_lt (m-5) (by decide : 0<32)
  rw [Nat.min_def]
  split_ifs <;> omega

end Astra2.GPUnit

namespace Astra2.GPUnit


theorem unit300_short_no_tie_max
    (hcert : ∀ q∈digitTablePrimes,digitTableOK q=true)
    (hSmall : ∀ m : ℕ, 5 ≤ m → m≤893 → shortSmallRowOK m=true)
    (hCritical : ∀ i : ℕ, 298 ≤ i → i≤8652 → shortCriticalRowOK i=true)
    (p m r s : ℕ) (hp300 : p≤300) (hp : 0<p) (hpmax : p<6*((m+3)/3)) (hm : 5 ≤ m)
    (hr0 : (m+3)/3≤r+1) (hr1 : r≤(m+3)/3+1)
    (hs0 : (m+3)/3 ≤ s+1) (hs1 : s≤(m+3)/3+1)
    (hrs : r<s) (heq : unitRatio m p r=unitRatio m p s) :
    ∃ t : ℕ, (m+3)/3≤t+1 ∧ t≤(m+3)/3+1 ∧ unitRatio m p r<unitRatio m p t := by
  by_cases hm' : m≤893
  · exact False.elim (shortSmallRow_sound hcert m r s p hm hm' hr0 hr1 hs0 hs1 hrs hp hp300
        (hSmall m hm hm') heq)
  · have hmLarge : 894 ≤ m := by omega
    by_cases h4 : 4≤p
    · apply window_critical_no_tie_max_short m p r s hmLarge h4 hp300 hr0 hr1 hs0 hs1 hrs heq
      intro i hi
      have hi0 : 298 ≤ i := by omega
      by_cases hi1 : i≤8652
      · rw [hi]
        exact shortCriticalRow_sound hcert i p hi0 hi1 h4 hp300 (hCritical i hi0 hi1)
      · rw [hi]
        have hI : 599 ≤ i := by omega
        have hN : 25*p ≤ i+1 := (Nat.mul_le_mul_left 25 hp300).trans (by omega)
        have hcut : 375*p*(p-1)≤3887*(i+1) :=
          (Nat.mul_le_mul (Nat.mul_le_mul_left 375 hp300) (show p-1≤299 by omega)).trans (by omega)
        exact ne_of_gt (critical_descent_sixth i p hI h4 hN hcut)
    · apply unique_window_no_tie_max m p r s hr0 hr1 hs0 hs1 hrs heq
      by_cases h1 : p=1
      · subst p
        exact window_small1_unique_short m hmLarge
      · exact window_small23_unique_short m p hmLarge (by omega)

end Astra2.GPUnit

namespace Astra2.GPUnit
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unitShortCertSerial :
    (∀ q∈digitTablePrimes,digitTableOK q=true) ∧
    (∀ b : Nat,b<131 → shortCriticalBlock b=true) ∧
    (∀ b : Nat,b<28 → shortSmallBlock b=true) := by
  refine ⟨?_,?_,?_⟩
  · intro q hq
    have H : q=3 ∨ q=5 ∨ q=7 ∨ q=11 ∨ q=13 ∨ q=17 ∨ q=19 ∨ q=23 ∨ q=29 ∨ q=31 ∨ q=37 ∨ q=41 ∨ q=43 := by simpa [digitTablePrimes] using hq
    rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel
  · intro b hb
    have J0 (v : Nat) (hl : 0≤v) (hh : v<8) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J1 (v : Nat) (hl : 8≤v) (hh : v<16) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J2 (v : Nat) (hl : 16≤v) (hh : v<24) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J3 (v : Nat) (hl : 24≤v) (hh : v<32) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J4 (v : Nat) (hl : 32≤v) (hh : v<40) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J5 (v : Nat) (hl : 40≤v) (hh : v<48) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J6 (v : Nat) (hl : 48≤v) (hh : v<56) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J7 (v : Nat) (hl : 56≤v) (hh : v<64) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J8 (v : Nat) (hl : 64≤v) (hh : v<72) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J9 (v : Nat) (hl : 72≤v) (hh : v<80) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J10 (v : Nat) (hl : 80≤v) (hh : v<88) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J11 (v : Nat) (hl : 88≤v) (hh : v<96) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J12 (v : Nat) (hl : 96≤v) (hh : v<104) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J13 (v : Nat) (hl : 104≤v) (hh : v<112) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J14 (v : Nat) (hl : 112≤v) (hh : v<120) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J15 (v : Nat) (hl : 120≤v) (hh : v<128) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J16 (v : Nat) (hl : 128≤v) (hh : v<131) : shortCriticalBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    by_cases h0 : b<8
    · exact J0 b (by omega) h0
    by_cases h1 : b<16
    · exact J1 b (by omega) h1
    by_cases h2 : b<24
    · exact J2 b (by omega) h2
    by_cases h3 : b<32
    · exact J3 b (by omega) h3
    by_cases h4 : b<40
    · exact J4 b (by omega) h4
    by_cases h5 : b<48
    · exact J5 b (by omega) h5
    by_cases h6 : b<56
    · exact J6 b (by omega) h6
    by_cases h7 : b<64
    · exact J7 b (by omega) h7
    by_cases h8 : b<72
    · exact J8 b (by omega) h8
    by_cases h9 : b<80
    · exact J9 b (by omega) h9
    by_cases h10 : b<88
    · exact J10 b (by omega) h10
    by_cases h11 : b<96
    · exact J11 b (by omega) h11
    by_cases h12 : b<104
    · exact J12 b (by omega) h12
    by_cases h13 : b<112
    · exact J13 b (by omega) h13
    by_cases h14 : b<120
    · exact J14 b (by omega) h14
    by_cases h15 : b<128
    · exact J15 b (by omega) h15
    exact J16 b (by omega) hb
  · intro b hb
    have J0 (v : Nat) (hl : 0≤v) (hh : v<8) : shortSmallBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J1 (v : Nat) (hl : 8≤v) (hh : v<16) : shortSmallBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J2 (v : Nat) (hl : 16≤v) (hh : v<24) : shortSmallBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    have J3 (v : Nat) (hl : 24≤v) (hh : v<28) : shortSmallBlock v=true := by
      interval_cases v
      all_goals decide +kernel
    by_cases h0 : b<8
    · exact J0 b (by omega) h0
    by_cases h1 : b<16
    · exact J1 b (by omega) h1
    by_cases h2 : b<24
    · exact J2 b (by omega) h2
    exact J3 b (by omega) hb

theorem unitDigitTablesVerified : ∀ q∈digitTablePrimes,digitTableOK q=true := unitShortCertSerial.1

theorem unitShortCriticalVerified (r : Nat) (h0 : 298≤r) (h1 : r≤8652) : shortCriticalRowOK r=true := unitShortCriticalVerified_of_blocks unitShortCertSerial.2.1 r h0 h1

theorem unitShortSmallVerified (r : Nat) (h0 : 5 ≤ r) (h1 : r≤893) : shortSmallRowOK r=true := unitShortSmallVerified_of_blocks unitShortCertSerial.2.2 r h0 h1
end Astra2.GPUnit

open Astra2.GPUnit
open OMA.S_arxiv_2604_14639
theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro l m r s hl300 hl hpmax hm hr0 hr1 hs0 hs1 hrs heq
  have H (j : ℕ) : x m l 1 j=unitRatio m l j := by
    simp [x,unitRatio,prefixMass,massWeight]
  rw [H r,H s] at heq
  obtain ⟨t,ht0,ht1,ht⟩ := unit300_short_no_tie_max unitDigitTablesVerified unitShortSmallVerified
    unitShortCriticalVerified l m r s hl300 hl hpmax hm hr0 hr1 hs0 hs1 hrs heq
  exact ⟨t,ht0,ht1,by simpa only [H] using ht⟩
