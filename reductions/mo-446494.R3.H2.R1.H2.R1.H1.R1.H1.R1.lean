import OMAReductions.R_mo_446494_R3_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction mo-446494.R3.H2.R1.H2.R1.H1.R1.H1.R1 of step mo-446494.R3.H2.R1.H2.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

/-
Two independent restrictions on a counterexample.

On the thirds grid, Lagrange interpolation clears denominators with
a factorial. Vanishing orders at the three residues show that the grid
and the exceptional coefficient force the central degree to be at least 33.

At infinity, use the symmetric coordinates z = 3^(n+1)s, u = a+b,
v = a-b and w' = 2*3^(n+1)w. If the three excess degrees above deg z
are ordered, they are x+y, x, y. The Vieta operation on the largest
coordinate replaces x+y with x-y, clearing denominators by z. Both
evaluation conditions are preserved with double the exponent. Thus
a positive sum of excesses descends to a tied pair and one zero.
Completing the square gives a Pell equation with a nonsquare
discriminant at the origin. When the sum was zero to begin with,
the original scale suffices and all three leading bounds are strict.
-/

namespace OMA.R_mo_446494_R3_H2_R1_H2_R1_H1_R1_H1_R1

open Polynomial Finset

/-- All four degrees coincide. The three outer leading coefficients
are each strictly larger than twice the central one in absolute value. -/
def H1 : Prop :=
  ∀ (m : ℕ) (c : ℤ) (z u v w : ℤ[X]),
    let G := fun f : ℤ[X] =>
      (∀ j : ℕ, ∃ t : ℤ, f.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (t:ℚ)) ∧
      ∀ j : ℕ, (3:ℤ)^(m+1) ∣ f.eval (3*(j:ℤ))
    (4 ≤ m ∧ ¬ (3:ℤ) ∣ c ∧ 3 ∣ z ∧ 33 ≤ z.natDegree ∧
    (∃ i : ℕ, 5 ≤ i ∧ i ≤ 2*(m-1) ∧ ¬ (3:ℤ)^(m+1-(i+1)/2) ∣ z.coeff i) ∧
    (∀ j : ℕ, ∃ v : ℤ, z.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c) ∧
    (∀ j : ℕ, (3:ℤ)^(m+2) ∣ z.eval (3*(j:ℤ))-3^m*((4+3*(j:ℤ))*c))) →
    G u → G v → G w →
    u.natDegree=z.natDegree → v.natDegree=z.natDegree → w.natDegree=z.natDegree →
    (2*z.leadingCoeff)^2 < u.leadingCoeff^2 →
    (2*z.leadingCoeff)^2 < v.leadingCoeff^2 →
    (2*z.leadingCoeff)^2 < w.leadingCoeff^2 →
    z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w) ≠ C (64*((3:ℤ)^m*c)^3)*(3*X+4)

/-- The only unbalanced case needed is a polynomial Pell equation.
Here the two long coordinates have equal degrees. The discriminant is
nonsquare at zero and has even degree and positive leading coefficient. -/
def H2 : Prop :=
  ∀ (m i : ℕ) (c : ℤ) (z u v w : ℤ[X]),
    let q := (2:ℕ)^i
    let s := z^q
    let D := w^2-4*s^2
    let G := fun f : ℤ[X] =>
      (∀ j : ℕ, ∃ t : ℤ, f.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^(m*q) * (t:ℚ)) ∧
      ∀ j : ℕ, (3:ℤ)^((m*q)+1) ∣ f.eval (3*(j:ℤ))
    (4 ≤ m ∧ ¬ (3:ℤ) ∣ c ∧ 3 ∣ z ∧ 33 ≤ z.natDegree ∧
    (∃ i : ℕ, 5 ≤ i ∧ i ≤ 2*(m-1) ∧ ¬ (3:ℤ)^(m+1-(i+1)/2) ∣ z.coeff i) ∧
    (∀ j : ℕ, ∃ v : ℤ, z.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c) ∧
    (∀ j : ℕ, (3:ℤ)^(m+2) ∣ z.eval (3*(j:ℤ))-3^m*((4+3*(j:ℤ))*c))) →
    G u → G v → G w →
    u.natDegree=v.natDegree → s.natDegree < v.natDegree → w.natDegree=s.natDegree →
    IsSquare (w.leadingCoeff^2-4*s.leadingCoeff^2) →
    ¬ IsSquare (D.eval 0) → 0 < D.leadingCoeff → Even D.natDegree →
    4*s.natDegree ≤ D.natDegree+2*v.natDegree →
    3*((2*s*u+v*w)^2-D*v^2) ≠
      4*s*(z^(3*(q-1))*(C (64*((3:ℤ)^m*c)^3)*(3*X+4))-s*(4*s^2+3*w^2))

/- At the points 0,...,d every Lagrange basis polynomial becomes integral
after multiplying by d!. Split the denominator on either side of its node. -/
lemma denLeft (i : ℕ) :
    ∏ j ∈ range i, ((i:ℤ)-j) = (i.factorial:ℤ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [prod_range_succ',Nat.factorial_succ]
    simp only [Nat.cast_succ,Nat.cast_zero,sub_zero,add_sub_add_right_eq_sub,Nat.cast_mul]
    rw [ih,mul_comm]

lemma denAt (i k : ℕ) :
    ∏ j ∈ (range (i+k+1)).erase i, ((i:ℤ)-j) =
      (-1:ℤ)^k*(i.factorial:ℤ)*(k.factorial:ℤ) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,range_add_one,erase_insert (notMem_range_self)]
    simpa using denLeft i
  | succ k ih =>
    rw [Nat.add_succ i k,range_add_one,erase_insert_of_ne (by omega : i+k+1 ≠ i),
      prod_insert (by simp),ih,Nat.factorial_succ,pow_succ]
    push_cast
    ring

lemma denDvd (d i : ℕ) (hi : i ∈ range (d+1)) :
    (∏ j ∈ (range (d+1)).erase i, ((i:ℤ)-j)) ∣ (d.factorial:ℤ) := by
  have hl : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
  have h := denAt i (d-i)
  rw [Nat.add_sub_of_le hl] at h
  rw [h]
  have hv : (d.choose i:ℤ)*i.factorial*(d-i).factorial = (d.factorial:ℤ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
  refine ⟨(-1:ℤ)^(d-i)*d.choose i,?_⟩
  have hp : ((-1:ℤ)^(d-i))^2=1 := by rw [← pow_mul,mul_comm,pow_mul];simp
  linear_combination -hv-(d.choose i:ℤ)*i.factorial*(d-i).factorial*hp

lemma basisIntegral (d i : ℕ) (hi : i ∈ range (d+1)) :
    ∃ p : ℤ[X], C (d.factorial:ℚ) * Lagrange.basis (range (d+1)) (fun j : ℕ => (j:ℚ)) i =
      p.map (Int.castRingHom ℚ) := by
  obtain ⟨v,hv⟩ := denDvd d i hi
  have h : (d.factorial:ℚ) = (∏ j ∈ (range (d+1)).erase i, ((i:ℚ)-j))*(v:ℚ) := by
    have he := congrArg (fun x : ℤ => (x:ℚ)) hv
    push_cast at he
    exact he
  have hn : (∏ j ∈ (range (d+1)).erase i, ((i:ℚ)-j)) ≠ 0 := by
    intro hd
    rw [hd,zero_mul] at h
    exact (Nat.cast_ne_zero.mpr d.factorial_ne_zero) h
  refine ⟨C v * ∏ j ∈ (range (d+1)).erase i, ((X:ℤ[X])-C (j:ℤ)),?_⟩
  unfold Lagrange.basis Lagrange.basisDivisor
  rw [prod_mul_distrib,← map_prod,prod_inv_distrib,← mul_assoc,← map_mul,h,
    mul_right_comm,mul_inv_cancel₀ hn,one_mul]
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_prod,Polynomial.map_sub,
    Polynomial.map_X]
  simp only [eq_intCast,Int.cast_natCast]

lemma clearValues (d m : ℕ) (f : ℚ[X]) (hd : f.natDegree ≤ d)
    (h : ∀ i : ℕ, ∃ u : ℤ, f.eval (i:ℚ) = 3^m*(u:ℚ)) :
    ∃ p : ℤ[X], C (d.factorial:ℚ) * f = 3^m*p.map (Int.castRingHom ℚ) := by
  have hi : Set.InjOn (fun j : ℕ => (j:ℚ)) (↑(range (d+1))) :=
    fun _ _ _ _ e => Nat.cast_injective (R:=ℚ) e
  have hf : f.degree < ↑(range (d+1)).card := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show f.natDegree < d+1 by omega))
  have h' (i : ℕ) (hh : i ∈ range (d+1)) :
      ∃ q : ℤ[X], C (d.factorial:ℚ)*(C (f.eval (i:ℚ))*
        Lagrange.basis (range (d+1)) (fun j : ℕ => (j:ℚ)) i) =
        3^m*q.map (Int.castRingHom ℚ) := by
    obtain ⟨p,hp⟩ := basisIntegral d i hh
    obtain ⟨u,hu⟩ := h i
    refine ⟨C u*p,?_⟩
    rw [mul_left_comm,hp,hu,map_mul,map_pow,map_ofNat,Polynomial.map_mul,
      Polynomial.map_C,eq_intCast,mul_assoc]
  choose! q hq using h'
  refine ⟨∑ i ∈ range (d+1), q i,?_⟩
  rw [Lagrange.eq_interpolate hi hf,Lagrange.interpolate_apply,Finset.mul_sum,
    Polynomial.map_sum,Finset.mul_sum]
  exact sum_congr rfl hq

/- Apply interpolation on the thirds grid. Subtract the prescribed affine
part first to gain one additional factor of three above degree one. -/
lemma coeff_substitute (u : ℚ[X]) (r : ℚ) (i : ℕ) :
    (u.comp (C r*X)).coeff i = r^i*u.coeff i := by
  induction u using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp,coeff_add,hf,hg,coeff_add,mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,
      ← map_pow,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_X_pow]
    split <;> simp_all [mul_comm]

lemma gridCoeff (u : ℤ[X]) (m d i : ℕ) (hd : u.natDegree ≤ d)
    (hg : ∀ j : ℕ, ∃ v : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m*(v:ℚ)) :
    (3:ℤ)^(m+i) ∣ d.factorial * u.coeff i := by
  let f := (u.map (Int.castRingHom ℚ)).comp (C (1/3)*X)
  have hdeg : f.natDegree ≤ d := by
    apply natDegree_comp_le.trans
    have hp := natDegree_C_mul_le (1/3:ℚ) X
    rw [natDegree_X] at hp
    exact (Nat.mul_le_mul (natDegree_map_le.trans hd) hp).trans (by simp)
  have he (j : ℕ) : ∃ v : ℤ, f.eval (j:ℚ)=(3:ℚ)^m*(v:ℚ) := by
    dsimp only [f]
    rw [eval_comp,eval_mul,eval_C,eval_X,show 1/3*(j:ℚ)=j/3 by ring,eval_map]
    exact hg j
  obtain ⟨a,ha⟩ := clearValues d m f hdeg he
  have hh := congrArg (fun z : ℚ[X] => z.coeff i) ha
  dsimp only [f] at hh
  rw [coeff_C_mul,coeff_substitute,coeff_map,← map_ofNat (C : ℚ →+* ℚ[X]) 3,← map_pow,
    coeff_C_mul,coeff_map,eq_intCast,eq_intCast] at hh
  refine ⟨a.coeff i,?_⟩
  have h : (d.factorial:ℚ)*(u.coeff i:ℚ)=3^(m+i)*(a.coeff i:ℚ) := by
    rw [div_pow,one_pow] at hh
    rw [pow_add]
    field_simp at hh
    linear_combination hh
  exact_mod_cast h

lemma slopeFactorial (s : ℤ[X]) (p d i : ℕ) (c : ℤ) (hd : s.natDegree ≤ d)
    (hd' : 1 ≤ d) (hi : 2 ≤ i) (hs : (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c)) :
    (3:ℤ)^(p+1+i) ∣ d.factorial * s.coeff i := by
  let a := (3:ℤ)^p*c
  let f : ℤ[X] := s-(C (3*a)*X+C (4*a))
  have hf : f.natDegree ≤ d := by
    refine (natDegree_sub_le _ _).trans (max_le hd ?_)
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X];exact hd'))
      (by rw [natDegree_C];omega)
  have hc : f.coeff i = s.coeff i := by
    dsimp only [f]
    simp only [coeff_sub,coeff_add,coeff_C,coeff_C_mul,coeff_X,
      if_neg (show ¬ i = 0 by omega),if_neg (show ¬ 1 = i by omega),mul_zero,add_zero,sub_zero]
  rw [← hc]
  apply gridCoeff f (p+1) d i hf
  intro j
  obtain ⟨v,hv,t,ht⟩ := hs j
  refine ⟨t,?_⟩
  dsimp only [f,a]
  rw [eval₂_sub,hv,eval₂_add,eval₂_mul,eval₂_X,eval₂_C,eval₂_C,eq_intCast,eq_intCast]
  have ht' := congrArg (fun u : ℤ => (u:ℚ)) ht
  push_cast at ht' ⊢
  rw [pow_succ]
  linear_combination (3:ℚ)^p*ht'

lemma unitSlope (s : ℤ[X]) (p d i : ℕ) (c : ℤ) (hd : s.natDegree ≤ d)
    (hd' : 1 ≤ d) (hi : 2 ≤ i) (hs : (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c))
    (hn : ¬ 3 ∣ s.coeff i) :
    (3:ℤ)^(p+1+i) ∣ d.factorial :=
  Int.prime_three.pow_dvd_of_dvd_mul_right _ hn (slopeFactorial s p d i c hd hd' hi hs)

lemma fact32 : ¬ (3:ℤ)^15 ∣ Nat.factorial 32 := by decide +kernel

private abbrev RF := (ZMod 3)[X]
private noncomputable def rem3 : ℤ[X] →+* RF := mapRingHom (Int.castRingHom (ZMod 3))

lemma coeffRem (s : ℤ[X]) (i : ℕ) : (rem3 s).coeff i = 0 ↔ 3 ∣ s.coeff i := by
  change (s.map _).coeff i=0 ↔ _
  rw [coeff_map,eq_intCast]
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (s.coeff i) 3)

lemma residueWeight (s : ℤ[X]) (p : ℕ) (c : ℤ) (hs : (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c))
    (hd : s.natDegree ≤ 32) (r : ℕ) (hr : 1 ≤ r) (hp : 13 ≤ p+r) :
    (rem3 s).natDegree ≤ r := by
  by_contra! h
  have hz : rem3 s ≠ 0 := by rintro e;rw [e,natDegree_zero] at h;omega
  have hn : ¬ 3 ∣ s.coeff (rem3 s).natDegree := by
    rw [← coeffRem,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hz
  exact fact32 (dvd_trans (pow_dvd_pow (3:ℤ) (by omega : 15 ≤ p+1+(rem3 s).natDegree))
    (unitSlope s p 32 _ c hd (by decide) (by omega) hs hn))

/- Triple roots at all three residues and a fourth vanishing coefficient
at zero raise the degree required of a nonzero residue polynomial. -/
open OMA.R_mo_446494_R3_H2_R1_H2_R1_H1_R1 (expandFour expandFive)

lemma gridUnit (s : ℤ[X]) (p : ℕ) (c : ℤ) (hp : 3 ≤ p)
    (hs : (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c)) (j : ℕ) :
    27 ∣ s.eval (j:ℤ) := by
  obtain ⟨v,hv,_⟩ := hs (3*j)
  have he := eval₂_at_apply (p:=s) (Int.castRingHom ℚ) (j:ℤ)
  rw [eq_intCast,Int.cast_natCast,eq_intCast] at he
  rw [show (((3*j:ℕ):ℚ)/3)=(j:ℚ) by push_cast;ring,he] at hv
  have h : s.eval (j:ℤ)=3^p*v := by exact_mod_cast hv
  rw [h]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (3:ℤ) hp) _

lemma shifts (u : ℤ[X]) (h0 : 27 ∣ u.eval 0) (h3 : 27 ∣ u.eval 3) (h6 : 27 ∣ u.eval 6) :
    (3:ℤ) ∣ u.coeff 0 ∧ 3 ∣ u.coeff 1 ∧ 3 ∣ u.coeff 2 := by
  have h := congrArg (eval 3) (expandFour u)
  have k := congrArg (eval 6) (expandFour u)
  simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X,coeff_zero_eq_eval_zero] at h k ⊢
  omega

lemma shiftCube (s : ℤ[X]) (g : ∀ j : ℕ, 27 ∣ s.eval (j:ℤ)) (k : ℕ) :
    (X-C (k:ZMod 3))^3 ∣ rem3 s := by
  have h := shifts (taylor (k:ℤ) s)
    (by simpa [taylor_eval] using g k) (by simpa [taylor_eval] using g (3+k))
    (by simpa [taylor_eval] using g (6+k))
  rw [X_sub_C_pow_dvd_iff]
  have e : (rem3 s).comp (X+C (k:ZMod 3))=rem3 (taylor (k:ℤ) s) := by
    change (s.map (Int.castRingHom (ZMod 3))).comp _ =
      (taylor (k:ℤ) s).map (Int.castRingHom (ZMod 3))
    rw [taylor_apply,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,
      Polynomial.map_C,eq_intCast,Int.cast_natCast]
  rw [e,X_pow_dvd_iff]
  intro i hi
  rw [coeffRem]
  interval_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

lemma shiftFourth (s : ℤ[X]) (p : ℕ) (c : ℤ) (hp : 3 ≤ p)
    (h : (∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c))) : 3 ∣ s.coeff 3 := by
  have h' (j : ℕ) : 243 ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c) :=
    dvd_trans (pow_dvd_pow (3:ℤ) (by omega : 5 ≤ p+2)) (h j)
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  have h3 := h' 3
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,mul_zero,mul_one,add_zero,
    show (3:ℤ)*2=6 by decide,show (3:ℤ)*3=9 by decide] at h0 h1 h2 h3
  have d : 243 ∣ s.eval 9-3*s.eval 6+3*s.eval 3-s.eval 0 := by
    obtain ⟨a,ha⟩ := h0
    obtain ⟨b,hb⟩ := h1
    obtain ⟨e,he⟩ := h2
    obtain ⟨f,hf⟩ := h3
    exact ⟨f-3*e+3*b-a,by linear_combination hf-3*he+3*hb-ha⟩
  have e1 := congrArg (eval 3) (expandFive s)
  have e2 := congrArg (eval 6) (expandFive s)
  have e3 := congrArg (eval 9) (expandFive s)
  simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X,coeff_zero_eq_eval_zero] at e1 e2 e3
  omega

lemma rootProduct (s : ℤ[X]) (g : ∀ j : ℕ, 27 ∣ s.eval (j:ℤ)) :
    (X^9-X^3 : RF) ∣ rem3 s := by
  have h0 := shiftCube s g 0
  have h1 := shiftCube s g 1
  have h2 := shiftCube s g 2
  rw [Nat.cast_zero] at h0
  rw [Nat.cast_one] at h1
  rw [Nat.cast_ofNat] at h2
  have pair (a b : ZMod 3) (h : a ≠ b) : IsCoprime ((X-C a)^3) ((X-C b)^3) :=
    (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))).pow
  have d := ((pair 0 2 (by decide)).mul_left (pair 1 2 (by decide))).mul_dvd
    ((pair 0 1 (by decide)).mul_dvd h0 h1) h2
  have ep : (X-C (0:ZMod 3))^3*(X-C 1)^3*(X-C 2)^3=X^9-X^3 := by
    rw [map_zero,map_one,show (2:ZMod 3)= -1 by decide,map_neg,map_one]
    have h3 : (3:RF)=0 := by rw [← map_ofNat (C : ZMod 3 →+* RF) 3,show (3:ZMod 3)=0 by decide,map_zero]
    linear_combination (-X^7+X^5)*h3
  rwa [ep] at d

lemma residueDegree (s : ℤ[X]) (p : ℕ) (c : ℤ) (hp : 3 ≤ p) (hs0 : ¬ 3 ∣ s)
    (hs : (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c)) (ht : (∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c))) :
    10 ≤ (rem3 s).natDegree ∧
    (∀ i : ℕ, 5 ≤ i → i ≤ 6 → ¬ 3 ∣ s.coeff i → 11 ≤ (rem3 s).natDegree) := by
  have hn : rem3 s ≠ 0 := by
    intro he
    apply hs0
    rw [show (3:ℤ[X])=C 3 by simp,C_dvd_iff_dvd_coeff]
    intro i
    rw [← coeffRem,he,coeff_zero]
  obtain ⟨q,hq⟩ := rootProduct s (gridUnit s p c hp hs)
  have hz : q ≠ 0 := by rintro rfl;rw [mul_zero] at hq;exact hn hq
  have hX : (X^9-X^3:RF).natDegree=9 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow,natDegree_X_pow];decide),natDegree_X_pow]
  have hx : (X^9-X^3:RF) ≠ 0 := by intro he;rw [he,natDegree_zero] at hX;omega
  have hd : (rem3 s).natDegree = 9+q.natDegree := by rw [hq,natDegree_mul hx hz,hX]
  have h (i : ℕ) (hi : i<6) : (rem3 s).coeff (i+3) = -q.coeff i := by
    rw [hq,sub_mul,coeff_sub,coeff_X_pow_mul',if_neg (by omega),coeff_X_pow_mul,zero_sub]
  constructor
  · have hc := (coeffRem s 3).mpr (shiftFourth s p c hp ht)
    have he : q.coeff 0 = 0 := by
      have h0 := h 0 (by decide)
      rw [show 0+3=3 by rfl,hc,eq_neg_iff_add_eq_zero,zero_add] at h0
      exact h0
    have hp' : q.natDegree ≠ 0 := fun e => leadingCoeff_ne_zero.mpr hz (by rw [← coeff_natDegree,e,he])
    omega
  · intro i hi hj hc
    by_contra! h'
    apply hc
    rw [← coeffRem,show i=i-3+3 by omega,h _ (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega),neg_zero]

/- In degree at most 32 we have only fourteen factors of three in d!.
For p = 3 the exceptional index is 5 or 6, so we need the stronger bound
on the degree of the residue. For larger p the basic bound suffices. -/
lemma degree33 (s : ℤ[X]) (p : ℕ) (c : ℤ) (hp : 3 ≤ p) (hs0 : ¬ 3 ∣ s)
    (hi : (∃ i : ℕ, 5 ≤ i ∧ i ≤ 2*p ∧ ¬ (3:ℤ)^(p+1-(i+1)/2) ∣ s.coeff i))
    (hs : (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c)) (ht : (∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c))) :
    33 ≤ s.natDegree := by
  by_contra! hd
  obtain ⟨hmin,hunit⟩ := residueDegree s p c hp hs0 hs ht
  by_cases hp' : p=3
  · subst p
    obtain ⟨i,h1,h2,h3⟩ := hi
    rw [show 3+1-(i+1)/2=1 by omega,pow_one] at h3
    have h4 := hunit i h1 h2 h3
    have h5 := residueWeight s 3 c hs (by omega) 10 (by decide) (by decide)
    omega
  · have h := residueWeight s p c hs (by omega) 9 (by decide) (by omega)
    omega

/- Degrees at infinity. Top coefficients of squares cannot cancel in
a positive weighted sum. -/
lemma square_top (f : ℤ[X]) (m : ℕ) (h : f.natDegree ≤ m) :
    (f^2).coeff (2*m) = f.coeff m ^ 2 := by
  rcases h.eq_or_lt with h|h
  · subst m
    rw [two_mul,sq,coeff_mul_degree_add_degree,coeff_natDegree,sq]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow];omega),
        coeff_eq_zero_of_natDegree_lt h,zero_pow (by decide : 2 ≠ 0)]

lemma four_top (s u v w : ℤ[X]) (m : ℕ) (hs : s ≠ 0)
    (hm : m = max (max s.natDegree u.natDegree) (max v.natDegree w.natDegree)) :
    (4*s^2+3*(u^2+v^2+w^2)).natDegree = 2*m ∧
    0 < (4*s^2+3*(u^2+v^2+w^2)).leadingCoeff := by
  have h (f : ℤ[X]) (hf : f.natDegree ≤ m) (hc : f.coeff m = 0) :
      f.natDegree < m ∨ f=0 := by
    rcases hf.eq_or_lt with r|r
    · rw [← r,coeff_natDegree] at hc
      exact Or.inr (by_contra fun hn => leadingCoeff_ne_zero.mpr hn hc)
    · exact Or.inl r
  have hv : 0 < (4*s^2+3*(u^2+v^2+w^2)).coeff (2*m) := by
    rw [← map_ofNat (C : ℤ →+* ℤ[X]) 4,← map_ofNat (C : ℤ →+* ℤ[X]) 3,coeff_add,
      coeff_C_mul,coeff_C_mul,coeff_add,coeff_add,square_top s m (by omega),
      square_top u m (by omega),square_top v m (by omega),square_top w m (by omega)]
    by_cases cs : s.coeff m=0
    · have ls := (h s (by omega) cs).resolve_right hs
      by_cases cu : u.coeff m=0
      · have lu : u.natDegree < m := by
          rcases h u (by omega) cu with a|rfl
          · exact a
          · rw [natDegree_zero];omega
        by_cases cv : v.coeff m=0
        · have lv : v.natDegree < m := by
            rcases h v (by omega) cv with a|rfl
            · exact a
            · rw [natDegree_zero];omega
          have cw : w.coeff m ≠ 0 := by
            intro e
            rcases h w (by omega) e with a|rfl
            · omega
            · rw [natDegree_zero] at hm;omega
          positivity
        · positivity
      · positivity
    · positivity
  have hd : (4*s^2+3*(u^2+v^2+w^2)).natDegree=2*m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ hv.ne'
    rw [← map_ofNat (C : ℤ →+* ℤ[X]) 4,← map_ofNat (C : ℤ →+* ℤ[X]) 3]
    apply le_trans (natDegree_add_le _ _)
    refine max_le ((natDegree_C_mul_le _ _).trans ?_) ((natDegree_C_mul_le _ _).trans ?_)
    · rw [natDegree_pow];omega
    · apply le_trans (natDegree_add_le _ _)
      apply max_le
      · apply le_trans (natDegree_add_le _ _)
        simp only [natDegree_pow]
        omega
      · rw [natDegree_pow];omega
  exact ⟨hd,by rwa [← hd,coeff_natDegree] at hv⟩

lemma affineDegree (k : ℤ) (hk : k ≠ 0) : (C k*(3*X+4:ℤ[X])).natDegree=1 := by
  have hd : (3*X+4:ℤ[X]).natDegree=1 := by
    rw [← map_ofNat (C : ℤ →+* ℤ[X]) 3,← map_ofNat (C : ℤ →+* ℤ[X]) 4,
      natDegree_linear (by decide)]
  have hn : (3*X+4:ℤ[X]) ≠ 0 := fun h => by rw [h,natDegree_zero] at hd;omega
  rw [natDegree_mul (C_ne_zero.mpr hk) hn,natDegree_C,zero_add,hd]

/- Vieta in the first coordinate, clearing the denominator by the centre.
The new centre is z² and the right side acquires the factor z³. -/
lemma transform (z u v w r : ℤ[X])
    (h : z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=r) :
    z^2*(4*(z^2)^2+3*((-(z*u)-v*w)^2+(z*v)^2+(z*w)^2))+
      3*((-(z*u)-v*w)*(z*v)*(z*w))=z^3*r := by
  linear_combination z^3*h

lemma exactDegrees (z u v w r : ℤ[X]) (hz : 0 < z.natDegree)
    (hr : r.natDegree < 3*z.natDegree)
    (h : z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=r) :
    u.natDegree+v.natDegree+w.natDegree =
      z.natDegree+2*max (max z.natDegree u.natDegree) (max v.natDegree w.natDegree) := by
  have hz' : z ≠ 0 := fun h => by rw [h,natDegree_zero] at hz;omega
  obtain ⟨hd,hL⟩ := four_top z u v w _ hz' rfl
  have hf := natDegree_mul hz' (leadingCoeff_ne_zero.mp hL.ne')
  rw [hd] at hf
  have hg : 3*(u*v*w) = r-z*(4*z^2+3*(u^2+v^2+w^2)) := by linear_combination h
  have hd' := congrArg natDegree hg
  rw [natDegree_sub_eq_right_of_natDegree_lt (by omega)] at hd'
  have hn : u*v*w ≠ 0 := by
    intro h'
    rw [h',mul_zero,natDegree_zero] at hd';omega
  obtain ⟨hab,hw⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hab
  rw [natDegree_mul (by norm_num : (3:ℤ[X]) ≠ 0) hn,natDegree_ofNat,zero_add,
    natDegree_mul hab hw,natDegree_mul hu hv,hf] at hd'
  exact hd'

lemma transformDegree (z u v w r : ℤ[X]) (hz : 0 < z.natDegree)
    (hr : r.natDegree < 3*z.natDegree)
    (h : z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=r)
    (huv : v.natDegree ≤ u.natDegree) (hvw : w.natDegree ≤ v.natDegree) :
    (-(z*u)-v*w).natDegree+u.natDegree=z.natDegree+2*v.natDegree := by
  have hz' : z ≠ 0 := fun h => by rw [h,natDegree_zero] at hz;omega
  have hd := exactDegrees z u v w r hz hr h
  obtain ⟨he,hL⟩ := four_top z 0 v w _ hz' rfl
  rw [natDegree_zero,show max (max z.natDegree 0) (max v.natDegree w.natDegree) = v.natDegree by omega,
    zero_pow (by decide : 2 ≠ 0),zero_add] at he
  rw [zero_pow (by decide : 2 ≠ 0),zero_add] at hL
  have hf := natDegree_mul hz' (leadingCoeff_ne_zero.mp hL.ne')
  rw [he] at hf
  have hi : 3*((-(z*u)-v*w)*u)=z*(4*z^2+3*(v^2+w^2))-r := by linear_combination -h
  have hq := congrArg natDegree hi
  rw [natDegree_sub_eq_left_of_natDegree_lt (by omega),hf] at hq
  have hn : (-(z*u)-v*w)*u ≠ 0 := by
    intro h'
    rw [h',mul_zero,natDegree_zero] at hq;omega
  obtain ⟨hx,hu⟩ := mul_ne_zero_iff.mp hn
  rw [natDegree_mul (by norm_num : (3:ℤ[X]) ≠ 0) hn,natDegree_ofNat,zero_add,natDegree_mul hx hu] at hq
  exact hq

/- The three outer coordinates have the same two evaluation constraints.
Both survive the homogeneous Vieta operation. -/
private def onGrid (m : ℕ) (u : ℤ[X]) : Prop :=
  ∀ j : ℕ, ∃ v : ℤ, u.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (v:ℚ)

private def contrast (m : ℕ) (u : ℤ[X]) : Prop :=
  onGrid m u ∧ ∀ j : ℕ, (3:ℤ)^(m+1) ∣ u.eval (3*(j:ℤ))

lemma onGrid.mul {m n : ℕ} {u v : ℤ[X]} (hu : onGrid m u) (hv : onGrid n v) :
    onGrid (m+n) (u*v) := by
  intro j
  obtain ⟨x,hx⟩ := hu j
  obtain ⟨y,hy⟩ := hv j
  refine ⟨x*y,?_⟩
  rw [eval₂_mul,hx,hy,Int.cast_mul,pow_add]
  ring

lemma onGrid.eval_dvd {m : ℕ} {u : ℤ[X]} (hu : onGrid m u) (j : ℕ) :
    (3:ℤ)^m ∣ u.eval (3*(j:ℤ)) := by
  obtain ⟨v,hv⟩ := hu (9*j)
  rw [show ((↑(9*j : ℕ):ℚ)/3) = Int.castRingHom ℚ (3*(j:ℤ)) by simp; ring,
    eval₂_at_apply,eq_intCast] at hv
  exact ⟨v,Int.cast_injective (α:=ℚ) (by push_cast;exact hv)⟩

lemma contrast.scale {m n : ℕ} {u v : ℤ[X]} (hu : onGrid m u) (hv : contrast n v) :
    contrast (m+n) (u*v) := by
  refine ⟨hu.mul hv.1, fun j => ?_⟩
  rw [eval_mul,add_assoc,pow_add]
  exact mul_dvd_mul (hu.eval_dvd j) (hv.2 j)

lemma contrast.add {m : ℕ} {u v : ℤ[X]} (hu : contrast m u) (hv : contrast m v) :
    contrast m (u+v) := by
  constructor
  · intro j
    obtain ⟨x,hx⟩ := hu.1 j
    obtain ⟨y,hy⟩ := hv.1 j
    exact ⟨x+y,by rw [eval₂_add,hx,hy,Int.cast_add,mul_add]⟩
  · intro j
    rw [eval_add]
    exact dvd_add (hu.2 j) (hv.2 j)

lemma contrast.neg {m : ℕ} {u : ℤ[X]} (hu : contrast m u) : contrast m (-u) := by
  constructor
  · intro j
    obtain ⟨x,hx⟩ := hu.1 j
    exact ⟨-x,by rw [eval₂_neg,hx,Int.cast_neg,mul_neg]⟩
  · intro j
    rw [eval_neg]
    exact dvd_neg.mpr (hu.2 j)

lemma contrast.flip {m : ℕ} {z u v w : ℤ[X]} (hz : onGrid m z)
    (hu : contrast m u) (hv : contrast m v) (hw : contrast m w) :
    contrast (m+m) (-(z*u)-v*w) := by
  rw [sub_eq_add_neg]
  exact (contrast.scale hz hu).neg.add (contrast.scale hv.1 hw).neg

lemma sortTriple {m : ℕ} {z u v w r : ℤ[X]}
    (hu : contrast m u) (hv : contrast m v) (hw : contrast m w)
    (h : z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=r) :
    ∃ a b c : ℤ[X], contrast m a ∧ contrast m b ∧ contrast m c ∧
      b.natDegree ≤ a.natDegree ∧ c.natDegree ≤ b.natDegree ∧
      a.natDegree+b.natDegree+c.natDegree = u.natDegree+v.natDegree+w.natDegree ∧
      z*(4*z^2+3*(a^2+b^2+c^2))+3*(a*b*c)=r := by
  rcases le_total v.natDegree u.natDegree with h₁|h₁
  · rcases le_total w.natDegree v.natDegree with h₂|h₂
    · exact ⟨u,v,w,hu,hv,hw,h₁,h₂,rfl,h⟩
    · rcases le_total w.natDegree u.natDegree with h₃|h₃
      · exact ⟨u,w,v,hu,hw,hv,h₃,h₂,by omega,by linear_combination h⟩
      · exact ⟨w,u,v,hw,hu,hv,h₃,h₁,by omega,by linear_combination h⟩
  · rcases le_total w.natDegree u.natDegree with h₂|h₂
    · exact ⟨v,u,w,hv,hu,hw,h₁,h₂,by omega,by linear_combination h⟩
    · rcases le_total w.natDegree v.natDegree with h₃|h₃
      · exact ⟨v,w,u,hv,hw,hu,h₃,h₂,by omega,by linear_combination h⟩
      · exact ⟨w,v,u,hw,hv,hu,h₃,h₁,by omega,by linear_combination h⟩

/- In descending degree order the three excesses above deg z have the
form x+y, x, y. A move changes them to x-y, x, y. Minimise their sum
among admissible triples with positive sum. -/
lemma dropSum {z u v w r : ℤ[X]} (hz : 0 < z.natDegree)
    (hr : r.natDegree < 3*z.natDegree)
    (h : z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=r)
    (huv : v.natDegree ≤ u.natDegree) (hvw : w.natDegree ≤ v.natDegree)
    (hw : z.natDegree < w.natDegree) :
    (-(z*u)-v*w).natDegree+(z*v).natDegree+(z*w).natDegree-3*(z^2).natDegree <
      u.natDegree+v.natDegree+w.natDegree-3*z.natDegree := by
  have hd := exactDegrees z u v w r hz hr h
  have hx := transformDegree z u v w r hz hr h huv hvw
  have hv := natDegree_mul_le (p:=z) (q:=v)
  have ht := natDegree_mul_le (p:=z) (q:=w)
  rw [natDegree_pow]
  omega

lemma descended (P : ℤ[X] → ℤ[X] → ℕ → Prop)
    (step : ∀ z r m, P z r m → P (z^2) (z^3*r) (m+m))
    {z u v w r : ℤ[X]} {m : ℕ} (hp : P z r m)
    (hz : 0 < z.natDegree) (hr : r.natDegree < 3*z.natDegree)
    (hg : onGrid m z) (hu : contrast m u) (hv : contrast m v) (hw : contrast m w)
    (h : z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=r) :
    3*z.natDegree < u.natDegree+v.natDegree+w.natDegree →
    ∃ (s a b c t : ℤ[X]) (n : ℕ), P s t n ∧ t.natDegree < 3*s.natDegree ∧
      contrast n a ∧ contrast n b ∧ contrast n c ∧
      a.natDegree=b.natDegree ∧ s.natDegree < b.natDegree ∧ c.natDegree=s.natDegree ∧
      s*(4*s^2+3*(a^2+b^2+c^2))+3*(a*b*c)=t := by
  intro hbig
  classical
  let B (l : ℕ) := ∃ (s a b c t : ℤ[X]) (n : ℕ), P s t n ∧
    0 < s.natDegree ∧ t.natDegree < 3*s.natDegree ∧
    onGrid n s ∧ contrast n a ∧ contrast n b ∧ contrast n c ∧
    s*(4*s^2+3*(a^2+b^2+c^2))+3*(a*b*c)=t ∧
    3*s.natDegree < a.natDegree+b.natDegree+c.natDegree ∧
    a.natDegree+b.natDegree+c.natDegree-3*s.natDegree=l
  have hB : ∃ l, B l := ⟨_,z,u,v,w,r,m,hp,hz,hr,hg,hu,hv,hw,h,hbig,rfl⟩
  obtain ⟨s,x,y,f,t,n,hs,hsd,htd,hsg,hx,hy,hf,he,hlg,hl⟩ := Nat.find_spec hB
  obtain ⟨a,b,c,ha,hb,hc,hab,hbc,hdeg,he'⟩ := sortTriple hx hy hf he
  have hm := exactDegrees s a b c t hsd htd he'
  by_cases hsc : s.natDegree < c.natDegree
  · have hd := dropSum hsd htd he' hab hbc hsc
    rw [hdeg,hl] at hd
    refine False.elim ((Nat.find_min hB hd) ⟨s^2,-(s*a)-b*c,s*b,s*c,s^3*t,n+n,
      step s t n hs,?_,?_,?_,contrast.flip hsg ha hb hc,contrast.scale hsg hb,
      contrast.scale hsg hc,transform s a b c t he',?_,rfl⟩)
    · rw [natDegree_pow];omega
    · refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [natDegree_pow,natDegree_pow];omega
    · rw [sq];exact hsg.mul hsg
    · have hs' : s ≠ 0 := by intro h;rw [h,natDegree_zero] at hsd;omega
      have hb' : b ≠ 0 := by intro h;rw [h,natDegree_zero] at hbc;omega
      have hc' : c ≠ 0 := by intro h;rw [h,natDegree_zero] at hsc;omega
      have hh := transformDegree s a b c t hsd htd he' hab hbc
      rw [natDegree_pow,natDegree_mul hs' hb',natDegree_mul hs' hc']
      omega
  · exact ⟨s,a,b,c,t,n,hs,htd,ha,hb,hc,by omega,by omega,by omega,he'⟩

/- Compare top coefficients after descent. In the equal case all three
strict inequalities follow by completing the square. In the other case
the leading equation gives a rational square, hence an integer square. -/
lemma topLaw (s a b c t : ℤ[X])
    (hs : 0 < s.natDegree) (ht : t.natDegree < 3*s.natDegree)
    (ha : a.natDegree=b.natDegree) (hb : s.natDegree ≤ b.natDegree)
    (hc : c.natDegree=s.natDegree)
    (h : s*(4*s^2+3*(a^2+b^2+c^2))+3*(a*b*c)=t) :
    s.leadingCoeff*(4*s.coeff b.natDegree^2+
      3*(a.leadingCoeff^2+b.leadingCoeff^2+c.coeff b.natDegree^2))+
      3*(a.leadingCoeff*b.leadingCoeff*c.leadingCoeff)=0 := by
  have hs' : s ≠ 0 := fun h => by rw [h,natDegree_zero] at hs;omega
  have ha' : a ≠ 0 := fun h => by rw [h,natDegree_zero] at ha;omega
  have hb' : b ≠ 0 := fun h => by rw [h,natDegree_zero] at hb;omega
  have hc' : c ≠ 0 := fun h => by rw [h,natDegree_zero] at hc;omega
  obtain ⟨hf,_⟩ := four_top s a b c b.natDegree hs' (by omega)
  have hprod : (a*b*c).natDegree=s.natDegree+2*b.natDegree := by
    rw [natDegree_mul (mul_ne_zero ha' hb') hc',natDegree_mul ha' hb'];omega
  have hg := congrArg (fun p : ℤ[X] => p.coeff (s.natDegree+2*b.natDegree)) h
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : t.natDegree<s.natDegree+2*b.natDegree),
      ← hf,coeff_mul_degree_add_degree,← coeff_natDegree (p:=4*s^2+3*(a^2+b^2+c^2)),hf,← map_ofNat (C : ℤ →+* ℤ[X]) 3,
      ← map_ofNat (C : ℤ →+* ℤ[X]) 4,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
      coeff_add,coeff_add,← hprod,coeff_natDegree,leadingCoeff_mul,leadingCoeff_mul,
      square_top s _ hb,square_top a _ ha.le,square_top b _ le_rfl,square_top c _ (by omega),
      show a.coeff b.natDegree = a.leadingCoeff by rw [← ha,coeff_natDegree],
      coeff_natDegree] at hg
  exact hg

lemma largeEnd (s a b c : ℤ) (hs : s ≠ 0)
    (h : s*(4*s^2+3*(a^2+b^2+c^2))+3*(a*b*c)=0) : (2*s)^2 < c^2 := by
  have he : 3*((c^2-(2*s)^2)*b^2) = 4*s^2*(4*s^2+3*c^2) + 3*(2*s*a+b*c)^2 := by
    linear_combination -4*s*h
  have hp : 0 < 4*s^2*(4*s^2+3*c^2) + 3*(2*s*a+b*c)^2 := by positivity
  by_contra! ht
  have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sq_nonneg b)
  linarith only [he,hp,hn]

lemma squareEnd (s a b c : ℤ) (hb : b ≠ 0)
    (h : s*(a^2+b^2)+a*b*c=0) : IsSquare (c^2-4*s^2) := by
  have he : (c^2-4*s^2)*b^2 = (2*s*a+b*c)^2 := by
    linear_combination -4*s*h
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨((2*s*a+b*c:ℤ):ℚ)/b,?_⟩
  rw [← sq, div_pow,eq_div_iff (by exact pow_ne_zero 2 (Int.cast_ne_zero.mpr hb))]
  exact_mod_cast he

/- Track the powers of the original centre, the right hand side and
the common grid exponent throughout the descent. -/
lemma terminalPair {z u v w r : ℤ[X]} {m : ℕ}
    (hz : 0 < z.natDegree) (hr : r.natDegree < 3*z.natDegree)
    (hg : onGrid m z) (hu : contrast m u) (hv : contrast m v) (hw : contrast m w)
    (h : z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=r)
    (hbig : 3*z.natDegree < u.natDegree+v.natDegree+w.natDegree) :
    ∃ (i : ℕ) (a b c : ℤ[X]), let s := z^(2^i)
      contrast (m*2^i) a ∧ contrast (m*2^i) b ∧ contrast (m*2^i) c ∧
      a.natDegree=b.natDegree ∧ s.natDegree < b.natDegree ∧ c.natDegree=s.natDegree ∧
      IsSquare (c.leadingCoeff^2-4*s.leadingCoeff^2) ∧
      s*(4*s^2+3*(a^2+b^2+c^2))+3*(a*b*c)=z^(3*(2^i-1))*r := by
  let P (s t : ℤ[X]) (n : ℕ) :=
    ∃ i : ℕ, s=z^(2^i) ∧ t=z^(3*(2^i-1))*r ∧ n=m*2^i
  have hstep : ∀ s t n, P s t n → P (s^2) (s^3*t) (n+n) := by
    rintro _ _ _ ⟨i,rfl,rfl,rfl⟩
    have hp : 0 < (2:ℕ)^i := by positivity
    refine ⟨i+1,?_,?_,?_⟩
    · rw [pow_succ (2:ℕ) i, pow_mul]
    · rw [← mul_assoc,← pow_mul,← pow_add,pow_succ (2:ℕ) i,
        show 2^i*3+3*(2^i-1)=3*(2^i*2-1) by omega]
    · rw [pow_succ,← mul_assoc,mul_two]
  have hzero : P z r m := ⟨0,by simp⟩
  obtain ⟨s,a,b,c,t,n,⟨i,hs,ht,hn⟩,hd,ha,hb,hc,hab,hbs,hcs,he⟩ :=
    descended P hstep hzero hz hr hg hu hv hw h hbig
  have hs' : 0 < s.natDegree := by omega
  have htop := topLaw s a b c t hs' hd hab hbs.le hcs he
  rw [coeff_eq_zero_of_natDegree_lt hbs,
      coeff_eq_zero_of_natDegree_lt (show c.natDegree<b.natDegree by omega)] at htop
  have hb' : b ≠ 0 := fun e => by rw [e,natDegree_zero] at hbs;omega
  have hk := squareEnd s.leadingCoeff a.leadingCoeff b.leadingCoeff c.leadingCoeff
    (leadingCoeff_ne_zero.mpr hb') (by linarith only [htop])
  refine ⟨i,a,b,c,?_⟩
  dsimp only
  rw [← hs,← ht,← hn]
  exact ⟨ha,hb,hc,hab,hbs,hcs,hk,he⟩

lemma startCubic (p n : ℕ) (c : ℤ) (s w a b : ℤ[X])
    (h : s*(a^2+b^2+2*3^(2*n+2)*w^2)+w*(a^2-b^2) =
      2*3^(2*n+1)*(16*(3*X+4)*(3^p*C c)^3-s^3)) :
    let z := 3^(n+1)*s
    let u := a+b
    let v := a-b
    let t := 2*3^(n+1)*w
    z*(4*z^2+3*(u^2+v^2+t^2))+3*(u*v*t)=C (64*((3:ℤ)^(n+1+p)*c)^3)*(3*X+4) := by
  dsimp only
  rw [map_mul,map_pow,map_mul,map_pow,map_ofNat,map_ofNat,pow_add (3:ℤ[X]) (n+1) p]
  rw [pow_add (3:ℤ[X]) (2*n) 2,pow_succ (3:ℤ[X]) (2*n),mul_comm 2 n,pow_mul] at h
  rw [pow_succ (3:ℤ[X]) n]
  linear_combination 18*3^n*h

lemma scaleGrid (m : ℕ) : onGrid m ((3:ℤ[X])^m) := by
  intro j
  exact ⟨1,by rw [eval₂_pow,eval₂_ofNat,Int.cast_one,mul_one]⟩

lemma gridDouble {m : ℕ} {f : ℤ[X]} (h : contrast m f) (n : ℕ) :
    contrast (n+m) (2*3^n*f) := by
  rw [mul_assoc,two_mul]
  exact (contrast.scale (scaleGrid n) h).add (contrast.scale (scaleGrid n) h)

private def prescribed (m : ℕ) (c : ℤ) (z : ℤ[X]) : Prop :=
  4 ≤ m ∧ ¬ (3:ℤ) ∣ c ∧ 3 ∣ z ∧ 33 ≤ z.natDegree ∧
    (∃ i : ℕ, 5 ≤ i ∧ i ≤ 2*(m-1) ∧ ¬ (3:ℤ)^(m+1-(i+1)/2) ∣ z.coeff i) ∧
    (∀ j : ℕ, ∃ v : ℤ, z.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^m * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c) ∧
    (∀ j : ℕ, (3:ℤ)^(m+2) ∣ z.eval (3*(j:ℤ))-3^m*((4+3*(j:ℤ))*c))

lemma scaleCenter (s : ℤ[X]) (p n : ℕ) (c : ℤ)
    (hp : 3 ≤ p) (hc : ¬ (3:ℤ) ∣ c) (hd : 33 ≤ s.natDegree)
    (hi : (∃ i : ℕ, 5 ≤ i ∧ i ≤ 2*p ∧ ¬ (3:ℤ)^(p+1-(i+1)/2) ∣ s.coeff i))
    (hs : (∀ j : ℕ, ∃ v : ℤ, s.eval₂ (Int.castRingHom ℚ) ((j:ℚ)/3) = (3:ℚ)^p * (v:ℚ) ∧
      (3:ℤ) ∣ v - ((j:ℤ)+4)*c))
    (ht : (∀ j : ℕ, (3:ℤ)^(p+2) ∣ s.eval (3*(j:ℤ))-3^p*((4+3*(j:ℤ))*c))) :
    prescribed (n+1+p) c (3^(n+1)*s) := by
  have hs' : s ≠ 0 := by intro h;rw [h,natDegree_zero] at hd;omega
  have h3 : (3:ℤ[X]) ≠ 0 := by norm_num
  refine ⟨by omega,hc,dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _,?_,?_,?_,?_⟩
  · rw [natDegree_mul (pow_ne_zero _ h3) hs',natDegree_pow,natDegree_ofNat]
    simpa using hd
  · obtain ⟨i,hl,hr,hk⟩ := hi
    refine ⟨i,hl,by omega,fun H => hk ?_⟩
    rw [show n+1+p+1-(i+1)/2 = n+1+(p+1-(i+1)/2) by omega,
      pow_add (3:ℤ) (n+1) (p+1-(i+1)/2),← map_ofNat (C : ℤ →+* ℤ[X]) 3,← map_pow,
      coeff_C_mul] at H
    exact (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^(n+1) ≠ 0)).mp H
  · intro j
    obtain ⟨v,hv,hc'⟩ := hs j
    exact ⟨v,by rw [eval₂_mul,eval₂_pow,eval₂_ofNat,hv,pow_add (3:ℚ) (n+1) p,mul_assoc],hc'⟩
  · intro j
    rw [eval_mul,eval_pow,eval_ofNat,add_assoc (n+1) p 2,
      pow_add (3:ℤ) (n+1) (p+2),pow_add (3:ℤ) (n+1) p,mul_assoc,← mul_sub]
    exact mul_dvd_mul_left _ (ht j)

/- At zero the centre is a unit after removing the common power of three,
and the short outer coordinate is still divisible by three. -/
lemma noSquareScale (a b k : ℤ) (hk : k ≠ 0) (hb : ¬ 3 ∣ b) :
    ¬ IsSquare ((3*k*a)^2-4*(k*b)^2) := by
  rintro ⟨t,ht⟩
  have hq : IsSquare (((3*a)^2-4*b^2 : ℤ) : ℚ) := by
    refine ⟨(t:ℚ)/k,?_⟩
    rw [← sq,div_pow,eq_div_iff (by exact pow_ne_zero 2 (Int.cast_ne_zero.mpr hk))]
    have h : ((3*a)^2-4*b^2)*k^2=t^2 := by linear_combination ht
    exact_mod_cast h
  obtain ⟨y,hy⟩ := Rat.isSquare_intCast_iff.mp hq
  have h0 := congrArg (fun x : ℤ => (x:ZMod 3)) hy
  push_cast at h0
  have h1 : (b:ZMod 3) ≠ 0 := by
    simpa using mt (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hb
  exact (show ∀ s t : ZMod 3, s ≠ 0 → (3*(a:ZMod 3))^2-4*s^2 ≠ t*t from
    (by rw [show (3:ZMod 3)=0 by decide,zero_mul];decide)) _ _ h1 h0

lemma discOrigin (m q : ℕ) (c : ℤ) (z w : ℤ[X])
    (hz : prescribed m c z) (hw : contrast (m*q) w) :
    ¬ IsSquare ((w^2-4*(z^q)^2).eval 0) := by
  obtain ⟨v,hv,ht⟩ := hz.2.2.2.2.2.1 0
  rw [Nat.cast_zero,zero_div,← map_zero (Int.castRingHom ℚ),eval₂_at_apply,eq_intCast] at hv
  have h : z.eval 0 = 3^m*v := by exact_mod_cast hv
  rw [Nat.cast_zero,zero_add] at ht
  have hv3 : ¬ 3 ∣ v := by
    intro hc
    apply hz.2.1
    obtain ⟨x,hx⟩ := ht
    obtain ⟨y,hy⟩ := hc
    exact ⟨y-x-c, by omega⟩
  obtain ⟨a,ha⟩ := hw.2 0
  rw [Nat.cast_zero,mul_zero,pow_succ'] at ha
  rw [eval_sub,eval_mul,eval_pow,eval_pow,eval_pow,eval_ofNat,h,ha,mul_pow ((3:ℤ)^m) v q,← pow_mul (3:ℤ) m q]
  exact noSquareScale a (v^q) (3^(m*q)) (by positivity)
    (fun h => hv3 (Int.prime_three.dvd_of_dvd_pow h))

/- Completing the square makes 3 D b² equal to a sum of weighted squares
up to a term of degree less than four times the degree of the centre. -/
lemma discDegree (s a b w t : ℤ[X]) (hs : 0 < s.natDegree)
    (hw : w.natDegree=s.natDegree) (ht : t.natDegree < 3*s.natDegree)
    (he : s*(4*s^2+3*(a^2+b^2+w^2))+3*(a*b*w)=t) :
    let D := w^2-4*s^2
    0 < D.leadingCoeff ∧ Even D.natDegree ∧ 4*s.natDegree ≤ D.natDegree+2*b.natDegree := by
  intro D
  have hs' : s ≠ 0 := fun e => by rw [e,natDegree_zero] at hs;omega
  have hw' : w ≠ 0 := fun e => by rw [e,natDegree_zero] at hw;omega
  have hn : (2:ℤ[X]) ≠ 0 := by norm_num
  let x := 2*s*a+b*w
  let L := 4*(2*s^2)^2+3*((2*s*w)^2+x^2+(0:ℤ[X])^2)
  let M := max (2*s.natDegree) x.natDegree
  have hl : L.natDegree=2*M ∧ 0 < L.leadingCoeff := by
    refine four_top _ _ _ _ _ (mul_ne_zero hn (pow_ne_zero _ hs')) ?_
    dsimp only [M]
    rw [natDegree_mul hn (pow_ne_zero 2 hs'),natDegree_ofNat,natDegree_pow,
      natDegree_mul (mul_ne_zero hn hs') hw',natDegree_mul hn hs',natDegree_ofNat,natDegree_zero]
    omega
  have hd : (4*s*t).natDegree < L.natDegree := by
    have hb := natDegree_mul_le (p:=4*s) (q:=t)
    rw [natDegree_mul (by norm_num : (4:ℤ[X]) ≠ 0) hs',natDegree_ofNat] at hb
    rw [hl.1]
    dsimp only [M]
    omega
  have hh : 3*(D*b^2)=L-4*s*t := by
    dsimp only [D,L,x]
    linear_combination -4*s*he
  have hh' := congrArg natDegree hh
  rw [natDegree_sub_eq_left_of_natDegree_lt hd] at hh'
  have hn' : D*b^2 ≠ 0 := by
    intro h
    rw [h,mul_zero,natDegree_zero] at hh';omega
  have hp : 0 < (3*(D*b^2)).leadingCoeff := by
    rw [← coeff_natDegree,hh',hh,coeff_sub,coeff_natDegree,
      coeff_eq_zero_of_natDegree_lt hd,sub_zero]
    exact hl.2
  rw [natDegree_mul (by norm_num : (3:ℤ[X]) ≠ 0) hn',natDegree_ofNat,zero_add,
    natDegree_mul (mul_ne_zero_iff.mp hn').1 (mul_ne_zero_iff.mp hn').2,natDegree_pow,hl.1] at hh'
  rw [← map_ofNat (C : ℤ →+* ℤ[X]) 3,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_mul,
    leadingCoeff_pow] at hp
  refine ⟨?_,⟨M-b.natDegree,by omega⟩,?_⟩
  · by_contra! hc
    have h' := mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg b.leadingCoeff)
    linarith only [hp,h']
  · dsimp only [M] at hh';omega

lemma useEnds (h₁ : H1) (h₂ : H2) (m : ℕ) (c : ℤ) (z u v w : ℤ[X])
    (hz : prescribed m c z) (hu : contrast m u) (hv : contrast m v) (hw : contrast m w)
    (h : z*(4*z^2+3*(u^2+v^2+w^2))+3*(u*v*w)=C (64*((3:ℤ)^m*c)^3)*(3*X+4)) :
    False := by
  let r := C (64*((3:ℤ)^m*c)^3)*(3*X+4)
  have hc : c ≠ 0 := fun e => hz.2.1 (e ▸ dvd_zero _)
  have hd : 0 < z.natDegree := lt_of_lt_of_le (by decide) hz.2.2.2.1
  have hr : r.natDegree < 3*z.natDegree := by
    dsimp only [r]
    rw [affineDegree _ (by positivity)]
    omega
  have hg : onGrid m z := fun j => (hz.2.2.2.2.2.1 j).imp fun _ h => h.1
  by_cases hl : 3*z.natDegree < u.natDegree+v.natDegree+w.natDegree
  · obtain ⟨i,a,b,f,ha,hb,hf,hab,hzb,hfz,hsq,he⟩ :=
      terminalPair hd hr hg hu hv hw h hl
    have hp : 0 < (2:ℕ)^i := by positivity
    have hsz : 0 < (z^(2^i)).natDegree := by rw [natDegree_pow];positivity
    have ht : (z^(3*(2^i-1))*r).natDegree < 3*(z^(2^i)).natDegree := by
      refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [natDegree_pow,natDegree_pow,mul_assoc,Nat.sub_mul,one_mul]
      have hh : z.natDegree ≤ 2^i*z.natDegree :=
        Nat.le_mul_of_pos_left z.natDegree hp
      omega
    obtain ⟨hpos,hev,hdeg⟩ := discDegree _ _ _ _ _ hsz hfz ht he
    refine h₂ m i c z a b f hz ha hb hf hab hzb hfz hsq (discOrigin _ _ _ _ _ hz hf)
      hpos hev hdeg ?_
    dsimp only [r] at he
    linear_combination 4*z^(2^i)*he
  · have hdeg := exactDegrees z u v w r hd hr h
    have hu' : u.natDegree=z.natDegree := by omega
    have hv' : v.natDegree=z.natDegree := by omega
    have hw' : w.natDegree=z.natDegree := by omega
    have htop := topLaw z u v w r hd hr (by omega) hv'.ge hw' h
    rw [hv',coeff_natDegree,show w.coeff z.natDegree=w.leadingCoeff by rw [← hw',coeff_natDegree]] at htop
    have hz' : z.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
      intro e;rw [e,natDegree_zero] at hd;omega)
    exact h₁ m c z u v w hz hu hv hw hu' hv' hw'
      (largeEnd _ v.leadingCoeff w.leadingCoeff _ hz' (by linear_combination htop))
      (largeEnd _ w.leadingCoeff u.leadingCoeff _ hz' (by linear_combination htop))
      (largeEnd _ _ _ _ hz' htop) h

theorem main : H1 → H2 → OMA.R_mo_446494_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ p n c s w a b hp hc hs0 _ _ _ hi hs ht hw hw' ha hb ha' hb' h
  have hd := degree33 s p c hp hs0 hi hs ht
  have hz := scaleCenter s p n c hp hc hd hi hs ht
  have ga : contrast (n+1+p) a := ⟨ha,ha'⟩
  have gb : contrast (n+1+p) b := ⟨hb,hb'⟩
  have gw : contrast p w := ⟨hw,hw'⟩
  exact useEnds h₁ h₂ _ _ _ _ _ _ hz (ga.add gb) (by rw [sub_eq_add_neg];exact ga.add gb.neg)
    (gridDouble gw (n+1)) (startCubic p n c s w a b h)

end OMA.R_mo_446494_R3_H2_R1_H2_R1_H1_R1_H1_R1

