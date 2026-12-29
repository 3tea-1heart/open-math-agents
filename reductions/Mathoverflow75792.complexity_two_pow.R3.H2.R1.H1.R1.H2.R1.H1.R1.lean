import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Mathoverflow75792.complexity_two_pow.R3.H2.R1.H1.R1.H2.R1.H1.R1 of step Mathoverflow75792.complexity_two_pow.R3.H2.R1.H1.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1_H2_R1_H1_R1

open Mathoverflow75792
open OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1
open OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1_H2_R1 hiding H1

-- Credit: @MonMothma1ABY, PR 394298 for the lifting argument
-- and PR 396562 for the initial carry bounds.
-- Normalize the ternary test separately for each binary quotient.
-- Then descend to the least exponent of the surviving divisor.

/-- Bound a gap in the ternary digits of a divisor D, at the first
positive exponent at which D occurs. Binary residuals are dealt with below. -/
def H1 : Prop :=
  ∀ d D k : ℕ, 503 ≤ d → d%2=1 → 2^d ≤ D^8 → D ∣ 2^d-1 →
    (∀ j : ℕ, 0 < j → j < d → ¬ D ∣ 2^j-1) →
    (∀ b : ℕ, (D%3^k)*((2^d-1)/D)+1 ≠ 2^b) →
    3^k ≤ (D%3^k)^8*3^(2*Nat.sqrt d)

/-- Only a large quotient can require a second division. X and Y
are the positive residues of D modulo H and of H modulo a power of three. -/
def H2 : Prop :=
  ∀ d D H t : ℕ, 503 ≤ d → d%2=1 → 2^d ≤ D^8 → D ∣ 2^d-1 →
    (∀ j : ℕ, 0 < j → j < d → ¬ D ∣ 2^j-1) →
    2*H ≤ D → 3^t < H →
    let X := D%H
    let Y := H%3^t
    0 < X → 0 < Y →
    (X*Y)^8*3^(3*Nat.sqrt d) < (D/H+1)^8 →
    (∀ b : ℕ, (X+Y*(D/H))*((2^d-1)/D)+1 ≠ 2^b) →
    3^t ≤ (X*Y^2)^8*3^(3*Nat.sqrt d)

/-- Recover a binary carry without making a division under a subtraction. -/
lemma read_carry {x r z b u W a Q : ℕ} (hb : 2^b ∣ x*z+1)
    (hQ : (x+r*(2^b*3^u*W))*z+1=2^(a+b)*Q) :
    ∃ c : ℕ, 0 < c ∧ x*z+1=2^b*c ∧ c+r*3^u*(W*z)=2^a*Q := by
  obtain ⟨c,hc⟩ := hb
  have hp : 0 < c := Nat.pos_of_mul_pos_left (show 0 < 2^b*c by omega)
  refine ⟨c,hp,hc,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^b)
  calc
    _ = 2^b*c + r*(2^b*3^u*W)*z := by ring
    _ = (x+r*(2^b*3^u*W))*z+1 := by rw [← hc]; ring
    _ = _ := by rw [hQ,pow_add]; ring

/-- Price and positivity of the normalized binary carry. -/
lemma carry_price {x r z b u W a Q S : ℕ} (hz : 0 < z) (hW : 0 < W) (hS : 0 < S)
    (hb : 2^b ∣ x*z+1) (hQ : (x+r*(2^b*3^u*W))*z+1=2^(a+b)*Q) :
    r*3^u*(S*W*z) < (2^a*S)*Q ∧
    (2^a*S)*Q ≤ (r*3^u+(x+1))*(S*W*z) := by
  obtain ⟨c,hc,hx,he⟩ := read_carry hb hQ
  have h1 : c ≤ x*z+1 := hx.symm ▸ Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^b)
  have h2 : c ≤ (x+1)*(W*z) := by
    apply h1.trans
    have hh : x*z+1 ≤ (x+1)*z := by rw [add_mul,one_mul]; omega
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hW))
  rw [show 2^a*S*Q=S*(2^a*Q) by ring,← he]
  constructor
  · rw [mul_add,show r*3^u*(S*W*z)=S*(r*3^u*(W*z)) by ring]
    exact Nat.lt_add_of_pos_left (Nat.mul_pos hS hc)
  · apply (Nat.mul_le_mul_left S (Nat.add_le_add_right h2 (r*3^u*(W*z)))).trans
    exact le_of_eq (by ring)

lemma rescale_carry {B Q m k r E A d : ℕ} (ha : 0 < A) (he : Q+A*(3^d*B)=2^m)
    (hl : r*B < k*Q) (hh : k*Q ≤ (r+E)*B) :
    r*(3^d*B) < (3^d*k)*Q ∧ (3^d*k)*Q ≤ (r+E)*(3^d*B) ∧
    2^m%A ≤ Q ∧ 3^d*B ≤ 2^m/A := by
  have h1 := Nat.mul_lt_mul_of_pos_left hl (by positivity : 0 < 3^d)
  have h2 := Nat.mul_le_mul_left (3^d) hh
  rw [mul_left_comm r, mul_left_comm (r+E), mul_assoc (3^d) k Q]
  refine ⟨h1,h2,?_,?_⟩
  · rw [← he, Nat.add_mul_mod_self_left]; exact Nat.mod_le _ _
  · rw [← he,Nat.add_mul_div_left _ _ ha]; exact Nat.le_add_left _ _

/- Outer length lower bounds give uniform quotient ratio tests. -/
set_option maxRecDepth 8000 in
lemma band_ratios (m : ℕ) (hm : m ≤ 501) :
    4*3^27*(2^m/3^(((10*m+635*(3+(if m ≤ 483 then 21 else 22))+754)/124))) < 2^m%3^(((10*m+635*(3+(if m ≤ 483 then 21 else 22))+754)/124)) ∧
    3^18*(2^m/3^(((10*m+635*(2+(if m ≤ 483 then 21 else 22))+754)/124))) < 2^m%3^(((10*m+635*(2+(if m ≤ 483 then 21 else 22))+754)/124)) := by
  have h : ∀ m : Fin 502,
      4*3^27*(2^m.val/3^(((10*m.val+635*(3+(if m.val ≤ 483 then 21 else 22))+754)/124))) < 2^m.val%3^(((10*m.val+635*(3+(if m.val ≤ 483 then 21 else 22))+754)/124)) ∧
      3^18*(2^m.val/3^(((10*m.val+635*(2+(if m.val ≤ 483 then 21 else 22))+754)/124))) < 2^m.val%3^(((10*m.val+635*(2+(if m.val ≤ 483 then 21 else 22))+754)/124)) := by
    decide +kernel
  exact h ⟨m,by omega⟩

set_option maxRecDepth 6000 in
lemma band_outer {n i u : ℕ} (hn : 465 ≤ n) (hn' : n ≤ 501) (ho : n%2=1)
    (hi : i ≤ 3)
    (hu : u ≤ 17 ∨ 3*u ≤ 16*i ∨ 15*u+20 ≤ n)
    (hr : u ≤ 17 ∨ 3*u ≤ 16*i ∨ (2^n%3^u)^2*2^(15*u) < 2^(n+2*i)) :
    u ≤ 28 ∧ (i ≤ 2 → u ≤ 27) := by
  have h : ∀ d : Fin 19, ∀ c : Fin 5,
      let m := 465 + 2*d.val
      let w := 28+c.val
      15*w+20 ≤ m →
      2^(m+4) ≤ (2^m%3^w)^2*2^(15*w) ∧
      (29 ≤ w → 2^(m+6) ≤ (2^m%3^w)^2*2^(15*w)) := by decide +kernel
  by_cases hs : u ≤ 27
  · omega
  have hr' : (2^n%3^u)^2*2^(15*u) < 2^(n+2*i) := by omega
  have hh := h ⟨(n-465)/2,by omega⟩ ⟨u-28,by omega⟩
  dsimp only at hh
  rw [show 465+2*((n-465)/2)=n by omega,show 28+(u-28)=u by omega] at hh
  obtain ⟨h1,h2⟩ := hh (by omega)
  constructor
  · by_contra! hc
    have := h2 hc
    exact (not_lt.mpr this) (hr'.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro hi'
    exact ((not_lt.mpr h1) (hr'.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).elim

/- For Q=q+A*j and coefficient k, it suffices to test one small
index. The first test runs over k and the second over j. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
lemma band_tests (m : ℕ) (hm : m ≤ 501) :
    let M := 2^m
    let A := 3^(((10*m+635*(2+(if m ≤ 483 then 21 else 22))+754)/124))
    let B := M/A
    let q := M%A
    let K := Nat.sqrt (((3^27+2*3^9)*B)/A)
    q ≤ (3^27+2)*B →
    (∀ t : Fin K,
      let k := t.val+1
      let F := k*A+3^27
      2*3^9*(k*M) < (k*M%F)*F) ∧
    (∀ t : Fin (K+1),
      let Q := q+t.val*A
      let B' := B-t.val
      3^27*B'%Q+2*3^9*B' < Q) := by
  have tests : ∀ i : Fin 502,
      let M := 2^i.val
      let A := 3^(((10*i.val+635*(2+(if i.val ≤ 483 then 21 else 22))+754)/124))
      let B := M/A
      let q := M%A
      let K := Nat.sqrt (((3^27+2*3^9)*B)/A)
      q ≤ (3^27+2)*B →
      (∀ t : Fin K,
        let k := t.val+1
        let F := k*A+3^27
        2*3^9*(k*M) < (k*M%F)*F) ∧
      (∀ t : Fin (K+1),
        let Q := q+t.val*A
        let B' := B-t.val
        3^27*B'%Q+2*3^9*B' < Q) := by decide +kernel
  exact tests ⟨m,by omega⟩

lemma short_multiple {R Q k J : ℕ} (hq : 0 < Q)
    (hl : R < k*Q) (hu : k*Q ≤ R+J) : Q ≤ R%Q+J := by
  have hd : R/Q < k := (Nat.div_lt_iff_lt_mul hq).mpr hl
  have hm := Nat.mul_le_mul_right Q (show R/Q+1 ≤ k from hd)
  rw [Nat.add_mul, Nat.one_mul] at hm
  have := Nat.mod_add_div' R Q
  omega

lemma low_tail {M F E B : ℕ} (hf : 0 < F) (hl : F*B ≤ M)
    (hu : M ≤ F*B+E*B) : M%F*F ≤ E*M := by
  have hd := (Nat.le_div_iff_mul_le hf).mpr (show B*F ≤ M by rw [mul_comm]; exact hl)
  have hm := Nat.mul_le_mul_left F hd
  have hsum := Nat.mod_add_div M F
  have he : M%F ≤ E*B := by omega
  calc
    M%F*F ≤ E*B*F := Nat.mul_le_mul_right _ he
    _ = E*(F*B) := by ring
    _ ≤ E*M := Nat.mul_le_mul_left E hl

lemma complementary_search {q A M B Q C k r E : ℕ}
    (ha : 0 < A) (h0 : 0 < k) (he : Q+A*C=M)
    (hq : M%A=q) (hb : M/A=B)
    (hl : r*C < k*Q) (hu : k*Q ≤ (r+E)*C) :
    let K := Nat.sqrt (((r+E)*B)/A)
    (∃ t : Fin K,
      let F := (t.val+1)*A+r
      ((t.val+1)*M%F)*F ≤ E*((t.val+1)*M)) ∨
    (∃ t : Fin (K+1),
      let U := q+t.val*A
      let V := B-t.val
      U ≤ r*V%U+E*V) := by
  intro K
  let j := Q/A
  have h1 : Q%A=q := by rw [← he,Nat.add_mul_mod_self_left] at hq; exact hq
  have h2 : Q=q+j*A := by rw [← h1]; exact (Nat.mod_add_div' _ _).symm
  have h3 : j+C=B := by rw [← he,Nat.add_mul_div_left _ _ ha] at hb; exact hb
  have h4 : k*j ≤ (r+E)*B/A := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left k (by omega : j*A ≤ Q)).trans
      (hu.trans (Nat.mul_le_mul_left _ (show C ≤ B by rw [← h3]; exact Nat.le_add_left C j)))
  by_cases hk : k ≤ K
  · left
    refine ⟨⟨k-1, by omega⟩, ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel h0]
    apply low_tail (B:=C) (by positivity)
    · rw [← he, mul_add, add_mul, mul_assoc]
      omega
    · rw [← he, mul_add, add_mul, mul_assoc]
      rw [add_mul] at hu
      omega
  · have hj : j ≤ K := by
      by_contra! hn
      have : (K+1)*(K+1) ≤ (r+E)*B/A :=
        (Nat.mul_le_mul (by omega : K+1 ≤ k) hn).trans h4
      have h5 := Nat.lt_succ_sqrt ((r+E)*B/A)
      exact (not_le.mpr h5) this
    right
    refine ⟨⟨j,by omega⟩,?_⟩
    dsimp only
    rw [← h2,show B-j=C by omega]
    have hp : 0 < Q := Nat.pos_of_mul_pos_left (by omega : 0 < k*Q)
    rw [add_mul] at hu
    exact short_multiple hp hl hu

/-- In the unit case, the ratio test forces u to be within nine
places of 27. Scaling the error through those places allows a single
pair of finite tests to cover all u. -/
lemma band_unit {m Q C k u : ℕ} (hm : m ≤ 501)
    (hk : 0 < k) (hu : u ≤ 27)
    (he : Q+3^(((10*m+635*(2+(if m ≤ 483 then 21 else 22))+754)/124))*C=2^m)
    (hl : 3^u*C < k*Q) (hh : k*Q ≤ (3^u+2)*C) : False := by
  let A := 3^(((10*m+635*(2+(if m ≤ 483 then 21 else 22))+754)/124))
  have h1 : 2^m%A ≤ Q := by
    rw [← he, Nat.add_mul_mod_self_left]
    exact Nat.mod_le _ _
  have h2 : C ≤ 2^m/A := by
    rw [← he, Nat.add_mul_div_left _ _ (by positivity)]
    exact Nat.le_add_left _ _
  have h0 := h1.trans ((Nat.le_mul_of_pos_left Q hk).trans
    (hh.trans (Nat.mul_le_mul_left _ h2)))
  have h3 : 18 ≤ u := by
    by_contra! hlt
    have hle : 3^u+2 ≤ (3:ℕ)^18 := by
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : u ≤ 17)
      omega
    exact (not_le.mpr (band_ratios m hm).2) (h0.trans (Nat.mul_le_mul_right _ hle))
  have h4 : 2^m%A ≤ (3^27+2)*(2^m/A) :=
    h0.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide) hu) _))
  have h5 : 3^(27-u)*3^u=3^27 := by rw [← pow_add,Nat.sub_add_cancel hu]
  have hh1 : 3^27*C < (3^(27-u)*k)*Q := by
    rw [← h5, mul_assoc, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hl (by positivity)
  have hh2 : (3^(27-u)*k)*Q ≤ (3^27+2*3^9)*C := by
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left _ hh).trans
    rw [← mul_assoc, mul_add,h5,mul_comm _ 2]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) _)
  obtain ⟨t1,t2⟩ := band_tests m hm h4
  rcases complementary_search (by positivity) (by positivity) he rfl rfl hh1 hh2 with
    ⟨t,h⟩|⟨t,h⟩
  · exact (not_le.mpr (t1 t)) h
  · exact (not_le.mpr (t2 t)) h

lemma digit_sum {x r i j : ℕ} (hx : Reachable x i) (hr : Reachable r j) :
    x+r+1 ≤ 3^((i+j+3)/3) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [← pow_mul]
  exact (cube_bound ((hx.add hr).add .one)).trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma band_larger {n x r i j u d : ℕ} (hx : Reachable x i) (hr : Reachable r j)
    (hn : 465 ≤ n) (hn' : n ≤ 501) (ho : n%2=1)
    (hu : u ≤ 17 ∨ 3*u ≤ 16*i ∨ 15*u+20 ≤ n)
    (hres : u ≤ 17 ∨ 3*u ≤ 16*i ∨ (2^n%3^u)^2*2^(15*u) < 2^(n+2*i))
    (hlo : 3 ≤ i+j) (hhi : i+j ≤ 30)
    (hd : 635*(i+j) ≤ 635*3+124*d+123) :
    r*3^u+(x+1) ≤ 4*3^27*3^d := by
  obtain ⟨_,_,_,hi⟩ := hx.dec
  obtain ⟨_,_,_,hj⟩ := hr.dec
  by_cases hs : i+j=3
  · have h1 := (band_outer hn hn' ho (by omega) hu hres).2 (by omega)
    have h2 := (plus_one hx).trans (Nat.pow_le_pow_right (by decide) (by omega : i ≤ 2))
    have h3 := (plus_one hr).trans (Nat.pow_le_pow_right (by decide) (by omega : j ≤ 2))
    have h4 := Nat.mul_le_mul (by omega : r ≤ 3) (Nat.pow_le_pow_right (by decide : 0 < 3) h1)
    have h5 : 4*3^27 ≤ 4*3^27*3^d := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hsmall : i ≤ 3 → u ≤ 28 := fun hi' => (band_outer hn hn' ho hi' hu hres).1
  have hlength : (i+j+3)/3+u ≤ 28+d := by omega
  calc
    r*3^u+(x+1) ≤ r*3^u+(x+1)*3^u :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
    _ = (x+r+1)*3^u := by ring
    _ ≤ 3^((i+j+3)/3)*3^u := Nat.mul_le_mul_right _ (digit_sum hx hr)
    _ ≤ 3^28*3^d := by rw [← pow_add,← pow_add]; exact Nat.pow_le_pow_right (by decide) hlength
    _ ≤ 4*3^27*3^d := Nat.mul_le_mul_right _ (by decide)

/- The absolute carry test excludes every odd exponent through 501. -/
set_option maxHeartbeats 1000000 in
lemma band_cut {n m T x r u i j k Q B : ℕ}
    (hx : Reachable x i) (hr : Reachable r j)
    (hn : 465 ≤ n) (ho : n%2=1) (hm : m ≤ n)
    (hB : 730 ≤ B) (hk : 0 < k)
    (he : Q+3^T*B=2^m)
    (hl : r*3^u*B < k*Q) (hh : k*Q ≤ (r*3^u+(x+1))*B)
    (hu : u ≤ 17 ∨ 3*u ≤ 16*i ∨ 15*u+20 ≤ n)
    (hres : u ≤ 17 ∨ 3*u ≤ 16*i ∨ (2^n%3^u)^2*2^(15*u) < 2^(n+2*i))
    (hc : 640*(i+j+Nat.sqrt n)+736 ≤ 109*T)
    (hb : 10*m+635*(i+j+Nat.sqrt n)+631 ≤ 124*T) :
    503 ≤ n := by
  by_contra! hsmall
  have hn' : n ≤ 501 := by omega
  have hm' : m ≤ 501 := by omega
  have h21 := Nat.sqrt_le_sqrt hn
  rw [show Nat.sqrt 465=21 by decide +kernel] at h21
  have hf : (if m ≤ 483 then 21 else 22) ≤ Nat.sqrt n := by
    split
    · exact h21
    · have h22 := Nat.sqrt_le_sqrt (by omega : 484 ≤ n)
      rw [show Nat.sqrt 484=22 by decide +kernel] at h22
      exact h22
  obtain ⟨_,_,_,hi⟩ := hx.dec
  obtain ⟨_,_,_,hj⟩ := hr.dec
  by_cases h3 : 3 ≤ i+j
  · have ht : T ≤ 310 := by
      by_contra! ht
      have h1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) ht) hB
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hm'
      have h3' : 2^501 < 3^311*730 := by decide +kernel
      omega
    let A := 3^(((10*m+635*(3+(if m ≤ 483 then 21 else 22))+754)/124))
    let d := T-((10*m+635*(3+(if m ≤ 483 then 21 else 22))+754)/124)
    have h0 : ((10*m+635*(3+(if m ≤ 483 then 21 else 22))+754)/124) + d = T := by unfold d; omega
    have hd : 635*(i+j) ≤ 635*3+124*d+123 := by unfold d; omega
    have h1 := band_larger hx hr hn hn' ho hu hres h3 (by omega) hd
    have he' : Q+A*(3^d*B)=2^m := by unfold A; rw [← mul_assoc, ← pow_add, h0]; exact he
    obtain ⟨_,_,hQ,hC⟩ := rescale_carry (by positivity) he' hl hh
    apply (not_le.mpr (band_ratios m hm').1)
    calc
      _ ≤ Q := hQ
      _ ≤ k*Q := Nat.le_mul_of_pos_left _ hk
      _ ≤ (r*3^u+(x+1))*B := hh
      _ ≤ 4*3^27*3^d*B := Nat.mul_le_mul_right _ h1
      _ ≤ _ := by rw [mul_assoc (4*3^27)]; exact Nat.mul_le_mul_left _ hC
  · have hu' := (band_outer hn hn' ho (by omega) hu hres).2 (by omega)
    have h1 := (plus_one hx).trans (Nat.pow_le_pow_right (by decide) (by omega : i ≤ 1))
    have h2 := (plus_one hr).trans (Nat.pow_le_pow_right (by decide) (by omega : j ≤ 1))
    obtain ⟨_,_,hx',_⟩ := hx.dec
    obtain ⟨_,_,hr',_⟩ := hr.dec
    rw [show r=1 by omega,one_mul] at hl hh
    rw [show x=1 by omega] at hh
    let d := T-((10*m+635*(2+(if m ≤ 483 then 21 else 22))+754)/124)
    have h0 : ((10*m+635*(2+(if m ≤ 483 then 21 else 22))+754)/124) + d = T := by unfold d; omega
    have he' : Q+3^(((10*m+635*(2+(if m ≤ 483 then 21 else 22))+754)/124))*(3^d*B)=2^m := by rw [← mul_assoc, ← pow_add, h0]; exact he
    obtain ⟨hlo,hhi,_⟩ := rescale_carry (by positivity) he' hl hh
    exact band_unit hm' (by positivity) hu' he' hlo hhi

/-- The total price limits the sixteenth power of the digit product,
including a factor of five times the square root in the exponent. -/
lemma total_weight {x r i j n T : ℕ} (hx : Reachable x i) (hr : Reachable r j)
    (hb : 640*(i+j+Nat.sqrt n)+736 ≤ 109*T) :
    (x*r)^16*3^(5*Nat.sqrt n) < 3^T := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 16 3, pow_mul (x*r)]
  have h1 := Nat.pow_le_pow_left (cube_bound (hx.mul hr)) 16
  rw [← pow_mul 3] at h1
  apply (Nat.mul_le_mul_right _ h1).trans_lt
  rw [← pow_add]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mpr (by omega)

lemma height_eighth {D z n e T : ℕ} (h : D*z+1=2^n)
    (hd : 3^T ≤ D) (hz : z^2 ≤ 2^e) (hc : 5*e < 109*T) : 2^n ≤ D^8 := by
  have h1 : z^2 < (D^7)^2 := by
    calc
      z^2 ≤ 2^e := hz
      _ < 2^(22*T) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
      _ = (2^22)^T := pow_mul _ _ _
      _ ≤ (3^14)^T := Nat.pow_le_pow_left (by decide) _
      _ = (3^T)^14 := by rw [← pow_mul,← pow_mul, mul_comm 14]
      _ ≤ D^14 := Nat.pow_le_pow_left hd _
      _ = (D^7)^2 := by rw [← pow_mul]
  have h2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp h1
  have h3 : 0 < D := (by positivity : 0 < 3^T).trans_le hd
  rw [← h, show (8:ℕ)=7+1 by decide, pow_succ', Nat.succ_le_iff]
  exact Nat.mul_lt_mul_of_pos_left h2 h3

/-- In a modulus longer than twice the square root, the exponent
is too short for any nontrivial return of a binary power.
The lifting argument refines long_gap from PR 394298 (@MonMothma1ABY). -/
lemma first_binary {n k g : ℕ} (hk : 2*Nat.sqrt n < k)
    (hg : 0 < g) (hgn : g ≤ n) : ¬ 3^k ∣ 2^g-1 := by
  intro hd
  have hb : 3^k ∣ 4^g-1 := by
    rw [show (4:ℕ)=2^2 by decide, ← pow_mul, Nat.mul_comm 2 g]
    exact hd.trans (Nat.pow_sub_one_dvd_pow_sub_one _ (dvd_mul_right _ _))
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hlarge : 1 < 4^g := Nat.one_lt_pow hg.ne' (by decide)
  have hv := (padicValNat_dvd_iff_le (by omega : 4^g-1 ≠ 0)).mp hb
  have hval := padicValNat.pow_sub_pow (p:=3) (by decide) (by decide : 1 < 4)
    (by decide) (by decide) hg.ne'
  rw [one_pow,show (4:ℕ)-1=3 by decide,padicValNat.self (by decide)] at hval
  have hh : 3^(k-1) ∣ g := (padicValNat_dvd_iff_le hg.ne').mpr (by omega)
  have h1 : n < 3^(k-1) := by
    calc
      n < (Nat.sqrt n).succ^2 := Nat.lt_succ_sqrt' n
      _ ≤ (3^(Nat.sqrt n))^2 := Nat.pow_le_pow_left
        (Nat.lt_pow_self (by decide : 1 < 3)) _
      _ ≤ 3^(k-1) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (not_lt.mpr (Nat.le_of_dvd hg hh)) (hgn.trans_lt h1)

lemma nonbinary {R n k : ℕ} (hk : 2*Nat.sqrt n < k)
    (hlt : R < 2^n) (hd : 3^k ∣ 2^n-R) : ∀ j : ℕ, R ≠ 2^j := by
  intro j hj
  rw [hj] at hlt hd
  have hjn := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  apply first_binary hk (by omega : 0 < n-j) (by omega)
  apply (((by decide : Nat.Coprime 3 2).pow_left k).pow_right j).dvd_of_dvd_mul_left
  rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_of_le hjn.le]
  exact hd

/-- Replace the original exponent by the first positive exponent
at which its divisor occurs. -/
lemma first_exponent {n D : ℕ} (hn : 0 < n) (h : D ∣ 2^n-1) :
    ∃ d : ℕ, 0 < d ∧ d ∣ n ∧ d ≤ n ∧ D ∣ 2^d-1 ∧
      ∀ j : ℕ, 0 < j → j < d → ¬ D ∣ 2^j-1 := by
  have hp : ∃ j : ℕ, 0 < j ∧ D ∣ 2^j-1 := ⟨n, hn, h⟩
  let d := Nat.find hp
  obtain ⟨hd,hD⟩ : 0 < d ∧ D ∣ 2^d-1 := Nat.find_spec hp
  have hg := Nat.dvd_gcd hD h
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  have hmin : d ≤ d.gcd n := Nat.find_min' hp ⟨Nat.gcd_pos_of_pos_left _ hd,hg⟩
  have he : d.gcd n = d := le_antisymm (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) hmin
  have hdv := Nat.gcd_dvd_right d n
  rw [he] at hdv
  exact ⟨d,hd,hdv,Nat.le_of_dvd hn hdv,hD,fun j hj hjd hj' =>
    (not_le.mpr hjd) (Nat.find_min' hp ⟨hj,hj'⟩)⟩

lemma first_lower {n d D : ℕ} (hd : 0 < d) (h : D ∣ 2^d-1) (hb : 2^n ≤ D^8) :
    n < 8*d := by
  have h1 : 1 < 2^d := Nat.one_lt_pow hd.ne' (by decide)
  have h2 := Nat.le_of_dvd (by omega : 0 < 2^d-1) h
  have h3 := hb.trans_lt (Nat.pow_lt_pow_left (by omega : D < 2^d) (by decide : 8 ≠ 0))
  rw [← pow_mul] at h3
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3
  omega

lemma period_ratio {n d : ℕ} (hd : 0 < d) (ho : n%2=1)
    (hdv : d ∣ n) (hu : n < 8*d) :
    d%2=1 ∧ (n=d ∨ n=3*d ∨ n=5*d ∨ n=7*d) := by
  have h1 : d%2=1 := by
    have hh : ¬ 2 ∣ d := fun he => (show ¬ 2 ∣ n by omega) (he.trans hdv)
    omega
  refine ⟨h1,?_⟩
  obtain ⟨w,rfl⟩ := hdv
  rw [mul_comm d w] at hu ho ⊢
  have hw := Nat.lt_of_mul_lt_mul_right hu
  interval_cases w <;> omega

lemma shrink_charge {n d D z e T : ℕ} (h : D*z+1=2^n)
    (hd : 0 < d) (hsmall : D ∣ 2^d-1) (hz0 : 0 < z) (ht : 3^T ≤ D) (hz : z^2 ≤ 2^e) :
    19*T < 12*d ∧ 2*n ≤ 2*d+e := by
  have h1 : 1 < 2^d := Nat.one_lt_pow hd.ne' (by decide)
  have h2 := Nat.le_of_dvd (by omega : 0 < 2^d-1) hsmall
  have h3 : 3^T < 2^d := by omega
  have h4 : 2^(19*T) < 2^(12*d) := by
    calc
      _ = ((2:ℕ)^19)^T := pow_mul _ _ _
      _ ≤ (3^12)^T := Nat.pow_le_pow_left (by decide) _
      _ = (3^T)^12 := by rw [← pow_mul,← pow_mul,mul_comm 12]
      _ < (2^d)^12 := Nat.pow_lt_pow_left h3 (by decide)
      _ = _ := by rw [← pow_mul, mul_comm d]
  have h5 := Nat.mul_lt_mul_of_pos_right (by omega : D < 2^d) hz0
  have h6 : 2^n ≤ 2^d*z := by omega
  have h7 := Nat.pow_le_pow_left h6 2
  rw [mul_pow, ← pow_mul, ← pow_mul] at h7
  have h8 := h7.trans (Nat.mul_le_mul_left _ hz)
  rw [← pow_add] at h8
  have h9 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h8
  exact ⟨(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h4, by omega⟩

set_option maxRecDepth 7000 in
lemma first_cutoff {n d e T : ℕ} (hn : 503 ≤ n) (ho : d%2=1)
    (hd : n=d ∨ n=3*d ∨ n=5*d ∨ n=7*d)
    (ht : 19*T < 12*d) (he : 2*n ≤ 2*d+e)
    (hc : 640*(2+Nat.sqrt n)+636+5*e ≤ 109*T) : 503 ≤ d := by
  by_contra! hlt
  have h0 : 3*d ≤ n := by omega
  have tab : ∀ j : Fin 502, j.val ≤ 14*Nat.sqrt (3*j.val) := by decide +kernel
  have h1 : d ≤ 14*Nat.sqrt (3*d) := tab ⟨d,by omega⟩
  have h2 := Nat.sqrt_le_sqrt h0
  omega

lemma short_value {d k x : ℕ} (hx : 0 < x)
    (hs : x^8*3^(2*Nat.sqrt d) < 3^k) : x < 3^k ∧ 2*Nat.sqrt d < k := by
  constructor
  · have h1 := Nat.pow_le_pow_right hx (by decide : 1 ≤ 8)
    rw [pow_one] at h1
    exact h1.trans_lt ((Nat.le_mul_of_pos_right _ (by positivity)).trans_lt hs)
  · apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt hs

lemma remove_power {P D d k : ℕ} (hd : D ∣ 2^d-1) (hp : P < D)
    (hd0 : 0 < d) (hk : 2*Nat.sqrt d < k) (h : 3^k ∣ D-P) :
    ∀ j : ℕ, P*((2^d-1)/D)+1 ≠ 2^j := by
  let c := (2^d-1)/D
  have h1 : 1 < 2^d := Nat.one_lt_pow hd0.ne' (by decide)
  have he : D*c=2^d-1 := Nat.mul_div_cancel' hd
  have hc : 0 < c := Nat.pos_of_mul_pos_left (show 0 < D*c by omega)
  have hh := Nat.mul_lt_mul_of_pos_right hp hc
  apply nonbinary hk (show P*c+1 < 2^d by omega)
  rw [show 2^d-(P*c+1)=(D-P)*c by rw [Nat.sub_mul]; omega]
  exact dvd_mul_of_dvd_left h _

lemma read_inner {D H x r A W t : ℕ} (hx : x < 3^t) (hr : r < 3^t)
    (hr' : 0 < r) (ha : 0 < A) (hw : 2 ≤ W)
    (hH : H=r+3^t*A) (hD : D=x+H*W) :
    D%H=x ∧ D/H=W ∧ H%3^t=r ∧ 2*H ≤ D ∧ 3^t < H ∧
    x+r*W < D ∧ 3^t ∣ D-(x+r*W) := by
  have h1 : 3^t < H := by
    rw [hH]
    exact (Nat.le_mul_of_pos_right _ ha).trans_lt (Nat.lt_add_of_pos_left hr')
  have h2 := (Nat.div_mod_unique (by omega : 0 < H)).mpr ⟨hD.symm, hx.trans h1⟩
  have h3 : H%3^t=r := by rw [hH,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  have h4 := Nat.mul_le_mul_left H hw
  rw [mul_comm H 2] at h4
  have h5 : D=x+r*W+3^t*(A*W) := by rw [hD,hH]; ring
  refine ⟨h2.2,h2.1,h3,by omega,h1,?_,?_⟩
  · have : 0 < W := by omega
    rw [h5]; exact Nat.lt_add_of_pos_right (by positivity)
  · rw [h5,Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _

lemma outer_test (hA : H1) {d D k X : ℕ} (hd : 503 ≤ d) (ho : d%2=1)
    (hb : 2^d ≤ D^8) (hf : D ∣ 2^d-1)
    (hmin : ∀ j : ℕ, 0 < j → j < d → ¬ D ∣ 2^j-1)
    (hx : 0 < X) (hlt : X < D) (h : 3^k ∣ D-X) :
    3^k ≤ X^8*3^(2*Nat.sqrt d) := by
  by_contra! hs
  obtain ⟨hX,hk⟩ := short_value hx hs
  have hmod : D%3^k=X := by
    have he := (Nat.modEq_iff_dvd' hlt.le).mpr h
    exact Eq.trans he.symm (Nat.mod_eq_of_lt hX)
  have h1 := hA d D k hd ho hb hf hmin
  rw [hmod] at h1
  exact (not_le.mpr hs) (h1 (remove_power hf hlt (by omega) hk h))

/-- Apply the first test both before and after absorbing the loose
digit r. This rules out small quotients even if u itself is small. -/
lemma two_pass {x r W d t u : ℕ} (hx : 0 < x) (hr : 0 < r)
    (h0 : (x*r)^16*3^(5*Nat.sqrt d) < 3^(t+u))
    (h1 : 3^u ≤ x^8*3^(2*Nat.sqrt d))
    (h2 : 3^(t+u) ≤ (x+r*W)^8*3^(2*Nat.sqrt d)) :
    (x*r^2)^8*3^(3*Nat.sqrt d) < 3^t ∧
    (x*r)^8*3^(3*Nat.sqrt d) < (W+1)^8 := by
  have he : 3^(5*Nat.sqrt d)=3^(3*Nat.sqrt d)*3^(2*Nat.sqrt d) := by
    rw [← pow_add]; congr 1; omega
  have h3 : x+r*W ≤ (x*r)*(W+1) := by
    have h4 := Nat.le_mul_of_pos_right x hr
    have h5 := Nat.mul_le_mul_right W (Nat.le_mul_of_pos_left r hx)
    rw [mul_add,mul_one]
    omega
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=x^8*3^(2*Nat.sqrt d))
    calc
      _ = (x*r)^16*3^(5*Nat.sqrt d) := by rw [he]; ring
      _ < 3^(t+u) := h0
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ h1
  · apply Nat.lt_of_mul_lt_mul_right (a:=(x*r)^8*3^(2*Nat.sqrt d))
    calc
      _ = (x*r)^16*3^(5*Nat.sqrt d) := by rw [he]; ring
      _ < 3^(t+u) := h0
      _ ≤ (x+r*W)^8*3^(2*Nat.sqrt d) := h2
      _ ≤ ((x*r)*(W+1))^8*3^(2*Nat.sqrt d) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h3 _)
      _ = _ := by rw [mul_pow (x*r)]; ring

lemma no_small_digits (hA : H1) (hB : H2) {d D H x r u t A V : ℕ}
    (hd : 503 ≤ d) (ho : d%2=1) (hb : 2^d ≤ D^8) (hf : D ∣ 2^d-1)
    (hmin : ∀ j : ℕ, 0 < j → j < d → ¬ D ∣ 2^j-1)
    (hx : 0 < x) (hr : 0 < r) (ha : 0 < A) (hv : 0 < V)
    (hw : 2 ≤ 3^u*V)
    (hH : H=r+3^t*A) (hD : D=x+H*(3^u*V))
    (hg : (x*r)^16*3^(5*Nat.sqrt d) < 3^(t+u)) : False := by
  have h1 : D=x+3^u*(H*V) := by rw [hD]; ring
  have h2 : D=x+r*(3^u*V)+3^(t+u)*(A*V) := by rw [hD,hH,pow_add]; ring
  have hp : 0 < H := by omega
  have hq1 := outer_test (k:=u) hA hd ho hb hf hmin hx
    (by rw [h1]; exact Nat.lt_add_of_pos_right (by positivity))
    (by rw [h1,Nat.add_sub_cancel_left]; exact dvd_mul_right _ _)
  have hq2 := outer_test (k:=t+u) hA hd ho hb hf hmin
    (by positivity : 0 < x+r*(3^u*V))
    (by rw [h2]; exact Nat.lt_add_of_pos_right (by positivity))
    (by rw [h2,Nat.add_sub_cancel_left]; exact dvd_mul_right _ _)
  obtain ⟨hs,hwide⟩ := two_pass hx hr hg hq1 hq2
  have hs' := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0 < 3) (by omega : 2*Nat.sqrt d ≤ 3*Nat.sqrt d))).trans_lt hs
  obtain ⟨hl,hk⟩ := short_value (by positivity : 0 < x*r^2) hs'
  have hx' := (Nat.le_mul_of_pos_right x (by positivity : 0 < r^2)).trans_lt hl
  have hr' := (Nat.le_mul_of_pos_right r hr).trans_lt
    ((Nat.le_mul_of_pos_left _ hx).trans_lt (by rw [← pow_two]; exact hl))
  obtain ⟨he,hv',hy,h2',ht,hlt,hdiv⟩ := read_inner hx' hr' hr ha hw hH hD
  have h3 := hB d D H t hd ho hb hf hmin h2' ht
  dsimp only at h3
  rw [he,hy,hv'] at h3
  exact (not_le.mpr hs) (h3 hx hr hwide (remove_power hf hlt (by omega) hk hdiv))

lemma pass_to_first (hA : H1) (hB : H2) {n z D H x r u t A V i j e : ℕ}
    (hn : 503 ≤ n) (ho : n%2=1) (hz : 0 < z) (he : D*z+1=2^n)
    (hx : 0 < x) (hr : 0 < r) (hxi : Reachable x i) (hrj : Reachable r j)
    (ha : 0 < A) (hv : 0 < V)
    (hw : 2 ≤ 3^u*V)
    (hH : H=r+3^t*A) (hD : D=x+H*(3^u*V))
    (he2 : z^2 ≤ 2^e)
    (hc : 640*(i+j+Nat.sqrt n)+636+5*e ≤ 109*(t+u)) (h20 : 20 ≤ e) :
    False := by
  have hD1 : 3^(t+u) ≤ D := by
    rw [pow_add,hD]
    exact (Nat.mul_le_mul
      (show 3^t ≤ H by rw [hH]; exact (Nat.le_mul_of_pos_right _ ha).trans (Nat.le_add_left _ _))
      (Nat.le_mul_of_pos_right _ hv)).trans (Nat.le_add_left _ _)
  have h8 := height_eighth he hD1 he2 (by omega)
  have hDiv : D ∣ 2^n-1 := by rw [← he, Nat.add_sub_cancel]; exact dvd_mul_right _ _
  obtain ⟨d,hd,hdv,hle,hf,hmin⟩ := first_exponent (by omega : 0 < n) hDiv
  have h8' := (Nat.pow_le_pow_right (by decide : 0 < 2) hle).trans h8
  have hsmall := first_lower hd hf h8
  obtain ⟨ho',hdn⟩ := period_ratio hd ho hdv hsmall
  obtain ⟨ht,hz'⟩ := shrink_charge he hd hf hz hD1 he2
  obtain ⟨_,_,_,hi⟩ := hxi.dec
  obtain ⟨_,_,_,hj⟩ := hrj.dec
  have hcut := first_cutoff hn ho' hdn ht hz' (by omega)
  have hroot := Nat.sqrt_le_sqrt hle
  have hg := total_weight (T:=t+u) (n:=d) hxi hrj (by omega)
  exact no_small_digits hA hB hcut ho' h8' hf hmin hx hr ha hv hw hH hD hg

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro hA hB n x r z a b t u S W m Q hn ho hz hx hr hs hw i j f g e B T w R
    hw2 _ _ _ _ hz2 hb hQ hm he _ _ _ _ hu hres hc hc' _ _ _ _
  have hz0 : 0 < z := by omega
  have hx' : Reachable x i := Reachable.complexity hx
  have hr' : Reachable r j := Reachable.complexity hr
  have hB0 : 730 ≤ B := hz.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hs hw))
  have h20 : 20 ≤ e := by
    have h20' : 20 ≤ complexity z := by
      by_contra! hsmall
      have h1 := (Nat.pow_le_pow_left hz 256).trans hz2
      have h2 := h1.trans (Nat.pow_le_pow_right (by decide) (by omega : 127*complexity z ≤ 127*19))
      exact (not_le.mpr (by decide +kernel)) h2
    unfold e
    omega
  have hp : (x+r*(2^b*3^u*W))*z+1=2^(a+b)*Q := hQ
  obtain ⟨hl,hhi⟩ := carry_price hz0 hw hs hb hp
  have hcut := band_cut hx' hr' hn ho (by omega : m ≤ n) hB0 (by positivity)
    he hl hhi hu hres (by omega) (by omega)
  let H := r+2^a*3^t*S
  let D := x+H*w
  have hc0 : D*z+1=2^n := by
    calc
      D*z+1 = R + 2^(a+b)*(3^T*B) := by
        unfold D H R w T B
        rw [pow_add,pow_add]
        ring
      _ = 2^(a+b)*(Q+3^T*B) := by rw [hQ,mul_add]
      _ = _ := by rw [he,← pow_add,Nat.add_comm (a+b),hm]
  have hz' : z^2 ≤ 2^e := (reduced_size hz2).trans
    (Nat.pow_le_pow_right (by decide) (by unfold e; omega))
  have hw' : 3^u*(2^b*W)=w := by unfold w; ring
  have hh' : H=r+3^t*(2^a*S) := by unfold H; ring
  exact (pass_to_first (t:=t) (u:=u) (A:=2^a*S) (V:=2^b*W) (H:=H) hA hB
    hcut ho hz0 hc0 hx hr hx' hr' (by positivity) (by positivity)
    (by rw [hw']; exact hw2) hh' (by rw [hw']) hz' hc h20).elim

end OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1_H2_R1_H1_R1
