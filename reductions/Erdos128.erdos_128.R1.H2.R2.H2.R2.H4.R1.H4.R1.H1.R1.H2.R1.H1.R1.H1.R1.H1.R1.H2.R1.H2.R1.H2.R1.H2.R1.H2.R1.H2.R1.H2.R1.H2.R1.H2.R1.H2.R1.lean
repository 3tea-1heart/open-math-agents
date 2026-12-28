import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Rotate the independent triple and use its complement to pay for the
whole cuts. The singleton-root cut then removes the root edge from the budget. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (a b r d e x y q : ℚ), 0<a → r≤b → 0<d → 0<r →
    a<50*d*e → b<50*r*y → b<50*(b*x+(r-a)*(e+y)) →
    x+y+e≤q → b*(a+b)*d+a*r*(a+b-r)<50*r*b*d*q

def H2 : Prop :=
  ∀ (a b e : ℚ) (s u v : Fin 7 → ℚ),
  let t j := s j+s (j+2)+s (j+4)
  let h := min (1/2) (b+t 0)
  let E := ∑ j,s j*s (j+1)
  let D := E+e+(∑ j,u j)+(∑ j,v j)
  let p (c : Bool) := if c then b else a
  let z (c : Bool) j := if c then v j else u j
  let M (I : Finset (Fin 7)) := ∑ j∈I,s j
  let w (j k : Fin 7) := if j+1=k ∨ k+1=j then s j*s k else 0
  let W (I : Finset (Fin 7)) := ∑ j∈I,∑ k∈I,w j k
  let Z c (I : Finset (Fin 7)) := ∑ j∈I,z c j
  13/27≤h → a<b → 200*b<69 → 93<500*a → 1<2*(a+b) → 8*(a+b)<5 →
  a+b+(∑ j,s j)=1 → (∀ j,0<s j) →
  197/2000<D → 9*D≤1 → 3<500*E → 250*E<11 →
  0≤e → e≤a*b → a<50*(h-b)*e → b<50*(h-a)*e →
  (∀ j,0≤u j ∧ 0≤v j) →
  (∀ j,u j ≤ s j*(h-b-s (j+1)-s (j-1))) →
  (∀ j,v j ≤ s j*(h-a-s (j+1)-s (j-1))) →
  (∀ j,a+t j<h) →
  (∀ j k : Fin 7,j≠k → j+1≠k → k+1≠j → b+s j+s k<h) →
  (∀ j,t j≤t 0) →
  1<50*(v 0+v 2+v 4) → 1<50*(v 1+v 3+v 5+v 6+s 5*s 6) →
  (b+t 0≤1/2 → 1<50*(u 1+u 3+u 5+u 6+s 5*s 6)) →
  e+E-s 5*s 6<16/225 →
  b*(a+b)<50*(h-t 0)*(b*(1/9-e-E-(1/50-s 5*s 6)-
    (if b+t 0≤1/2 then 1/50-s 5*s 6 else 0))+(h-t 0-a)*e) →
  a+b+50*a*e<50*b*(1/9-E-(1/50-s 5*s 6)-
    (if b+t 0≤1/2 then 1/50-s 5*s 6 else 0)) →
  (∀ j,h-b≤t j →
    let r := h-t j
    let w' := s (j+5)*s (j+6)
    let q := 1/9-E-(1/50-w')-(if h≤1-b-t j then 1/50-w' else 0)
    b*(a+b)*(h-b)+a*r*(a+b-r)<50*r*b*(h-b)*q) →
  (∀ I,M I≤h → h≤a+M I → (a+b)*(1-25*W I)<50*(h-M I)*(1/9-e-E)) →
  (∀ I c,h≤p c+M I → 1<25*(W I+2*Z c I)) →
  (∀ I c,M I≤h → h≤p c+M I → p c<25*(p c*W I+2*(h-M I)*Z c I)) →
  (∀ I c,p c+M I≤h → h≤a+b+M I →
    p (!c)<25*(p (!c)*(W I+2*Z c I)+2*(h-p c-M I)*(e+Z (!c) I))) →
  (∀ I c k,k∉I → p c+M I≤h → h≤p c+M I+s k →
    s k<25*(s k*(W I+2*Z c I)+2*(h-p c-M I)*(z c k+∑ j∈I,w j k))) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro eliminate solve a b e s u v
  dsimp only
  intro hlo hab hb ha hablo habhi hmass hs dlo dhi elo ehi en ecap
    ea eb uvn uc vc ta pairs top vT vC uC edgeBudget budget combined whole fracRoot fracBoth fracCycle
  classical
  let h : ℚ := min (1/2) (b+(s 0+s (0+2)+s (0+4)))
  let E : ℚ := ∑ i : Fin 7, s i*s (i+1)
  change a < 50*(h-b)*e at ea
  have hbpos : 0 < h-b := by
    by_contra! hbad
    have hz := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ) ≤ 50 by norm_num) hbad) en
    linarith only [ha, ea, hz]
  let t0 := s 0+s (0+2)+s (0+4)
  let r0 := h-t0
  let w0 := s 5*s 6
  let q0 := 1/9-E-(1/50-w0)-(if b+t0≤1/2 then 1/50-w0 else 0)
  have anchor : a+b+50*a*e<50*b*q0 := by
    have pa : 0 < a := by linarith only [ha]
    have pb := pa.trans hab
    have pr : 0 < r0 := by
      have hta := ta 0
      change a+t0 < h at hta
      change 0 < h-t0
      linarith only [pa,hta]
    have hrb : r0 ≤ b := by
      have hh : h ≤ b+t0 := min_le_right _ _
      change h-t0 ≤ b
      linarith only [hh]
    have orig : b*(a+b) < 50*r0*(b*q0-(a+b-r0)*e) := by
      change b*(a+b) < 50*r0*(b*(1/9-e-E-(1/50-w0)-
        (if b+t0≤1/2 then 1/50-w0 else 0))+(r0-a)*e) at budget
      dsimp only [q0]
      linarith only [budget]
    let K := b*q0-(a+b-r0)*e
    have hK : 0 < K := by
      have hprod : 0 < 50*r0*K := (mul_pos pb (add_pos pa pb)).trans orig
      exact pos_of_mul_pos_right hprod (by positivity)
    have hmono := mul_le_mul_of_nonneg_right hrb (show 0 ≤ 50*K by positivity)
    have hgap := mul_nonneg (mul_nonneg pb.le (sub_nonneg.mpr hrb)) en
    have hscaled : b*(a+b+50*a*e)<b*(50*b*q0) := by
      dsimp only [K] at hmono
      linarith only [orig,hmono,hgap]
    exact lt_of_mul_lt_mul_left hscaled pb.le
  have rot (j : Fin 7) (hj : h-b ≤ s j+s (j+2)+s (j+4)) :
      let t := s j+s (j+2)+s (j+4)
      let r := h-t
      let w := s (j+5)*s (j+6)
      let q := 1/9-E-(1/50-w)-(if h≤1-b-t then 1/50-w else 0)
      b*(a+b)*(h-b)+a*r*(a+b-r)<50*r*b*(h-b)*q := by
    dsimp only
    let T (j : Fin 7) : Finset (Fin 7) := {j,j+2,j+4}
    let C (j : Fin 7) : Finset (Fin 7) := {j+1,j+3,j+5,j+6}
    let t := s j+s (j+2)+s (j+4)
    let r := h-t
    let w := s (j+5)*s (j+6)
    let x := ∑ i ∈ T j, u i
    let y := ∑ i ∈ T j, v i
    let q := 1/9-E-(1/50-w)-(if h≤1-b-t then 1/50-w else 0)
    have cpl : ∀ k, C k = (T k)ᶜ := by decide
    have sumT (f : Fin 7 → ℚ) (k : Fin 7) :
        ∑ i ∈ T k, f i = f k+f (k+2)+f (k+4) := by
      have h1 : ∀ k : Fin 7, k ∉ ({k+2,k+4} : Finset (Fin 7)) := by decide
      have h2 : ∀ k : Fin 7, k+2 ∉ ({k+4} : Finset (Fin 7)) := by decide
      dsimp only [T]
      rw [Finset.sum_insert (h1 k), Finset.sum_insert (h2 k), Finset.sum_singleton]
      ring
    have repart (f : Fin 7 → ℚ) :
        (∑ i ∈ T j, f i)+(∑ i ∈ C j, f i)=∑ i, f i := by
      rw [cpl]
      exact Finset.sum_add_sum_compl _ _
    have tw (k : Fin 7) :
        (∑ i ∈ T k, ∑ l ∈ T k, if i+1=l ∨ l+1=i then s i*s l else 0)=0 := by
      have hn : ∀ k i l : Fin 7, i ∈ T k → l ∈ T k → ¬ (i+1=l ∨ l+1=i) := by decide
      exact Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun l hl => if_neg (hn k i l hi hl)
    have sumC (f : Fin 7 → ℚ) (k : Fin 7) :
        ∑ i ∈ C k, f i = f (k+1)+f (k+3)+f (k+5)+f (k+6) := by
      have h1 : ∀ k : Fin 7, k+1 ∉ ({k+3,k+5,k+6} : Finset (Fin 7)) := by decide
      have h2 : ∀ k : Fin 7, k+3 ∉ ({k+5,k+6} : Finset (Fin 7)) := by decide
      have h3 : ∀ k : Fin 7, k+5 ∉ ({k+6} : Finset (Fin 7)) := by decide
      dsimp only [C]
      rw [Finset.sum_insert (h1 k), Finset.sum_insert (h2 k),
        Finset.sum_insert (h3 k), Finset.sum_singleton]
      ring
    have cw (k : Fin 7) :
        (∑ i ∈ C k, ∑ l ∈ C k, if i+1=l ∨ l+1=i then s i*s l else 0)
          =2*(s (k+5)*s (k+6)) := by
      have adjacent (i l : Fin 7) :
          ((k+i)+1=k+l ∨ (k+l)+1=k+i) ↔ (i+1=l ∨ l+1=i) := by
        simp only [add_assoc, add_left_cancel_iff]
      simp only [sumC, adjacent, Fin.reduceAdd, Fin.reduceEq, or_false, false_or,
        if_true, if_false, zero_add, add_zero]
      ring
    have tm : ∑ i ∈ T j, s i = t := sumT s j
    have cm : ∑ i ∈ C j, s i = 1-a-b-t := by linarith only [hmass, repart s, tm]
    have hpos : 0 < a := by linarith only [ha]
    have har : a < r := by
      have ht := ta j
      change a+t < h at ht
      change a < h-t
      linarith only [ht]
    have hr := hpos.trans har
    have hrb : r ≤ b := by
      change h-b ≤ t at hj
      change h-t ≤ b
      linarith only [hj]
    have fy : b < 50*r*y := by
      have cut := fracRoot (T j) true
      simp only [if_true] at cut
      rw [tm, tw] at cut
      change t ≤ h → h ≤ b+t → b < 25*(b*0+2*(h-t)*y) at cut
      have ht : h = r+t := by dsimp [r]; ring
      have hc := cut (by linarith only [ht,hr]) (by linarith only [ht,hrb])
      linarith only [hc]
    have fxy : b < 50*(b*x+(r-a)*(e+y)) := by
      have cut := fracBoth (T j) false
      simp only [Bool.not_false, Bool.false_eq_true, if_false, if_true] at cut
      rw [tm, tw] at cut
      change a+t ≤ h → h ≤ a+b+t →
        b < 25*(b*(0+2*x)+2*(h-a-t)*(e+y)) at cut
      have ht : h = r+t := by dsimp [r]; ring
      have hc := cut (by linarith only [ht,har]) (by linarith only [ht,hrb,hpos])
      rw [ht] at hc
      linarith only [hc]
    have hcV : 1/50-w < ∑ i ∈ C j, v i := by
      have cut := whole (C j) true
      simp only [if_true] at cut
      rw [cm, cw] at cut
      change h ≤ b+(1-a-b-t) → 1<25*(2*w+2*(∑ i ∈ C j, v i)) at cut
      have hh : h ≤ 1/2 := min_le_left _ _
      have ht : h = r+t := by dsimp [r]; ring
      have hc := cut (by linarith only [ht,hh,har])
      linarith only [hc]
    have qbound : x+y+e ≤ q := by
      have H := dhi
      change 9*(E+e+(∑ i,u i)+(∑ i,v i)) ≤ 1 at H
      rw [← repart u, ← repart v] at H
      change 9*(E+e+(x+∑ i ∈ C j,u i)+(y+∑ i ∈ C j,v i)) ≤ 1 at H
      change x+y+e ≤ 1/9-E-(1/50-w)-(if h≤1-b-t then 1/50-w else 0)
      split_ifs with hrC
      · have cut := whole (C j) false
        simp only [Bool.false_eq_true, if_false] at cut
        rw [cm, cw] at cut
        change h ≤ a+(1-a-b-t) → 1<25*(2*w+2*(∑ i ∈ C j,u i)) at cut
        have hc := cut (by linarith only [hrC])
        linarith only [H,hcV,hc]
      · have hz : 0 ≤ ∑ i ∈ C j,u i := Finset.sum_nonneg fun i _ => (uvn i).1
        linarith only [H,hcV,hz]
    exact eliminate a b r (h-b) e x y q hpos hrb hbpos hr ea fy fxy qbound
  exact solve a b e s u v hlo hab hb ha hablo habhi hmass hs dlo dhi elo ehi en ecap
    ea eb uvn uc vc ta pairs top vT vC uC edgeBudget budget anchor rot combined whole fracRoot fracBoth fracCycle


end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
