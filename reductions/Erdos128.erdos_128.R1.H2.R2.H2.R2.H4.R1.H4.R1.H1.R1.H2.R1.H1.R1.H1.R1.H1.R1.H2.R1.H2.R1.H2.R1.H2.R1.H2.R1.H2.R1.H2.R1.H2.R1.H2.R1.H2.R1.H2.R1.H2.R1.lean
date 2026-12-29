import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! On each rotated triple, cap the edge mass from the root filled first.
Reserve the edges required by the cuts on the complement. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (a b r e x y U V c k q : ℚ) (f : Bool),
    a≤r → r≤a+b → x≤q → 0≤U → 0≤V → k<V → (f=true → k<U) →
    e+x+y+U+V≤c → b<50*(b*x+(r-a)*(e+y)) →
    b<50*((a+b-r)*q+(r-a)*(c-max 0 k*(if f then 2 else 1)))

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
 let W I := ∑ j∈I,∑ k∈I,w j k
 let Z c I := ∑ j∈I,z c j
 13/27≤h → a<b → 200*b<69 → 93<500*a → 1<2*(a+b) → 8*(a+b)<5 →
 a+b+(∑ j,s j)=1 → (∀ j,0<s j) → 197/2000<D → 9*D≤1 → 3<500*E → 250*E<11 →
 0≤e → e≤a*b → a<50*(h-b)*e → b<50*(h-a)*e →
 (∀ c j,0 ≤ z c j ∧ z c j ≤ s j*(h-p (!c)-s (j+1)-s (j-1))) →
 (∀ j,a+t j<h ∧ t j≤t 0) →
 (∀ j k : Fin 7,j≠k → j+1≠k → k+1≠j → b+s j+s k<h) →
 1<50*(v 0+v 2+v 4) → 1<50*(v 1+v 3+v 5+v 6+s 5*s 6) →
 (b+t 0≤1/2 → 1<50*(u 1+u 3+u 5+u 6+s 5*s 6)) →
 e+E-s 5*s 6<16/225 →
 b*(a+b)<50*(h-t 0)*(b*(1/9-e-E-(1/50-s 5*s 6)-
   (if b+t 0≤1/2 then 1/50-s 5*s 6 else 0))+(h-t 0-a)*e) →
 a+b+50*a*e<50*b*(1/9-E-(1/50-s 5*s 6)-
   (if b+t 0≤1/2 then 1/50-s 5*s 6 else 0)) →
 (∀ j,h-b≤t j →
   let r:=h-t j
   let k:=1/50-s (j+5)*s (j+6)
   let c:=1/9-E
   b*(a+b)*(h-b)+a*r*(a+b-r)<
     50*r*(h-b)*min (b*(c-k)) (b*(c-2*k)+max 0 (h+b+t j-1)*(e+k))) →
 (∀ j c,p c+t j≤h →
   let r:=h-t j
   let k:=max 0 (1/50-s (j+5)*s (j+6))
   let q:=(h-p (!c))*t j-(E-s (j+5)*s (j+6))
   p (!c)<50*((a+b-r)*q+(r-p c)*(1/9-E-k*(if h+b+t j≤1 then 2 else 1)))) →
 (∀ I,M I≤h → h≤a+M I → (a+b)*(1-25*W I)<50*(h-M I)*(1/9-e-E)) →
 (∀ I c,h≤p c+M I → 1<25*(W I+2*Z c I)) →
 (∀ I c,M I≤h → h≤p c+M I → p c<25*(p c*W I+2*(h-M I)*Z c I)) →
 (∀ I c,p c+M I≤h → h≤a+b+M I →
   p (!c)<25*(p (!c)*(W I+2*Z c I)+2*(h-p c-M I)*(e+Z (!c) I))) →
 (∀ I c k,k∉I → p c+M I≤h → h≤p c+M I+s k →
   s k<25*(s k*(W I+2*Z c I)+2*(h-p c-M I)*(z c k+∑ j∈I,w j k))) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro bound solve a b e s u v
  dsimp only
  intro hlo hab hb ha hablo habhi hmass hs dlo dhi elo ehi en ecap ea eb
    cap triples pairs vT vC uC edgeBudget budget anchor rotated
    combined whole fracRoot fracBoth fracCycle
  classical
  let h : ℚ := min (1/2) (b+(s 0+s (0+2)+s (0+4)))
  let E : ℚ := ∑ i : Fin 7, s i*s (i+1)
  refine solve a b e s u v hlo hab hb ha hablo habhi hmass hs dlo dhi elo ehi en ecap ea eb
    cap triples pairs vT vC uC edgeBudget budget anchor rotated ?_ combined whole fracRoot fracBoth fracCycle
  intro j c0 hfit
  let A := if c0 then b else a
  let B := if !c0 then b else a
  let z (c : Bool) (i : Fin 7) := if c then v i else u i
  have hAB : A+B=a+b := by
    cases c0 <;> simp [A,B,add_comm]
  have sharpened :
      let t := s j+s (j+2)+s (j+4)
      let r := h-t
      let k := max 0 (1/50-s (j+5)*s (j+6))
      let q := (h-B)*t-(E-s (j+5)*s (j+6))
      B<50*((a+b-r)*q+(r-A)*(1/9-E-k*(if h+b+t≤1 then 2 else 1))) := by
    dsimp only
    let T (j : Fin 7) : Finset (Fin 7) := {j,j+2,j+4}
    let C (j : Fin 7) : Finset (Fin 7) := {j+1,j+3,j+5,j+6}
    let t := s j+s (j+2)+s (j+4)
    let r := h-t
    let w := s (j+5)*s (j+6)
    let x := ∑ i ∈ T j, z c0 i
    let y := ∑ i ∈ T j, z (!c0) i
    let k := 1/50-w
    let U := ∑ i ∈ C j, u i
    let V := ∑ i ∈ C j, v i
    let c := 1/9-E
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
    let q := ∑ i∈T j,s i*(h-B-s (i+1)-s (i-1))
    have capSum (i : Fin 7) (d : ℚ) :
        (∑ l∈T i,s l*(d-s (l+1)-s (l-1))) =
          d*(s i+s (i+2)+s (i+4))-(E-s (i+5)*s (i+6)) := by
      have rotE : (∑ l : Fin 7, s (i+l)*s ((i+l)+1)) = E :=
        Equiv.sum_comp (Equiv.addLeft i) (fun l => s l*s (l+1))
      have prev : ∀ l : Fin 7, l-1=l+6 := by decide
      rw [sumT, ← rotE, Fin.sum_univ_seven]
      simp only [prev, add_assoc, Fin.reduceAdd, add_zero]
      ring
    have hqeq : q = (h-B)*t-(E-w) := capSum j (h-B)
    have tm : ∑ i ∈ T j, s i = t := sumT s j
    have cm : ∑ i ∈ C j, s i = 1-a-b-t := by linarith only [hmass, repart s, tm]
    have ht := (triples j).1
    change a+t < h at ht
    change A+t ≤ h at hfit
    have hh : h ≤ 1/2 := min_le_left _ _
    have ta0 : 0 < t := by
      dsimp only [t]
      linarith only [hs j, hs (j+2), hs (j+4)]
    have hj : h ≤ a+b+t := by linarith only [hh, hablo, ta0]
    have har : A ≤ r := by
      dsimp only [r]
      linarith only [hfit]
    have hrab : r ≤ A+B := by
      dsimp only [r]
      linarith only [hj,hAB]
    have hc : B < 50*(B*x+(r-A)*(e+y)) := by
      have cut := fracBoth (T j) c0
      rw [tm, tw] at cut
      change A+t ≤ h → h ≤ a+b+t →
        B < 25*(B*(0+2*x)+2*(h-A-t)*(e+y)) at cut
      have hc := cut hfit hj
      dsimp only [r]
      calc
        B < 25*(B*(0+2*x)+2*(h-A-t)*(e+y)) := hc
        _ = 50*(B*x+(h-t-A)*(e+y)) := by ring
    have hq : x ≤ q := Finset.sum_le_sum fun i _ => (cap c0 i).2
    have u0 : 0 ≤ U := Finset.sum_nonneg fun i _ => (cap false i).1
    have v0 : 0 ≤ V := Finset.sum_nonneg fun i _ => (cap true i).1
    have vhi : k < V := by
      have cut := whole (C j) true
      simp only [if_true] at cut
      rw [cm, cw] at cut
      change h ≤ b+(1-a-b-t) → 1<25*(2*w+2*V) at cut
      have hc := cut (by linarith only [hh,ht])
      dsimp only [k]
      linarith only [hc]
    have total : e+x+y+U+V ≤ c := by
      have hd := dhi
      change 9*(E+e+(∑ i,u i)+(∑ i,v i)) ≤ 1 at hd
      rw [← repart u, ← repart v] at hd
      dsimp only [c]
      cases c0 <;> simp only [x,y,z,U,V,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false] <;>
        linarith only [hd]
    change B<50*((a+b-r)*((h-B)*t-(E-w))+(r-A)*(c-max 0 k*(if h+b+t≤1 then 2 else 1)))
    rw [← hAB, ← hqeq]
    by_cases hf : h+b+t≤1
    · rw [if_pos hf]
      have cut := whole (C j) false
      simp only [Bool.false_eq_true, if_false] at cut
      rw [cm, cw] at cut
      change h ≤ a+(1-a-b-t) → 1<25*(2*w+2*U) at cut
      have hcut := cut (by linarith only [hf])
      have uhi : k < U := by
        dsimp only [k]
        linarith only [hcut]
      simpa only [if_true] using
        bound A B r e x y U V c k q true har hrab hq u0 v0 vhi (fun _ => uhi) total hc
    · rw [if_neg hf]
      simpa only [Bool.false_eq_true, if_false] using
        bound A B r e x y U V c k q false har hrab hq u0 v0 vhi
          (fun bad => Bool.noConfusion bad) total hc
  exact sharpened

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
