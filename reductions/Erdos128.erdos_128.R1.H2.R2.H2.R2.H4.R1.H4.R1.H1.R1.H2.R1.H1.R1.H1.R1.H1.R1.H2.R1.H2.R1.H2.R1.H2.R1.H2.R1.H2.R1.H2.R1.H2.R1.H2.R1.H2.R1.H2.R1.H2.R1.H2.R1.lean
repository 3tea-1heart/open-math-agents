import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use the fractional root cuts to reserve attachment mass on the complement
of the heaviest independent triple. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (a b e d x k U V B : ℚ), 0<d → 0≤x → x≤b → U+V<B →
    b*k<d*V → (x=0 → a*k<d*U) →
    (0<x → d=a+x) → (0<x → b*k<b*U+x*(e+V)) →
    if 0<x then b*(a+b)*k < b*d*B+x*d*e else (a+b)*k < d*B

def H2 : Prop :=
 ∀ (a b e : ℚ) (s u v : Fin 7 → ℚ),
 let t j := s j+s (j+2)+s (j+4)
 let h := min (1/2) (b+t 0)
 let k₀:=1/50-s 5*s 6
 let E := ∑ j,s j*s (j+1)
 let L:=1/9-E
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
 b*(a+b)<50*(h-t 0)*(b*(1/9-e-E-k₀-
   (if b+t 0≤1/2 then k₀ else 0))+(h-t 0-a)*e) →
 a+b+50*a*e<50*b*(L-k₀-
   (if b+t 0≤1/2 then k₀ else 0)) →
 (∀ j,h-b≤t j →
   let r:=h-t j
   let k:=1/50-s (j+5)*s (j+6)
   let c:=L
   b*(a+b)*(h-b)+a*r*(a+b-r)<
     50*r*(h-b)*min (b*(c-k)) (b*(c-2*k)+max 0 (h+b+t j-1)*(e+k))) →
 (∀ j c,p c+t j≤h →
   let r:=h-t j
   let k:=max 0 (1/50-s (j+5)*s (j+6))
   let q:=(h-p (!c))*t j-(E-s (j+5)*s (j+6))
   p (!c)<50*((a+b-r)*q+(r-p c)*(L-k*(if h+b+t j≤1 then 2 else 1)))) →
 (∀ I,M I≤h → h≤a+M I → (a+b)*(1-25*W I)<50*(h-M I)*(1/9-e-E)) →
 (∀ I c,h≤p c+M I → 1<25*(W I+2*Z c I)) →
 (∀ I c,M I≤h → h≤p c+M I → p c<25*(p c*W I+2*(h-M I)*Z c I)) →
 (∀ I c,p c+M I≤h → h≤a+b+M I →
   p (!c)<25*(p (!c)*(W I+2*Z c I)+2*(h-p c-M I)*(e+Z (!c) I))) →
 (∀ I c k,k∉I → p c+M I≤h → h≤p c+M I+s k →
   s k<25*(s k*(W I+2*Z c I)+2*(h-p c-M I)*(z c k+∑ j∈I,w j k))) →
 (let d:=h-(1-a-b-t 0)
  let x:=max 0 (h+b+t 0-1)
  let k:=k₀
  let q:=(h-a)*t 0-(E-s 5*s 6)
  let B:=min (L-e-1/50) (L-e-1/25+(h-a-t 0)*(e+q)/b)
  if 0<x then b*(a+b)*k<b*d*B+x*d*e else (a+b)*k<d*B) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro combine solve a b e s u v
  dsimp only
  intro hlo hab hb ha hablo habhi hmass hs dlo dhi elo ehi en ecap ea eb
    cap triples pairs vT vC uC edgeBudget budget anchor rotated
    tight combined whole fracRoot fracBoth fracCycle
  classical
  refine solve a b e s u v hlo hab hb ha hablo habhi hmass hs dlo dhi elo ehi en ecap ea eb
    cap triples pairs vT vC uC edgeBudget budget anchor rotated tight combined whole fracRoot
    fracBoth fracCycle ?_
  let C : Finset (Fin 7) := {1, 3, 5, 6}
  let T : Finset (Fin 7) := {0, 2, 4}
  let t := s 0 + s 2 + s 4
  let h := min (1/2) (b+t)
  let E := ∑ j : Fin 7, s j*s (j+1)
  let w := s 5*s 6
  let g := h-a-t
  let d := h-(1-a-b-t)
  let x := max 0 (h+b+t-1)
  let k := 1/50-w
  let q := (h-a)*t-(E-w)
  let B := min (1/9-E-e-1/50) (1/9-E-e-1/25+g*(e+q)/b)
  let U := ∑ i ∈ C, u i
  let V := ∑ i ∈ C, v i
  let Ut := ∑ i ∈ T, u i
  let Vt := ∑ i ∈ T, v i
  change if 0<x then b*(a+b)*k < b*d*B+x*d*e else (a+b)*k < d*B
  have sumT (f : Fin 7 → ℚ) : ∑ i ∈ T, f i = f 0 + f 2 + f 4 := by
    have h0 : (0 : Fin 7) ∉ ({2, 4} : Finset (Fin 7)) := by decide
    have h2 : (2 : Fin 7) ∉ ({4} : Finset (Fin 7)) := by decide
    simp only [T, Finset.sum_insert h0, Finset.sum_insert h2, Finset.sum_singleton]
    ring
  have sumC (f : Fin 7 → ℚ) : ∑ i ∈ C, f i = f 1 + f 3 + f 5 + f 6 := by
    have h1 : (1 : Fin 7) ∉ ({3, 5, 6} : Finset (Fin 7)) := by decide
    have h3 : (3 : Fin 7) ∉ ({5, 6} : Finset (Fin 7)) := by decide
    have h5 : (5 : Fin 7) ∉ ({6} : Finset (Fin 7)) := by decide
    simp only [C, Finset.sum_insert h1, Finset.sum_insert h3,
      Finset.sum_insert h5, Finset.sum_singleton]
    ring
  have comp : Tᶜ = C := by decide
  have partition (f : Fin 7 → ℚ) : (∑ i ∈ T, f i) + (∑ i ∈ C, f i) = ∑ i, f i := by
    rw [← comp]
    exact Finset.sum_add_sum_compl _ _
  have massC : ∑ i ∈ C, s i = 1-a-b-t := by
    have hCt := partition s
    rw [sumT] at hCt
    dsimp only [t]
    linarith only [hCt, hmass]
  have massT : ∑ i ∈ T, s i = t := sumT s
  have edgesC :
      (∑ i ∈ C, ∑ j ∈ C, if i+1=j ∨ j+1=i then s i*s j else 0) = 2*w := by
    simp only [sumC, Fin.reduceAdd, Fin.reduceEq, or_false, false_or, if_true, if_false, w]
    ring
  have edgesT :
      (∑ i ∈ T, ∑ j ∈ T, if i+1=j ∨ j+1=i then s i*s j else 0) = 0 := by
    simp only [sumT, Fin.reduceAdd, Fin.reduceEq, or_false, if_false, add_zero]
  have hHt : h ≤ b+t := min_le_right _ _
  have hH : h ≤ 1/2 := min_le_left _ _
  have ht := (triples 0).1
  change a+t<h at ht
  have hd : 0<d := by
    change 13/27≤h at hlo
    dsimp only [d]
    linarith only [hlo, hHt, ha]
  have hx0 : 0≤x := le_max_left _ _
  have hxb : x≤b := by
    have hb0 : 0≤b := by linarith only [ha, hab]
    apply max_le hb0
    have ht1 : t≤1/2 := by linarith only [ht, hH, ha]
    linarith only [hH, ht1]
  have hb0 : 0<b := by linarith only [ha, hab]
  have hVt : 1/50<Vt := by
    change 1<50*(v 0+v 2+v 4) at vT
    dsimp only [Vt]
    rw [sumT]
    linarith only [vT]
  have hq : Vt≤q := by
    have c0 := (cap true 0).2
    have c2 := (cap true 2).2
    have c4 := (cap true 4).2
    change v 0 ≤ s 0*(h-a-s 1-s 6) at c0
    change v 2 ≤ s 2*(h-a-s 3-s 1) at c2
    change v 4 ≤ s 4*(h-a-s 5-s 3) at c4
    dsimp only [Vt, q, t, E, w]
    rw [sumT, Fin.sum_univ_seven]
    simp only [Fin.reduceAdd]
    linarith only [c0, c2, c4]
  have hv : b*k<d*V := by
    have cut := fracRoot C true
    rw [massC, edgesC] at cut
    change 1-a-b-t≤h → h≤b+(1-a-b-t) → b<25*(b*(2*w)+2*d*V) at cut
    have hc := cut (by dsimp only [d] at hd; linarith only [hd]) (by linarith only [ht,hH])
    dsimp only [k]
    linarith only [hc]
  have hu (hx : x=0) : a*k<d*U := by
    have hx' : h+b+t-1≤0 := (le_max_right 0 _).trans_eq hx
    have cut := fracRoot C false
    rw [massC, edgesC] at cut
    change 1-a-b-t≤h → h≤a+(1-a-b-t) → a<25*(a*(2*w)+2*d*U) at cut
    have hc := cut (by dsimp only [d] at hd; linarith only [hd]) (by linarith only [hx'])
    dsimp only [k]
    linarith only [hc]
  have hxEq (hx : 0<x) : x=h+b+t-1 := by
    rcases lt_max_iff.mp hx with hn | hp
    · exact (lt_irrefl _ hn).elim
    · exact max_eq_right hp.le
  have hdEq (hx : 0<x) : d=a+x := by
    dsimp only [d]
    linarith only [hxEq hx]
  have huv (hx : 0<x) : b*k<b*U+x*(e+V) := by
    have cut := fracBoth C false
    rw [massC, edgesC] at cut
    change a+(1-a-b-t)≤h → h≤a+b+(1-a-b-t) →
      b<25*(b*(2*w+2*U)+2*(h-a-(1-a-b-t))*(e+V)) at cut
    have hc := cut (by linarith only [hx, hxEq hx]) (by linarith only [ht,hH,ha])
    have slack : h-a-(1-a-b-t)=x := by linarith only [hxEq hx]
    rw [slack] at hc
    dsimp only [k]
    linarith only [hc]
  have hut : 1/50-g*(e+q)/b<Ut := by
    have cut := fracBoth T false
    rw [massT, edgesT] at cut
    change a+t≤h → h≤a+b+t → b<25*(b*(0+2*Ut)+2*g*(e+Vt)) at cut
    have hc := cut ht.le (by linarith only [hHt,ha])
    have hg : 0≤g := by
      dsimp only [g]
      linarith only [ht]
    have hvq := mul_le_mul_of_nonneg_left (add_le_add_left hq e) hg
    have hdiv : 1/50-Ut < g*(e+q)/b := (lt_div_iff₀ hb0).2 (by
      linarith only [hc, hvq])
    linarith only [hdiv]
  have hUT0 : 0≤Ut := Finset.sum_nonneg fun i _ => (cap false i).1
  have htotal : E+e+Ut+U+Vt+V≤1/9 := by
    change 9*(E+e+(∑ i,u i)+(∑ i,v i))≤1 at dhi
    rw [← partition u, ← partition v] at dhi
    change 9*(E+e+(Ut+U)+(Vt+V))≤1 at dhi
    linarith only [dhi]
  have hbudget : U+V<B := by
    apply lt_min
    · linarith only [htotal, hVt, hUT0]
    · linarith only [htotal, hVt, hut]
  exact combine a b e d x k U V B hd hx0 hxb hbudget hv hu hdEq huv

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
