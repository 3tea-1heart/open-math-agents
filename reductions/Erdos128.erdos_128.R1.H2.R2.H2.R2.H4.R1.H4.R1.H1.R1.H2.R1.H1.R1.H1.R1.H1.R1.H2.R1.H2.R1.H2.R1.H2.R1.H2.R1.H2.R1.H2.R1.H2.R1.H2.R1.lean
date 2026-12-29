import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! The independent triple 0, 2, 4 gives two fractional cuts. Use both cuts
to bound the edges incident to that triple in the remaining budget. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (a b r e x y K : ℚ), 0<r → r≤b → 0<a →
  b<50*r*y → b<50*(b*x+(r-a)*(e+y)) → x+y≤K →
  b*(a+b)<50*r*(b*K+(r-a)*e)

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
  (∀ I,M I≤h → h≤a+M I → (a+b)*(1-25*W I)<50*(h-M I)*(1/9-e-E)) →
  (∀ I c,h≤p c+M I → 1<25*(W I+2*Z c I)) →
  (∀ I c,M I≤h → h≤p c+M I → p c<25*(p c*W I+2*(h-M I)*Z c I)) →
  (∀ I c,p c+M I≤h → h≤a+b+M I →
    p (!c)<25*(p (!c)*(W I+2*Z c I)+2*(h-p c-M I)*(e+Z (!c) I))) →
  (∀ I c k,k∉I → p c+M I≤h → h≤p c+M I+s k →
    s k<25*(s k*(W I+2*Z c I)+2*(h-p c-M I)*(z c k+∑ j∈I,w j k))) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro budget solve a b e s u v
  dsimp only
  intro hlo hab hb ha hablo habhi hmass hs dlo dhi elo ehi en ecap
    ea eb uvn uc vc ta pairs top vT vC uC edgeBudget combined whole fracRoot fracBoth fracCycle
  let t := s 0+s 2+s 4
  let r := min (1/2) (b+t)-t
  let E := ∑ j : Fin 7,s j*s (j+1)
  let w := s 5*s 6
  let x := u 0+u 2+u 4
  let y := v 0+v 2+v 4
  let K := 1/9-e-E-(1/50-w)-(if b+t≤1/2 then 1/50-w else 0)
  let T : Finset (Fin 7) := {0, 2, 4}
  have hdef : min (1/2) (b+(s 0+s (0+2)+s (0+4))) = r+t := by
    change min (1/2) (b+t) = min (1/2) (b+t)-t+t
    ring
  have tM : (∑ j∈T,s j) = t := by
    dsimp [T,t]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have tU : (∑ j∈T,u j) = x := by
    dsimp [T,x]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have tV : (∑ j∈T,v j) = y := by
    dsimp [T,y]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have tW : (∑ j∈T,∑ k∈T,if j+1=k ∨ k+1=j then s j*s k else 0) = 0 := by
    have zero (j k : Fin 7) (hj : j ∈ T) (hk : k ∈ T) :
        ¬ (j+1=k ∨ k+1=j) := by
      revert hj hk
      revert j k
      decide
    exact Finset.sum_eq_zero fun j hj =>
      Finset.sum_eq_zero fun k hk => if_neg (zero j k hj hk)
  have ra : a < r := by
    have ht := ta 0
    rw [hdef] at ht
    change a+t < r+t at ht
    linarith only [ht]
  have aPos : 0 < a := by linarith only [ha]
  have rPos := aPos.trans ra
  have rb : r ≤ b := by
    have hh : min (1/2) (b+t) ≤ b+t := min_le_right _ _
    linarith only [hh, show r = min (1/2) (b+t)-t from rfl]
  have fy := fracRoot T true
  have fy' : b < 50*r*y := by
    simp only [eq_self, if_true] at fy
    rw [tM,tW,tV,hdef] at fy
    have f := fy (by linarith only [rPos]) (by linarith only [rb])
    linarith only [f]
  have fxy : b < 50*(b*x+(r-a)*(e+y)) := by
    have f := fracBoth T false
    simp only [Bool.not_false, Bool.false_eq_true, eq_self, if_false, if_true] at f
    rw [tM,tW,tU,tV,hdef] at f
    have fc := f (by linarith only [ra]) (by linarith only [rb,aPos])
    linarith only [fc]
  have uRest : 0 ≤ u 1+u 3+u 5+u 6 := by
    linarith only [(uvn 1).1,(uvn 3).1,(uvn 5).1,(uvn 6).1]
  have sumU : (∑ j : Fin 7,u j) = x+(u 1+u 3+u 5+u 6) := by
    rw [Fin.sum_univ_seven]
    dsimp [x]
    ring
  have sumV : (∑ j : Fin 7,v j) = y+(v 1+v 3+v 5+v 6) := by
    rw [Fin.sum_univ_seven]
    dsimp [y]
    ring
  have upper : x+y ≤ K := by
    change 9*(E+e+(∑ j,u j)+(∑ j,v j)) ≤ 1 at dhi
    rw [sumU,sumV] at dhi
    change 1<50*(v 1+v 3+v 5+v 6+w) at vC
    by_cases hc : b+t≤1/2
    · have huc := uC hc
      change 1<50*(u 1+u 3+u 5+u 6+w) at huc
      change x+y ≤ 1/9-e-E-(1/50-w)-(if b+t≤1/2 then 1/50-w else 0)
      rw [if_pos hc]
      linarith only [dhi,vC,huc]
    · change x+y ≤ 1/9-e-E-(1/50-w)-(if b+t≤1/2 then 1/50-w else 0)
      rw [if_neg hc]
      linarith only [dhi,vC,uRest]
  have sharpened := budget a b r e x y K rPos rb aPos fy' fxy upper
  exact solve a b e s u v hlo hab hb ha hablo habhi hmass hs dlo dhi elo ehi en ecap
    ea eb uvn uc vc ta pairs top vT vC uC edgeBudget sharpened combined whole fracRoot fracBoth fracCycle

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
