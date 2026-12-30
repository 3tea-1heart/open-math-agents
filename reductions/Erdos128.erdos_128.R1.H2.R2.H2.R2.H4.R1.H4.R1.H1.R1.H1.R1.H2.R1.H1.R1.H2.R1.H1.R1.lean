import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
Split the non-bipartite remainder by whether it has a closed walk of
length five. In the second case an odd closed walk has length at least seven.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (not_adj_of_cliqueFree_three)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let A := G.Adj
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let t := ∑ x,d x^2
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3→26≤n→197*n^2<2000*e→9*e≤n^2→¬ G.Colorable 4 →
  11240*t + 931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I→8*I.ncard<3*n) →
  (¬ ∃ c : V→Fin 5,∀ x y,A x y→c x+1=c y∨c y+1=c x) →
  (∀ x y,¬ A x y→2*(N x∪N y).ncard<n) →
  10*n*e<6*t + n^3 →
  3*n*t + 8*e^2<2*n^2*e + 6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n)→(∃ x,4*d x<n) →
  A u v→d u≤d v→n<2*(d u+d v)→93*n<500*d u →
  (∀ x y,A x y→d x+d y≤d u+d v)→8*(d u+d v)<5*n →
  3*n^2<500*E R→250*E R<11*n^2 →
  (∃ x y,A x y∧2*(d x+d y)<n) →
  (∃ x y z,¬ A x y∧¬ A x z∧¬ A y z∧n≤2*(N x∪N y∪N z).ncard) →
  (∃ a b c t,a ≠ c∧b ≠ t∧A a b∧A b c∧A c t∧A t a) →
  (let q := E (N u∪N v)
  n^2*d v<25*q*(n-2*d u)∧n^2*d u<25*q*(n-2*d v)) →
  ∀ f : Fin 5→R,let a i := (f i).1
  Function.Injective f→(∀ i,A (a i) (a (i+1))) →
  (∀ x i j,i≠j→A x (a i)→A x (a j)→∃ k,x=a k)→
  (∃ x i,(∀ j,x≠a j)∧A x (a i))→
  (∑ i,d (a i))≤n+3→ 2*(∑ i,d (a i))≤5*(d u+d v)→
  (∀ x,#(univ.filter fun i => A x (a i))≤2)→
  (∀ i,N (a i)∩N (a (i+2))={a (i+1)})→
  (∀ i,2*(d (a i)+d (a (i+2)))<n+2)→
  let B := G.induce (R \ Set.range a)
  (∃ z,∃ w : B.Walk z z,w.length=5)→
  (∀ S : Set V,n≤2*S.ncard+1→n^2/50<E S)→
  let c (x : V) : Fin 5 := if x=u then 3 else if x=v then 4 else
    if A u x then 0 else if A v x then 1 else 2
  let p (x : V) := (c x,fun i => (decide (x=a i),decide (A x (a i))))
  (∀ w : (Fin 5 × (Fin 5→Bool×Bool))→ℚ,(∀ i,0≤w i∧w i≤1)→
    (↑(n/2) : ℚ)≤∑ x,w (p x)→(n : ℚ)^2<25*∑ x,∑ y,if A x y then w (p x)*w (p y) else 0)→False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let A := G.Adj
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let t := ∑ x,d x^2
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3→26≤n→197*n^2<2000*e→9*e≤n^2→¬ G.Colorable 4 →
  11240*t + 931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I→8*I.ncard<3*n) →
  (¬ ∃ c : V→Fin 5,∀ x y,A x y→c x+1=c y∨c y+1=c x) →
  (∀ x y,¬ A x y→2*(N x∪N y).ncard<n) →
  10*n*e<6*t + n^3 →
  3*n*t + 8*e^2<2*n^2*e + 6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n)→(∃ x,4*d x<n) →
  A u v→d u≤d v→n<2*(d u+d v)→93*n<500*d u →
  (∀ x y,A x y→d x+d y≤d u+d v)→8*(d u+d v)<5*n →
  3*n^2<500*E R→250*E R<11*n^2 →
  (∃ x y,A x y∧2*(d x+d y)<n) →
  (∃ x y z,¬ A x y∧¬ A x z∧¬ A y z∧n≤2*(N x∪N y∪N z).ncard) →
  (∃ a b c t,a ≠ c∧b ≠ t∧A a b∧A b c∧A c t∧A t a) →
  (let q := E (N u∪N v)
  n^2*d v<25*q*(n-2*d u)∧n^2*d u<25*q*(n-2*d v)) →
  ∀ f : Fin 5→R,let a i := (f i).1
  Function.Injective f→(∀ i,A (a i) (a (i+1))) →
  (∀ x i j,i≠j→A x (a i)→A x (a j)→∃ k,x=a k)→
  (∃ x i,(∀ j,x≠a j)∧A x (a i))→
  (∑ i,d (a i))≤n+3→ 2*(∑ i,d (a i))≤5*(d u+d v)→
  (∀ x,#(univ.filter fun i => A x (a i))≤2)→
  (∀ i,N (a i)∩N (a (i+2))={a (i+1)})→
  (∀ i,2*(d (a i)+d (a (i+2)))<n+2)→
  let B := G.induce (R \ Set.range a)
  (∀ z,∀ w : B.Walk z z,w.length≠5)→
  (∃ z,∃ w : B.Walk z z,Odd w.length∧7≤w.length)→
  (∀ S : Set V,n≤2*S.ncard+1→n^2/50<E S)→
  let c (x : V) : Fin 5 := if x=u then 3 else if x=v then 4 else
    if A u x then 0 else if A v x then 1 else 2
  let p (x : V) := (c x,fun i => (decide (x=a i),decide (A x (a i))))
  (∀ w : (Fin 5 × (Fin 5→Bool×Bool))→ℚ,(∀ i,0≤w i∧w i≤1)→
    (↑(n/2) : ℚ)≤∑ x,w (p x)→(n : ℚ)^2<25*∑ x,∑ y,if A x y then w (p x)*w (p y) else 0)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ V _ _ G _ u v A n e N d t E R hTF hn hlo hhi hnot4 hmom hα hC5
    hpair hquad hcub hcompl hΔ hδ huv hord hheavy hdu hmax hbound hRlo hRhi
    hlight htriple hC4 hq f a hf hadj hsingle hatt hsum hcycle hcap hdiag hgap hB hInt c p hcut
  classical
  let B := G.induce (R \ Set.range a)
  by_cases hFive : ∃ z, ∃ w : B.Walk z z, w.length = 5
  · exact h₁ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq f hf hadj
      hsingle hatt hsum hcycle hcap hdiag hgap hFive hInt hcut
  · have hNoFive (z) (w : B.Walk z z) : w.length ≠ 5 :=
      fun hw => hFive ⟨z, w, hw⟩
    have hOdd : ∃ z, ∃ w : B.Walk z z, Odd w.length := by
      by_contra! he
      exact hB (SimpleGraph.two_colorable_iff_forall_loop_even.mpr
        (fun z w => Nat.not_odd_iff_even.mp (he z w)))
    obtain ⟨z, w, hw⟩ := hOdd
    have hOne : w.length ≠ 1 := fun h =>
      B.irrefl (SimpleGraph.Walk.adj_of_length_eq_one (p := w) h)
    have hThree : w.length ≠ 3 := by
      intro h
      have h01 : G.Adj (w.getVert 0).val (w.getVert 1).val :=
        w.adj_getVert_succ (i := 0) (by omega)
      have h12 : G.Adj (w.getVert 1).val (w.getVert 2).val :=
        w.adj_getVert_succ (i := 1) (by omega)
      have h23 : G.Adj (w.getVert 2).val (w.getVert 3).val :=
        w.adj_getVert_succ (i := 2) (by omega)
      have hz : w.getVert 3 = w.getVert 0 := by
        calc
          w.getVert 3 = z := by simpa only [h] using w.getVert_length
          _ = w.getVert 0 := w.getVert_zero.symm
      rw [hz] at h23
      exact not_adj_of_cliqueFree_three hTF h01 h12 h23.symm
    have hLong : 7 ≤ w.length := by
      have h5 := hNoFive z w
      obtain ⟨k, hk⟩ := hw
      omega
    exact h₂ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq f hf hadj
      hsingle hatt hsum hcycle hcap hdiag hgap hNoFive ⟨z, w, hw, hLong⟩ hInt hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
