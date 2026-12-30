import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
A shortest odd cycle after deleting the marked vertex admits no walk
shorter than the shorter of its two arcs. Split the length of this cycle
into the first possible value and all larger odd values.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

private lemma shortest_odd_arcs {W : Type} {J : SimpleGraph W} {x : W}
    (w : J.Walk x x) (ho : Odd w.length)
    (hmin : ∀ y (q : J.Walk y y), Odd q.length → w.length ≤ q.length)
    (a b : ℕ) (p : J.Walk (w.getVert a) (w.getVert b))
    (hab : a ≤ b) (hb : b ≤ w.length) :
    min (b - a) (w.length - (b - a)) ≤ p.length := by
  let inner := ((w.drop a).take (b - a)).copy rfl
    (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le hab])
  let outer := (w.drop b).append (w.take a)
  have hin : inner.length = b - a := by
    dsimp only [inner]
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
    exact min_eq_left (by omega)
  have hout : outer.length = w.length - (b - a) := by
    dsimp only [outer]
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.drop_length,
      SimpleGraph.Walk.take_length, min_eq_left (hab.trans hb)]
    omega
  let q := p.append inner.reverse
  let r := p.append outer
  have hq : q.length = p.length + (b - a) := by
    simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hin]
  have hr : r.length = p.length + (w.length - (b - a)) := by
    simp only [r, SimpleGraph.Walk.length_append, hout]
  by_cases hpar : Odd q.length
  · have h := hmin _ q hpar
    apply (min_le_right _ _).trans
    omega
  · have he := Nat.not_odd_iff_even.mp hpar
    have hro : Odd r.length := by
      rw [Nat.odd_iff] at ho ⊢
      rw [Nat.even_iff] at he
      omega
    have h := hmin _ r hro
    apply (min_le_left _ _).trans
    omega

def H1 : Prop :=
 ∀ (V:Type) [Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](u v:V),
 let a:=G.Adj
 let n:=Fintype.card V
 let e:=G.edgeSet.ncard
 let N:=G.neighborSet
 let d x:=(N x).ncard
 let E S:=(G.induce S).edgeSet.ncard
 let Q x y:=N x∪N y
 let C S:=Set.univ \ S
 let R:=C (Q u v)
 let s:=d u+d v
 let D:=∑ x,d x^2
 G.CliqueFree 3→12≤n→n^2<8*e→500*e<79*n^2→¬G.Colorable 4→
 11240*D+931*n^3<14163*n*e→
 (∀ I,G.IsIndepSet I→5*I.ncard<2*n)→¬G.Colorable 3→
 (¬∃ c:V→Fin 5,∀ x y,a x y→c x+1=c y∨c y+1=c x)→
 (∀ x y,¬a x y→2*(Q x y).ncard<n)→
 10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3)→
 (∀ x,4*E (C (N x))<(n-1-d x)*(n-2*d x))→
 (∃ x,4*d x<n)→(∀ x y,a x y→500*(d x+d y)<361*n)→
 a u v→d u≤d v→n<2*s→26*n<125*d u→
 (∀ x y,a x y→d x+d y ≤ s)→1000*E R<43*n^2→
 (∃ x y,a x y ∧ 2*(d x+d y)<n)→
 (∃ x y z,¬a x y ∧¬a x z ∧¬a y z∧n≤2*(N x∪N y∪N z).ncard)→
 (16≤n→∃ x y z t,x≠z ∧y≠t∧a x y ∧a y z ∧a z t ∧a t x)→
 (∀ x y,¬a x y→let U:=Q x y; 2*(n-U.ncard)^2<25*E (C U))→
 (∀ x y,¬(G.induce (C (Q x y))).Colorable 2)→
 (∀ x∈R,d x+(N x∩R).ncard+s≤2*((n-1)/2))→
 ∀ k:ℕ, 11≤k→Odd k→k+s≤n→∀ f:ℕ→R,
 let J:=G.induce R
 let A:=J.Adj
 let F:=Set.Iio k
 f k=f 0→(∀ i<k,A (f i) (f (i+1)))→Set.InjOn f F→
 (∀ i j,i+2≤j→j<k→j-i≤k-2→¬A (f i) (f j))→
 (∀ l<k,Odd l→¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1)))→
 (∀ x : R,((range k).filter fun i=> a x.1 (f i).1).card≤2)→
 (∑ i∈range k,(N (f i).1∩R).ncard)≤2*R.ncard→
 (∀ i j m(g:ℕ→R),i≤j→j<k→ g 0=f i→ g m=f j→
   (∀ t < m,A (g t) (g (t+1)))→if Odd (m+(j-i)) then k ≤ m+(j-i) else j-i ≤ m)→
 (J.induce (f '' F)ᶜ).Colorable 2→
 let B x i:=∃ y,a x y∧a (f i).1 y
 (∃ i<k,(¬B u i∨¬B v i)∧let L:=J.induce {z|z≠f i}; ∃ x,∃ w:L.Walk x x,
   let l:=w.length
   w.IsCycle∧Odd l∧l=k+2∧(∃ j,(w.getVert j).1∈f '' F)∧
   (∀ y(p:L.Walk y y),Odd p.length→l≤p.length)∧
   (∀ a b(p:L.Walk (w.getVert a) (w.getVert b)),a≤b→b≤l→min (b-a) (l-(b-a))≤p.length))→
 (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→(↑(n/2):ℚ)≤∑ x,w x→
   (n:ℚ)^2<25*∑ x,∑ y,if a x y then w x*w y else 0)→
 ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

def H2 : Prop :=
 ∀ (V:Type) [Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](u v:V),
 let a:=G.Adj
 let n:=Fintype.card V
 let e:=G.edgeSet.ncard
 let N:=G.neighborSet
 let d x:=(N x).ncard
 let E S:=(G.induce S).edgeSet.ncard
 let Q x y:=N x∪N y
 let C S:=Set.univ \ S
 let R:=C (Q u v)
 let s:=d u+d v
 let D:=∑ x,d x^2
 G.CliqueFree 3→12≤n→n^2<8*e→500*e<79*n^2→¬G.Colorable 4→
 11240*D+931*n^3<14163*n*e→
 (∀ I,G.IsIndepSet I→5*I.ncard<2*n)→¬G.Colorable 3→
 (¬∃ c:V→Fin 5,∀ x y,a x y→c x+1=c y∨c y+1=c x)→
 (∀ x y,¬a x y→2*(Q x y).ncard<n)→
 10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3)→
 (∀ x,4*E (C (N x))<(n-1-d x)*(n-2*d x))→
 (∃ x,4*d x<n)→(∀ x y,a x y→500*(d x+d y)<361*n)→
 a u v→d u≤d v→n<2*s→26*n<125*d u→
 (∀ x y,a x y→d x+d y ≤ s)→1000*E R<43*n^2→
 (∃ x y,a x y ∧ 2*(d x+d y)<n)→
 (∃ x y z,¬a x y ∧¬a x z ∧¬a y z∧n≤2*(N x∪N y∪N z).ncard)→
 (16≤n→∃ x y z t,x≠z ∧y≠t∧a x y ∧a y z ∧a z t ∧a t x)→
 (∀ x y,¬a x y→let U:=Q x y; 2*(n-U.ncard)^2<25*E (C U))→
 (∀ x y,¬(G.induce (C (Q x y))).Colorable 2)→
 (∀ x∈R,d x+(N x∩R).ncard+s≤2*((n-1)/2))→
 ∀ k:ℕ, 11≤k→Odd k→k+s≤n→∀ f:ℕ→R,
 let J:=G.induce R
 let A:=J.Adj
 let F:=Set.Iio k
 f k=f 0→(∀ i<k,A (f i) (f (i+1)))→Set.InjOn f F→
 (∀ i j,i+2≤j→j<k→j-i≤k-2→¬A (f i) (f j))→
 (∀ l<k,Odd l→¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1)))→
 (∀ x : R,((range k).filter fun i=> a x.1 (f i).1).card≤2)→
 (∑ i∈range k,(N (f i).1∩R).ncard)≤2*R.ncard→
 (∀ i j m(g:ℕ→R),i≤j→j<k→ g 0=f i→ g m=f j→
   (∀ t < m,A (g t) (g (t+1)))→if Odd (m+(j-i)) then k ≤ m+(j-i) else j-i ≤ m)→
 (J.induce (f '' F)ᶜ).Colorable 2→
 let B x i:=∃ y,a x y∧a (f i).1 y
 (∃ i<k,(¬B u i∨¬B v i)∧let L:=J.induce {z|z≠f i}; ∃ x,∃ w:L.Walk x x,
   let l:=w.length
   w.IsCycle∧Odd l∧k+4≤l∧(∃ j,(w.getVert j).1∈f '' F)∧
   (∀ y(p:L.Walk y y),Odd p.length→l≤p.length)∧
   (∀ a b(p:L.Walk (w.getVert a) (w.getVert b)),a≤b→b≤l→min (b-a) (l-(b-a))≤p.length))→
 (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→(↑(n/2):ℚ)≤∑ x,w x→
   (n:ℚ)^2<25*∑ x,∑ y,if a x y then w x*w y else 0)→
 ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro hNear hFar V _ G _ u v
  dsimp only
  intro ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
    huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
    k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hgap hT hav hweights
  obtain ⟨i, hik, hmiss, x, w, hw, hwo, hlong, hmeet, hshort⟩ := hav
  have hdist := shortest_odd_arcs w hwo hshort
  by_cases heq : w.length = k + 2
  · exact hNear V G u v ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
      k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hgap hT
      ⟨i, hik, hmiss, x, w, hw, hwo, heq, hmeet, hshort, hdist⟩ hweights
  · have hfar : k + 4 ≤ w.length := by
      obtain ⟨r, hr⟩ := hodd
      obtain ⟨s, hs⟩ := hwo
      omega
    exact hFar V G u v ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
      k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hgap hT
      ⟨i, hik, hmiss, x, w, hw, hwo, hfar, hmeet, hshort, hdist⟩ hweights

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
