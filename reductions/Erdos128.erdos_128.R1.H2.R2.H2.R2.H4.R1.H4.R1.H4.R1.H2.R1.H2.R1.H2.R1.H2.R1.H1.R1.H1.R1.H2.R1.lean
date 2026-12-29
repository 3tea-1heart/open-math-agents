import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Add back one vertex of the marked cycle to the bipartite remainder.
In the first case, some such extension has an odd closed walk of length
at least the girth bound. In the second case, every such extension
is bipartite, so an odd cycle must use at least two marked vertices.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let a := G.Adj
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let N := G.neighborSet
 let d x := (N x).ncard
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 let s := d u+d v
 let D := ∑ x,d x^2
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*D+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
 (¬∃ c : V→Fin 5,∀ x y,a x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬a x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*D+n^3 →
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,a x y → 500*(d x+d y)<361*n) →
 a u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,a x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,a x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬a x y ∧ ¬a x z ∧ ¬a y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ x y z t,x≠z ∧ y≠t ∧ a x y ∧ a y z ∧ a z t ∧ a t x) →
 (∀ x y,¬a x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+s≤2*((n-1)/2)) →
 ∀ k : ℕ, 11≤k → Odd k → k+s≤n → ∀ f : ℕ→R,
 let J := G.induce R
 let F := Set.Iio k
 f k=f 0 → (∀ i<k,J.Adj (f i) (f (i+1))) → Set.InjOn f F →
 (∀ i j,i+2≤j → j<k → j-i≤k-2 → ¬J.Adj (f i) (f j)) →
 (∀ l<k,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,J.Adj (g i) (g (i+1))) →
 (∀ x : R,((range k).filter fun i => a x.1 (f i).1).card≤2) →
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard →
 (J.induce (f '' F)ᶜ).Colorable 2 →
 let B (x : V) i := ∃ y,a x y∧a (f i).1 y
 (∀ i<k,B u i∧B v i) →
 let L i := J.induce {z | z ≠ f i}
 (∀ i<k,∃ x,∃ w : (L i).Walk x x,w.IsCycle ∧ Odd w.length ∧ k≤w.length) →
 let P i:=J.induce ((f '' F)ᶜ∪{f i})
 (∃ i<k,∃ x,∃ w : (P i).Walk x x,Odd w.length∧k≤w.length) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if a x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let a := G.Adj
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let N := G.neighborSet
 let d x := (N x).ncard
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 let s := d u+d v
 let D := ∑ x,d x^2
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*D+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
 (¬∃ c : V→Fin 5,∀ x y,a x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬a x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*D+n^3 →
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,a x y → 500*(d x+d y)<361*n) →
 a u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,a x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,a x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬a x y ∧ ¬a x z ∧ ¬a y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ x y z t,x≠z ∧ y≠t ∧ a x y ∧ a y z ∧ a z t ∧ a t x) →
 (∀ x y,¬a x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+s≤2*((n-1)/2)) →
 ∀ k : ℕ, 11≤k → Odd k → k+s≤n → ∀ f : ℕ→R,
 let J := G.induce R
 let F := Set.Iio k
 f k=f 0 → (∀ i<k,J.Adj (f i) (f (i+1))) → Set.InjOn f F →
 (∀ i j,i+2≤j → j<k → j-i≤k-2 → ¬J.Adj (f i) (f j)) →
 (∀ l<k,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,J.Adj (g i) (g (i+1))) →
 (∀ x : R,((range k).filter fun i => a x.1 (f i).1).card≤2) →
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard →
 (J.induce (f '' F)ᶜ).Colorable 2 →
 let B (x : V) i := ∃ y,a x y∧a (f i).1 y
 (∀ i<k,B u i∧B v i) →
 let L i := J.induce {z | z ≠ f i}
 (∀ i<k,∃ x,∃ w : (L i).Walk x x,w.IsCycle ∧ Odd w.length ∧ k≤w.length) →
 let P i:=J.induce ((f '' F)ᶜ∪{f i})
 (∀ i<k,(P i).Colorable 2) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if a x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro hOne hNone V _ G _ u v
  dsimp only
  intro ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
    huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
    k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hgap hT hall hweights
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let J := G.induce R
  let P (i : ℕ) := J.induce ((f '' Set.Iio k)ᶜ ∪ {f i})
  by_cases h : ∃ i < k, ¬ (P i).Colorable 2
  · obtain ⟨i, hik, hnb⟩ := h
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hnb
    push Not at hnb
    obtain ⟨x, w, hw⟩ := hnb
    have hOdd := Nat.not_even_iff_odd.mp hw
    have hLength : k ≤ w.length := by
      by_contra! hshort
      apply hmin w.length hshort hOdd
      exact ⟨fun j => (w.getVert j).1, by simp, fun j hj => w.adj_getVert_succ hj⟩
    exact hOne V G u v ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub
      hcomp hsmall hlarge huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip
      hres k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hgap hT hall
      ⟨i, hik, x, w, hOdd, hLength⟩ hweights
  · have hc (i : ℕ) (hik : i < k) : (P i).Colorable 2 := by
      by_contra hnbi
      exact h ⟨i, hik, hnbi⟩
    exact hNone V G u v ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub
      hcomp hsmall hlarge huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip
      hres k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hgap hT hall hc hweights

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
