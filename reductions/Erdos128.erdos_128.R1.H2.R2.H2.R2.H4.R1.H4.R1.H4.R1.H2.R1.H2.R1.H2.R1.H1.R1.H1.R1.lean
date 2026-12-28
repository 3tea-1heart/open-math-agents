import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Each proper three-coloring of the residual cycle forces, on each outer side,
a vertex adjacent to all three colors. Split on whether two consecutive
classes can contain more than a third of the residual vertices.
-/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

private lemma seesAllThree {V : Type} (G : SimpleGraph V) (A B : Set V)
    (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) (h4 : ¬ G.Colorable 4)
    (g : (Set.univ \ (A ∪ B) : Set V) → Fin 3)
    (hg : ∀ x y, G.Adj x.1 y.1 → g x ≠ g y) :
    ∃ x ∈ A, ∀ j, ∃ y, G.Adj x y.1 ∧ g y = j := by
  classical
  by_contra! h
  choose missing hmissing using h
  let R : Set V := Set.univ \ (A ∪ B)
  let lift (j : Fin 3) : Fin 4 := j.castLE (by decide)
  have liftInj : Function.Injective lift := fun _ _ eq => Fin.ext (congrArg (fun z : Fin 4 => z.val) eq)
  have liftNe (j : Fin 3) : lift j ≠ 3 := by
    intro eq
    have valEq : j.val = 3 := congrArg Fin.val eq
    omega
  let paint (x : V) : Fin 4 :=
    if hx : x ∈ R then lift (g ⟨x, hx⟩)
    else if hx : x ∈ A then lift (missing x hx) else 3
  have other {x : V} (hx : x ∉ R) (hxA : x ∉ A) : x ∈ B := by
    simpa [R, hxA] using hx
  apply h4
  refine ⟨SimpleGraph.Coloring.mk paint ?_⟩
  intro x y hxy
  unfold paint
  split_ifs with hx hy hyA hxA hyR hyA hyR hyA
  · exact fun eq => hg ⟨x, hx⟩ ⟨y, hy⟩ hxy (liftInj eq)
  · exact fun eq => hmissing y hyA ⟨x, hx⟩ hxy.symm (liftInj eq)
  · exact liftNe _
  · exact fun eq => hmissing x hxA ⟨y, hyR⟩ hxy (liftInj eq).symm
  · exact False.elim (hA hxA hyA (G.ne_of_adj hxy) hxy)
  · exact liftNe _
  · exact (liftNe _).symm
  · exact (liftNe _).symm
  · exact False.elim (hB (other hx hxA) (other hyR hyA) (G.ne_of_adj hxy) hxy)



def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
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
 (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*D+n^3 →
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,G.Adj x y → 500*(d x+d y)<361*n) →
 G.Adj u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,G.Adj x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,G.Adj x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ a b c t,a≠c ∧ b≠t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
 (∀ x y,¬G.Adj x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+d u+d v≤2*((n-1)/2)) →
 9+d u+d v≤n →
 (∀ l<9,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,G.Adj (g i).1 (g (i+1)).1) →
 ∀ f : Fin 9→R,let a i (x : R) := G.Adj (f i).1 x.1
 Function.Injective f → (∀ i,a i (f (i+1))) →
 (∑ i,(N (f i).1∩R).ncard)≤2*R.ncard →
 ∀ c : R→Fin 9,(∀ i,c (f i)=i) → (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
 (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
 (∀ x,x=u∨x=v → ∀ k : Fin 9→Fin 3,(∀ i,k i≠k (i+1)) →
   ∃ z∈N x,∀ j,∃ y : R,G.Adj z y.1 ∧ k (c y)=j) →
 let m i := ({y : R | c y=i} : Set R).ncard
 (∀ i,3*(m i+m (i+1))≤R.ncard) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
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
 (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*D+n^3 →
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,G.Adj x y → 500*(d x+d y)<361*n) →
 G.Adj u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,G.Adj x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,G.Adj x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ a b c t,a≠c ∧ b≠t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
 (∀ x y,¬G.Adj x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+d u+d v≤2*((n-1)/2)) →
 9+d u+d v≤n →
 (∀ l<9,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,G.Adj (g i).1 (g (i+1)).1) →
 ∀ f : Fin 9→R,let a i (x : R) := G.Adj (f i).1 x.1
 Function.Injective f → (∀ i,a i (f (i+1))) →
 (∑ i,(N (f i).1∩R).ncard)≤2*R.ncard →
 ∀ c : R→Fin 9,(∀ i,c (f i)=i) → (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
 (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
 (∀ x,x=u∨x=v → ∀ k : Fin 9→Fin 3,(∀ i,k i≠k (i+1)) →
   ∃ z∈N x,∀ j,∃ y : R,G.Adj z y.1 ∧ k (c y)=j) →
 let m i := ({y : R | c y=i} : Set R).ncard
 (∃ i,R.ncard<3*(m i+m (i+1))) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro diffuse concentrated V _ G _ u v
  dsimp only
  intro htf hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
    huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres hsize hshort
    f hf hcycle hdegrees c hfix hattach hmap hw
  classical
  let A := G.neighborSet u
  let B := G.neighborSet v
  let R := Set.univ \ (A ∪ B)
  have witness (x : V) (hx : x = u ∨ x = v) (k : Fin 9 → Fin 3)
      (hk : ∀ i, k i ≠ k (i+1)) :
      ∃ z ∈ G.neighborSet x, ∀ j, ∃ y : R, G.Adj z y.1 ∧ k (c y) = j := by
    have proper {i j : Fin 9} (h : i+1=j ∨ j+1=i) : k i ≠ k j := by
      rcases h with rfl | rfl
      · exact hk i
      · exact (hk j).symm
    rcases hx with hx | hx
    · rw [hx]
      exact seesAllThree G A B (G.isIndepSet_neighborSet_of_triangleFree htf u) (G.isIndepSet_neighborSet_of_triangleFree htf v)
        h4 (k ∘ c) (fun a b hab => proper (hmap a b hab))
    · rw [hx]
      let swap (y : (Set.univ \ (B ∪ A) : Set V)) : R :=
        ⟨y.1, by simpa [R, Set.union_comm] using y.2⟩
      obtain ⟨z, hz, hall⟩ := seesAllThree G B A (G.isIndepSet_neighborSet_of_triangleFree htf v)
        (G.isIndepSet_neighborSet_of_triangleFree htf u) h4 (k ∘ c ∘ swap)
        (fun a b hab => proper (hmap (swap a) (swap b) hab))
      exact ⟨z, hz, fun j => by
        obtain ⟨y, hy, hcol⟩ := hall j
        exact ⟨swap y, hy, hcol⟩⟩
  let m (i : Fin 9) := ({y : R | c y=i} : Set R).ncard
  by_cases hmass : ∀ i, 3*(m i+m (i+1))≤R.ncard
  · exact diffuse V G u v htf hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall
      hlarge huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres hsize hshort
      f hf hcycle hdegrees c hfix hattach hmap witness hmass hw
  · push Not at hmass
    exact concentrated V G u v htf hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall
      hlarge huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres hsize hshort
      f hf hcycle hdegrees c hfix hattach hmap witness hmass hw

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
