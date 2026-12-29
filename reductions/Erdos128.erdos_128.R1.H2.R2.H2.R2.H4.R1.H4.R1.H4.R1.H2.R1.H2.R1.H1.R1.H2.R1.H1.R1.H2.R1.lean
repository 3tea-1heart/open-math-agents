import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
An unattached vertex has residual neighbors only in the two classes
adjacent to its image under the seven-cycle retraction. Split by whether
zero, one, or both of those classes contain a neighbor.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let b := n^2
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let A := G.Adj
  let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  let s := d u+d v
  G.CliqueFree 3 → 12≤n → b<8*e → 500*e<79*b → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
  (¬∃ c : V→Fin 5,∀ x y,A x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬A x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*b*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∃ x,4*d x<n) → (∀ x y,A x y → 500*(d x+d y)<361*n) →
  A u v → d u≤d v → n<2*s → 26*n<125*d u →
  (∀ x y,A x y → d x+d y ≤ s) → 1000*E R<43*b →
  (∃ x y,A x y∧2*(d x+d y)<n) →
  (∃ x y z,¬A x y∧¬A x z∧¬A y z∧n≤2*(N x∪N y∪N z).ncard) →
  (16≤n → ∃ a b c t,a≠c∧b≠t∧A a b∧A b c∧A c t∧A t a) →
  (∀ x y,¬A x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
  (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
  (∀ x∈R,d x+(N x∩R).ncard+d u+d v≤2*((n-1)/2)) →
  7+d u+d v≤n →
  let B := (G.induce R).Adj
  ∀ f : Fin 7→R,let a i := B (f i)
  Function.Injective f → (∀ i,a i (f (i+1))) →
  (∑ i,(N (f i).1∩R).ncard)≤2*R.ncard →
  let C i x := a (i-1) x∧a (i+1) x
  let P x := ∀ i,¬C i x
  (∀ i x,C i x → ∀ j,a j x ↔ j=i-1∨j=i+1) →
  (∀ i j x y,C i x → C j y → B x y → i+1=j∨j+1=i) →
  (∀ i j x y,i ≤ j → a i x → B x y → a j y → j.val-i.val∈({1,3,4,6}:Finset ℕ)) →
  (∀ x,P x → ∀ i j,a i x → a j x → i=j) →
  (∀ x y,P x → P y → ¬B x y) →
  ∀ (c:R→Fin 7) (x:R),
  (∀ i y,C i y→c y=i) → (∀ y z,B y z→c y+1=c z∨c z+1=c y) →
  (∀ i,¬a i x) →
  (∀ y,¬B x y) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
    (n:ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤b

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let b := n^2
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let A := G.Adj
  let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  let s := d u+d v
  G.CliqueFree 3 → 12≤n → b<8*e → 500*e<79*b → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
  (¬∃ c : V→Fin 5,∀ x y,A x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬A x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*b*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∃ x,4*d x<n) → (∀ x y,A x y → 500*(d x+d y)<361*n) →
  A u v → d u≤d v → n<2*s → 26*n<125*d u →
  (∀ x y,A x y → d x+d y ≤ s) → 1000*E R<43*b →
  (∃ x y,A x y∧2*(d x+d y)<n) →
  (∃ x y z,¬A x y∧¬A x z∧¬A y z∧n≤2*(N x∪N y∪N z).ncard) →
  (16≤n → ∃ a b c t,a≠c∧b≠t∧A a b∧A b c∧A c t∧A t a) →
  (∀ x y,¬A x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
  (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
  (∀ x∈R,d x+(N x∩R).ncard+d u+d v≤2*((n-1)/2)) →
  7+d u+d v≤n →
  let B := (G.induce R).Adj
  ∀ f : Fin 7→R,let a i := B (f i)
  Function.Injective f → (∀ i,a i (f (i+1))) →
  (∑ i,(N (f i).1∩R).ncard)≤2*R.ncard →
  let C i x := a (i-1) x∧a (i+1) x
  let P x := ∀ i,¬C i x
  (∀ i x,C i x → ∀ j,a j x ↔ j=i-1∨j=i+1) →
  (∀ i j x y,C i x → C j y → B x y → i+1=j∨j+1=i) →
  (∀ i j x y,i ≤ j → a i x → B x y → a j y → j.val-i.val∈({1,3,4,6}:Finset ℕ)) →
  (∀ x,P x → ∀ i j,a i x → a j x → i=j) →
  (∀ x y,P x → P y → ¬B x y) →
  ∀ (c:R→Fin 7) (x:R),
  (∀ i y,C i y→c y=i) → (∀ y z,B y z→c y+1=c z∨c z+1=c y) →
  (∀ i,¬a i x) →
  (∃ i,(∃ y,B x y)∧∀ y,B x y→C i y) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
    (n:ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤b

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let b := n^2
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let A := G.Adj
  let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  let s := d u+d v
  G.CliqueFree 3 → 12≤n → b<8*e → 500*e<79*b → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
  (¬∃ c : V→Fin 5,∀ x y,A x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬A x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*b*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∃ x,4*d x<n) → (∀ x y,A x y → 500*(d x+d y)<361*n) →
  A u v → d u≤d v → n<2*s → 26*n<125*d u →
  (∀ x y,A x y → d x+d y ≤ s) → 1000*E R<43*b →
  (∃ x y,A x y∧2*(d x+d y)<n) →
  (∃ x y z,¬A x y∧¬A x z∧¬A y z∧n≤2*(N x∪N y∪N z).ncard) →
  (16≤n → ∃ a b c t,a≠c∧b≠t∧A a b∧A b c∧A c t∧A t a) →
  (∀ x y,¬A x y → let U := N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U)) →
  (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2) →
  (∀ x∈R,d x+(N x∩R).ncard+d u+d v≤2*((n-1)/2)) →
  7+d u+d v≤n →
  let B := (G.induce R).Adj
  ∀ f : Fin 7→R,let a i := B (f i)
  Function.Injective f → (∀ i,a i (f (i+1))) →
  (∑ i,(N (f i).1∩R).ncard)≤2*R.ncard →
  let C i x := a (i-1) x∧a (i+1) x
  let P x := ∀ i,¬C i x
  (∀ i x,C i x → ∀ j,a j x ↔ j=i-1∨j=i+1) →
  (∀ i j x y,C i x → C j y → B x y → i+1=j∨j+1=i) →
  (∀ i j x y,i ≤ j → a i x → B x y → a j y → j.val-i.val∈({1,3,4,6}:Finset ℕ)) →
  (∀ x,P x → ∀ i j,a i x → a j x → i=j) →
  (∀ x y,P x → P y → ¬B x y) →
  ∀ (c:R→Fin 7) (x:R),
  (∀ i y,C i y→c y=i) → (∀ y z,B y z→c y+1=c z∨c z+1=c y) →
  (∀ i,¬a i x) →
  (∀ y,B x y→C (c x-1) y∨C (c x+1) y) →
  (∃ y z,B x y∧B x z∧C (c x-1) y∧C (c x+1) z) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
    (n:ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤b

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro hZero hOne hTwo V _ G _ u v
  dsimp only
  intro ht hn hlo hhi h4 hm hind h3 hc5 hNu hsum hcub hcomp hsmall hlarge
    huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres hsize
    five f finj cycle hdegrees hchord sides inter bridge few independent
    retract hColor missing hweights
  classical
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let B := (G.induce R).Adj
  let a (i : Fin 7) (y : R) := B (f i) y
  let C (i : Fin 7) (y : R) := a (i-1) y ∧ a (i+1) y
  obtain ⟨c, pinned, mapsEdges⟩ := retract
  obtain ⟨x, hx⟩ := missing
  have next : ∀ i j : Fin 7, i+1=j ∨ j+1=i → j=i-1 ∨ j=i+1 := by decide
  have support (y : R) (hxy : B x y) : C (c x-1) y ∨ C (c x+1) y := by
    have hex : ∃ i, C i y := by
      by_contra hy
      exact independent x y (fun i hi => hx (i-1) hi.1) (fun i hi => hy ⟨i, hi⟩) hxy
    obtain ⟨i, hi⟩ := hex
    have hj := mapsEdges x y hxy
    rw [pinned i y hi] at hj
    rcases next (c x) i hj with he | he
    · exact Or.inl (he ▸ hi)
    · exact Or.inr (he ▸ hi)
  have split (i : Fin 7) :
      (∃ y : R, B x y ∧ C i y) ∨ (∀ y : R, B x y → ¬C i y) := by
    by_cases hi : ∃ y, B x y ∧ C i y
    · exact Or.inl hi
    · exact Or.inr fun y hxy hy => hi ⟨y, hxy, hy⟩
  specialize hZero V G u v ht hn hlo hhi h4 hm hind h3 hc5 hNu hsum hcub hcomp
    hsmall hlarge huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
    hsize f finj cycle hdegrees sides inter bridge few independent c x pinned mapsEdges hx
  specialize hOne V G u v ht hn hlo hhi h4 hm hind h3 hc5 hNu hsum hcub hcomp
    hsmall hlarge huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
    hsize f finj cycle hdegrees sides inter bridge few independent c x pinned mapsEdges hx
  specialize hTwo V G u v ht hn hlo hhi h4 hm hind h3 hc5 hNu hsum hcub hcomp
    hsmall hlarge huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
    hsize f finj cycle hdegrees sides inter bridge few independent c x pinned mapsEdges hx support
  rcases split (c x-1) with left | left <;> rcases split (c x+1) with right | right
  · obtain ⟨y, hxy, hy⟩ := left
    obtain ⟨z, hxz, hz⟩ := right
    exact hTwo ⟨y, z, hxy, hxz, hy, hz⟩ hweights
  · obtain ⟨y, hxy, _⟩ := left
    exact hOne ⟨c x-1, ⟨y, hxy⟩, fun z hxz => (support z hxz).resolve_right (right z hxz)⟩ hweights
  · obtain ⟨y, hxy, _⟩ := right
    exact hOne ⟨c x+1, ⟨y, hxy⟩, fun z hxz => (support z hxz).resolve_left (left z hxz)⟩ hweights
  · exact hZero (fun y hxy => right y hxy ((support y hxy).resolve_left (left y hxy))) hweights


end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
