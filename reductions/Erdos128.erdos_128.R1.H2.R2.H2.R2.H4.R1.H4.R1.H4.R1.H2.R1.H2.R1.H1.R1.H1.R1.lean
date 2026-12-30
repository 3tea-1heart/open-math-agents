import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
Every class of the residual seven-cycle contains a vertex with a neighbor
in each of the two neighborhoods of the maximal edge. Otherwise the
remaining six classes use two colors and each vertex of the deleted class
can use an available color from the two neighborhoods.
Split on whether all seven cycle vertices themselves have both neighbors.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1

private lemma pathParity (i p q : Fin 7)
    (hp : p ≠ i) (hq : q ≠ i) (he : p+1=q ∨ q+1=p) :
    (p-i).val % 2 ≠ (q-i).val % 2 :=
  (by decide : ∀ i p q : Fin 7, p ≠ i → q ≠ i →
    (p+1=q ∨ q+1=p) → (p-i).val % 2 ≠ (q-i).val % 2) i p q hp hq he

private lemma mixedClass {V : Type} (G : SimpleGraph V) (u v : V)
    (hTF : G.CliqueFree 3) (h4 : ¬ G.Colorable 4)
    (c : {x : V // x ∈ Set.univ \ (G.neighborSet u ∪ G.neighborSet v)} → Fin 7)
    (hc : ∀ x y, G.Adj x.1 y.1 → c x+1=c y ∨ c y+1=c x)
    (i : Fin 7) :
    ∃ x, c x=i ∧ (∃ a, G.Adj u a ∧ G.Adj x.1 a) ∧
      (∃ b, G.Adj v b ∧ G.Adj x.1 b) := by
  classical
  by_contra h
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let A (x : V) := ∃ a, G.Adj u a ∧ G.Adj x a
  let B (x : V) := ∃ b, G.Adj v b ∧ G.Adj x b
  have hr (x : V) (hu : ¬ G.Adj u x) (hv : ¬ G.Adj v x) : x ∈ R :=
    ⟨Set.mem_univ x, fun h => h.elim hu hv⟩
  let res (x : R) : Fin 4 :=
    if c x = i then (if A x.1 then 1 else 0)
    else (if (c x - i).val % 2 = 0 then 2 else 3)
  have hres0 (x : R) (hz : res x = 0) : ¬ A x.1 := by
    by_cases hi : c x=i <;> by_cases ha : A x.1 <;>
      by_cases hp : (c x-i).val%2=0 <;> simp [res, hi, ha, hp] at hz ⊢
  have hres1 (x : R) (hz : res x = 1) : ¬ B x.1 := by
    have hx : c x=i ∧ A x.1 := by
      by_cases hi : c x=i <;> by_cases ha : A x.1 <;>
        by_cases hp : (c x-i).val%2=0 <;> simp [res, hi, ha, hp] at hz ⊢
    exact fun hb => h ⟨x, hx.1, hx.2, hb⟩
  have hres (x y : R) (he : G.Adj x.1 y.1) : res x ≠ res y := by
    have hh := hc x y he
    by_cases hx : c x=i <;> by_cases hy : c y=i
    · simp [hx, hy, (by decide : ∀ j : Fin 7, j+1 ≠ j) i] at hh
    · by_cases ha : A x.1 <;> by_cases hp : (c y-i).val%2=0 <;>
        simp [res, hx, hy, ha, hp]
    · by_cases ha : A y.1 <;> by_cases hp : (c x-i).val%2=0 <;>
        simp [res, hx, hy, ha, hp]
    · have hpar := pathParity i (c x) (c y) hx hy hh
      by_cases hp : (c x-i).val%2=0 <;> by_cases hq : (c y-i).val%2=0
      · exact (hpar (hp.trans hq.symm)).elim
      · simp [res, hx, hy, hp, hq]
      · simp [res, hx, hy, hp, hq]
      · exfalso
        apply hpar
        omega
  let color (x : V) : Fin 4 :=
    if hu : G.Adj u x then 0
    else if hv : G.Adj v x then 1
    else res ⟨x,hr x hu hv⟩
  apply h4
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro x y he
  by_cases hxu : G.Adj u x <;> by_cases hyu : G.Adj u y <;>
    by_cases hxv : G.Adj v x <;> by_cases hyv : G.Adj v y
  all_goals try exact ((G.isIndepSet_neighborSet_of_triangleFree hTF u) hxu hyu he.ne he).elim
  all_goals try exact ((G.isIndepSet_neighborSet_of_triangleFree hTF v) hxv hyv he.ne he).elim
  all_goals simp only [color, hxu, hyu, hxv, hyv, dite_true, dite_false]
  all_goals first
    | decide
    | exact hres _ _ he
    | exact fun heq => hres0 _ heq ⟨y, hyu, he⟩
    | exact fun heq => hres0 _ heq.symm ⟨x, hxu, he.symm⟩
    | exact fun heq => hres1 _ heq ⟨y, hyv, he⟩
    | exact fun heq => hres1 _ heq.symm ⟨x, hxv, he.symm⟩

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let t := ∑ x,(G.neighborSet x).ncard^2
 let N := G.neighborSet
 let d x := (N x).ncard
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 let s := d u+d v
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*t+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
 (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*t+n^3 →
 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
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
 7+d u+d v≤n →
 (∀ l<7,Odd l → ¬∃ g : ℕ→R,g l=g 0∧∀ i<l,G.Adj (g i).1 (g (i+1)).1) →
 ∀ f : Fin 7→R,let a i (x : R) := G.Adj (f i).1 x.1
 Function.Injective f → (∀ i,a i (f (i+1))) →
 (∑ i : Fin 7,(N (f i).1∩R).ncard)≤2*R.ncard →
 ∀ c : R→Fin 7,(∀ i,c (f i)=i) → (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
 (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
 let m (x : R) := (∃ a,G.Adj u a∧G.Adj x.1 a) ∧ (∃ b,G.Adj v b∧G.Adj x.1 b)
 (∀ i,∃ x,c x=i ∧ m x) →
 (∀ i,m (f i)) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let t := ∑ x,(G.neighborSet x).ncard^2
 let N := G.neighborSet
 let d x := (N x).ncard
 let E S := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u∪N v)
 let s := d u+d v
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*t+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) → ¬G.Colorable 3 →
 (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y ∨ c y+1=c x) →
 (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
 10*n*e<6*t+n^3 →
 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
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
 7+d u+d v≤n →
 (∀ l<7,Odd l → ¬∃ g : ℕ→R,g l=g 0∧∀ i<l,G.Adj (g i).1 (g (i+1)).1) →
 ∀ f : Fin 7→R,let a i (x : R) := G.Adj (f i).1 x.1
 Function.Injective f → (∀ i,a i (f (i+1))) →
 (∑ i : Fin 7,(N (f i).1∩R).ncard)≤2*R.ncard →
 ∀ c : R→Fin 7,(∀ i,c (f i)=i) → (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
 (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
 let m (x : R) := (∃ a,G.Adj u a∧G.Adj x.1 a) ∧ (∃ b,G.Adj v b∧G.Adj x.1 b)
 (∀ i,∃ x,c x=i ∧ m x) →
 (∃ i x,c x=i ∧ x≠f i ∧ m x ∧ ¬m (f i)) →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 V instV G instG u v
  dsimp only
  intro hTF hn hlo hhi h4 ht hInd h3 h5 hUnion hLow hCub
    hDel hSmall hCap huv hOrder hHeavy hMinU hMax hE hLight hTriple hSquare hRest hNonbip
    hRes hSize hWalk f hInj hCycle hSum c hOn hAt hHom hWeight
  classical
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let m (x : R) := (∃ a,G.Adj u a ∧ G.Adj x.1 a) ∧ (∃ b,G.Adj v b ∧ G.Adj x.1 b)
  have hm : ∀ i, ∃ x, c x=i ∧ m x := mixedClass G u v hTF h4 c hHom
  by_cases hf : ∀ i, m (f i)
  · exact h1 V G u v hTF hn hlo hhi h4 ht hInd h3 h5 hUnion hLow hCub
      hDel hSmall hCap huv hOrder hHeavy hMinU hMax hE hLight hTriple hSquare hRest hNonbip
      hRes hSize hWalk f hInj hCycle hSum c hOn hAt hHom hm hf hWeight
  · obtain ⟨i, hi⟩ := not_forall.mp hf
    obtain ⟨x, hx, hmixed⟩ := hm i
    have hne : x ≠ f i := fun heq => hi (by simpa only [heq] using hmixed)
    exact h2 V G u v hTF hn hlo hhi h4 ht hInd h3 h5 hUnion hLow hCub
      hDel hSmall hCap huv hOrder hHeavy hMinU hMax hE hLight hTriple hSquare hRest hNonbip
      hRes hSize hWalk f hInj hCycle hSum c hOn hAt hHom hm ⟨i,x,hx,hne,hmixed,hi⟩ hWeight

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
