import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Each anchor side has two contacts joined by an odd walk after deletion.
The contacts on the first side either contain an edge or form an independent set.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

private lemma odd_walk_between_contacts {W : Type} {J : SimpleGraph W}
    (c : J.Coloring (Fin 2)) (T : W → Prop)
    (h : ∀ d : J.Coloring (Fin 2), ∃ x, T x ∧ d x = 1) :
    ∃ x y, T x ∧ T y ∧ ∃ w : J.Walk x y, Odd w.length := by
  classical
  by_contra hn
  let Reach (x : W) := ∃ y, T y ∧ J.Reachable y x
  let OddReach (x : W) := ∃ y, T y ∧ ∃ w : J.Walk y x, Odd w.length
  let color (x : W) : Fin 2 :=
    if Reach x then (if OddReach x then 1 else 0) else c x
  have odd_of_not_odd {x y : W} (ha : J.Adj x y) (hx : Reach x)
      (hnx : ¬ OddReach x) : OddReach y := by
    obtain ⟨z, hz, ⟨w⟩⟩ := hx
    have hw : ¬ Odd w.length := fun hwo => hnx ⟨z, hz, w, hwo⟩
    exact ⟨z, hz, w.concat ha, by
      rw [SimpleGraph.Walk.length_concat, Nat.odd_add_one]
      exact hw⟩
  have valid {x y : W} (ha : J.Adj x y) : color x ≠ color y := by
    by_cases hx : Reach x
    · have hy : Reach y := by
        obtain ⟨z, hz, hr⟩ := hx
        exact ⟨z, hz, hr.trans ha.reachable⟩
      simp only [color, if_pos hx, if_pos hy]
      by_cases ho : OddReach x
      · by_cases hp : OddReach y
        · obtain ⟨a, hat, p, hpo⟩ := ho
          obtain ⟨b, hbt, q, hqo⟩ := hp
          exfalso
          apply hn
          refine ⟨a, b, hat, hbt, (p.concat ha).append q.reverse, ?_⟩
          rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
            SimpleGraph.Walk.length_reverse]
          obtain ⟨m, hm⟩ := hpo
          obtain ⟨n, hn'⟩ := hqo
          exact ⟨m + n + 1, by omega⟩
        · simp [ho, hp]
      · simp [ho, odd_of_not_odd ha hx ho]
    · have hy : ¬ Reach y := by
        rintro ⟨z, hz, hr⟩
        exact hx ⟨z, hz, hr.trans ha.symm.reachable⟩
      simpa only [color, if_neg hx, if_neg hy] using c.valid ha
  obtain ⟨x, hx, hxc⟩ := h (SimpleGraph.Coloring.mk color valid)
  have hr : Reach x := ⟨x, hx, ⟨SimpleGraph.Walk.nil⟩⟩
  have ho : ¬ OddReach x := by
    rintro ⟨y, hy, w, hw⟩
    exact hn ⟨y, x, hy, hx, w, hw⟩
  change color x = 1 at hxc
  simp [color, hr, ho] at hxc

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let a := G.Adj
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let N := G.neighborSet
 let d x := (N x).ncard
 let U x y := N x∪N y
 let K (S : Set V) := Set.univ \ S
 let E S := (G.induce S).edgeSet.ncard
 let R := K (U u v)
 let s := d u+d v
 let D := ∑ x,d x^2
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*D+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) →
 (∀ x y,¬a x y → 2*(U x y).ncard<n) →
 10*n*e<6*D+n^3 →
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (K (N x))<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,a x y → 500*(d x+d y)<361*n) →
 a u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,a x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,a x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬a x y ∧ ¬a x z ∧ ¬a y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ x y z t,x≠z ∧ y≠t ∧ a x y ∧ a y z ∧ a z t ∧ a t x) →
 (∀ x y,¬a x y → 2*(n-(U x y).ncard)^2<25*E (K (U x y))) →
 (∀ x y,¬(G.induce (K (U x y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+s≤2*((n-1)/2)) →
 ∀ k, 11≤k → Odd k → k+s≤n → ∀ f : ℕ→R,
 let J := G.induce R
 let A := J.Adj
 let F := Set.Iio k
 f k=f 0 → (∀ i<k,A (f i) (f (i+1))) → Set.InjOn f F →
 (∀ i j,i+2≤j → j<k → j-i≤k-2 → ¬A (f i) (f j)) →
 (∀ l<k,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1))) →
 (∀ x : R,((range k).filter fun i => a x.1 (f i).1).card≤2) →
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard →
 (J.induce (f '' F)ᶜ).Colorable 2 →
 let B (x : V) i := ∃ y,a x y∧a (f i).1 y
 (∀ i<k,B u i∧B v i) →
 let L i := J.induce {z | z ≠ f i}
 ∀ i<k,(L i).Colorable 2 →
 let T b (x : {z // z ≠ f i}) := ∃ y,a b y∧a (f i).1 y∧a x.1.1 y
 let C b := ∃ x y,T b x∧T b y∧∃ w : (L i).Walk x y,Odd w.length
 (∃ x y,T u x∧T u y∧(L i).Adj x y) → C v →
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
 let U x y := N x∪N y
 let K (S : Set V) := Set.univ \ S
 let E S := (G.induce S).edgeSet.ncard
 let R := K (U u v)
 let s := d u+d v
 let D := ∑ x,d x^2
 G.CliqueFree 3 → 12≤n → n^2<8*e → 500*e<79*n^2 → ¬G.Colorable 4 →
 11240*D+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 5*I.ncard<2*n) →
 (∀ x y,¬a x y → 2*(U x y).ncard<n) →
 10*n*e<6*D+n^3 →
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
 (∀ x,4*E (K (N x))<(n-1-d x)*(n-2*d x)) →
 (∃ x,4*d x<n) → (∀ x y,a x y → 500*(d x+d y)<361*n) →
 a u v → d u≤d v → n<2*s → 26*n<125*d u →
 (∀ x y,a x y → d x+d y ≤ s) → 1000*E R<43*n^2 →
 (∃ x y,a x y ∧ 2*(d x+d y)<n) →
 (∃ x y z,¬a x y ∧ ¬a x z ∧ ¬a y z ∧ n≤2*(N x∪N y∪N z).ncard) →
 (16≤n → ∃ x y z t,x≠z ∧ y≠t ∧ a x y ∧ a y z ∧ a z t ∧ a t x) →
 (∀ x y,¬a x y → 2*(n-(U x y).ncard)^2<25*E (K (U x y))) →
 (∀ x y,¬(G.induce (K (U x y))).Colorable 2) →
 (∀ x∈R,d x+(N x∩R).ncard+s≤2*((n-1)/2)) →
 ∀ k, 11≤k → Odd k → k+s≤n → ∀ f : ℕ→R,
 let J := G.induce R
 let A := J.Adj
 let F := Set.Iio k
 f k=f 0 → (∀ i<k,A (f i) (f (i+1))) → Set.InjOn f F →
 (∀ i j,i+2≤j → j<k → j-i≤k-2 → ¬A (f i) (f j)) →
 (∀ l<k,Odd l → ¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1))) →
 (∀ x : R,((range k).filter fun i => a x.1 (f i).1).card≤2) →
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard →
 (J.induce (f '' F)ᶜ).Colorable 2 →
 let B (x : V) i := ∃ y,a x y∧a (f i).1 y
 (∀ i<k,B u i∧B v i) →
 let L i := J.induce {z | z ≠ f i}
 ∀ i<k,(L i).Colorable 2 →
 let T b (x : {z // z ≠ f i}) := ∃ y,a b y∧a (f i).1 y∧a x.1.1 y
 let C b := ∃ x y,T b x∧T b y∧∃ w : (L i).Walk x y,Odd w.length
 (L i).IsIndepSet {x | T u x} → (∃ x y,T u x∧T u y∧∃ w : (L i).Walk x y,Odd w.length∧3≤w.length) → C v →
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1) → (↑(n/2):ℚ)≤∑ x,w x →
   (n:ℚ)^2<25*∑ x,∑ y,if a x y then w x*w y else 0) →
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro hnear hfar V _ G _ u v
  dsimp only
  intro ht hn hlo hhi h4 hm hi _ _ hNu hsum hcub hcomp hsmall hlarge
    huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
    k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hgap hall hdel hw
  obtain ⟨i, hik, hb, hpaths⟩ := hdel
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let L := (G.induce R).induce {z | z ≠ f i}
  let T (b : V) (x : {z : R // z ≠ f i}) :=
    ∃ y, G.Adj b y ∧ G.Adj (f i).1 y ∧ G.Adj x.1.1 y
  have contacts (b : V) (h : b = u ∨ b = v) :
      ∃ x y, T b x ∧ T b y ∧ ∃ w : L.Walk x y, Odd w.length := by
    obtain ⟨c⟩ := hb
    apply odd_walk_between_contacts c (T b)
    intro d
    obtain ⟨x, y, hx, hy⟩ := hpaths d 1 b h
    exact ⟨x, ⟨y, hy⟩, hx⟩
  have hv := contacts v (Or.inr rfl)
  by_cases h : ∃ x y, T u x ∧ T u y ∧ L.Adj x y
  · exact hnear V G u v ht hn hlo hhi h4 hm hi hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
      k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hgap hall
      i hik hb h hv hw
  · have hind (x y : {z : R // z ≠ f i}) (hx : T u x) (hy : T u y) :
        ¬ L.Adj x y := fun ha => h ⟨x, y, hx, hy, ha⟩
    have hlong : ∃ x y, T u x ∧ T u y ∧ ∃ w : L.Walk x y, Odd w.length ∧ 3 ≤ w.length := by
      obtain ⟨x, y, hx, hy, w, ho⟩ := contacts u (Or.inl rfl)
      have hne : w.length ≠ 1 :=
        fun he => hind x y hx hy (SimpleGraph.Walk.adj_of_length_eq_one he)
      refine ⟨x, y, hx, hy, w, ho, ?_⟩
      obtain ⟨m, hm⟩ := ho
      omega
    have hindSet : L.IsIndepSet {x | T u x} :=
      fun _ hx _ hy _ => hind _ _ hx hy
    exact hfar V G u v ht hn hlo hhi h4 hm hi hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
      k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hgap hall
      i hik hb hindSet hlong hv hw

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
