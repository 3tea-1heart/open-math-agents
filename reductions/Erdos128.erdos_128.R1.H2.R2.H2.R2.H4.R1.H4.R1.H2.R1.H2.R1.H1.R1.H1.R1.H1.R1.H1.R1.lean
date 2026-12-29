import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
The part of S with a cycle neighbor lies in the union of the two remaining
cycle neighborhoods. That union also contains both light-edge endpoints,
which lie outside S. The nonedge bound leaves a nonempty set T in S with no
cycle neighbors. Split on whether there is an edge inside T.
-/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V)
 (c : G.Coloring (Fin 4)) (i j k : Fin 4) (g : Fin 5 → V) (a : Fin 5),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let A := G.Adj
 let N := G.neighborSet
 let d y := (N y).ncard
 let E T := (G.induce T).edgeSet.ncard
 let R := Set.univ \ (N (g a) ∪ N (g (a+1)))
 let S := R \ N (g (a+3))
 let T := S \ (N (g (a+2)) ∪ N (g (a+4)))
 let h := n/2
 G.CliqueFree 3 → 12≤n → n^2<9*e → 8*e≤n^2 → ¬G.Colorable 3 →
 11240*(∑ y,d y^2)+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
 (¬∃ f : V→Fin 5,∀ y z,A y z → f y+1=f z ∨ f z+1=f y) →
 (∀ y z,¬A y z → 2*(N y∪N z).ncard<n) →
 10*n*e<6*(∑ y,d y^2)+n^3 → 3*n*(∑ y,d y^2)+8*e^2<2*n^2*e+6*(∑ y,d y^3) →
 (∀ y,4*E (Set.univ \ N y)<(n-1-d y)*(n-2*d y)) →
 (∀ y z,A y z → 125*(d y+d z)<89*n) →
 A u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
 (∀ y z,A y z → d y+d z≤d u+d v) →
 let U := N u∪N v
 250*E (Set.univ \ U)<11*n^2 → ¬(G.induce (Set.univ \ U)).Colorable 1 →
 n^2*d v<25*E U*(n-2*d u) → n^2*d u<25*E U*(n-2*d v) →
 (∃ y,4*d y<n) →
 (∀ y z,A y z → 2*(d y+d z)<n → n^2<50*E (Set.univ \ (N y∪N z))) →
 (∃ y z t,¬A y z ∧ ¬A y t ∧ ¬A z t ∧ n≤2*(N y∪N z∪N t).ncard) →
 (21≤n → ∃ b t p q,b≠p ∧ t≠q ∧ A b t ∧ A t p ∧ A p q ∧ A q b) →
 (∀ (b : G.Coloring (Fin 4)) t,(c.colorClass i).ncard≤(b.colorClass t).ncard) →
 (∀ y,c y=i → ∀ t≠i,∃ z,A y z ∧ c z=t) →
 (∀ T : Set V,n≤2*T.ncard+1 → n^2/50<E T) →
 8*(c.colorClass i).ncard≤n → c x=i → j≠i → k≠i → j≠k → (∃ b,g b=x) →
 (∀ b,g b=x ∨ c (g b)=j ∨ c (g b)=k) → Function.Injective g →
 (∀ b t,A (g b) (g t) ↔ b+1=t ∨ t+1=b) →
 (∀ y,(Finset.univ.filter fun b => A y (g b)).card≤2) →
 (∃ y,(Finset.univ.filter fun b => A y (g b)).card<2) → (∑ b,d (g b))<2*n →
 2*(d (g a)+d (g (a+1)))<n → n^2<50*E R →
 R.ncard+d (g a)+d (g (a+1))=n →
 2*((R\S).ncard+max (d (g a)) (d (g (a+1))))<n →
 n^2*R.ncard^2<50*h^2*E R →
 h≤S.ncard → n^2*S.ncard^2<50*h^2*E S →
 2*(S.ncard+2)<n+2*T.ncard → G.IsIndepSet T → False

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V)
 (c : G.Coloring (Fin 4)) (i j k : Fin 4) (g : Fin 5 → V) (a : Fin 5),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let A := G.Adj
 let N := G.neighborSet
 let d y := (N y).ncard
 let E T := (G.induce T).edgeSet.ncard
 let R := Set.univ \ (N (g a) ∪ N (g (a+1)))
 let S := R \ N (g (a+3))
 let T := S \ (N (g (a+2)) ∪ N (g (a+4)))
 let h := n/2
 G.CliqueFree 3 → 12≤n → n^2<9*e → 8*e≤n^2 → ¬G.Colorable 3 →
 11240*(∑ y,d y^2)+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
 (¬∃ f : V→Fin 5,∀ y z,A y z → f y+1=f z ∨ f z+1=f y) →
 (∀ y z,¬A y z → 2*(N y∪N z).ncard<n) →
 10*n*e<6*(∑ y,d y^2)+n^3 → 3*n*(∑ y,d y^2)+8*e^2<2*n^2*e+6*(∑ y,d y^3) →
 (∀ y,4*E (Set.univ \ N y)<(n-1-d y)*(n-2*d y)) →
 (∀ y z,A y z → 125*(d y+d z)<89*n) →
 A u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
 (∀ y z,A y z → d y+d z≤d u+d v) →
 let U := N u∪N v
 250*E (Set.univ \ U)<11*n^2 → ¬(G.induce (Set.univ \ U)).Colorable 1 →
 n^2*d v<25*E U*(n-2*d u) → n^2*d u<25*E U*(n-2*d v) →
 (∃ y,4*d y<n) →
 (∀ y z,A y z → 2*(d y+d z)<n → n^2<50*E (Set.univ \ (N y∪N z))) →
 (∃ y z t,¬A y z ∧ ¬A y t ∧ ¬A z t ∧ n≤2*(N y∪N z∪N t).ncard) →
 (21≤n → ∃ b t p q,b≠p ∧ t≠q ∧ A b t ∧ A t p ∧ A p q ∧ A q b) →
 (∀ (b : G.Coloring (Fin 4)) t,(c.colorClass i).ncard≤(b.colorClass t).ncard) →
 (∀ y,c y=i → ∀ t≠i,∃ z,A y z ∧ c z=t) →
 (∀ T : Set V,n≤2*T.ncard+1 → n^2/50<E T) →
 8*(c.colorClass i).ncard≤n → c x=i → j≠i → k≠i → j≠k → (∃ b,g b=x) →
 (∀ b,g b=x ∨ c (g b)=j ∨ c (g b)=k) → Function.Injective g →
 (∀ b t,A (g b) (g t) ↔ b+1=t ∨ t+1=b) →
 (∀ y,(Finset.univ.filter fun b => A y (g b)).card≤2) →
 (∃ y,(Finset.univ.filter fun b => A y (g b)).card<2) → (∑ b,d (g b))<2*n →
 2*(d (g a)+d (g (a+1)))<n → n^2<50*E R →
 R.ncard+d (g a)+d (g (a+1))=n →
 2*((R\S).ncard+max (d (g a)) (d (g (a+1))))<n →
 n^2*R.ncard^2<50*h^2*E R →
 h≤S.ncard → n^2*S.ncard^2<50*h^2*E S →
 2*(S.ncard+2)<n+2*T.ncard → (∃ y z,y∈T ∧ z∈T ∧ A y z) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2 V _ G _ u v x c i j k g a
  dsimp only
  intro hTF hn helo hehi h3 hm ha h5 hpair hq hc hcomp hcap
    huv huvle hmass hdu hmax hR hR1 hcut1 hcut2 hlo hlightR htri hcycle
    hmin hsat hset hsmall hx hj hk hjk hroot hsupp hinj hadj hB hdef hsum
    hlight hE hcard hCD hUniform hh hES
  let N := G.neighborSet
  let S := (Set.univ \ (N (g a) ∪ N (g (a+1)))) \ N (g (a+3))
  let U := N (g (a+2)) ∪ N (g (a+4))
  let T := S \ U
  let P : Set V := {g a, g (a+1)}
  have hsteps : ∀ b : Fin 5,
      (b+4)+1=b ∧ ¬((b+2)+1=b+4 ∨ (b+4)+1=b+2) := by decide
  have ha01 : G.Adj (g a) (g (a+1)) :=
    (hadj a (a+1)).2 (Or.inl rfl)
  have ha04 : G.Adj (g a) (g (a+4)) :=
    (hadj a (a+4)).2 (Or.inr (hsteps a).1)
  have ha12 : G.Adj (g (a+1)) (g (a+2)) :=
    (hadj (a+1) (a+2)).2 (Or.inl ((show ∀ b : Fin 5, (b+1)+1=b+2 by decide) a))
  have hpair24 : 2*U.ncard<Fintype.card V :=
    hpair (g (a+2)) (g (a+4)) (fun h => (hsteps a).2 ((hadj _ _).1 h))
  have hPU : P ⊆ U := by
    intro y hy
    rcases (show y = g a ∨ y = g (a+1) from by simpa [P] using hy) with rfl | rfl
    · exact Or.inr ha04.symm
    · exact Or.inl ha12.symm
  have hPS : Disjoint (S ∩ U) P := by
    rw [Set.disjoint_left]
    intro y hy hyP
    rcases (show y = g a ∨ y = g (a+1) from by simpa [P] using hyP) with rfl | rfl
    · exact hy.1.1.2 (Or.inr ha01.symm)
    · exact hy.1.1.2 (Or.inl ha01)
  have hP : P.ncard = 2 := Set.ncard_pair ha01.ne
  have hbound := Set.ncard_le_ncard
    (Set.union_subset (Set.inter_subset_right : S ∩ U ⊆ U) hPU)
  rw [Set.ncard_union_eq hPS, hP] at hbound
  have hsplit : T.ncard + (S ∩ U).ncard = S.ncard := by
    rw [show T = S \ (S ∩ U) by ext y; simp [T]]
    exact Set.ncard_sdiff_add_ncard_of_subset Set.inter_subset_left
  have hgap : 2*(S.ncard+2)<Fintype.card V+2*T.ncard := by omega
  by_cases ht : G.IsIndepSet T
  · exact h1 V G u v x c i j k g a hTF hn helo hehi h3 hm ha h5 hpair hq hc hcomp
      hcap huv huvle hmass hdu hmax hR hR1 hcut1 hcut2 hlo hlightR htri hcycle
      hmin hsat hset hsmall hx hj hk hjk hroot hsupp hinj hadj hB hdef hsum hlight
      hE hcard hCD hUniform hh hES hgap ht
  · have he : ∃ y z, y∈T ∧ z∈T ∧ G.Adj y z := by
      by_contra h'
      apply ht
      intro y hy z hz _ hyz
      exact h' ⟨y,z,hy,hz,hyz⟩
    exact h2 V G u v x c i j k g a hTF hn helo hehi h3 hm ha h5 hpair hq hc hcomp
      hcap huv huvle hmass hdu hmax hR hR1 hcut1 hcut2 hlo hlightR htri hcycle
      hmin hsat hset hsmall hx hj hk hjk hroot hsupp hinj hadj hB hdef hsum hlight
      hE hcard hCD hUniform hh hES hgap he


end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
