import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Let y-z be an edge from the cycle-anticomplete set to the opposite cycle
vertex's residual neighborhood. A cross-edge between the neighborhoods of y
and the opposite vertex completes another five-cycle through y-z. If there
is no cross-edge, their union is independent and has size below 3n/8.
-/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
 ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (u v x:V)
 (c:G.Coloring (Fin 4)) (i j k:Fin 4) (g:Fin 5→V) (a:Fin 5) (y z:V),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let A := G.Adj
 let N := G.neighborSet
 let d y := (N y).ncard
 let E X := (G.induce X).edgeSet.ncard
 let R := Set.univ \ (N (g a)∪N (g (a+1)))
 let S := R\N (g (a+3))
 let T := S\(N (g (a+2))∪N (g (a+4)))
 let h := n/2
 G.CliqueFree 3 → 12≤n → n^2<9*e → 8*e≤n^2 → ¬G.Colorable 3 →
 11240*(∑ y,d y^2)+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
 (¬∃ f:V→Fin 5,∀ y z,A y z → f y+1=f z ∨ f z+1=f y) →
 (∀ y z,¬A y z → 2*(N y∪N z).ncard<n) →
 10*n*e<6*(∑ y,d y^2)+n^3 → 3*n*(∑ y,d y^2)+8*e^2<2*n^2*e+6*(∑ y,d y^3) →
 (∀ y,4*E (Set.univ\N y)<(n-1-d y)*(n-2*d y)) →
 A u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u → 125*(d u+d v)<89*n →
 (∀ y z,A y z → d y+d z≤d u+d v) →
 let U := N u∪N v
 250*E (Set.univ\U)<11*n^2 → ¬(G.induce (Set.univ\U)).Colorable 1 →
 n^2*d v<25*E U*(n-2*d u) → n^2*d u<25*E U*(n-2*d v) →
 (∃ y,4*d y<n) →
 (∀ y z,A y z → 2*(d y+d z)<n → n^2<50*E (Set.univ\(N y∪N z))) →
 (∃ y z t,¬A y z ∧ ¬A y t ∧ ¬A z t ∧ n≤2*(N y∪N z∪N t).ncard) →
 (21≤n → ∃ b t p q,b≠p ∧ t≠q ∧ A b t ∧ A t p ∧ A p q ∧ A q b) →
 (∀ (b:G.Coloring (Fin 4)) t,(c.colorClass i).ncard≤(b.colorClass t).ncard) →
 (∀ y,c y=i → ∀ t≠i,∃ z,A y z ∧ c z=t) →
 (∀ X:Set V,n≤2*X.ncard+1 → n^2/50<E X) →
 8*(c.colorClass i).ncard≤n → c x=i → j≠i → k≠i → j≠k → (∃ b,g b=x) →
 (∀ b,g b=x ∨ c (g b)=j ∨ c (g b)=k) →
 Function.Injective g → (∀ b t,A (g b) (g t) ↔ b+1=t ∨ t+1=b) →
 (∑ b,d (g b))<2*n → 2*(d (g a)+d (g (a+1)))<n → n^2<50*E R →
 R.ncard+d (g a)+d (g (a+1))=n →
 2*((R\S).ncard+max (d (g a)) (d (g (a+1))))<n →
 n^2*R.ncard^2<50*h^2*E R → S.ncard<h →
 n^2*(R.ncard-S.ncard)<50*((R.ncard-h)*E S+(h-S.ncard)*E R) →
 2*(S.ncard+2)<n+2*T.ncard →
 G.IsIndepSet T → y∈T → z∈R\S → A y z → A z (g (a+3)) →
 y≠g (a+3) → ¬A y (g (a+3)) → (∃ p q,p≠z ∧ q≠z ∧ A y p ∧ A p q ∧ A q (g (a+3))) → False

def H2 : Prop :=
 ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (u v x:V)
 (c:G.Coloring (Fin 4)) (i j k:Fin 4) (g:Fin 5→V) (a:Fin 5) (y z:V),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let A := G.Adj
 let N := G.neighborSet
 let d y := (N y).ncard
 let E X := (G.induce X).edgeSet.ncard
 let R := Set.univ \ (N (g a)∪N (g (a+1)))
 let S := R\N (g (a+3))
 let T := S\(N (g (a+2))∪N (g (a+4)))
 let h := n/2
 G.CliqueFree 3 → 12≤n → n^2<9*e → 8*e≤n^2 → ¬G.Colorable 3 →
 11240*(∑ y,d y^2)+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
 (¬∃ f:V→Fin 5,∀ y z,A y z → f y+1=f z ∨ f z+1=f y) →
 (∀ y z,¬A y z → 2*(N y∪N z).ncard<n) →
 10*n*e<6*(∑ y,d y^2)+n^3 → 3*n*(∑ y,d y^2)+8*e^2<2*n^2*e+6*(∑ y,d y^3) →
 (∀ y,4*E (Set.univ\N y)<(n-1-d y)*(n-2*d y)) →
 A u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u → 125*(d u+d v)<89*n →
 (∀ y z,A y z → d y+d z≤d u+d v) →
 let U := N u∪N v
 250*E (Set.univ\U)<11*n^2 → ¬(G.induce (Set.univ\U)).Colorable 1 →
 n^2*d v<25*E U*(n-2*d u) → n^2*d u<25*E U*(n-2*d v) →
 (∃ y,4*d y<n) →
 (∀ y z,A y z → 2*(d y+d z)<n → n^2<50*E (Set.univ\(N y∪N z))) →
 (∃ y z t,¬A y z ∧ ¬A y t ∧ ¬A z t ∧ n≤2*(N y∪N z∪N t).ncard) →
 (21≤n → ∃ b t p q,b≠p ∧ t≠q ∧ A b t ∧ A t p ∧ A p q ∧ A q b) →
 (∀ (b:G.Coloring (Fin 4)) t,(c.colorClass i).ncard≤(b.colorClass t).ncard) →
 (∀ y,c y=i → ∀ t≠i,∃ z,A y z ∧ c z=t) →
 (∀ X:Set V,n≤2*X.ncard+1 → n^2/50<E X) →
 8*(c.colorClass i).ncard≤n → c x=i → j≠i → k≠i → j≠k → (∃ b,g b=x) →
 (∀ b,g b=x ∨ c (g b)=j ∨ c (g b)=k) →
 Function.Injective g → (∀ b t,A (g b) (g t) ↔ b+1=t ∨ t+1=b) →
 (∑ b,d (g b))<2*n → 2*(d (g a)+d (g (a+1)))<n → n^2<50*E R →
 R.ncard+d (g a)+d (g (a+1))=n →
 2*((R\S).ncard+max (d (g a)) (d (g (a+1))))<n →
 n^2*R.ncard^2<50*h^2*E R → S.ncard<h →
 n^2*(R.ncard-S.ncard)<50*((R.ncard-h)*E S+(h-S.ncard)*E R) →
 2*(S.ncard+2)<n+2*T.ncard →
 G.IsIndepSet T → y∈T → z∈R\S → A y z → A z (g (a+3)) →
 G.IsIndepSet (N y∪N (g (a+3))) → 8*(N y∪N (g (a+3))).ncard<3*n → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2 V _ G _ u v x c i j k g a
  dsimp only
  intro hTF hn helo hehi hnc hm ha h5 hpair hq hc hcomp huv huvle hmass hdu
    hcap hmax hR hR1 hCut1 hCut2 hlo hlightR htri hcycle hmin hsat hset hsmall
    hx hj hk hjk hroot hsupp hinj hadj _ hsum hlight hE hcard hCD hUniform hh
    hMixed hgap ht he
  obtain ⟨y, z, hy, hz, hyz⟩ := he
  have hzw : G.Adj z (g (a+3)) := by
    by_contra h
    exact hz.2 ⟨hz.1, fun h' => h h'.symm⟩
  by_cases hcross : ∃ p q, G.Adj y p ∧ G.Adj p q ∧ G.Adj q (g (a+3))
  · obtain ⟨p, q, hyp, hpq, hqw⟩ := hcross
    have hyw : ¬G.Adj y (g (a+3)) := fun h => hy.1.2 h.symm
    have hywne : y ≠ g (a+3) := by
      intro h
      have hstep : ∀ b : Fin 5, (b+3)+1=b+4 := by decide
      have h34 := (hadj (a+3) (a+4)).2 (Or.inl (hstep a))
      apply hy.2
      right
      show G.Adj (g (a+4)) y
      rw [h]
      exact h34.symm
    have hpz : p ≠ z := by
      intro h
      subst p
      exact hTF {z,q,g (a+3)} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hpq, hzw, hqw⟩)
    have hqz : q ≠ z := by
      intro h
      subst q
      exact hTF {y,p,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hyp, hyz, hpq⟩)
    exact h1 V G u v x c i j k g a y z hTF hn helo hehi hnc hm ha h5 hpair hq hc hcomp
      huv huvle hmass hdu hcap hmax hR hR1 hCut1 hCut2 hlo hlightR htri hcycle hmin hsat hset
      hsmall hx hj hk hjk hroot hsupp hinj hadj hsum hlight hE hcard hCD hUniform hh hMixed
      hgap ht hy hz hyz hzw hywne hyw ⟨p, q, hpz, hqz, hyp, hpq, hqw⟩
  · have hN (w : V) : G.IsIndepSet (G.neighborSet w) := by
      intro p hp q hq _ hpq
      exact hTF {p,q,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hpq, hp.symm, hq.symm⟩)
    have hind : G.IsIndepSet (G.neighborSet y ∪ G.neighborSet (g (a+3))) := by
      intro p hp q hq hpne hpq
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact hN y hp hq hpne hpq
      · exact hcross ⟨p, q, hp, hpq, hq.symm⟩
      · exact hcross ⟨q, p, hq, hpq.symm, hp.symm⟩
      · exact hN (g (a+3)) hp hq hpne hpq
    exact h2 V G u v x c i j k g a y z hTF hn helo hehi hnc hm ha h5 hpair hq hc hcomp
      huv huvle hmass hdu hcap hmax hR hR1 hCut1 hCut2 hlo hlightR htri hcycle hmin hsat hset
      hsmall hx hj hk hjk hroot hsupp hinj hadj hsum hlight hE hcard hCD hUniform hh hMixed
      hgap ht hy hz hyz hzw hind (ha _ hind)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
