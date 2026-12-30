import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
Separate the cases by whether a cross edge has degree sum below half the
order. Two additional vertices, chosen independently of the roots, refine
the profiles for fractional half cuts in both cases.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
  (fractional_sparse_half)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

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
  ∀ f g : Fin 5→R,let a i := (f i).1
  let b i := (g i).1
  Function.Injective f→(∀ i,A (a i) (a (i+1))) →
  (∀ x i j,i≠j→A x (a i)→A x (a j)→∃ k,x=a k)→
  (∃ x i,(∀ j,x≠a j)∧A x (a i))→
  (∑ i,d (a i))≤n+3→ 2*(∑ i,d (a i))≤5*(d u+d v)→
  (∀ x,#(univ.filter fun i => A x (a i))≤2)→
  (∀ i,N (a i)∩N (a (i+2))={a (i+1)})→
  (∀ i,2*(d (a i)+d (a (i+2)))<n+2)→
  Function.Injective g→(∀ i,A (b i) (b (i+1)))→(∀ i j,a i≠b j)→
  ∀ i j,A (a i) (b j)→2*(d (a i)+d (b j))<n→
  (∀ S : Set V,n≤2*S.ncard+1→n^2/50<E S)→
  let s := Sum.elim a b
  let p (x y z : V) := (z=u,z=v,A u z,A v z,fun i => (z=s i,A z (s i)),(z=x,A x z),(z=y,A y z))
  (∀ x y (w : _→ℚ),(∀ i,0≤w i∧w i≤1)→
    (↑(n/2) : ℚ)≤∑ z,w (p x y z)→(n : ℚ)^2<25*∑ z,∑ k,if A z k then w (p x y z)*w (p x y k) else 0)→False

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
  ∀ f g : Fin 5→R,let a i := (f i).1
  let b i := (g i).1
  Function.Injective f→(∀ i,A (a i) (a (i+1))) →
  (∀ x i j,i≠j→A x (a i)→A x (a j)→∃ k,x=a k)→
  (∃ x i,(∀ j,x≠a j)∧A x (a i))→
  (∑ i,d (a i))≤n+3→ 2*(∑ i,d (a i))≤5*(d u+d v)→
  (∀ x,#(univ.filter fun i => A x (a i))≤2)→
  (∀ i,N (a i)∩N (a (i+2))={a (i+1)})→
  (∀ i,2*(d (a i)+d (a (i+2)))<n+2)→
  Function.Injective g→(∀ i,A (b i) (b (i+1)))→(∀ i j,a i≠b j)→
  (∃ i j,A (a i) (b j))→
  (∀ i j,A (a i) (b j)→n≤2*(d (a i)+d (b j))∧
    31*n<200*d (a i)∧31*n<200*d (b j))→
  (∀ S : Set V,n≤2*S.ncard+1→n^2/50<E S)→
  let s := Sum.elim a b
  let p (x y z : V) := (z=u,z=v,A u z,A v z,fun i => (z=s i,A z (s i)),(z=x,A x z),(z=y,A y z))
  (∀ x y (w : _→ℚ),(∀ i,0≤w i∧w i≤1)→
    (↑(n/2) : ℚ)≤∑ z,w (p x y z)→(n : ℚ)^2<25*∑ z,∑ k,if A z k then w (p x y z)*w (p x y k) else 0)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h₁ h₂ V _ _ G _ u v A n e N d t E R hTF hn hlo hhi hnot4 hmom hα hC5
    hpair hquad hcub hcompl hΔ hδ huv hord hheavy hdu hmax hbound hRlo hRhi
    hlight htriple hC4 hq f g a b hf ha hsingle hatt hsum hcycle hcap hdiag hgap
    hg hb hdis hcross hInt _c _s _p _hcut
  classical
  let s := Sum.elim a b
  let p (x y z : V) := (z=u,z=v,A u z,A v z,fun i => (z=s i,A z (s i)),(z=x,A x z),(z=y,A y z))
  have hcut (x y : V) (w : _ → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
      (hm : (↑(n/2) : ℚ) ≤ ∑ z, w (p x y z)) :
      (n : ℚ)^2 < 25 * ∑ z, ∑ k, if A z k then w (p x y z) * w (p x y k) else 0 := by
    by_contra! hle
    obtain ⟨S, hS, hE⟩ := fractional_sparse_half G (fun z => w (p x y z))
      (fun z => hw _) hm hle
    have hs := hInt S hS
    change 50 * E S ≤ n^2 at hE
    omega
  by_cases hl : ∃ i j, A (a i) (b j) ∧ 2*(d (a i)+d (b j))<n
  · obtain ⟨i, j, hij, hijlt⟩ := hl
    exact h₁ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq
      f g hf ha hsingle hatt hsum hcycle hcap hdiag hgap hg hb hdis
      i j hij hijlt hInt hcut
  · have hall i j (hij : A (a i) (b j)) :
        n ≤ 2*(d (a i)+d (b j)) ∧ 31*n<200*d (a i) ∧ 31*n<200*d (b j) := by
      have hge : n ≤ 2*(d (a i)+d (b j)) :=
        le_of_not_gt fun hlt => hl ⟨i, j, hij, hlt⟩
      have hda := hΔ (a i)
      have hdb := hΔ (b j)
      omega
    exact h₂ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      huv hord hheavy hdu hmax hbound hRlo hRhi hlight htriple hC4 hq
      f g hf ha hsingle hatt hsum hcycle hcap hdiag hgap hg hb hdis
      hcross hall hInt hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
