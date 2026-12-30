import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Index the half-mass cuts by a set of full blocks and one additional block. -/

open scoped BigOperators Finset
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] (A : B → ℕ) (p : B → B → ℕ) (M K : ℕ),
    (∀ j, p j j = 0) →
    (∀ y : B → ℚ, (∀ i, y i ∈ Set.Icc 0 1) → (∑ i, (A i : ℚ) * y i) = M →
      (∀ i j, i ≠ j → y i = 0 ∨ y i = 1 ∨ y j = 0 ∨ y j = 1) →
      (K : ℚ) < 25 * ∑ i, ∑ j, (p i j : ℚ) * y i * y j) →
    ∀ (T : Finset B) j r, j ∉ T → 0 < A j → r ≤ A j → (∑ i ∈ T, A i) + r = M →
      A j * K < 25 * (∑ i ∈ T, ((∑ l ∈ T, A j * p i l) + r * (p i j + p j i)))

def H2 : Prop :=
  ∀ (V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
    (c:G.Coloring (Fin 3)) (u v:V),
    let n:=Fintype.card V;let e:=G.edgeSet.ncard;let N:=G.neighborSet;let d x:=(N x).ncard
    let E (S:Set V):=(G.induce S).edgeSet.ncard;let C i:=({x | c x=i}:Set V).ncard
    let k:=n/2+1
    let S (i:Fin 3×Fin 3):=
      univ.filter fun x=>c x=i.1∧(if G.Adj u x then 0 else if G.Adj v x then 1 else 2)=i.2
    let A i:=#(S i);let m i z:=#((S i).filter fun x=>G.Adj x z)
    let p i j:=∑ z∈S j,m i z
    let t (T:Finset V):=∑ x∈T,d x;let L:=23*n/200+1
    let U:=fun (i:Fin 3×Fin 3)=>
      if i.2=0 then d v else if i.2=1 then d u else min ((2*n-1)/5) (d u+d v-L)
    G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2→
    C 2≤C 1→C 1≤C 0→n<5*C 2→3*n<10*C 1→
    (∀ I:Set V,G.IsIndepSet I→5*I.ncard<2*n)→
    (¬ ∃ f:V→Fin 5,∀ x y,G.Adj x y→f x+1=f y ∨ f y+1=f x)→
    (∀ x y,¬ G.Adj x y→2*(N x∪N y).ncard<n)→
    (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→
    (∀ x y,G.Adj x y→n≤2*(d x+d y))→
    n*e≤2*(∑ x,d x^2)→10*n*e<6*(∑ x,d x^2)+n^3→
    3*n*(∑ x,d x^2)+8*e^2<2*n^2*e+6*(∑ x,d x^3)→
    11240*(∑ x,d x^2)+931*n^3<14163*n*e→
    (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x))→
    G.Adj u v→c u=0→c v=2→500*(d u+d v)<361*n→
    (∀ x y,G.Adj x y→d x+d y≤d u+d v)→
    1000*E (Set.univ \ (N u∪N v))<43*n^2→
    (∃ a b z,¬ G.Adj a b∧¬ G.Adj a z∧¬ G.Adj b z ∧
      n≤2*(N a∪N b∪N z).ncard)→
    (16≤n→∃ a b c d,a ≠ c∧b ≠ d∧G.Adj a b∧G.Adj b c∧G.Adj c d∧G.Adj d a)→
    (∀ i j,
      let a:=A i;let b:=A j;let p₀:=p j i;let q:=#(S i∩S j)+p₀;
      let W i j:=min (U i*p j i) (A j*t (S i)-L*(A i*A j-p j i))
      a*b*k+n*q+b*t (S i)+a*t (S j)≤n*(a*b)+q*k+t (S i∩S j)+W i j+W j i+
        (∑ l,min (A l*(a*b-p₀)) (min (b*p i l) (a*p j l))))→
    (∀ i j l,A l*p i j+A i*p j l+A j*p l i≤2*(A i*A j*A l))→
    (∀ (T : Finset (Fin 3 × Fin 3)) j r, j ∉ T → 0 < A j → r ≤ A j → (∑ i∈T,A i)+r=n/2 →
      A j*n^2<25*(∑ i∈T,((∑ l∈T,A j*p i l)+r*(p i j+p j i))))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ c u v
  dsimp only
  intro htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hcomp huv hu hv huvSum hmax hR htriple hC4 hbound htriangle hcut
  apply h2 V G c u v htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hcomp huv hu hv huvSum hmax hR htriple hC4 hbound htriangle
  let B := Fin 3 × Fin 3
  let S (i : B) : Finset V :=
    univ.filter fun x => c x = i.1 ∧
      (if G.Adj u x then 0 else if G.Adj v x then 1 else 2) = i.2
  let A (i : B) := #(S i)
  let p (i j : B) : ℕ := ∑ z ∈ S j, #((S i).filter fun x => G.Adj x z)
  have hpDiag (i : B) : p i i = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    have hzColor : c z = i.1 := (Finset.mem_filter.mp hz).2.1
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha, haz⟩ := Finset.mem_filter.mp ha
    have haColor : c a = i.1 := (Finset.mem_filter.mp ha).2.1
    exact c.valid haz (haColor.trans hzColor.symm)
  intro T j r hj hA hr hm
  have hc := h1 B A p (Fintype.card V / 2) (Fintype.card V ^ 2) hpDiag
    (by simpa only [Nat.cast_pow] using hcut) T j r hj hA hr hm
  exact hc

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
