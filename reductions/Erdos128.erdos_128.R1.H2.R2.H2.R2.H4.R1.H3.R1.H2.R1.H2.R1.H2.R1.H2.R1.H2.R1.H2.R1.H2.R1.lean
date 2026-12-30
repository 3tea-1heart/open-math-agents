import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bound each degree-weighted incidence sum by its block edge count.
The degree bounds on the complementary incidences give a second upper bound.
-/

open scoped BigOperators Finset
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (A : Finset V) (d m : V → ℕ) (b L U : ℕ),
    (∀ x ∈ A, L ≤ d x ∧ d x ≤ U ∧ m x ≤ b) →
    (∑ x ∈ A, d x * m x) ≤
      min (U * (∑ x ∈ A, m x)) (b * (∑ x ∈ A, d x) - L * (#A * b - ∑ x ∈ A, m x))

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (c:G.Coloring (Fin 3)) (u v:V),
    let n:=Fintype.card V;let e:=G.edgeSet.ncard
    let N:=G.neighborSet;let d:=fun x => (N x).ncard
    let E:=fun S:Set V => (G.induce S).edgeSet.ncard
    let C:=fun i => ({x | c x=i}:Set V).ncard
    let k:=n/2+1
    let S:=fun (i:Fin 3×Fin 3) =>
      univ.filter fun x => c x=i.1∧(if G.Adj u x then 0 else if G.Adj v x then 1 else 2)=i.2
    let m:=fun i z => #((S i).filter fun x => G.Adj x z)
    let p:=fun i j => ∑ z∈S j,m i z
    let t:=fun T:Finset V => ∑ x∈T,d x
    let L:=23*n/200+1
    let U:=fun (i:Fin 3×Fin 3) =>
      if i.2=0 then d v else if i.2=1 then d u else min ((2*n-1)/5) (d u+d v-L)
    G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2 →
    C 2≤C 1→C 1≤C 0→n<5*C 2→3*n<10*C 1 →
    (∀ I:Set V,G.IsIndepSet I→5*I.ncard<2*n) →
    (¬ ∃ f:V→Fin 5,∀ x y,G.Adj x y→f x + 1=f y ∨ f y + 1=f x) →
    (∀ x y,¬ G.Adj x y→2*(N x∪N y).ncard<n) →
    (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n) →
    (∀ x y,G.Adj x y→n≤2*(d x+d y)) →
    n*e≤2*(∑ x,d x^2) →
    10*n*e<6*(∑ x,d x^2) + n^3 →
    3*n*(∑ x,d x^2) + 8*e^2<2*n^2*e + 6*(∑ x,d x^3) →
    11240*(∑ x,d x^2) + 931*n^3<14163*n*e →
    (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
    G.Adj u v→c u=0→c v=2→500*(d u+d v)<361*n →
    (∀ x y,G.Adj x y→d x+d y≤d u+d v) →
    1000*E (Set.univ \ (N u∪N v))<43*n^2 →
    (∃ a b z,¬ G.Adj a b∧¬ G.Adj a z∧¬ G.Adj b z ∧
      n≤2*(N a∪N b∪N z).ncard) →
    (16≤n→∃ a b c d,a ≠ c∧b ≠ d∧G.Adj a b∧G.Adj b c∧G.Adj c d∧G.Adj d a) →
    (∀ i j,
      let a:=#(S i);let b:=#(S j);let p₀:=p j i;let q:=#(S i∩S j)+p₀;
      let W:=fun i j => min (U i*p j i) (#(S j)*t (S i)-L*(#(S i)*#(S j)-p j i))
      a*b*k+n*q+b*t (S i)+a*t (S j)≤n*(a*b)+q*k+t (S i∩S j)+W i j+W j i+
        (∑ l,min (#(S l)*(a*b-p₀)) (min (b*p i l) (a*p j l)))) →
    (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→(↑(n/2):ℚ)≤∑ x,w x →
      (n:ℚ)^2<25*(∑ x,∑ y,if G.Adj x y then w x*w y else 0))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ c u v
  dsimp only
  intro htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hcomp huv hu hv huvSum hmax hR htriple hC4 hbound hcut
  let n := Fintype.card V
  let d (x : V) := (G.neighborSet x).ncard
  let L := 23*n/200+1
  let U (i : Fin 3 × Fin 3) :=
    if i.2=0 then d v else if i.2=1 then d u else min ((2*n-1)/5) (d u+d v-L)
  let S (i : Fin 3 × Fin 3) : Finset V :=
    univ.filter fun x => c x=i.1 ∧ (if G.Adj u x then 0 else if G.Adj v x then 1 else 2) = i.2
  let m (i : Fin 3 × Fin 3) (x : V) := #((S i).filter fun z => G.Adj z x)
  let p (i j : Fin 3 × Fin 3) := ∑ x ∈ S j, m i x
  let t (A : Finset V) := ∑ x ∈ A, d x
  have hlo (x : V) : L ≤ d x := by
    have hx := hdeg x
    dsimp only [L, n, d]
    omega
  have hglobal (x : V) : d x ≤ d u + d v - L := by
    have hpos : 0 < (G.neighborSet x).ncard := by
      have := hlo x
      dsimp only [L, d] at this
      omega
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
    have hedge : G.Adj x y := hy
    have hs : d x + d y ≤ d u+d v := hmax x y hedge
    have hlow := hlo y
    omega
  have hupper (i : Fin 3 × Fin 3) (x : V) (hx : x ∈ S i) : d x ≤ U i := by
    have hlabel := (mem_filter.mp hx).2.2
    dsimp only [U]
    by_cases hu₀ : G.Adj u x
    · have hi : i.2=0 := by simpa [hu₀] using hlabel.symm
      simp only [hi, if_pos]
      have hs : d u + d x ≤ d u + d v := hmax u x hu₀
      omega
    · by_cases hv₀ : G.Adj v x
      · have hi : i.2=1 := by simpa [hu₀, hv₀] using hlabel.symm
        have hs : d v + d x ≤ d u + d v := hmax v x hv₀
        rw [hi, if_neg (by decide : (1 : Fin 3) ≠ 0), if_pos rfl]
        omega
      · have hi : i.2=2 := by simpa [hu₀, hv₀] using hlabel.symm
        rw [hi, if_neg (by decide : (2 : Fin 3) ≠ 0), if_neg (by decide : (2 : Fin 3) ≠ 1)]
        apply le_min _ (hglobal x)
        have hind := hα (G.neighborSet x) (G.isIndepSet_neighborSet_of_triangleFree htf x)
        change 5 * d x < 2 * n at hind
        omega
  have hweighted (i j : Fin 3 × Fin 3) :
      (∑ x ∈ S i, d x*m j x) ≤
        min (U i*p j i) (#(S j)*t (S i)-L*(#(S i)*#(S j)-p j i)) :=
    h1 V (S i) d (m j) #(S j) L (U i)
      (fun x hx => ⟨hlo x, hupper i x hx, Finset.card_filter_le _ _⟩)
  apply h2 V G c u v htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hcomp huv hu hv huvSum hmax hR htriple hC4 _ hcut
  intro i j
  have hp := hbound i j
  have hi := hweighted i j
  have hj := hweighted j i
  dsimp only at hp ⊢
  dsimp only [U, L, n, p, t, d, m, S] at hi hj
  omega

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
