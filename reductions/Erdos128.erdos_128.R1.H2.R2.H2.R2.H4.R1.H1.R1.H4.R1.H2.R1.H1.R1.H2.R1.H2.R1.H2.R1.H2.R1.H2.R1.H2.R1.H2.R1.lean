import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the edges in either cycle union by the size of the rectangle of exclusive neighbors. -/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.CliqueFree 3 → ∀ a c,
    let N := G.neighborSet
    let L := (N a).toFinset ∪ (N c).toFinset
    (G.induce (↑L : Set V)).edgeSet.ncard ≤ (#L - (N a).ncard) * (#L - (N c).ncard)

def H2 : Prop :=
 ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V),
 let n:=Fintype.card V
 let N:=G.neighborSet
 let F:=fun v=>(N v).toFinset
 let d:=fun v=>(N v).ncard
 let J:=G.Adj
 let m:=∑ v, d v^2
 let e:=G.edgeSet.ncard
 let E:=fun S:Set V=>(G.induce S).edgeSet.ncard
 let R:=fun u v=>Set.univ\(N u∪N v)
 let Q (A B:Finset V) (h:ℤ):=
  let C:=univ\(A∪B)
  let t:ℤ:=(n/2:ℕ)-(#A:ℤ)
  let f (i j:ℕ):ℤ:=#(G.edgeFinset.filter fun x=>#(x.toFinset∩B)=i∧#(x.toFinset∩C)=j)
  let u:ℤ:=(#B).descFactorial (min #B 2)
  let v:ℤ:=(#C).descFactorial (min #C 2)
  let p (k:ℤ):=
   let j:=t-k
   let b:=k*max ((#B:ℤ)-1) 1
   let c:=j*max ((#C:ℤ)-1) 1
   (f 0 0*u+f 1 0*b+f 2 0*k*(k-1))*v+(f 0 1*u+f 1 1*b)*c+f 0 2*u*j*(j-1)
  let d:=p 1+p (-1)-2*p 0
  let k:=if 0<d then min h (max 0 ((d-(p 1-p 0)-1)/d)) else if p 0≤p h then 0 else h
  ((n^2/50+1:ℕ):ℤ)*(u*v)≤p k
 let D (A B:Finset V):=Q A B (min (#B:ℤ) ((n/2:ℕ)-(#A:ℤ)))
 G.CliqueFree 3→16≤n→¬ G.Colorable 4→
 934*n^2<10000*e→8*e≤n^2→
 2*m≤n*e→11240*m+931*n^3<14163*n*e→
 (∀ I, G.IsIndepSet I→8*I.ncard<3*n∧2*n*(n-I.ncard)^2<25*(n-2*I.ncard)*e)→
 (¬ ∃ φ:V→Fin 5, ∀ x y, J x y→φ x+1=φ y ∨ φ y+1=φ x)→
 (∀ x y, ¬ J x y→2*(N x∪N y).ncard<n)→
 (∃ a b c, a≠b∧a≠c∧b≠c∧¬ J a b∧¬ J a c∧¬ J b c∧n≤2*(N a∪N b∪N c).ncard)→
 10*n*e<6*m+n^3→
 3*n*m+8*e^2<2*n^2*e+6*(∑ v, d v^3)→
 (∀ v, 4*E (Set.univ\N v)<(n-1-d v)*(n-2*d v))→
 (∀ v, 16*d v<5*n)→(∃ v, 4*d v≤n)→
 (∀ x y, J x y→2*(d x+d y)≤n)→
 (∀ S,n≤2*S.ncard→2*S.ncard^2<25*E S)→
 (∀ x y, ¬ (G.induce (R x y)).Colorable 2)→
 (∃ u v, J u v∧d u≤d v∧41*n<250*d u∧4*e≤n*(d u+d v)∧
 (∀ x y, J x y→d x+d y≤d u+d v)∧625*(R u v).ncard<392*n∧
 1000*E (R u v)<47*n^2∧3*n^2<400*E (N u∪N v)∧250*E (N u∪N v)<11*n^2)→
 (∃ a b c z, a≠c∧b≠z∧J a b∧J b c∧J c z∧J z a∧
 n≤8*(N a∩N c).ncard∧
 let L:=F a∪F c
 let R:=F b∪F z
 let X:=({F a∩F c,F a,F c}:Finset _)
 E ↑L≤(#L-d a)*(#L-d c)∧E ↑R≤(#R-d b)*(#R-d z)∧
 (∀ A∈insert L (insert R X),Q A ∅ 0)∧
 (∀ A∈X, Q A (L\A) #(L\A)∧D A R)∧D L R∧D R L)→
 ∃ S:Set V, n≤2*S.ncard+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hCap hFinish V _ _ G
  classical
  dsimp only
  intro hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion hTriple
    hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge hCycle
  apply hFinish V G hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion
    hTriple hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge
  obtain ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, hTests⟩ := hCycle
  exact ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg,
    hCap V G hTF a c, hCap V G hTF b z, hTests⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
