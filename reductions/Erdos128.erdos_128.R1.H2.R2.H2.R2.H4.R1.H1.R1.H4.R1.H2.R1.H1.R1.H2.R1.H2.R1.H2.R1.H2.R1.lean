import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Evaluate the quota bound once per nonempty interval, at its integer minimum. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- The formula selects a feasible endpoint or the interior minimum. -/
def H1 : Prop :=
  ∀ (p : ℤ → ℤ) (l h : ℤ), (∃ a b c : ℤ, ∀ x, p x = a*x^2+b*x+c) →
    let d := p 1+p (-1)-2*p 0
    let j := if 0<d then min h (max l ((d-(p 1-p 0)-1)/d))
      else if p l≤p h then l else h
    l≤h → l≤j ∧ j≤h ∧ (j=l ∨ j=h ∨ (p j<p (j-1) ∧ p j≤p (j+1)))

/-- The graph argument with one explicit minimizing quota per feasible interval. -/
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
    let w:=fun (r:ℕ) (k:ℤ) (j:ℕ)=>match j with
    | 0=>(r.descFactorial (min r 2):ℤ)
    | 1=>k*max ((r:ℤ)-1) 1
    | _+2=>k*(k-1)
    let R:=fun u v=>Set.univ \ (N u∪N v)
    G.CliqueFree 3 → 16≤n → ¬ G.Colorable 4 →
    934*n^2<10000*e → 8*e≤n^2 →
    2*m≤n*e → 11240*m+931*n^3<14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard<3*n ∧ 2*n*(n-I.ncard)^2<25*(n-2*I.ncard)*e) →
    (¬ ∃ φ:V → Fin 5, ∀ x y, J x y → φ x+1=φ y ∨ φ y+1=φ x) →
    (∀ x y, ¬ J x y → 2*(N x∪N y).ncard<n) →
    (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ J a b ∧ ¬ J a c ∧ ¬ J b c ∧ n≤2*(N a∪N b∪N c).ncard) →
    10*n*e<6*m+n^3 →
    3*n*m+8*e^2<2*n^2*e+6*(∑ v, d v^3) →
    (∀ v, 4*E (Set.univ \ N v)<(n-1-d v)*(n-2*d v)) →
    (∀ v, 16*d v<5*n) → (∃ v, 4*d v≤n) →
    (∀ x y, J x y → 2*(d x+d y)≤n) →
    (∀ S, n≤2*S.ncard → 2*S.ncard^2<25*E S) →
    (∀ x y, ¬ (G.induce (R x y)).Colorable 2) →
    (∃ u v, J u v ∧ d u≤d v ∧ 41*n<250*d u ∧ 4*e≤n*(d u+d v) ∧
    (∀ x y, J x y → d x+d y≤d u+d v) ∧ 625*(R u v).ncard<392*n ∧
    1000*E (R u v)<47*n^2 ∧ 3*n^2<400*E (N u∪N v) ∧ 250*E (N u∪N v)<11*n^2) →
    (∃ a b c z, a ≠ c ∧ b ≠ z ∧ J a b ∧ J b c ∧ J c z ∧ J z a ∧
    n≤8*(N a∩N c).ncard ∧
    ∀ A ∈ ({F a∪F c, F b∪F z, F a∩F c, F a, F c}:Finset _),
    ∀ P∈({F a∪F c,F b∪F z,∅}:Finset _),
    let B:=P\A
    let C:=univ\(A∪B)
    let t:ℤ:=(n/2:ℕ)-(#A:ℤ)
    let l:=max 0 (t-#C)
    let h:=min (#B:ℤ) t
    let p:=fun (k:ℤ)=> ∑ f ∈ G.edgeFinset, w #B k #(f.toFinset∩B)*w #C (t-k) #(f.toFinset∩C)
    let d:=p 1+p (-1)-2*p 0
    let k:=if 0<d then min h (max l ((d-(p 1-p 0)-1)/d)) else if p l≤p h then l else h
    l≤h →
    ((n^2/50+1:ℕ):ℤ)*(w #B 0 0*w #C 0 0)≤p k) →
    ∃ S:Set V, n≤2*S.ncard+1 ∧ 50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hMin hFinish V _ _ G
  classical
  dsimp only
  intro hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion hTriple
    hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge hCycle
  apply hFinish V G hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion
    hTriple hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge
  obtain ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, hBound⟩ := hCycle
  refine ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, ?_⟩
  intro A hA P hP
  dsimp only
  intro hlh
  let B := P \ A
  let C := (univ : Finset V) \ (A ∪ B)
  let t : ℤ := (Fintype.card V / 2 : ℕ) - (#A : ℤ)
  let l := max 0 (t - #C)
  let h := min (#B : ℤ) t
  let w := fun (r : ℕ) (k : ℤ) (j : ℕ) => match j with
    | 0 => (r.descFactorial (min r 2) : ℤ)
    | 1 => k * max ((r : ℤ)-1) 1
    | _+2 => k*(k-1)
  let p := fun (k : ℤ) =>
    ∑ f ∈ G.edgeFinset, w #B k #(f.toFinset∩B) * w #C (t-k) #(f.toFinset∩C)
  let d := p 1+p (-1)-2*p 0
  let q := (d-(p 1-p 0)-1)/d
  let j := if 0<d then min h (max l q) else if p l≤p h then l else h
  change l ≤ h at hlh
  change ((Fintype.card V^2/50+1 : ℕ) : ℤ) * (w #B 0 0 * w #C 0 0) ≤ p j
  have hBC : Disjoint B C := by
    refine disjoint_left.mpr fun v hvB hvC => ?_
    exact (mem_sdiff.mp hvC).2 (mem_union_right A hvB)
  have hQuadratic : ∃ a b c : ℤ, ∀ k, p k = a*k^2+b*k+c :=
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.quota_quadratic G.edgeFinset B C hBC t
  have hSelected : l ≤ j ∧ j ≤ h ∧
      (j = l ∨ j = h ∨ (p j < p (j-1) ∧ p j ≤ p (j+1))) :=
    hMin p l h hQuadratic hlh
  exact hBound A hA P hP j hSelected.1 hSelected.2.1 hSelected.2.2

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
