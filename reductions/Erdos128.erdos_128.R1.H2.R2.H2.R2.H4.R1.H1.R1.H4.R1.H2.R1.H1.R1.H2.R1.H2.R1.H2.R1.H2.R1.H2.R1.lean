import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Express the quota tests using six edge counts for the two pools. -/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (edges : Finset (Sym2 V)) (B C : Finset V),
    Disjoint B C → ∀ t k : ℤ,
    let w (r : ℕ) (k : ℤ) : ℕ → ℤ
      | 0 => r.descFactorial (min r 2)
      | 1 => k * max ((r : ℤ) - 1) 1
      | _+2 => k*(k-1)
    let e (i j : ℕ) : ℤ := #(edges.filter fun f =>
      #(f.toFinset ∩ B) = i ∧ #(f.toFinset ∩ C) = j)
    let u := w #B 0 0
    let v := w #C 0 0
    let b := k * max ((#B : ℤ) - 1) 1
    let c := (t-k) * max ((#C : ℤ) - 1) 1
    (∑ f ∈ edges, w #B k #(f.toFinset ∩ B) * w #C (t-k) #(f.toFinset ∩ C)) =
      (e 0 0*u+e 1 0*b+e 2 0*k*(k-1))*v+(e 0 1*u+e 1 1*b)*c+e 0 2*u*(t-k)*(t-k-1)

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
  let R:=fun u v=>Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 16≤n → ¬ G.Colorable 4 →
  934*n^2<10000*e → 8*e≤n^2 →
  2*m≤n*e → 11240*m+931*n^3<14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard<3*n ∧ 2*n*(n-I.ncard)^2<25*(n-2*I.ncard)*e) →
  (¬ ∃ φ:V → Fin 5, ∀ x y, J x y → φ x+1=φ y ∨ φ y+1=φ x) →
  (∀ x y, ¬ J x y → 2*(N x∪N y).ncard<n) →
  (∃ a b c, a≠b ∧ a≠c ∧ b≠c ∧ ¬ J a b ∧ ¬ J a c ∧ ¬ J b c ∧ n≤2*(N a∪N b∪N c).ncard) →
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
  (∃ a b c z, a≠c ∧ b≠z ∧ J a b ∧ J b c ∧ J c z ∧ J z a ∧
  n≤8*(N a∩N c).ncard ∧
  ∀ A ∈ ({F a∪F c,F b∪F z,F a∩F c,F a,F c}:Finset _),
  ∀ P∈({F a∪F c,F b∪F z,∅}:Finset _),
  let B:=P\A
  let C:=univ\(A∪B)
  let t:ℤ:=(n/2:ℕ)-(#A:ℤ)
  let l:=max 0 (t-#C)
  let h:=min (#B:ℤ) t
  let f (i j:ℕ):ℤ:=#(G.edgeFinset.filter fun x=>#(x.toFinset∩B)=i∧#(x.toFinset∩C)=j)
  let u:ℤ:=(#B).descFactorial (min #B 2)
  let v:ℤ:=(#C).descFactorial (min #C 2)
  let p (k:ℤ):=
    let j:=t-k
    let b:=k*max ((#B:ℤ)-1) 1
    let c:=j*max ((#C:ℤ)-1) 1
    (f 0 0*u+f 1 0*b+f 2 0*k*(k-1))*v+(f 0 1*u+f 1 1*b)*c+f 0 2*u*j*(j-1)
  let d:=p 1+p (-1)-2*p 0
  let k:=if 0<d then min h (max l ((d-(p 1-p 0)-1)/d)) else if p l ≤ p h then l else h
  l≤h → ((n^2/50+1:ℕ):ℤ)*(u*v)≤p k) →
  ∃ S:Set V, n≤2*S.ncard+1 ∧ 50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hCount hFinish V _ _ G
  classical
  dsimp only
  intro hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion hTriple
    hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge hCycle
  apply hFinish V G hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion
    hTriple hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge
  obtain ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, hBound⟩ := hCycle
  refine ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, ?_⟩
  intro A hA P hP
  let B := P \ A
  let C := (univ : Finset V) \ (A ∪ B)
  let t : ℤ := (Fintype.card V / 2 : ℕ) - (#A : ℤ)
  let l := max 0 (t - #C)
  let h := min (#B : ℤ) t
  let w (r : ℕ) (k : ℤ) : ℕ → ℤ
    | 0 => r.descFactorial (min r 2)
    | 1 => k * max ((r : ℤ) - 1) 1
    | _+2 => k*(k-1)
  let p (k : ℤ) :=
    ∑ f ∈ G.edgeFinset, w #B k #(f.toFinset ∩ B) * w #C (t-k) #(f.toFinset ∩ C)
  let f (i j : ℕ) : ℤ := #(G.edgeFinset.filter fun x => #(x.toFinset ∩ B) = i ∧ #(x.toFinset ∩ C) = j)
  let u := w #B 0 0
  let v := w #C 0 0
  let q (k : ℤ) :=
    let j := t-k
    let b := k * max ((#B : ℤ) - 1) 1
    let c := j * max ((#C : ℤ) - 1) 1
    (f 0 0*u+f 1 0*b+f 2 0*k*(k-1))*v+(f 0 1*u+f 1 1*b)*c+f 0 2*u*j*(j-1)
  let best (s : ℤ → ℤ) :=
    let d := s 1+s (-1)-2*s 0
    if 0<d then min h (max l ((d-(s 1-s 0)-1)/d)) else if s l ≤ s h then l else h
  let T : ℤ := (Fintype.card V ^ 2 / 50 + 1 : ℕ)
  have hBC : Disjoint B C := by
    refine disjoint_left.mpr fun v hvB hvC => ?_
    exact (mem_sdiff.mp hvC).2 (mem_union_right A hvB)
  have hpq : p = q := funext (hCount V G.edgeFinset B C hBC t)
  change l ≤ h → T * (u*v) ≤ q (best q)
  have hb := hBound A hA P hP
  change l ≤ h → T * (u*v) ≤ p (best p) at hb
  rw [← hpq]
  exact hb

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
