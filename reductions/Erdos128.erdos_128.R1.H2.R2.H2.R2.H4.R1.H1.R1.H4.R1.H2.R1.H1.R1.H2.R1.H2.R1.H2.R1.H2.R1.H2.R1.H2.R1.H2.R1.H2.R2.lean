import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Eliminate empty edge classes from the four-cycle quota polynomials. -/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.CliqueFree 3 → ∀ a c,
    let F := fun v => (G.neighborSet v).toFinset
    let I := F a ∩ F c
    let L := F a ∪ F c
    let f (A B : Finset V) (i j : ℕ) :=
      #(G.edgeFinset.filter fun e =>
        #(e.toFinset ∩ B) = i ∧ #(e.toFinset ∩ (univ \ (A ∪ B))) = j)
    (∀ A ∈ ({I, F a, F c} : Finset _), ∀ B, f A B 0 0 = 0) ∧ f I (L \ I) 1 0 = 0

def H2 : Prop :=
 ∀ (V:Type) [Fintype V] [DecidableEq V] (G:SimpleGraph V),
 let n:=Fintype.card V
 let N:=G.neighborSet
 let F:=fun v=>(N v).toFinset
 let d v:=(N v).ncard
 let J:=G.Adj
 let m:=∑ v, d v^2
 let e:=G.edgeSet.ncard
 let E S:=(G.induce S).edgeSet.ncard
 let U u v:=N u∪N v
 let R u v:=Set.univ\U u v
 G.CliqueFree 3→16≤n→¬ G.Colorable 4→
 934*n^2<10000*e→8*e≤n^2→
 2*m≤n*e→11240*m+931*n^3<14163*n*e→
 (∀ I, G.IsIndepSet I→8*I.ncard<3*n∧2*n*(n-I.ncard)^2<25*(n-2*I.ncard)*e)→
 (¬ ∃ φ:V→Fin 5, ∀ x y, J x y→φ x+1=φ y ∨ φ y+1=φ x)→
 (∀ x y, ¬ J x y→2*(U x y).ncard<n)→
 (∃ a b c, a≠b∧a≠c∧b≠c∧¬ J a b∧¬ J a c∧¬ J b c∧n≤2*(U a b∪N c).ncard)→
 10*n*e<6*m+n^3→
 3*n*m+8*e^2<2*n^2*e+6*(∑ v, d v^3)→
 (∀ v,4*E (Set.univ\N v)<(n-1-d v)*(n-2*d v)∧16*d v<5*n)→(∃ v, 4*d v≤n)→
 (∀ S,n≤2*S.ncard→2*S.ncard^2<25*E S)→
 (∀ x y, ¬ (G.induce (R x y)).Colorable 2)→
 (∃ u v, J u v∧d u≤d v∧41*n<250*d u∧4*e≤n*(d u+d v)∧2*(d u+d v)≤n∧
 (∀ x y, J x y→d x+d y≤d u+d v)∧625*(R u v).ncard<392*n∧
 1000*E (R u v)<47*n^2∧3*n^2<400*E (U u v)∧250*E (U u v)<11*n^2)→
 (∃ a b c z, a≠c∧b≠z∧J a b∧J b c∧J c z∧J z a∧
 n≤8*(N a∩N c).ncard∧
 let L:=F a∪F c
 let R:=F b∪F z
 let I:=F a∩F c
 let X:Finset _:={I,F a,F c}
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
   ((if A∈X then 0 else f 0 0)*u+(if A=I∧B=L\I then 0 else f 1 0)*b+f 2 0*k*(k-1))*v+(f 0 1*u+f 1 1*b)*c+f 0 2*u*j*(j-1)
  let d:=p 1+p (-1)-2*p 0
  let k:=if 0<d then min h (max 0 ((d-(p 1-p 0)-1)/d)) else if p 0≤p h then 0 else h
  ((n^2/50+1:ℕ):ℤ)*(u*v)≤p k
 let D (A B:Finset V):=Q A B (min (#B:ℤ) ((n/2:ℕ)-(#A:ℤ)))
 E ↑L≤(#L-d a)*(#L-d c)∧E ↑R≤(#R-d b)*(#R-d z)∧
 (∀ A∈insert L (insert R X),Q A ∅ 0)∧
 (∀ A∈X, Q A (L\A) #(L\A)∧D A R)∧D L R∧D R L)→
 ∃ S:Set V, n≤2*S.ncard+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hZeros hFinish V _ _ G
  classical
  dsimp only
  intro hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion hTriple
    hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge hCycle
  apply hFinish V G hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion
    hTriple hWalk hCubic (fun v => ⟨hDelete v, hMaxDeg v⟩) hLowDeg hDensity hR ?_ ?_
  · obtain ⟨u, v, huv, huvOrder, hu, hSum, hMax, hRest⟩ := hMaxEdge
    exact ⟨u, v, huv, huvOrder, hu, hSum, hEdgeDeg u v huv, hMax, hRest⟩
  · obtain ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg,
      hLeftCap, hRightCap, hTests⟩ := hCycle
    refine ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, hLeftCap, hRightCap, ?_⟩
    let n := Fintype.card V
    let q := n ^ 2
    let F := fun v => (G.neighborSet v).toFinset
    let L := F a ∪ F c
    let R := F b ∪ F z
    let I := F a ∩ F c
    let X := ({I, F a, F c} : Finset (Finset V))
    let bucket (A B : Finset V) (i j : ℕ) : ℤ :=
      #(G.edgeFinset.filter fun x =>
        #(x.toFinset ∩ B) = i ∧ #(x.toFinset ∩ ((univ : Finset V) \ (A ∪ B))) = j)
    let check (A B : Finset V) (h x y : ℤ) :=
      let C := univ \ (A ∪ B)
      let t : ℤ := (n / 2 : ℕ) - (#A : ℤ)
      let f := bucket A B
      let w (r : ℕ) : ℤ := r.descFactorial (min r 2)
      let u := w #B
      let v := w #C
      let p (k : ℤ) :=
        let j := t - k
        let b := k * max ((#B : ℤ) - 1) 1
        let c := j * max ((#C : ℤ) - 1) 1
        (x * u + y * b + f 2 0 * k * (k - 1)) * v +
          (f 0 1 * u + f 1 1 * b) * c + f 0 2 * u * j * (j - 1)
      let d := p 1 + p (-1) - 2 * p 0
      let k := if 0 < d then min h (max 0 ((d - (p 1 - p 0) - 1) / d))
        else if p 0 ≤ p h then 0 else h
      (↑(q / 50 + 1) : ℤ) * (u * v) ≤ p k
    let oldTest (A B : Finset V) (h : ℤ) := check A B h (bucket A B 0 0) (bucket A B 1 0)
    let test (A B : Finset V) (h : ℤ) := check A B h
      (if A ∈ X then 0 else bucket A B 0 0)
      (if A = I ∧ B = L \ I then 0 else bucket A B 1 0)
    let upper (A B : Finset V) : ℤ := min (#B : ℤ) ((n / 2 : ℕ) - (#A : ℤ))
    have hInside := (hZeros V G hTF a c).1
    have hCross := (hZeros V G hTF a c).2
    have hTestsAgree (A B : Finset V) (h : ℤ) : test A B h = oldTest A B h := by
      apply congrArg₂ (check A B h)
      · split
        · rename_i hA
          have hz := hInside A hA B
          simpa [bucket] using congrArg (fun t : ℕ => (t : ℤ)) hz.symm
        · rfl
      · split
        · rename_i hAB
          obtain ⟨rfl, rfl⟩ := hAB
          simpa [bucket, L, I, F] using congrArg (fun t : ℕ => (t : ℤ)) hCross.symm
        · rfl
    change (∀ A ∈ insert L (insert R X), oldTest A ∅ 0) ∧
      (∀ A ∈ X, oldTest A (L \ A) #(L \ A) ∧ oldTest A R (upper A R)) ∧
        oldTest L R (upper L R) ∧ oldTest R L (upper R L) at hTests
    change (∀ A ∈ insert L (insert R X), test A ∅ 0) ∧
      (∀ A ∈ X, test A (L \ A) #(L \ A) ∧ test A R (upper A R)) ∧
        test L R (upper L R) ∧ test R L (upper R L)
    simpa only [hTestsAgree] using hTests

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
