import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Remove duplicate cycle quota tests and start every quota interval at zero. -/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A P : Finset V),
    let n := Fintype.card V
    let B := P \ A
    let C := univ \ (A ∪ B)
    let t : ℤ := (n / 2 : ℕ) - (#A : ℤ);
    (#A ≤ n / 2) → (#P ≤ n / 2) →
    max 0 (t - #C) = 0 ∧ 0 ≤ min (#B : ℤ) t ∧
    (A ⊆ P → min (#B : ℤ) t = #B)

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
 (∀ S, n≤2*S.ncard→2*S.ncard^2<25*E S)→
 (∀ x y, ¬ (G.induce (R x y)).Colorable 2)→
 (∃ u v, J u v∧d u≤d v∧41*n<250*d u∧4*e≤n*(d u+d v) ∧
 (∀ x y, J x y→d x+d y≤d u+d v)∧625*(R u v).ncard<392*n ∧
 1000*E (R u v)<47*n^2∧3*n^2<400*E (N u∪N v)∧250*E (N u∪N v)<11*n^2)→
 (∃ a b c z, a≠c∧b≠z∧J a b∧J b c∧J c z∧J z a ∧
 n≤8*(N a∩N c).ncard ∧
 let L:=F a∪F c
 let R:=F b∪F z
 let X:=({F a∩F c,F a,F c}:Finset _)
 (∀ A∈insert L (insert R X), Q A ∅ 0) ∧
 (∀ A∈X, Q A (L\A) #(L\A)∧D A R)∧D L R∧D R L)→
 ∃ S:Set V, n≤2*S.ncard+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hLimits hFinish V _ _ G
  classical
  dsimp only
  intro hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion hTriple
    hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge hCycle
  apply hFinish V G hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion
    hTriple hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge
  obtain ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, hBound⟩ := hCycle
  refine ⟨a, b, c, z, hac, hbz, hab, hbc, hcz, hza, hCodeg, ?_⟩
  let F := fun v => (G.neighborSet v).toFinset
  let L := F a ∪ F c
  let R := F b ∪ F z
  let X : Finset (Finset V) := {F a ∩ F c, F a, F c}
  let n := Fintype.card V
  let quota := fun (A B : Finset V) (l h : ℤ) =>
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
    let k := if 0 < d then min h (max l ((d - (p 1 - p 0) - 1) / d))
      else if p l ≤ p h then l else h
    ((n^2/50+1:ℕ):ℤ)*(u*v)≤p k
  let Q (A B : Finset V) (h : ℤ) := quota A B 0 h
  let D (A B : Finset V) := Q A B (min (#B : ℤ) ((n / 2 : ℕ) - (#A : ℤ)))
  change (∀ A ∈ insert L (insert R X), Q A ∅ 0) ∧
    (∀ A ∈ X, Q A (L \ A) #(L \ A) ∧ D A R) ∧ D L R ∧ D R L
  have hCommon {x y w : V} (hx : G.Adj x w) (hy : G.Adj y w) : ¬ G.Adj x y := by
    intro hxy
    exact (G.isIndepSet_neighborSet_of_triangleFree hTF w) hx.symm hy.symm hxy.ne hxy
  -- Each opposite pair has a common neighbor. Its union has size at most half.
  have hLeft : #L ≤ n / 2 := by
    have h := hUnion a c (hCommon hab hbc.symm)
    have hcard : #L = (G.neighborSet a ∪ G.neighborSet c).ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_union]
    omega
  have hRight : #R ≤ n / 2 := by
    have h := hUnion b z (hCommon hab.symm hza)
    have hcard : #R = (G.neighborSet b ∪ G.neighborSet z).ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_union]
    omega
  -- Each pair across the two sides is adjacent, hence has no common neighbor.
  have hLR : Disjoint L R := by
    refine disjoint_left.mpr fun x hx hy => ?_
    simp only [L, R, F, mem_union, Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hCommon hx hy hab
    · exact hCommon hx hy hza.symm
    · exact hCommon hx hy hbc.symm
    · exact hCommon hx hy hcz
  have hSub {A : Finset V} (hA : A ∈ X) : A ⊆ L := by
    simp only [X, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact inter_subset_left.trans subset_union_left
    · exact subset_union_left
    · exact subset_union_right
  have hTest (A P : Finset V) (hA : A ∈ insert L (insert R X))
      (hP : P ∈ ({L, R, ∅} : Finset (Finset V))) (hAs : #A ≤ n / 2)
      (hPs : #P ≤ n / 2) :
      D A (P \ A) := by
    have hb := hBound A hA P hP
    let B := P \ A
    let C := (univ : Finset V) \ (A ∪ B)
    let t : ℤ := (n / 2 : ℕ) - (#A : ℤ)
    let l := max 0 (t - #C)
    let h := min (#B : ℤ) t
    obtain ⟨hl, hh, _⟩ := hLimits V A P hAs hPs
    change l = 0 at hl
    change 0 ≤ h at hh
    have hq : l ≤ h := by rw [hl]; exact hh
    specialize hb hq
    change quota A B l h at hb
    rw [hl] at hb
    exact hb
  have hNested (A : Finset V) (hA : A ∈ insert L (insert R X)) (hAL : A ⊆ L) :
      Q A (L \ A) #(L \ A) := by
    have hAs := (card_le_card hAL).trans hLeft
    have h := hTest A L hA (by simp) hAs hLeft
    have hh := (hLimits V A L hAs hLeft).2.2 hAL
    change Q A (L \ A) (min (#(L \ A) : ℤ) ((n / 2 : ℕ) - (#A : ℤ))) at h
    rw [hh] at h
    exact h
  have hCross (A P : Finset V) (hA : A ∈ insert L (insert R X))
      (hP : P ∈ ({L, R, ∅} : Finset (Finset V))) (hAs : #A ≤ n / 2)
      (hPs : #P ≤ n / 2) (hAP : Disjoint A P) : D A P := by
    simpa only [sdiff_eq_left.mpr hAP.symm] using hTest A P hA hP hAs hPs
  -- For a split with an empty first pool, both quota endpoints equal zero.
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA
    have hAs : #A ≤ n / 2 := by
      rcases mem_insert.mp hA with rfl | hA
      · exact hLeft
      rcases mem_insert.mp hA with rfl | hA
      · exact hRight
      exact (card_le_card (hSub hA)).trans hLeft
    have h := hTest A ∅ hA (by simp) hAs (by simp)
    have ht : 0 ≤ (n / 2 : ℕ) - (#A : ℤ) := by omega
    simpa only [empty_sdiff, D, card_empty, Nat.cast_zero, min_eq_left ht] using h
  · intro A hA
    have hAL := hSub hA
    have hAm : A ∈ insert L (insert R X) := mem_insert_of_mem (mem_insert_of_mem hA)
    exact ⟨hNested A hAm hAL, hCross A R hAm (by simp)
      ((card_le_card hAL).trans hLeft) hRight (hLR.mono_left hAL)⟩
  · exact hCross L R (by simp) (by simp) hLeft hRight hLR
  · exact hCross R L (by simp) (by simp) hRight hLeft hLR.symm

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
