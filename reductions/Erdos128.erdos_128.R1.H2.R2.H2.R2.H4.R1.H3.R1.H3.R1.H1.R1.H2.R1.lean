import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Project the bipartite remainder case onto the sizes and edge counts of four color classes. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 4)),
    let s i := (c.colorClass i).ncard
    let F i := univ.filter fun x : V => c x = i
    let p i j := ∑ x ∈ F i, ∑ y ∈ F j, if G.Adj x y then (1 : ℕ) else 0
    let R := c.colorClass 2 ∪ c.colorClass 3
    (∑ i, s i) = Fintype.card V ∧
    (∀ i j, p i j = p j i ∧ p i j ≤ s i*s j) ∧
    (∀ i, p i i = 0 ∧ (∑ j, p i j) = ∑ x ∈ F i, (G.neighborSet x).ncard) ∧
    (∀ I : Finset (Fin 4), (∑ i ∈ I, ∑ j ∈ I, p i j) =
      2*(G.induce {x | c x ∈ I}).edgeSet.ncard) ∧
    (∀ i, p i 2+p i 3 = ∑ x ∈ F i, (G.neighborSet x ∩ R).ncard) ∧
    (∀ f : V → ℕ, (∑ x, f x) = ∑ i, ∑ x ∈ F i, f x) ∧
    (∀ w : Fin 4 → ℚ, (∑ x, w (c x)) = ∑ i, (s i : ℚ)*w i ∧
      (∑ x, ∑ y, if G.Adj x y then w (c x)*w (c y) else 0) =
        ∑ i, ∑ j, (p i j : ℚ)*w i*w j)

def H2 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](u v:V)(c:G.Coloring (Fin 4)),
 let n:=Fintype.card V
 let e:=G.edgeSet.ncard
 let A:=G.Adj
 let N:=G.neighborSet
 let d x:=(N x).ncard
 let E S:=(G.induce S).edgeSet.ncard
 let R:=Set.univ\(N u∪N v)
 let B:=c.colorClass
 let s i:=(B i).ncard
 let F i:=univ.filter fun x:V=>c x=i
 let p i j:=∑ x∈F i,∑ y∈F j,if A x y then (1:ℕ) else 0
 let q i:=∑ j,p i j
 let z:=p 2 3
 let D:=∑ x,d x^2
 let T:=∑ x,d x^3
 let r:=s 2+s 3
 let K (i:Fin 4):=if i=0 then s 1 else if i=1 then s 0 else r-1
 G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2→n*e≤2*D→11240*D+931*n^3<14163*n*e→
 (∀ I,G.IsIndepSet I→5*I.ncard<2*n)→¬G.Colorable 3→
 (¬∃ f:V→Fin 5,∀ x y,A x y→f x+1=f y∨f y+1=f x)→
 (∀ x y,¬A x y→2*(N x∪N y).ncard<n)→10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*n^2*e+6*T→(∀ x,4*E (Set.univ\N x)<(n-1-d x)*(n-2*d x))→
 (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→
 (∀ x y,A x y→n≤2*(d x+d y)∧500*(d x+d y)<361*n)→
 A u v→(∀ x y,A x y→d x+d y≤d u+d v)→1000*z<43*n^2→
 (∃ a b c,¬A a b∧¬A a c∧¬A b c∧n≤2*(N a∪N b∪N c).ncard)→
 (16≤n→∃ a b c d,a≠c∧b≠d∧A a b∧A b c∧A c d∧A d a)→
 (∀ x∈R,d x+(N x∩R).ncard<R.ncard)→
 (∀ x y,¬A x y→let U:=N x∪N y;2*(n-U.ncard)^2<25*E (Set.univ\U))→
 B 0=N u→B 1=N v→B 2∪B 3=R→(∀ S,n≤2*S.ncard+1→n^2<50*E S)→
 (∑ i,s i)=n→(∀ i j,p i j=p j i∧p i j≤ s i*s j)→(∀ i,p i i=0)→(∑ i,q i)=2*e→
 (∀ i,(23*n/200+1)*s i≤q i∧q i≤ s i*K i)→D≤(∑ i,K i*q i)→T≤(∑ i,K i^2*q i)→
 (∀ i:Fin 4,2 ≤ i→q i+p i 2+p i 3≤ s i*(r-1))→
 (∀ i j,i<2→2≤j→p i j+z≤ s j*((n-1)/2-s (1-i)))→
 4*(p 1 2+p 1 3+z)<(n-1-s 0)*(n-2*s 0)→4*(p 0 2+p 0 3+z)<(n-1-s 1)*(n-2*s 1)→
 2*(n-s 0)^2<25*(p 1 2+p 1 3+z)→2*(n-s 1)^2<25*(p 0 2+p 0 3+z)→
 (∀ i j,i<2→2≤j→n≤2*(s i+s j)+1→n^2+50*z<50*(s j*((n-1)/2-s (1-i))))→
 (∀ w:Fin 4→ℚ,(∀ j,0≤w j∧w j≤1)→((n/2:ℕ):ℚ)≤∑ i,(s i:ℚ)*w i→
 (n:ℚ)^2<25*∑ i,∑ j,(p i j:ℚ)*w i*w j)→False

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro project finish V _ _ G _ u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair hquad hcub hcomp hmin hlow
    hheavy huv hmax hcap htri hcycle hrem hgap hB0 hB1 hB23 hhalf hbound hstrict hfloor hcut
  let n := Fintype.card V
  let N := G.neighborSet
  let E := fun S => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let B := c.colorClass
  let s (i : Fin 4) := (B i).ncard
  let F (i : Fin 4) := univ.filter fun x : V => c x = i
  let p (i j : Fin 4) := ∑ x ∈ F i, ∑ y ∈ F j, if G.Adj x y then (1 : ℕ) else 0
  obtain ⟨hs, hp, hrow, hE, hR, hfib, hw⟩ := project V G c
  change (∑ i, s i) = n at hs
  change ∀ i j, p i j = p j i ∧ p i j ≤ s i*s j at hp
  change ∀ i, p i i = 0 ∧ (∑ j, p i j) = ∑ x ∈ F i, (N x).ncard at hrow
  change ∀ I : Finset (Fin 4), (∑ i ∈ I, ∑ j ∈ I, p i j) = 2*E {x | c x ∈ I} at hE
  change ∀ i, p i 2+p i 3 = ∑ x ∈ F i, (N x ∩ (B 2 ∪ B 3)).ncard at hR
  rw [hB23] at hR
  change B 0 = N u at hB0
  change B 1 = N v at hB1
  change B 2 ∪ B 3 = R at hB23
  have hf (i : Fin 4) : #(F i) = s i := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [F, B, SimpleGraph.Coloring.colorClass]
  have mem {x : V} {i : Fin 4} (hx : x ∈ F i) : x ∈ B i :=
    (mem_filter.mp hx).2
  have hdiag (i : Fin 4) := (hrow i).1
  have flip (i j : Fin 4) := (hp i j).1
  have hpairE (i j : Fin 4) (hij : i ≠ j) : E (B i ∪ B j) = p i j := by
    have h := hE {i,j}
    have hset : {x | c x ∈ ({i,j} : Finset (Fin 4))} = B i ∪ B j := by
      ext x
      simp [B, SimpleGraph.Coloring.colorClass]
    rw [hset] at h
    simp [hij, hdiag, flip j i] at h
    omega
  have hrest : E R = p 2 3 := by
    rw [← hB23]
    exact hpairE 2 3 (by decide)
  have htotal : (∑ i, ∑ j, p i j) = 2*G.edgeSet.ncard := by
    have h := hE univ
    simp only [mem_univ, Set.ofPred_true] at h
    have he : E Set.univ = G.edgeSet.ncard := by
      change (G.induce Set.univ).edgeSet.ncard = G.edgeSet.ncard
      rw [← (G.induce Set.univ).coe_edgeFinset, ← G.coe_edgeFinset, Set.ncard_coe_finset,
        Set.ncard_coe_finset]
      exact (G.induceUnivIso).card_edgeFinset_eq
    rwa [he] at h
  have hcompl0 : E (Set.univ \ N u) = p 1 2+p 1 3+p 2 3 := by
    have h := hE ({1,2,3} : Finset (Fin 4))
    have hset : {x | c x ∈ ({1,2,3} : Finset (Fin 4))} = Set.univ \ N u := by
      rw [← hB0]
      ext x
      simp only [Set.mem_ofPred_eq, mem_insert, mem_singleton, Set.mem_sdiff, Set.mem_univ,
        true_and, B, SimpleGraph.Coloring.colorClass, Set.mem_ofPred_eq]
      generalize c x = k
      fin_cases k <;> decide
    rw [hset] at h
    simp only [sum_insert (by decide : (1 : Fin 4) ∉ ({2,3} : Finset (Fin 4))),
      sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      sum_singleton, hdiag, flip 2 1, flip 3 1, flip 3 2] at h
    omega
  have hcompl1 : E (Set.univ \ N v) = p 0 2+p 0 3+p 2 3 := by
    have h := hE ({0,2,3} : Finset (Fin 4))
    have hset : {x | c x ∈ ({0,2,3} : Finset (Fin 4))} = Set.univ \ N v := by
      rw [← hB1]
      ext x
      simp only [Set.mem_ofPred_eq, mem_insert, mem_singleton, Set.mem_sdiff, Set.mem_univ,
        true_and, B, SimpleGraph.Coloring.colorClass, Set.mem_ofPred_eq]
      generalize c x = k
      fin_cases k <;> decide
    rw [hset] at h
    simp only [sum_insert (by decide : (0 : Fin 4) ∉ ({2,3} : Finset (Fin 4))),
      sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      sum_singleton, hdiag, flip 2 0, flip 3 0, flip 3 2] at h
    omega
  have hlower (i : Fin 4) : (23*n/200+1)*s i ≤ ∑ j, p i j := by
    rw [(hrow i).2, ← hf i, Nat.mul_comm (23*n/200+1) #(F i),
      ← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x _
    have hx := hmin x
    change 23*n < 200*(N x).ncard at hx
    omega
  have hroot (i : Fin 4) (a b : V) (ha : B i = N a)
      (hab : (N a).ncard+(N b).ncard = (N u).ncard+(N v).ncard)
      (x : V) (hx : x ∈ F i) : (N x).ncard ≤ (N b).ncard := by
    have hax : x ∈ N a := ha ▸ mem hx
    have hm := hmax a x hax
    change (N a).ncard+(N x).ncard ≤ (N u).ncard+(N v).ncard at hm
    omega
  have hRcard : R.ncard = s 2+s 3 := by
    rw [← hB23, Set.ncard_union_eq]
    exact Set.disjoint_left.mpr fun x hx hy => (by decide : (2 : Fin 4) ≠ 3) (hx.symm.trans hy)
  have hrempoint (i : Fin 4) (hi : 2 ≤ i) (x : V) (hx : x ∈ F i) :
      (N x).ncard + (N x ∩ R).ncard ≤ R.ncard - 1 := by
    have hi' : i = 2 ∨ i = 3 := by
      change 2 ≤ i.val at hi
      have hi4 := i.isLt
      rcases (show i.val = 2 ∨ i.val = 3 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hxR : x ∈ R := by
      rw [← hB23]
      rcases hi' with rfl | rfl
      · exact Or.inl (mem hx)
      · exact Or.inr (mem hx)
    have h := hrem x hxR
    change (N x).ncard + (N x ∩ R).ncard < R.ncard at h
    omega
  have hremrow (i : Fin 4) (hi : 2 ≤ i) :
      (∑ j, p i j)+p i 2+p i 3 ≤ s i*(s 2+s 3-1) := by
    rw [add_assoc, (hrow i).2, hR, ← sum_add_distrib, ← hRcard, ← hf i,
      ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (hrempoint i hi)
  let K (i : Fin 4) := if i = 0 then s 1 else if i = 1 then s 0 else s 2+s 3-1
  have hK (i : Fin 4) (x : V) (hx : x ∈ F i) : (N x).ncard ≤ K i := by
    by_cases h0 : i = 0
    · subst i
      simpa only [K, if_pos rfl] using (show (N x).ncard ≤ s 1 from by
        change _ ≤ (B 1).ncard
        rw [hB1]
        exact hroot 0 u v hB0 rfl x hx)
    by_cases h1 : i = 1
    · subst i
      simpa only [K, if_neg h0, if_pos rfl, if_true] using (show (N x).ncard ≤ s 0 from by
        change _ ≤ (B 0).ncard
        rw [hB0]
        exact hroot 1 v u hB1 (Nat.add_comm _ _) x hx)
    have hi : 2 ≤ i := by
      change 2 ≤ i.val
      have hn0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
      have hn1 : i.val ≠ 1 := fun h => h1 (Fin.ext h)
      omega
    have h := hrempoint i hi x hx
    rw [hRcard] at h
    simpa only [K, if_neg h0, if_neg h1] using (Nat.le_add_right _ _).trans h
  have hupper (i : Fin 4) : (∑ j, p i j) ≤ s i*K i := by
    rw [(hrow i).2, ← hf i, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (hK i)
  have hpowers (k : ℕ) :
      (∑ x,(N x).ncard^(k+1)) ≤ ∑ i, K i^k*(∑ j,p i j) := by
    rw [hfib (fun x => (N x).ncard^(k+1))]
    refine sum_le_sum fun i _ => ?_
    rw [(hrow i).2, mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hK i x hx) k)
  have hb (i j : Fin 4) (hi : i < 2) (hj : 2 ≤ j) :
      p i j + p 2 3 ≤ s j*((n-1)/2 - s (1-i)) := by
    have hij : i ≠ j := fun h => (not_lt_of_ge hj) (h ▸ hi)
    have h := hbound i j hi hj
    change E (B i ∪ B j) + E R ≤ s j*((n-1)/2 - s (1-i)) at h
    rwa [hpairE i j hij, hrest] at h
  have hc0 := hcomp u
  have hc1 := hcomp v
  change 4*E (Set.univ \ N u) < (n-1-(N u).ncard)*(n-2*(N u).ncard) at hc0
  change 4*E (Set.univ \ N v) < (n-1-(N v).ncard)*(n-2*(N v).ncard) at hc1
  rw [hcompl0, ← hB0] at hc0
  rw [hcompl1, ← hB1] at hc1
  change 1000*E R < 43*n^2 at hcap
  rw [hrest] at hcap
  have gap (x : V) : 2*(n-(N x).ncard)^2 < 25*E (Set.univ \ N x) := by
    have h := hgap x x (G.loopless.irrefl x)
    change 2*(n-(N x ∪ N x).ncard)^2 < 25*E (Set.univ \ (N x ∪ N x)) at h
    rwa [Set.union_self] at h
  have gap0 := gap u
  have gap1 := gap v
  rw [hcompl0, ← hB0] at gap0
  rw [hcompl1, ← hB1] at gap1
  refine finish V G u v c hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair hquad hcub
    hcomp hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hB0 hB1 hB23 hfloor
    hs hp hdiag htotal (fun i => ⟨hlower i,hupper i⟩) ?_ (hpowers 2) hremrow hb hc0 hc1 gap0 gap1 ?_ ?_
  · simpa only [pow_one] using hpowers 1
  · intro i j hi hj hh
    have h := hstrict i j hi hj hh
    change n^2+50*E R < 50*(s j*((n-1)/2 - s (1-i))) at h
    rwa [hrest] at h
  · intro w hwBounds hwMass
    obtain ⟨hmass, henergy⟩ := hw w
    change (∑ x, w (c x)) = ∑ i, (s i : ℚ)*w i at hmass
    rw [← hmass] at hwMass
    have h := hcut w hwBounds hwMass
    rw [henergy] at h
    exact h

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
