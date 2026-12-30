import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Choose a shortest odd closed walk after deleting the marked vertex. It is
a cycle and meets the original cycle, whose complement is bipartite.
Its length is either the original length or at least two greater.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

private lemma shortest_odd_cycle {W : Type} (G : SimpleGraph W)
    (hex : ∃ k : ℕ, ∃ a : W, ∃ w : G.Walk a a, Odd w.length ∧ w.length = k) :
    ∃ a : W, ∃ w : G.Walk a a, w.IsCycle ∧ Odd w.length ∧
      (∀ b (p : G.Walk b b), Odd p.length → w.length ≤ p.length) := by
  classical
  obtain ⟨a, w, hwOdd, hwLen⟩ := Nat.find_spec hex
  have hmin {b : W} (p : G.Walk b b) (hp : Odd p.length) : w.length ≤ p.length := by
    rw [hwLen]
    exact Nat.find_min' hex ⟨b, p, hp, rfl⟩
  have hwpos : 0 < w.length := by
    rcases hwOdd with ⟨k, hk⟩
    omega
  have hnw : ¬ w.Nil := by
    intro hw
    simp [hw.eq_nil] at hwpos
  have htail : w.tail.IsPath := by
    rw [SimpleGraph.Walk.isPath_iff_isSubwalk_imp_nil]
    intro b p hp
    by_contra hpn
    obtain ⟨l, r, hsplit⟩ := hp
    have hlen := congrArg SimpleGraph.Walk.length hsplit
    simp only [SimpleGraph.Walk.length_append] at hlen
    have htailLen := SimpleGraph.Walk.length_tail_add_one hnw
    have hpPos : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hpn
    by_cases hpOdd : Odd p.length
    · have := hmin p hpOdd
      omega
    · let q := (SimpleGraph.Walk.cons (w.adj_snd hnw) l).append r
      have hqLen : q.length = l.length + r.length + 1 := by
        simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
        omega
      have hpEven := Nat.not_odd_iff_even.mp hpOdd
      have hqOdd : Odd q.length := by
        obtain ⟨i, hi⟩ := hpEven
        obtain ⟨j, hj⟩ := hwOdd
        have hjge : i ≤ j := by omega
        refine ⟨j - i, ?_⟩
        omega
      have := hmin q hqOdd
      omega
  have hwne1 : w.length ≠ 1 := by
    intro h1
    have hAdj := w.adj_snd hnw
    have hs : w.snd = a := by
      change w.getVert 1 = a
      rw [← h1]
      exact w.getVert_length
    rw [hs] at hAdj
    exact G.irrefl hAdj
  have hwCycle : w.IsCycle := by
    apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨htail, ?_⟩
    obtain ⟨k, hk⟩ := hwOdd
    omega
  exact ⟨a, w, hwCycle, hwOdd, fun _ _ hp => hmin _ hp⟩


private lemma meets_cycle {W : Type} {J : SimpleGraph W} {z : W} {S : Set W}
    {a : {x : W // x ≠ z}} (w : (J.induce {x | x ≠ z}).Walk a a)
    (ho : Odd w.length) (hb : (J.induce Sᶜ).Colorable 2) :
    ∃ j, (w.getVert j).1 ∈ S := by
  classical
  by_contra! hd
  let q := w.map (SimpleGraph.Embedding.induce _).toHom
  have hS : ∀ y ∈ q.support, y ∈ Sᶜ := by
    intro y hy
    obtain ⟨j, hj, _⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy
    rw [← hj]
    simp only [q, SimpleGraph.Walk.getVert_map]
    exact hd j
  let r := q.induce Sᶜ hS
  have hr : r.length = q.length := by
    have hs : r.support.length = q.support.length := by
      simp only [r, SimpleGraph.Walk.support_induce, List.length_attachWith]
    simp only [SimpleGraph.Walk.length_support] at hs
    omega
  have he := SimpleGraph.two_colorable_iff_forall_loop_even.mp hb _ r
  rw [hr, show q.length = w.length by simp only [q, SimpleGraph.Walk.length_map]] at he
  exact (Nat.not_odd_iff_even.mpr he) ho

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let a:=G.Adj
 let n:=Fintype.card V
 let e:=G.edgeSet.ncard
 let N:=G.neighborSet
 let d x:=(N x).ncard
 let E S:=(G.induce S).edgeSet.ncard
 let R:=Set.univ \ (N u∪N v)
 let s:=d u+d v
 let D:=∑ x,d x^2
 G.CliqueFree 3→12≤n→n^2<8*e→500*e<79*n^2→¬G.Colorable 4→
 11240*D+931*n^3<14163*n*e→
 (∀ I,G.IsIndepSet I→5*I.ncard<2*n)→¬G.Colorable 3→
 (¬∃ c : V→Fin 5,∀ x y,a x y→c x+1=c y ∨ c y+1=c x)→
 (∀ x y,¬a x y→2*(N x∪N y).ncard<n)→
 10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3)→
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x))→
 (∃ x,4*d x<n)→(∀ x y,a x y→500*(d x+d y)<361*n)→
 a u v→d u≤d v→n<2*s→26*n<125*d u→
 (∀ x y,a x y→d x+d y ≤ s)→1000*E R<43*n^2→
 (∃ x y,a x y ∧ 2*(d x+d y)<n)→
 (∃ x y z,¬a x y ∧ ¬a x z ∧ ¬a y z ∧ n≤2*(N x∪N y∪N z).ncard)→
 (16≤n→∃ x y z t,x≠z ∧ y≠t ∧ a x y ∧ a y z ∧ a z t ∧ a t x)→
 (∀ x y,¬a x y→let U:=N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U))→
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2)→
 (∀ x∈R,d x+(N x∩R).ncard+s≤2*((n-1)/2))→
 ∀ k : ℕ, 11≤k→Odd k→k+s≤n→∀ f : ℕ→R,
 let J:=G.induce R
 let A:=J.Adj
 let F:=Set.Iio k
 f k=f 0→(∀ i<k,A (f i) (f (i+1)))→Set.InjOn f F→
 (∀ i j,i+2≤j→j<k→j-i≤k-2→¬A (f i) (f j))→
 (∀ l<k,Odd l→¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1)))→
 (∀ x : R,((range k).filter fun i => a x.1 (f i).1).card≤2)→
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard→
 (∀ i j m (g : ℕ→R),i ≤ j → j < k → g 0 = f i → g m = f j →
   (∀ t < m,A (g t) (g (t+1))) → if Odd (m+(j-i)) then k ≤ m+(j-i) else j-i ≤ m) →
 (J.induce (f '' F)ᶜ).Colorable 2→
 let B (x : V) i:=∃ y,a x y∧a (f i).1 y
 (∃ i<k,(¬B u i∨¬B v i)∧let L:=J.induce {z|z≠f i}; ∃ x,∃ w:L.Walk x x,
   w.IsCycle∧w.length=k∧(∃ j,(w.getVert j).1∈f '' F))→
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1)→(↑(n/2):ℚ)≤∑ x,w x→
   (n:ℚ)^2<25*∑ x,∑ y,if a x y then w x*w y else 0)→
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
 let a:=G.Adj
 let n:=Fintype.card V
 let e:=G.edgeSet.ncard
 let N:=G.neighborSet
 let d x:=(N x).ncard
 let E S:=(G.induce S).edgeSet.ncard
 let R:=Set.univ \ (N u∪N v)
 let s:=d u+d v
 let D:=∑ x,d x^2
 G.CliqueFree 3→12≤n→n^2<8*e→500*e<79*n^2→¬G.Colorable 4→
 11240*D+931*n^3<14163*n*e→
 (∀ I,G.IsIndepSet I→5*I.ncard<2*n)→¬G.Colorable 3→
 (¬∃ c : V→Fin 5,∀ x y,a x y→c x+1=c y ∨ c y+1=c x)→
 (∀ x y,¬a x y→2*(N x∪N y).ncard<n)→
 10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3)→
 (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x))→
 (∃ x,4*d x<n)→(∀ x y,a x y→500*(d x+d y)<361*n)→
 a u v→d u≤d v→n<2*s→26*n<125*d u→
 (∀ x y,a x y→d x+d y ≤ s)→1000*E R<43*n^2→
 (∃ x y,a x y ∧ 2*(d x+d y)<n)→
 (∃ x y z,¬a x y ∧ ¬a x z ∧ ¬a y z ∧ n≤2*(N x∪N y∪N z).ncard)→
 (16≤n→∃ x y z t,x≠z ∧ y≠t ∧ a x y ∧ a y z ∧ a z t ∧ a t x)→
 (∀ x y,¬a x y→let U:=N x∪N y; 2*(n-U.ncard)^2<25*E (Set.univ \ U))→
 (∀ x y,¬(G.induce (Set.univ \ (N x∪N y))).Colorable 2)→
 (∀ x∈R,d x+(N x∩R).ncard+s≤2*((n-1)/2))→
 ∀ k : ℕ, 11≤k→Odd k→k+s≤n→∀ f : ℕ→R,
 let J:=G.induce R
 let A:=J.Adj
 let F:=Set.Iio k
 f k=f 0→(∀ i<k,A (f i) (f (i+1)))→Set.InjOn f F→
 (∀ i j,i+2≤j→j<k→j-i≤k-2→¬A (f i) (f j))→
 (∀ l<k,Odd l→¬∃ g : ℕ→R,g l=g 0 ∧ ∀ i<l,A (g i) (g (i+1)))→
 (∀ x : R,((range k).filter fun i => a x.1 (f i).1).card≤2)→
 (∑ i ∈ range k,(N (f i).1∩R).ncard)≤2*R.ncard→
 (∀ i j m (g : ℕ→R),i ≤ j → j < k → g 0 = f i → g m = f j →
   (∀ t < m,A (g t) (g (t+1))) → if Odd (m+(j-i)) then k ≤ m+(j-i) else j-i ≤ m) →
 (J.induce (f '' F)ᶜ).Colorable 2→
 let B (x : V) i:=∃ y,a x y∧a (f i).1 y
 (∃ i<k,(¬B u i∨¬B v i)∧let L:=J.induce {z|z≠f i}; ∃ x,∃ w:L.Walk x x,
   w.IsCycle∧Odd w.length∧k+2≤w.length∧(∃ j,(w.getVert j).1∈f '' F)∧
   (∀ y (p:L.Walk y y),Odd p.length→w.length≤p.length))→
 (∀ w : V→ℚ,(∀ x,0≤w x ∧ w x≤1)→(↑(n/2):ℚ)≤∑ x,w x→
   (n:ℚ)^2<25*∑ x,∑ y,if a x y then w x*w y else 0)→
 ∃ S : Set V,n≤2*S.ncard+1 ∧ 50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro hEqual hLong V _ G _ u v
  dsimp only
  intro ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
    huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
    k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hgap hT hav hweights
  obtain ⟨i,hik,hmiss,a,w,hw,ho,hlen⟩ := hav
  let J := G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))
  let L := J.induce {z | z ≠ f i}
  obtain ⟨b,p,hp,hpo,hpmin⟩ := shortest_odd_cycle L ⟨w.length,a,w,ho,rfl⟩
  have hkp : k ≤ p.length := by
    by_contra! hlt
    apply hmin p.length hlt hpo
    exact ⟨fun j => (p.getVert j).1, by simp, fun j hj => p.adj_getVert_succ hj⟩
  have hmeet := meets_cycle p hpo hT
  by_cases heq : p.length = k
  · exact hEqual V G u v ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
      k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hgap hT
      ⟨i,hik,hmiss,b,p,hp,heq,hmeet⟩ hweights
  · have hlong : k + 2 ≤ p.length := by
      obtain ⟨r,hr⟩ := hodd
      obtain ⟨s,hs⟩ := hpo
      omega
    exact hLong V G u v ht hn hlo hhi h4 hm hi h3 hc5 hNu hsum hcub hcomp hsmall hlarge
      huv huvle hcut hu hmax hER hlow htriple hfour hcomps hnonbip hres
      k hk hodd hsize f hclosed hadj hinj hchord hmin htwo hdegrees hgap hT
      ⟨i,hik,hmiss,b,p,hp,hpo,hlong,hmeet,hpmin⟩ hweights

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
