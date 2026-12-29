import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @TheBeems
namespace OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
open OMA.S_arxiv_2509_13432

def H1 : Prop :=
  ∀ n:ℕ,2<n→let A:=Fin n;let T:=Equiv.Perm A;∀ E:A→A→Prop,let V(F:Fin 2→T):=(∀ v i,E v (F i v))∧(∀ v u,E v u→∃! i,F i v=u);let G(F:Fin 2→T):=Subgroup.closure (Set.range F);let S(B:Subgroup T):=(∀ g:B,∀ x y,E x y↔E (g.val x) (g.val y))∧(∀ x y,∃ g:B,g.val x=y);(∀ x y,Relation.ReflTransGen E x y)→vertexTransitive E→(∃ F:Fin 2→T,V F)→(¬(∃ F:Fin 2→T,V F∧∃ P:A→T,(∀ i,P i∈G F)∧(∀ v u,∃! i,P i v=u)∧(1:T)∈Set.range P∧F 0∈Set.range P∧F 1∈Set.range P))→(¬(∃ F:Fin 2→T,V F∧∃ k m:ℕ,1 < k∧ k < n∧ 1 < m∧ ∃ e:A≃Fin k×Fin m,∃ q:Equiv.Perm (Fin k),(∀ i x,(e (F i x)).1=(e x).1∨(e (F i x)).1=q (e x).1)∧(∃ i,∀ x,(e (F i x)).1=q (e x).1)))→∃ B:Subgroup T,S B∧commutator B=⊤∧∃ N:Subgroup B,N.Normal∧N≠⊥∧(∀ M:Subgroup B,M.Normal→M≤N→M=⊥∨M=N)∧(N=⊤∨((∀ g:N,∀ x,g.val.val x=x → g=1)∧((∃ p a:ℕ,p.Prime∧0<a∧Nat.card N=p^a∧∀ g:N,g^p=1)∨(commutator N=⊤∧Subgroup.center N=⊥))))

def H2 : Prop :=
  ∀ n:ℕ,0<n→let A:=Fin n;let T:=Equiv.Perm A;∀ E:A→A→Prop,let V(F:Fin 2→T):=(∀ v i,E v (F i v))∧(∀ v u,E v u→∃! i,F i v=u);let G(F:Fin 2→T):=Subgroup.closure (Set.range F);let S(B:Subgroup T):=(∀ g:B,∀ x y,E x y↔E (g.val x) (g.val y))∧(∀ x y,∃ g:B,g.val x=y);(∀ v,¬ E v v)→(∀ x y,Relation.ReflTransGen E x y)→vertexTransitive E→(∀ v,{u | E v u}.ncard=2)→(¬ ∃ m k:ℕ,2 ≤ m∧ 0<k∧ ∃ e:A≃ZMod m × (ZMod k→ZMod 2),∀ v u,E v u ↔ (e u).1=(e v).1+1∧ ∀ i:ZMod k,i ≠ 0→(e u).2 i=(e v).2 (i+1))→(∃ v u,E v u∧ ¬ E u v)→(¬ ∀ x y,Relation.EqvGen (fun a b => ∃ z,E a z∧ E b z) x y ↔ Relation.EqvGen (fun a b => ∃ z,E z a∧ E z b) x y)→(¬ Nat.Prime n)→(¬ ∃ a:ℕ,1<a∧n=2^a)→(¬ ∃ p a:ℕ,p.Prime∧p≠2∧0<a∧n=2*p^a)→(¬ ∃ p a:ℕ,p.Prime∧p≠2∧1<a∧n=p^a)→(∃ F:Fin 2→T,V F∧ ∃ k:ℕ,1<k∧ k<n∧ ∃ π:A→Fin k,Function.Surjective π∧ ∃ σ:Fin 2→Equiv.Perm (Fin k),∀ i x,π (F i x)=σ i (π x))→let C:=∃ F:Fin 2→T,V F∧∃ k m:ℕ,1 < k∧ k < n∧ 1 < m∧ ∃ e:A≃Fin k×Fin m,∃ q:Equiv.Perm (Fin k),(∀ i x,(e (F i x)).1=(e x).1∨(e (F i x)).1=q (e x).1)∧(∃ i,∀ x,(e (F i x)).1=q (e x).1);(¬ C)→let W:=∃ F:Fin 2→T,V F∧∃ k m:ℕ,1 < k∧ k < n∧ 1 < m∧ ∃ e:A≃Fin k×ZMod m,(∀ q:Equiv.Perm (Fin k),∀ c:Fin k→ZMod m,∃ g∈G F,∀ x,e (g x)=(q (e x).1,(e x).2+c (e x).1))∧(∀ i,∃ q:Equiv.Perm (Fin k),∃ c:Fin k→ZMod m,∀ x,e (F i x)=(q (e x).1,(e x).2+c (e x).1));(¬ W)→(¬ ∃ F:Fin 2→T,V F∧ (∃ k m:ℕ,1<k∧ k<n∧ 1 < m∧ ∃ e:A≃Fin k×Fin m,∃ q:Fin k→Equiv.Perm (Fin k),(∀ u v,∃! i,q i u=v)∧ ∃ L:Fin k→T,(∀ i,L i∈G F)∧(∀ i x,(e (L i x)).1=q i (e x).1)∧ ∃ D:Fin m→T,(∀ j,D j∈G F)∧(∀ j x,(e (D j x)).1=(e x).1)∧ (∀ x y,(e x).1=(e y).1→∃! j,D j x=y)∧ (∀ g:T,g=1∨g=F 0∨g=F 1→∃ i j,g=L i*D j)))→(¬∃ B:Subgroup T,S B∧Group.IsSolvable B)→(∃ B:Subgroup T,S B∧commutator B=⊤∧∃ N:Subgroup B,N.Normal∧N≠⊥∧(∀ M:Subgroup B,M.Normal→M≤N→M=⊥∨M=N)∧(N=⊤∨((∀ g:N,∀ x,g.val.val x=x → g=1)∧((∃ p a:ℕ,p.Prime∧0<a∧Nat.card N=p^a∧∀ g:N,g^p=1)∨(commutator N=⊤∧Subgroup.center N=⊥)))))→∃ F:Fin 2→T,V F∧ ∃ P:A→T,(∀ i,P i∈G F)∧ (∀ v u,∃! i,P i v=u)∧ (1:T)∈Set.range P∧ F 0∈Set.range P∧ F 1∈Set.range P

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n hn A T E V G hloop hconn hvt hdeg hshift hasym hneq hnprime hp2 hsize hs hblock C hnoC W hnoW hnoD hS
  have hn2 : 2 < n := by
    obtain ⟨_,_,k,hk,hkn,_⟩ := hblock
    omega
  have hnoCompact : ¬ (∃ F:Fin 2→T,V F∧∃ k m:ℕ,1 < k∧ k < n∧ 1 < m∧ ∃ e:A≃Fin k×Fin m,∃ q:Equiv.Perm (Fin k),(∀ i x,(e (F i x)).1=(e x).1∨(e (F i x)).1=q (e x).1)∧(∃ i,∀ x,(e (F i x)).1=q (e x).1)) := by
    intro hh
    apply hnoC
    obtain ⟨F,hV,k,m,hk,hkn,hm,e,q,hstep,i,hi⟩ := hh
    let j : Fin 2 := if i=0 then 1 else 0
    have hcases : ∀ a : Fin 2, a=i ∨ a=j := by
      intro a
      fin_cases i <;> fin_cases a <;> simp [j]
    refine ⟨F,hV,k,m,hk,hkn,hm,e,q,1,F j,F i,
      (G F).one_mem,Subgroup.subset_closure ⟨j,rfl⟩,Subgroup.subset_closure ⟨i,rfl⟩,?_,hstep,
      Or.inl ⟨fun x=>rfl,hi⟩⟩
    intro g hg
    rcases hg with h|h|h
    · exact Or.inl h
    · rcases hcases 0 with he|he
      · exact Or.inr (Or.inr (h.trans (congrArg F he)))
      · exact Or.inr (Or.inl (h.trans (congrArg F he)))
    · rcases hcases 1 with he|he
      · exact Or.inr (Or.inr (h.trans (congrArg F he)))
      · exact Or.inr (Or.inl (h.trans (congrArg F he)))
  by_cases hdone : ∃ F:Fin 2→T,V F∧∃ P:A→T,(∀ i,P i∈G F)∧(∀ v u,∃! i,P i v=u)∧(1:T)∈Set.range P∧F 0∈Set.range P∧F 1∈Set.range P
  · exact hdone
  · have hB := h1 n hn2 E hconn hvt ⟨hblock.choose,hblock.choose_spec.1⟩ hdone hnoCompact
    exact h2 n hn E hloop hconn hvt hdeg hshift hasym hneq hnprime hp2 hsize hs hblock hnoCompact hnoW hnoD (by
      rintro ⟨B,hB,hsol⟩
      exact hS ⟨B,hsol,hB.1,hB.2⟩) hB

end OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
