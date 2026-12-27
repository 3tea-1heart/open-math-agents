import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @TheBeems
namespace OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_arxiv_2509_13432

open Equiv

/-- The faithful automorphism vertex stabilizer of a strongly connected
outdegree-two digraph is a 2-group. This uses the actual arc relation, not a
transitive factor group in place of the automorphism group. -/
theorem binary_stabilizer_card_power_two
    {n : ℕ} (E : Fin n → Fin n → Prop)
    (F : Fin 2 → Perm (Fin n))
    (hU : ∀ x y, E x y → ∃! i, F i x = y)
    (hpath : ∀ x y, Relation.ReflTransGen E x y)
    (B : Subgroup (Perm (Fin n)))
    (haut : ∀ g : B, ∀ x y, E x y ↔ E (g.val x) (g.val y))
    (base : Fin n) :
    ∃ k : ℕ, Nat.card (MulAction.stabilizer B base) = 2^k := by
  classical
  let T := MulAction.stabilizer B base
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hd : ∀ x y z w, E x y → E x z → E x w → y=z ∨ y=w ∨ z=w := by
    intro x y z w hy hz hw
    obtain ⟨i,hi,_⟩ := hU x y hy
    obtain ⟨j,hj,_⟩ := hU x z hz
    obtain ⟨k,hk,_⟩ := hU x w hw
    rw [←hi,←hj,←hk]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  have hT : IsPGroup 2 T := by
    apply (isPGroup_iff_card_dvd_pow (p:=2)).2
    refine ⟨Nat.card T, (Nat.dvd_pow_self_iff (Nat.card_pos : 0 < Nat.card T).ne' (by decide : (2:ℕ)≠0)).mpr ?_⟩
    intro p hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    have heq : p=2 := by
      by_contra hne
      obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p (hp:=⟨hpp⟩) hpd
      let f : Perm (Fin n) := g.val.val
      have hpowT : g^p=1 := by rw [←hg, pow_orderOf_eq_one]
      have hpow : f^p=1 := by
        have hh := congrArg (fun z:T => z.val.val) hpowT
        simpa only [f,Subgroup.coe_pow,Subgroup.coe_one] using hh
      have hbase : f base = base := MulAction.mem_stabilizer_iff.mp g.property
      have hlocal : ∀ x y, f x=x → E x y → f y=y := by
        intro x y hx hxy
        by_contra hny
        have hgy : E x (f y) := by
          have hh := (haut g.val x y).mp hxy
          change E (f x) (f y) at hh
          rwa [hx] at hh
        have hggy : E x (f (f y)) := by
          have hh := (haut g.val x (f y)).mp hgy
          change E (f x) (f (f y)) at hh
          rwa [hx] at hh
        have hsq : (f^2) y = y := by
          rw [pow_two, Equiv.Perm.mul_apply]
          rcases hd x y (f y) (f (f y)) hxy hgy hggy with h | h | h
          · exact (hny h.symm).elim
          · exact h.symm
          · exact (hny (f.injective h).symm).elim
        obtain ⟨m,hm⟩ := hpp.odd_of_ne_two hne
        have hodd : p=1+2*m := by omega
        have hh : (f^p) y=y := by rw [hpow]; rfl
        rw [hodd, pow_add, pow_one, pow_mul, Equiv.Perm.mul_apply,
          Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hsq m] at hh
        exact hny hh
      have hgid : g=1 := by
        apply Subtype.ext
        apply Subtype.ext
        apply Equiv.ext
        intro y
        change f y=y
        induction hpath base y with
        | refl => exact hbase
        | @tail a b _ hab ih => exact hlocal a b ih hab
      have : p=1 := hg.symm.trans (orderOf_eq_one_iff.mpr hgid)
      exact hpp.ne_one this
    subst p
    exact Nat.mem_primeFactors.mpr ⟨by decide, dvd_rfl, by decide⟩
  exact hT.exists_card_eq

theorem binary_transitive_card
    {n : ℕ} (E : Fin n → Fin n → Prop)
    (F : Fin 2 → Perm (Fin n))
    (hU : ∀ x y, E x y → ∃! i, F i x = y)
    (hpath : ∀ x y, Relation.ReflTransGen E x y)
    (B : Subgroup (Perm (Fin n)))
    (haut : ∀ g : B, ∀ x y, E x y ↔ E (g.val x) (g.val y))
    (htrans : ∀ x y, ∃ g : B, g.val x=y)
    (base : Fin n) :
    ∃ k : ℕ, Nat.card B = n * 2^k := by
  obtain ⟨k,hk⟩ := binary_stabilizer_card_power_two E F hU hpath B haut base
  letI : MulAction.IsPretransitive B (Fin n) := ⟨htrans⟩
  have hi := MulAction.index_stabilizer_of_transitive (G:=B) (x:=base)
  simp only [Nat.card_fin] at hi
  have h := (MulAction.stabilizer B base).card_mul_index
  rw [hk,hi] at h
  exact ⟨k, h.symm.trans (Nat.mul_comm _ _)⟩


def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], commutator G=⊤ → ∀ r:ℕ,Nat.card G≠2^r*3

def H2 : Prop :=
  ∀ n:ℕ,0<n→let A:=Fin n;let T:=Equiv.Perm A;∀ E:A→A→Prop,let V(F:Fin 2→T):=(∀ v i,E v (F i v))∧(∀ v u,E v u→∃! i,F i v=u);let G(F:Fin 2→T):=Subgroup.closure (Set.range F);let S(B:Subgroup T):=(∀ g:B,∀ x y,E x y↔E (g.val x) (g.val y))∧(∀ x y,∃ g:B,g.val x=y);(∀ v,¬ E v v)→(∀ x y,Relation.ReflTransGen E x y)→vertexTransitive E→(∀ v,{u | E v u}.ncard=2)→(¬ ∃ m k:ℕ,2 ≤ m∧ 0<k∧ ∃ e:A≃ZMod m × (ZMod k→ZMod 2),∀ v u,E v u ↔ (e u).1=(e v).1+1∧ ∀ i:ZMod k,i ≠ 0→(e u).2 i=(e v).2 (i+1))→(∃ v u,E v u∧ ¬ E u v)→(¬ ∀ x y,Relation.EqvGen (fun a b => ∃ z,E a z∧ E b z) x y ↔ Relation.EqvGen (fun a b => ∃ z,E z a∧ E z b) x y)→(¬ Nat.Prime n)→(¬∃ a:ℕ,n=2^a*3)→(¬ ∃ a:ℕ,1<a∧n=2^a)→(¬ ∃ p a:ℕ,p.Prime∧p≠2∧0<a∧n=2*p^a)→(¬ ∃ p a:ℕ,p.Prime∧p≠2∧1<a∧n=p^a)→(∃ F:Fin 2→T,V F∧ ∃ k:ℕ,1<k∧ k<n∧ ∃ π:A→Fin k,Function.Surjective π∧ ∃ σ:Fin 2→Equiv.Perm (Fin k),∀ i x,π (F i x)=σ i (π x))→let C:=∃ F:Fin 2→T,V F∧∃ k m:ℕ,1 < k∧ k < n∧ 1 < m∧ ∃ e:A≃Fin k×Fin m,∃ q:Equiv.Perm (Fin k),(∀ i x,(e (F i x)).1=(e x).1∨(e (F i x)).1=q (e x).1)∧(∃ i,∀ x,(e (F i x)).1=q (e x).1);(¬ C)→let W:=∃ F:Fin 2→T,V F∧∃ k m:ℕ,1 < k∧ k < n∧ 1 < m∧ ∃ e:A≃Fin k×ZMod m,(∀ q:Equiv.Perm (Fin k),∀ c:Fin k→ZMod m,∃ g∈G F,∀ x,e (g x)=(q (e x).1,(e x).2+c (e x).1))∧(∀ i,∃ q:Equiv.Perm (Fin k),∃ c:Fin k→ZMod m,∀ x,e (F i x)=(q (e x).1,(e x).2+c (e x).1));(¬ W)→(¬ ∃ F:Fin 2→T,V F∧ (∃ k m:ℕ,1<k∧ k<n∧ 1 < m∧ ∃ e:A≃Fin k×Fin m,∃ q:Fin k→Equiv.Perm (Fin k),(∀ u v,∃! i,q i u=v)∧ ∃ L:Fin k→T,(∀ i,L i∈G F)∧(∀ i x,(e (L i x)).1=q i (e x).1)∧ ∃ D:Fin m→T,(∀ j,D j∈G F)∧(∀ j x,(e (D j x)).1=(e x).1)∧ (∀ x y,(e x).1=(e y).1→∃! j,D j x=y)∧ (∀ g:T,g=1∨g=F 0∨g=F 1→∃ i j,g=L i*D j)))→(¬∃ B:Subgroup T,S B∧Group.IsSolvable B)→(∃ B:Subgroup T,S B∧commutator B=⊤∧(∀ K:Subgroup T,K≤B→S K→K=B)∧(∀ x y z w,E x y→E z w→∃ g:B,g.val x=z∧g.val y=w)∧∀ N:Subgroup B,N.Normal→N≠⊥→N≠⊤→(∀ g:N,∀ x,g.val.val x=x → g=1)∧¬∃ p a:ℕ,p.Prime∧n=Nat.card N*p^a)→∃ F:Fin 2→T,V F∧ ∃ P:A→T,(∀ i,P i∈G F)∧ (∀ v u,∃! i,P i v=u)∧ (1:T)∈Set.range P∧ F 0∈Set.range P∧ F 1∈Set.range P


theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n hn A T E V G S hloop hconn hvt hdeg hshift hasym hneq hnprime hp2 hsize hs hblock C hnoC W hnoW hnoD hS hB
  have hno3 : ¬∃ r:ℕ,n=2^r*3 := by
    rintro ⟨r,hr⟩
    obtain ⟨B,hSB,hperf,_⟩ := hB
    obtain ⟨F,hVF,_⟩ := hblock
    obtain ⟨k,hk⟩ := binary_transitive_card E F hVF.2 hconn B hSB.1 hSB.2 ⟨0,hn⟩
    have hc : Nat.card B=2^(r+k)*3 := by
      rw [hk,hr,pow_add]
      ac_rfl
    exact h1 B hperf (r+k) hc
  exact h2 n hn E hloop hconn hvt hdeg hshift hasym hneq hnprime hno3 hp2 hsize hs hblock hnoC hnoW hnoD hS hB

end OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
