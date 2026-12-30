import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @TheBeems
namespace OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_arxiv_2509_13432

/-- Classical two-prime-power obstruction for nontrivial finite perfect groups.
    The complement now excludes every graph order and every proper normal
    quotient order supported on two and at most one odd prime.
    The independent prime-pair obstruction further excludes semiprime degrees. -/
def H1 : Prop :=
  ∀ (G:Type) [Group G] [Finite G], commutator G=⊤ → ∀ p r s:ℕ,p.Prime → 1<Nat.card G → Nat.card G≠2^r*p^s

/-- Odd distinct prime-pair degree is impossible in this actual graph residual. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → let A := Fin n; let T := Equiv.Perm A; ∀ (E : A → A → Prop) (F : Fin 2 → T), (∀ v i, E v (F i v)) → (∀ v u, E v u → ∃! i, F i v = u) → (∀ x y, Relation.ReflTransGen E x y) → ∀ B : Subgroup T, (∀ g : B, ∀ x y, E x y ↔ E (g.val x) (g.val y)) → (∀ x y, ∃ g : B, g.val x = y) → commutator B = ⊤ → (∀ N : Subgroup B, N.Normal → N ≠ ⊥ → N ≠ ⊤ → ∀ g : N, ∀ x : A, g.val.val x = x → g = 1) → (¬ ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔ Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y) → ∀ p q : ℕ, p.Prime → q.Prime → p < q → p ≠ 2 → q ≠ 2 → n ≠ p*q

def H3 : Prop :=
  ∀ n:ℕ,0<n→let A:=Fin n;let T:=Equiv.Perm A;∀ E:A→A→Prop,let V(F:Fin 2→T):=(∀ v i,E v (F i v))∧(∀ v u,E v u→∃! i,F i v=u);let G(F:Fin 2→T):=Subgroup.closure (Set.range F);let S(B:Subgroup T):=(∀ g:B,∀ x y,E x y↔E (g.val x) (g.val y))∧(∀ x y,∃ g:B,g.val x=y);(∀ v,¬ E v v)→(∀ x y,Relation.ReflTransGen E x y)→vertexTransitive E→(∀ v,{u | E v u}.ncard=2)→(¬ ∃ m k:ℕ,2 ≤ m∧ 0<k∧ ∃ e:A≃ZMod m × (ZMod k→ZMod 2),∀ v u,E v u ↔ (e u).1=(e v).1+1∧ ∀ i:ZMod k,i ≠ 0→(e u).2 i=(e v).2 (i+1))→(∃ v u,E v u∧ ¬ E u v)→(¬ ∀ x y,Relation.EqvGen (fun a b => ∃ z,E a z∧ E b z) x y ↔ Relation.EqvGen (fun a b => ∃ z,E z a∧ E z b) x y)→(¬∃ p r s:ℕ,p.Prime∧n=2^r*p^s)→(¬∃ p q:ℕ,p.Prime∧q.Prime∧n=p*q)→(∃ F:Fin 2→T,V F∧ ∃ k:ℕ,1<k∧ k<n∧ ∃ π:A→Fin k,Function.Surjective π∧ ∃ σ:Fin 2→Equiv.Perm (Fin k),∀ i x,π (F i x)=σ i (π x))→let C:=∃ F:Fin 2→T,V F∧∃ k m:ℕ,1 < k∧ k < n∧ 1 < m∧ ∃ e:A≃Fin k×Fin m,∃ q:Equiv.Perm (Fin k),(∀ i x,(e (F i x)).1=(e x).1∨(e (F i x)).1=q (e x).1)∧(∃ i,∀ x,(e (F i x)).1=q (e x).1);(¬ C)→let W:=∃ F:Fin 2→T,V F∧∃ k m:ℕ,1 < k∧ k < n∧ 1 < m∧ ∃ e:A≃Fin k×ZMod m,(∀ q:Equiv.Perm (Fin k),∀ c:Fin k→ZMod m,∃ g∈G F,∀ x,e (g x)=(q (e x).1,(e x).2+c (e x).1))∧(∀ i,∃ q:Equiv.Perm (Fin k),∃ c:Fin k→ZMod m,∀ x,e (F i x)=(q (e x).1,(e x).2+c (e x).1));(¬ W)→(¬ ∃ F:Fin 2→T,V F∧ (∃ k m:ℕ,1<k∧ k<n∧ 1 < m∧ ∃ e:A≃Fin k×Fin m,∃ q:Fin k→Equiv.Perm (Fin k),(∀ u v,∃! i,q i u=v)∧ ∃ L:Fin k→T,(∀ i,L i∈G F)∧(∀ i x,(e (L i x)).1=q i (e x).1)∧ ∃ D:Fin m→T,(∀ j,D j∈G F)∧(∀ j x,(e (D j x)).1=(e x).1)∧ (∀ x y,(e x).1=(e y).1→∃! j,D j x=y)∧ (∀ g:T,g=1∨g=F 0∨g=F 1→∃ i j,g=L i*D j)))→(¬∃ B:Subgroup T,S B∧Group.IsSolvable B)→(∃ B:Subgroup T,S B∧commutator B=⊤∧(∀ K:Subgroup T,K≤B→S K→K=B)∧(∀ x y z w,E x y→E z w→∃ g:B,g.val x=z∧g.val y=w)∧∀ N:Subgroup B,N.Normal→N≠⊥→N≠⊤→(∀ g:N,∀ x,g.val.val x=x → g=1)∧¬∃ p r s:ℕ,p.Prime∧n=Nat.card N*(2^r*p^s))→∃ F:Fin 2→T,V F∧ ∃ P:A→T,(∀ i,P i∈G F)∧ (∀ v u,∃! i,P i v=u)∧ (1:T)∈Set.range P∧ F 0∈Set.range P∧ F 1∈Set.range P

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 n hn A T E V G S hloop hconn hvt hdeg hshift hasym hneq hnprime hno3 hp2 hsize hs hblock C hnoC W hnoW hnoD hS hB
  obtain ⟨B,hSB,hperf,hmin,harc,hN⟩ := hB
  have hn1 : 1 < n := by
    obtain ⟨F,hVF,k,hk,hkn,hrest⟩ := hblock
    omega
  obtain ⟨k,hk⟩ : ∃ k : ℕ,Nat.card B=n*2^k := by
    obtain ⟨F,hVF,_⟩ := hblock
    exact OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.binary_transitive_card E F hVF.2 hconn B hSB.1 hSB.2 ⟨0,hn⟩
  have hB1 : 1 < Nat.card B := by
    rw [hk]
    exact hn1.trans_le (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < (2:ℕ)) _))
  have hnoBad : ¬∃ p r s:ℕ,p.Prime∧n=2^r*p^s := by
    rintro ⟨p,r,s,hp,hr⟩
    have hc : Nat.card B=2^(r+k)*p^s := by
      rw [hk,hr,pow_add]
      ac_rfl
    exact h1 B hperf p (r+k) s hp hB1 hc
  have hnoPQ : ¬∃ p q:ℕ,p.Prime∧q.Prime∧n=p*q := by
    rintro ⟨p,q,hp,hq,heq⟩
    by_cases hp2' : p=2
    · exact hnoBad ⟨q,1,1,hq,by simpa [hp2'] using heq⟩
    by_cases hq2' : q=2
    · exact hnoBad ⟨p,1,1,hp,by simpa [hq2',mul_comm] using heq⟩
    by_cases hpq : p=q
    · exact hnoBad ⟨p,0,2,hp,by simpa [hpq,pow_two] using heq⟩
    obtain ⟨F,hVF,_⟩ := hblock
    have hsemi : ∀ N : Subgroup B, N.Normal → N ≠ ⊥ → N ≠ ⊤ → ∀ g : N, ∀ x : A, g.val.val x = x → g = 1 :=
      fun N hNn hNb hNt => (hN N hNn hNb hNt).1
    rcases lt_or_gt_of_ne hpq with hlt|hgt
    · exact h2 n hn E F hVF.1 hVF.2 hconn B hSB.1 hSB.2 hperf hsemi hneq p q hp hq hlt hp2' hq2' heq
    · exact h2 n hn E F hVF.1 hVF.2 hconn B hSB.1 hSB.2 hperf hsemi hneq q p hq hp hgt hq2' hp2' (heq.trans (Nat.mul_comm _ _))
  apply h3 n hn E hloop hconn hvt hdeg hshift hasym hneq hnoBad hnoPQ hblock hnoC hnoW hnoD hS
  refine ⟨B,hSB,hperf,hmin,harc,?_⟩
  intro N hNnormal hNbot hNtop
  obtain ⟨hsemi,hNold⟩ := hN N hNnormal hNbot hNtop
  refine ⟨hsemi,?_⟩
  rintro ⟨p,r,s,hp,hnN⟩
  letI : N.Normal := hNnormal
  letI : Group.IsPerfect B := ⟨hperf⟩
  letI : Nontrivial (B ⧸ N) := QuotientGroup.nontrivial_iff.mpr hNtop
  have he : Nat.card N * Nat.card (B ⧸ N) = Nat.card N * ((2^r*p^s)*2^k) := by
    rw [← N.index_eq_card,N.card_mul_index,hk]
    exact (congrArg (fun m : ℕ => m*2^k) hnN).trans (Nat.mul_assoc _ _ _)
  have hq : Nat.card (B ⧸ N) = (2^r*p^s)*2^k :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos he
  have hq' : Nat.card (B ⧸ N) = 2^(r+k)*p^s := by
    rw [hq,pow_add]
    ac_rfl
  exact h1 (B ⧸ N) Group.IsPerfect.commutator_eq_top p (r+k) s hp
    (Finite.one_lt_card_iff_nontrivial.mpr inferInstance) hq'

end OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
