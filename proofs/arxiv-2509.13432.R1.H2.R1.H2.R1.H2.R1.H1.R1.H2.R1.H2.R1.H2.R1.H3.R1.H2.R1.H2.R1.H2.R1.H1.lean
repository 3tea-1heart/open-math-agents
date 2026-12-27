import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib
open scoped Pointwise

namespace FaberR222
open Function
noncomputable section

/-- A permutation subgroup commuting with a transitive group acts freely. -/
theorem commuting_free {n : ℕ} (P G : Subgroup (Equiv.Perm (Fin n)))
    (htrans : ∀ x y, ∃ p : P, p.val x = y)
    (hc : ∀ p : P, ∀ g : G, Commute p.val g.val) :
    ∀ g : G, ∀ x, g.val x = x  →  g = 1 := by
  intro g x hx
  apply Subtype.ext
  apply Equiv.ext
  intro y
  obtain ⟨p,hp⟩ := htrans x y
  have h := congrFun (congrArg Equiv.toFun (hc p g).eq) x
  change p.val (g.val x) = g.val (p.val x) at h
  rw [hx,hp] at h
  exact h.symm

/-- A legal two-factor graph with directed reachability gives transitivity of
the generated permutation subgroup. -/
theorem generated_transitive {n : ℕ} (E : Fin n  →  Fin n  →  Prop)
    (F : Fin 2  →  Equiv.Perm (Fin n))
    (hE : ∀ x y, E x y  →  ∃! i, F i x = y)
    (hpath : ∀ x y, Relation.ReflTransGen E x y) :
    ∀ x y, ∃ g : Subgroup.closure (Set.range F), g.val x = y := by
  intro x y
  induction hpath x y with
  | refl => exact ⟨1,rfl⟩
  | @tail a b _ hab ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨i,hi,_⟩ := hE a b hab
    let f : Subgroup.closure (Set.range F) := ⟨F i,Subgroup.subset_closure ⟨i,rfl⟩⟩
    refine ⟨f*g,?_⟩
    change F i (g.val x) = b
    rw [hg,hi]

/-- Regular action means evaluation at any point is bijective. -/
theorem eval_bijective {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (htrans : ∀ x y, ∃ g : G, g.val x = y)
    (hfree : ∀ g : G, ∀ x, g.val x = x  →  g=1) (x : Fin n) :
    Function.Bijective (fun g : G => g.val x) := by
  constructor
  · intro g h he
    change g.val x = h.val x at he
    have hh : (h⁻¹*g : G).val x=x := by
      change h.val.symm (g.val x) = x
      rw [he,Equiv.symm_apply_apply]
    simpa using (inv_mul_eq_one.mp (hfree _ _ hh)).symm
  · exact htrans x


end
end FaberR222
namespace FaberR223
open Function
noncomputable section

/-- A regular group of automorphisms gives genuine Cayley factors, independent
of parity. The legal monodromy is transitive and centralizes that group, hence
is regular as well; enumerating it yields the required sharply transitive set
including the three pins. -/
theorem regular_automorphism_completion {n : ℕ} (hn : 0 < n)
    (E : Fin n  →  Fin n  →  Prop) (F : Fin 2  →  Equiv.Perm (Fin n))
    (hE : ∀ x i, E x (F i x))
    (hU : ∀ x y, E x y  →  ∃! i,F i x=y)
    (hpath : ∀ x y, Relation.ReflTransGen E x y)
    (K : Subgroup (Equiv.Perm (Fin n)))
    (hK : ∀ g : K, ∀ x y,E x y ↔ E (g.val x) (g.val y))
    (htrans : ∀ x y,∃ g : K,g.val x=y)
    (hfree : ∀ g:K,∀ x,g.val x=x → g=1) :
    ∃ P : Fin 2  →  Equiv.Perm (Fin n),
      (∀ x i,E x (P i x)) ∧ (∀ x y,E x y  →  ∃! i,P i x=y) ∧
      ∃ R : Fin n  →  Equiv.Perm (Fin n),
        (∀ i,R i ∈ Subgroup.closure (Set.range P)) ∧
        (∀ x y,∃! i,R i x=y) ∧
        (1:Equiv.Perm (Fin n))∈Set.range R ∧
        P 0 ∈ Set.range R ∧ P 1 ∈ Set.range R := by
  classical
  let x0 : Fin n := ⟨0,hn⟩
  let b : K ≃ Fin n := Equiv.ofBijective (fun g:K=>g.val x0)
    (FaberR222.eval_bijective K htrans hfree x0)
  have bx : ∀ (g:K) (x:Fin n), b.symm (g.val x) = g*b.symm x := by
    intro g x
    apply b.injective
    rw [Equiv.apply_symm_apply]
    change g.val x = g.val ((b.symm x).val x0)
    exact congrArg g.val (b.apply_symm_apply x).symm
  let t : Fin 2  →  K := fun i=>b.symm (F i x0)
  let P : Fin 2  →  Equiv.Perm (Fin n) :=
    fun i=>b.symm.trans ((Equiv.mulRight (t i)).trans b)
  have pform : ∀ i x, P i x = (b.symm x).val (F i x0) := by
    intro i x
    change b (b.symm x * b.symm (F i x0)) = _
    change (b.symm x).val ((b.symm (F i x0)).val x0) = _
    rw [show (b.symm (F i x0)).val x0=F i x0 from b.apply_symm_apply _]
  have hP : ∀ x i,E x (P i x) := by
    intro x i
    rw [pform]
    have hh := (hK (b.symm x) x0 (F i x0)).mp (hE x0 i)
    simpa only [show (b.symm x).val x0=x from b.apply_symm_apply x] using hh
  have hPU : ∀ x y,E x y  →  ∃! i,P i x=y := by
    intro x y hey
    let k := b.symm x
    have hx : k.val x0=x := b.apply_symm_apply x
    have hh : E x0 (k.val.symm y) := by
      apply (hK k x0 (k.val.symm y)).mpr
      rwa [hx,Equiv.apply_symm_apply]
    obtain ⟨i,hi,huniq⟩ := hU x0 (k.val.symm y) hh
    refine ⟨i,?_,?_⟩
    · change P i x=y
      rw [pform]
      change k.val (F i x0)=y
      rw [hi,Equiv.apply_symm_apply]
    · intro j hj
      apply huniq j
      change P j x=y at hj
      rw [pform] at hj
      exact k.val.injective (hj.trans (k.val.apply_symm_apply y).symm)
  let G := Subgroup.closure (Set.range P)
  have hcomm : ∀ g:K,∀ h:G,Commute g.val h.val := by
    intro g h
    have hsub : G ≤ Subgroup.centralizer ({g.val}:Set (Equiv.Perm (Fin n))) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      have hy' : y=g.val := Set.mem_singleton_iff.mp hy
      subst y
      apply Equiv.ext
      intro x
      change g.val (P i x) = P i (g.val x)
      rw [pform,pform,bx]
      rfl
    exact Subgroup.mem_centralizer_iff.mp (hsub h.property) g.val (by simp)
  have ht : ∀ x y,∃ g:G,g.val x=y := FaberR222.generated_transitive E P hPU hpath
  have hf := FaberR222.commuting_free K G htrans hcomm
  let c : G ≃ Fin n := Equiv.ofBijective _ (FaberR222.eval_bijective G ht hf x0)
  let R : Fin n  →  Equiv.Perm (Fin n) := fun j => (c.symm j).val
  refine ⟨P,hP,hPU,R,fun j=>(c.symm j).property,?_,?_,?_,?_⟩
  · intro x y
    obtain ⟨g,hg⟩ := ht x y
    refine ⟨c g,?_,?_⟩
    · simpa [R] using hg
    · intro j hj
      apply c.symm.injective
      rw [Equiv.symm_apply_apply]
      apply (FaberR222.eval_bijective G ht hf x).1
      change (c.symm j).val x=g.val x
      exact hj.trans hg.symm
  · exact ⟨c 1,by simp [R]⟩
  · let g : G := ⟨P 0,Subgroup.subset_closure ⟨0,rfl⟩⟩
    exact ⟨c g,by simp [R,g]⟩
  · let g : G := ⟨P 1,Subgroup.subset_closure ⟨1,rfl⟩⟩
    exact ⟨c g,by simp [R,g]⟩

/-- For a transitive group on an outdegree-two directed graph, a local
stabilizer moving one outgoing neighbor already implies arc transitivity.
Thus failure of arc transitivity forces all point stabilizers trivial. -/
theorem nonarc_regular {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (F : Fin 2 → Equiv.Perm (Fin n))
    (hU : ∀ x y,E x y → ∃! i,F i x=y)
    (hpath : ∀ x y,Relation.ReflTransGen E x y)
    (A : Subgroup (Equiv.Perm (Fin n)))
    (haut : ∀ g:A,∀ x y,E x y↔E (g.val x) (g.val y))
    (htrans : ∀ x y,∃ g:A,g.val x=y)
    (hnonarc : ¬ ∀ a b c d, E a b → E c d → ∃ g:A,g.val a=c∧g.val b=d) :
    ∀ g:A,∀ x,g.val x=x → g=1 := by
  classical
  have hdegree : ∀ x y z w, E x y → E x z → E x w → y=z∨y=w∨z=w := by
    intro x y z w hy hz hw
    obtain ⟨i,hi,_⟩ := hU x y hy
    obtain ⟨j,hj,_⟩ := hU x z hz
    obtain ⟨k,hk,_⟩ := hU x w hw
    rw [←hi,←hj,←hk]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  have hlocal : ∀ g:A,∀ x y,g.val x=x → E x y → g.val y=y := by
    intro g x y hg hey
    by_contra hne
    apply hnonarc
    have hgy : E x (g.val y) := by
      have h := (haut g x y).mp hey
      rwa [hg] at h
    have hreachEdge : ∀ a b,E a b → ∃ u:A,u.val x=a∧u.val y=b := by
      intro a b hab
      obtain ⟨u,hu⟩ := htrans x a
      have h1 : E a (u.val y) := by
        have h := (haut u x y).mp hey
        rwa [hu] at h
      have h2 : E a (u.val (g.val y)) := by
        have h := (haut u x (g.val y)).mp hgy
        rwa [hu] at h
      have hd := hdegree a b (u.val y) (u.val (g.val y)) hab h1 h2
      rcases hd with hb|hb|hb
      · exact ⟨u,hu,hb.symm⟩
      · refine ⟨u*g,?_,?_⟩
        · change u.val (g.val x)=a
          rw [hg,hu]
        · exact hb.symm
      · exact (hne (u.val.injective hb).symm).elim
    intro a b c d hab hcd
    obtain ⟨u,hua,hub⟩ := hreachEdge a b hab
    obtain ⟨v,hvc,hvd⟩ := hreachEdge c d hcd
    refine ⟨v*u⁻¹,?_,?_⟩
    · change v.val (u.val.symm a)=c
      rw [←hua,Equiv.symm_apply_apply,hvc]
    · change v.val (u.val.symm b)=d
      rw [←hub,Equiv.symm_apply_apply,hvd]
  intro g x hx
  apply Subtype.ext
  apply Equiv.ext
  intro y
  change g.val y=y
  induction hpath x y with
  | refl => exact hx
  | @tail a b _ hab ih => exact hlocal g a b ih hab

theorem nonarc_completion {n : ℕ} (hn:0 < n)
    (E : Fin n → Fin n → Prop)
    (F : Fin 2 → Equiv.Perm (Fin n))
    (hE : ∀ x i,E x (F i x))
    (hU : ∀ x y,E x y → ∃! i,F i x=y)
    (hpath : ∀ x y,Relation.ReflTransGen E x y)
    (A : Subgroup (Equiv.Perm (Fin n)))
    (haut : ∀ g:A,∀ x y,E x y↔E (g.val x) (g.val y))
    (htrans : ∀ x y,∃ g:A,g.val x=y)
    (hnonarc : ¬ ∀ a b c d, E a b → E c d → ∃ g:A,g.val a=c∧g.val b=d) :
    ∃ P : Fin 2  →  Equiv.Perm (Fin n),
      (∀ x i,E x (P i x)) ∧ (∀ x y,E x y  →  ∃! i,P i x=y) ∧
      ∃ R : Fin n  →  Equiv.Perm (Fin n),
        (∀ i,R i ∈ Subgroup.closure (Set.range P)) ∧
        (∀ x y,∃! i,R i x=y) ∧
        (1:Equiv.Perm (Fin n))∈Set.range R ∧
        P 0 ∈ Set.range R ∧ P 1 ∈ Set.range R :=
  regular_automorphism_completion hn E F hE hU hpath A haut htrans
    (nonarc_regular E F hU hpath A haut htrans hnonarc)
end
end FaberR223
namespace FaberR224Derived
open Subgroup

/-- A proper normal subgroup containing the vertex stabilizer yields
a phase chart whenever the transitive symmetry group is arc-transitive.
The subgroup must strictly contain the stabilizer, to give nontrivial fibers. -/
theorem normal_phase {n : ℕ} (E : Fin n  →  Fin n  →  Prop)
    (A : Subgroup (Equiv.Perm (Fin n)))
    (base : Fin n)
    (htrans : ∀ x y, ∃ g : A, g.val x=y)
    (harc : ∀ x y z w, E x y  →  E z w  → 
      ∃ g : A, g.val x=z ∧ g.val y=w)
    (F : Fin 2  →  Equiv.Perm (Fin n)) (hE : ∀ x i, E x (F i x))
    (N : Subgroup A) [N.Normal]
    (hproper : N ≠ ⊤)
    (hS : MulAction.stabilizer A base ≤ N)
    (hstrict : ¬ N ≤ MulAction.stabilizer A base) :
    ∃ k m : ℕ, 1 < k ∧ k < n ∧ 1 < m ∧
      ∃ (e : Fin n ≃ Fin k × Fin m) (q : Equiv.Perm (Fin k)),
      ∀ i x, (e (F i x)).1 = q (e x).1 := by
  classical
  let Q := A ⧸ N
  let f : A  →* Q := QuotientGroup.mk' N
  let g (x : Fin n) : A := Classical.choose (htrans base x)
  have hg (x : Fin n) : (g x).val base = x := Classical.choose_spec (htrans base x)
  let p (x : Fin n) : Q := f (g x)
  have hdiff (a b : A) (hab : a.val base = b.val base) : f a = f b := by
    apply QuotientGroup.eq.mpr
    apply hS
    rw [MulAction.mem_stabilizer_iff]
    change a.val.symm (b.val base) = base
    rw [←hab,Equiv.symm_apply_apply]
  have hbase : p base = 1 := by
    change f (g base) = 1
    rw [←f.map_one]
    exact hdiff _ _ (hg base)
  have hact (a : A) (x : Fin n) : p (a.val x) = f a * p x := by
    change f (g (a.val x)) = f a * f (g x)
    rw [←f.map_mul]
    apply hdiff
    rw [hg]
    change a.val x = a.val ((g x).val base)
    rw [hg]
  have hsurj : Function.Surjective p := by
    intro q
    refine ⟨q.out.val base,?_⟩
    rw [hact,hbase,mul_one]
    exact QuotientGroup.out_eq' q
  let d : Q := p (F 0 base)
  have hstep (i : Fin 2) (x : Fin n) : p (F i x) = p x * d := by
    obtain ⟨a,hax,hay⟩ := harc base (F 0 base) x (F i x) (hE _ _) (hE _ _)
    rw [←hay,hact,←hax,hact,hbase,mul_one]
  let B := {x : Fin n // p x = (1:Q)}
  have hB : Nontrivial B := by
    have hex : ∃ a : A, a ∈ N ∧ a ∉ MulAction.stabilizer A base := by
      by_contra hh
      apply hstrict
      intro a ha
      by_contra hbad
      exact hh ⟨a,ha,hbad⟩
    obtain ⟨a,haN,haS⟩ := hex
    have hpa : p (a.val base) = 1 := by
      rw [hact,hbase,mul_one]
      exact (QuotientGroup.eq_one_iff a).mpr haN
    exact ⟨⟨⟨a.val base,hpa⟩,⟨base,hbase⟩, by
      intro h
      exact haS (MulAction.mem_stabilizer_iff.mpr (congrArg Subtype.val h))⟩⟩
  have hQ : Nontrivial Q := by
    obtain ⟨a,ha⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hproper)
    exact ⟨⟨f a,1,fun h => ha.2 ((QuotientGroup.eq_one_iff a).mp h)⟩⟩
  let φ (q : Q) : {x : Fin n // p x = q} ≃ B := {
    toFun := fun x => ⟨q.out.val.symm x,by
      change p (q.out⁻¹.val x) = 1
      rw [hact,map_inv,x.property,show f q.out=q from QuotientGroup.out_eq' q,inv_mul_cancel]⟩
    invFun := fun x => ⟨q.out.val x,by
      rw [hact,x.property,mul_one]
      exact QuotientGroup.out_eq' q⟩
    left_inv := fun x => Subtype.ext (q.out.val.apply_symm_apply x)
    right_inv := fun x => Subtype.ext (q.out.val.symm_apply_apply x)
  }
  let c : Fin n ≃ Q × B := (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaEquivProd Q B))
  have hc (x : Fin n) : (c x).1=p x := rfl
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Fintype B := Fintype.ofFinite B
  let k := Fintype.card Q
  let m := Fintype.card B
  have hk : 1 < k := Fintype.one_lt_card_iff_nontrivial.mpr hQ
  have hm : 1 < m := Fintype.one_lt_card_iff_nontrivial.mpr hB
  have hkm : n = k*m := by
    simpa only [Fintype.card_fin,Fintype.card_prod] using Fintype.card_congr c
  have hkn : k < n := by
    rw [hkm]
    calc
      k = k*1 := by simp
      _ < k*m := Nat.mul_lt_mul_of_pos_left hm (by omega)
  let eQ := Fintype.equivFin Q
  let eB := Fintype.equivFin B
  let e := c.trans (Equiv.prodCongr eQ eB)
  let q := eQ.permCongr (Equiv.mulRight d)
  refine ⟨k,m,hk,hkn,hm,e,q,?_⟩
  intro i x
  change eQ (c (F i x)).1 = eQ ((eQ.symm (eQ (c x).1))*d)
  rw [Equiv.symm_apply_apply,hc,hc,hstep]

end FaberR224Derived

namespace FaberR224Derived
open Subgroup

def transitiveOn {n : ℕ} (A : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ x y, ∃ g:A,g.val x=y

/-- A transitive subgroup with intransitive derived subgroup yields either a
regular completion or a proper phase chart. -/
theorem not_derived_transitive {n : ℕ} (hn:0 < n)
    (E : Fin n → Fin n → Prop) (F : Fin 2 → Equiv.Perm (Fin n))
    (hE : ∀ x i,E x (F i x))
    (hU : ∀ x y,E x y → ∃! i,F i x=y)
    (hpath : ∀ x y,Relation.ReflTransGen E x y)
    (A : Subgroup (Equiv.Perm (Fin n)))
    (haut : ∀ g:A,∀ x y,E x y↔E (g.val x) (g.val y))
    (htrans : transitiveOn A)
    (hD : ¬ ∀ x y : Fin n, ∃ g : commutator A, g.val.val x=y) :
    (∃ P : Fin 2  →  Equiv.Perm (Fin n),
      (∀ x i,E x (P i x)) ∧ (∀ x y,E x y  →  ∃! i,P i x=y) ∧
      ∃ R : Fin n  →  Equiv.Perm (Fin n),
        (∀ i,R i ∈ Subgroup.closure (Set.range P)) ∧
        (∀ x y,∃! i,R i x=y) ∧
        (1:Equiv.Perm (Fin n))∈Set.range R ∧
        P 0 ∈ Set.range R ∧ P 1 ∈ Set.range R) ∨
    (∃ k m : ℕ, 1 < k ∧ k < n ∧ 1 < m ∧
      ∃ (e : Fin n ≃ Fin k × Fin m) (q : Equiv.Perm (Fin k)),
        ∀ i x,(e (F i x)).1=q (e x).1) := by
  classical
  by_cases harc : ∀ a b c d, E a b  →  E c d  →  ∃ g:A,g.val a=c∧g.val b=d
  · let base : Fin n := ⟨0,hn⟩
    let S := MulAction.stabilizer A base
    let N := commutator A ⊔ S
    let hN : N.Normal := Subgroup.Normal.of_commutator_le A le_sup_left
    have hNS : S≤N := le_sup_right
    have hproper : N ≠ ⊤ := by
      intro he
      apply hD
      have ht : ∀ x : Fin n, ∃ g : commutator A, g.val.val base=x := by
        intro x
        obtain ⟨g,hg⟩ := htrans base x
        have hgN : g ∈ N := by rw [he]; trivial
        obtain ⟨c,hc,s,hs,hcs⟩ := mem_sup_of_normal_left.mp hgN
        refine ⟨⟨c,hc⟩,?_⟩
        rw [←hcs] at hg
        change c.val (s.val base) = x at hg
        have hs' : s.val base=base := hs
        simpa only [hs'] using hg
      intro x y
      obtain ⟨u,hu⟩ := ht x
      obtain ⟨v,hv⟩ := ht y
      refine ⟨v*u⁻¹,?_⟩
      change v.val.val (u.val.val.symm x)=y
      rw [←hu,Equiv.symm_apply_apply,hv]
    by_cases hstrict : N ≤ S
    · have hSN : S=N := le_antisymm hNS hstrict
      let hSNorm : S.Normal := hSN ▸ hN
      have hfree : ∀ g:A,∀ x, g.val x=x  →  g=1 := by
        intro g x hx
        obtain ⟨u,hu⟩ := htrans base x
        have hconj : u⁻¹*g*u ∈ S := by
          rw [MulAction.mem_stabilizer_iff]
          change u.val.symm (g.val (u.val base))=base
          rw [hu,hx,←hu,Equiv.symm_apply_apply]
        have hgS : g ∈ S := by
          have hh := hSNorm.conj_mem _ hconj u
          convert hh using 1 <;> group
        apply Subtype.ext
        apply Equiv.ext
        intro y
        obtain ⟨v,hv⟩ := htrans base y
        have hh := hSNorm.conj_mem g hgS v⁻¹
        have hfix : (v⁻¹*g*v : A).val base=base := by
          exact MulAction.mem_stabilizer_iff.mp (by simpa only [inv_inv] using hh)
        change v.val.symm (g.val (v.val base))=base at hfix
        rw [hv] at hfix
        exact (v.val.symm_apply_eq.mp hfix).trans hv
      exact Or.inl (FaberR223.regular_automorphism_completion hn E F hE hU hpath A haut htrans hfree)
    · exact Or.inr (normal_phase E A base htrans harc F hE N hproper hNS hstrict)
  · exact Or.inl (FaberR223.nonarc_completion hn E F hE hU hpath A haut htrans harc)


end FaberR224Derived
namespace FaberR225

open Subgroup

/-- A proper intransitive normal subgroup whose orbits collapse both outgoing
neighbors forces a common phase, even when its action is semiregular. -/
theorem normal_collapsed_phase {n : ℕ} (hn : 0 < n)
    (E : Fin n → Fin n → Prop)
    (F : Fin 2 → Equiv.Perm (Fin n))
    (hE : ∀ x i, E x (F i x))
    (hconn : ∀ x y, Relation.ReflTransGen E x y)
    (A : Subgroup (Equiv.Perm (Fin n)))
    (haut : ∀ g : A, ∀ x y, E x y ↔ E (g.val x) (g.val y))
    (htrans : ∀ x y, ∃ g : A, g.val x = y)
    (harc : ∀ x y z w, E x y → E z w →
      ∃ g : A, g.val x = z ∧ g.val y = w)
    (N : Subgroup A) [hN : N.Normal]
    (hNi : ¬ ∀ x y : Fin n, ∃ g : N, g.val.val x = y)
    (hNmove : ∃ (g : N) (x : Fin n), g.val.val x ≠ x)
    (hlocal : ∀ a b c, E a b → E a c → ∃ t : N, t.val.val b = c) :
    ∃ k m : ℕ, 1 < k ∧ k < n ∧ 1 < m ∧
      ∃ (e : Fin n ≃ Fin k × Fin m) (q : Equiv.Perm (Fin k)),
        ∀ i x, (e (F i x)).1 = q (e x).1 := by
  classical
  let base : Fin n := ⟨0,hn⟩
  -- Define the kernel of the induced action on the set of N-orbits explicitly.
  let K : Subgroup A :=
    { carrier := {a | ∀ x : Fin n, ∃ t : N, t.val.val x = a.val x}
      one_mem' := by
        intro x
        exact ⟨1,rfl⟩
      mul_mem' := by
        intro a b ha hb x
        obtain ⟨s,hs⟩ := hb x
        obtain ⟨t,ht⟩ := ha (b.val x)
        refine ⟨t*s,?_⟩
        change t.val.val (s.val.val x) = a.val (b.val x)
        rw [hs,ht]
      inv_mem' := by
        intro a ha x
        obtain ⟨s,hs⟩ := ha (a.val.symm x)
        refine ⟨s⁻¹,?_⟩
        change s.val.val.symm x = a.val.symm x
        apply s.val.val.injective
        simpa only [Equiv.apply_symm_apply] using hs.symm }
  have hKnormal : K.Normal := by
    constructor
    intro a ha p x
    obtain ⟨s,hs⟩ := ha (p.val.symm x)
    refine ⟨⟨p*s.val*p⁻¹,hN.conj_mem s.val s.property p⟩,?_⟩
    change p.val (s.val.val (p.val.symm x)) = p.val (a.val (p.val.symm x))
    rw [hs]
  letI := hKnormal
  have hNK : N ≤ K := by
    intro a ha x
    exact ⟨⟨a,ha⟩,rfl⟩
  have hSK : MulAction.stabilizer A base ≤ K := by
    intro a ha x
    have hfix : a.val base = base := ha
    have hpath := hconn base x
    induction hpath with
    | refl => exact ⟨1,by simp [hfix]⟩
    | @tail b c hxb hbc ih =>
      obtain ⟨s,hs⟩ := ih
      have hsbc : E (a.val b) (s.val.val c) := by
        simpa only [hs] using (haut s.val b c).mp hbc
      have habc : E (a.val b) (a.val c) := (haut a b c).mp hbc
      obtain ⟨t,ht⟩ := hlocal (a.val b) (s.val.val c) (a.val c) hsbc habc
      exact ⟨t*s, by change t.val.val (s.val.val c) = a.val c; exact ht⟩
  have hKproper : K ≠ ⊤ := by
    intro he
    apply hNi
    intro a b
    obtain ⟨p,hp⟩ := htrans a b
    have hpK : p ∈ K := by rw [he]; trivial
    obtain ⟨t,ht⟩ := hpK a
    exact ⟨t,ht.trans hp⟩
  have hKstrict : ¬ K ≤ MulAction.stabilizer A base := by
    intro hKS
    obtain ⟨g,y,hy⟩ := hNmove
    obtain ⟨p,hp⟩ := htrans base y
    let a : A := p⁻¹*g.val*p
    have haN : a ∈ N := by
      simpa only [a,inv_inv] using hN.conj_mem g.val g.property p⁻¹
    have hfix : a.val base = base := hKS (hNK haN)
    change p.val.symm (g.val.val (p.val base)) = base at hfix
    rw [hp] at hfix
    exact hy ((p.val.symm_apply_eq.mp hfix).trans hp)
  exact FaberR224Derived.normal_phase E A base htrans harc F hE K hKproper hSK hKstrict


/-- With two distinct legal factors, any proper nontrivial normal intransitive
subgroup which has a nontrivial point stabilizer forces a common phase. -/
theorem normal_nonfree_phase {n : ℕ} (hn : 0 < n)
    (E : Fin n → Fin n → Prop)
    (F : Fin 2 → Equiv.Perm (Fin n))
    (hE : ∀ x i, E x (F i x))
    (hU : ∀ x y, E x y → ∃! i, F i x = y)
    (hconn : ∀ x y, Relation.ReflTransGen E x y)
    (A : Subgroup (Equiv.Perm (Fin n)))
    (haut : ∀ g : A, ∀ x y, E x y ↔ E (g.val x) (g.val y))
    (htrans : ∀ x y, ∃ g : A, g.val x = y)
    (N : Subgroup A) [hN : N.Normal]
    (hNi : ¬ ∀ x y : Fin n, ∃ g : N, g.val.val x = y)
    (hNnonfree : ∃ (g : N) (x : Fin n), g.val.val x = x ∧ g ≠ 1) :
    ∃ k m : ℕ, 1 < k ∧ k < n ∧ 1 < m ∧
      ∃ (e : Fin n ≃ Fin k × Fin m) (q : Equiv.Perm (Fin k)),
        ∀ i x, (e (F i x)).1 = q (e x).1 := by
  classical
  let base : Fin n := ⟨0, hn⟩
  obtain ⟨g,x,hgx,hg1⟩ := hNnonfree
  have hgm : ∃ y : Fin n, g.val.val y ≠ y := by
    by_contra hh
    push_neg at hh
    apply hg1
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    exact hh
  have hstep : ∃ u v : Fin n, E u v ∧ g.val.val u = u ∧ g.val.val v ≠ v := by
    by_contra hh
    have hfixall : ∀ y, g.val.val y = y := by
      intro y
      induction hconn x y with
      | refl => exact hgx
      | @tail u v hxu huv ih =>
        by_contra hv
        exact hh ⟨u,v,huv,ih,hv⟩
    obtain ⟨y,hy⟩ := hgm
    exact hy (hfixall y)
  obtain ⟨u,v,huv,hgu,hgv⟩ := hstep
  have huv' : E u (g.val.val v) := by
    simpa only [hgu] using (haut g.val u v).mp huv
  -- Conjugating the locally nontrivial N-fixer to any vertex puts
  -- the two distinct outgoing neighbours in a single N-orbit.
  have hlocal : ∀ a b c, E a b → E a c → ∃ t : N, t.val.val a = a ∧ t.val.val b = c := by
    intro a b c hab hac
    obtain ⟨p,hpa⟩ := htrans u a
    let t : A := p * g.val * p⁻¹
    have htN : t ∈ N := hN.conj_mem g.val g.property p
    let z := p.val v
    have hz : E a z := by
      simpa only [hpa] using (haut p u v).mp huv
    have hta : t.val a = a := by
      change p.val (g.val.val (p.val.symm a)) = a
      rw [← hpa,Equiv.symm_apply_apply,hgu]
    have htz : t.val z ≠ z := by
      intro hb
      change p.val (g.val.val (p.val.symm (p.val v))) = p.val v at hb
      rw [Equiv.symm_apply_apply] at hb
      exact hgv (p.val.injective hb)
    have hEt : E a (t.val z) := by
      simpa only [hta] using (haut t a z).mp hz
    have hpair : ∀ y, E a y → y = z ∨ y = t.val z := by
      intro y hy
      obtain ⟨i,hi,_⟩ := hU a z hz
      obtain ⟨j,hj,_⟩ := hU a (t.val z) hEt
      obtain ⟨k,hk,_⟩ := hU a y hy
      have hij : i ≠ j := by
        intro he
        exact htz (hj.symm.trans ((congrArg (fun t => F t a) he).symm.trans hi))
      have hcases : ∀ i j k : Fin 2, i ≠ j → k = i ∨ k = j := by decide
      rcases hcases i j k hij with he|he
      · exact Or.inl (hk.symm.trans ((congrArg (fun t => F t a) he).trans hi))
      · exact Or.inr (hk.symm.trans ((congrArg (fun t => F t a) he).trans hj))
    rcases hpair b hab with hb | hb <;> rcases hpair c hac with hc | hc
    · exact ⟨1,rfl,by simpa using hb.trans hc.symm⟩
    · exact ⟨⟨t,htN⟩,hta,by simpa only [hb] using hc.symm⟩
    · refine ⟨(⟨t,htN⟩ : N)⁻¹,?_,?_⟩
      · change t.val.symm a = a
        exact (t.val.symm_apply_eq.mpr hta.symm)
      · change t.val.symm b = c
        rw [hb,Equiv.symm_apply_apply,hc]
    · exact ⟨1,rfl,by simpa using hb.trans hc.symm⟩
  have harc : ∀ a b c d, E a b → E c d →
      ∃ q : A, q.val a = c ∧ q.val b = d := by
    intro a b c d hab hcd
    obtain ⟨p,hp⟩ := htrans a c
    have hpab : E c (p.val b) := by
      simpa only [hp] using (haut p a b).mp hab
    obtain ⟨s,hs,hs'⟩ := hlocal c (p.val b) d hpab hcd
    refine ⟨s.val*p,?_,?_⟩
    · change s.val.val (p.val a) = c
      rw [hp,hs]
    · exact hs'
  exact normal_collapsed_phase hn E F hE hconn A haut htrans harc N hNi
    (by obtain ⟨y,hy⟩ := hgm; exact ⟨g,y,hy⟩)
    (fun a b c hab hac => by
      obtain ⟨s,_,hs⟩ := hlocal a b c hab hac
      exact ⟨s,hs⟩)

/-- In the no-common-phase residual, every intransitive normal subgroup
is semiregular and its orbit partition never identifies the two successors.
This is a local normal-cover obstruction, without solvability or order restrictions. -/
theorem residual_normal_fibers {n : ℕ} (hn : 0 < n)
    (E : Fin n → Fin n → Prop)
    (F : Fin 2 → Equiv.Perm (Fin n))
    (hE : ∀ x i, E x (F i x))
    (hU : ∀ x y, E x y → ∃! i, F i x = y)
    (hconn : ∀ x y, Relation.ReflTransGen E x y)
    (A : Subgroup (Equiv.Perm (Fin n)))
    (haut : ∀ g : A, ∀ x y, E x y ↔ E (g.val x) (g.val y))
    (htrans : ∀ x y, ∃ g : A, g.val x = y)
    (harc : ∀ x y z w, E x y → E z w →
      ∃ g : A, g.val x = z ∧ g.val y = w)
    (N : Subgroup A) [hN : N.Normal]
    (hNi : ¬ ∀ x y : Fin n, ∃ g : N, g.val.val x = y)
    (hnoPhase : ¬ ∃ k m : ℕ, 1 < k ∧ k < n ∧ 1 < m ∧
      ∃ (e : Fin n ≃ Fin k × Fin m) (q : Equiv.Perm (Fin k)),
        ∀ i x, (e (F i x)).1 = q (e x).1) :
    (∀ (g : N) (x : Fin n), g.val.val x = x → g = 1) ∧
    (∀ x, ¬ ∃ g : N, g.val.val (F 0 x) = F 1 x) := by
  classical
  constructor
  · intro g x hx
    by_contra hg
    exact hnoPhase (normal_nonfree_phase hn E F hE hU hconn A haut htrans N hNi
      ⟨g,x,hx,hg⟩)
  · intro x hx
    obtain ⟨g,hg⟩ := hx
    have hneq : F 0 x ≠ F 1 x := by
      intro he
      obtain ⟨i,hi,huniq⟩ := hU x (F 0 x) (hE x 0)
      have h0 := huniq 0 rfl
      have h1 := huniq 1 he.symm
      exact (by decide : (0 : Fin 2) ≠ 1) (h0.trans h1.symm)
    have hNmove : ∃ (t : N) (y : Fin n), t.val.val y ≠ y :=
      ⟨g,F 0 x,fun he => hneq (he.symm.trans hg)⟩
    apply hnoPhase
    apply normal_collapsed_phase hn E F hE hconn A haut htrans harc N hNi hNmove
    intro a b c hab hac
    obtain ⟨p,hp⟩ := htrans x a
    let z := p.val (F 0 x)
    let w := p.val (F 1 x)
    let t : A := p*g.val*p⁻¹
    have htN : t ∈ N := hN.conj_mem g.val g.property p
    have htw : t.val z = w := by
      change p.val (g.val.val (p.val.symm (p.val (F 0 x)))) = p.val (F 1 x)
      rw [Equiv.symm_apply_apply,hg]
    have hz : E a z := by simpa only [hp] using (haut p x (F 0 x)).mp (hE x 0)
    have hw : E a w := by simpa only [hp] using (haut p x (F 1 x)).mp (hE x 1)
    have hzw : z ≠ w := fun he => hneq (p.val.injective he)
    have hpair : ∀ y, E a y → y = z ∨ y = w := by
      intro y hy
      obtain ⟨i,hi,_⟩ := hU a z hz
      obtain ⟨j,hj,_⟩ := hU a w hw
      obtain ⟨k,hk,_⟩ := hU a y hy
      have hij : i ≠ j := by
        intro he
        exact hzw (hi.symm.trans ((congrArg (fun t => F t a) he).trans hj))
      have hcases : ∀ i j k : Fin 2, i ≠ j → k = i ∨ k = j := by decide
      rcases hcases i j k hij with he|he
      · exact Or.inl (hk.symm.trans ((congrArg (fun t => F t a) he).trans hi))
      · exact Or.inr (hk.symm.trans ((congrArg (fun t => F t a) he).trans hj))
    rcases hpair b hab with hb | hb <;> rcases hpair c hac with hc | hc
    · exact ⟨1,by simpa using hb.trans hc.symm⟩
    · exact ⟨⟨t,htN⟩,by rw [hb,hc]; exact htw⟩
    · refine ⟨(⟨t,htN⟩ : N)⁻¹,?_⟩
      change t.val.symm b = c
      rw [hb,← htw,Equiv.symm_apply_apply,hc]
    · exact ⟨1,by simpa using hb.trans hc.symm⟩

end FaberR225
namespace FaberR227

theorem subgroup_card_lt {G : Type*} [Group G] [Finite G]
    (K B : Subgroup G) (hKB : K ≤ B) (hne : K ≠ B) :
    Nat.card K < Nat.card B := by
  have hs : (K : Set G) ⊂ (B : Set G) :=
    lt_of_le_of_ne hKB (fun h => hne (SetLike.coe_injective h))
  exact (Set.toFinite (B : Set G)).card_lt_card hs

/-- Pick a cardinality-minimal member of any inhabited subgroup family. -/
theorem exists_min_card_subgroup {G : Type*} [Group G] [Finite G]
    (P : Subgroup G → Prop) (hex : ∃ B, P B) :
    ∃ B, P B ∧ ∀ K, P K → K ≤ B → K = B := by
  classical
  obtain ⟨B,hB⟩ := hex
  have hExist : ∃ m : ℕ, ∃ K : Subgroup G, P K ∧ Nat.card K = m :=
    ⟨Nat.card B,B,hB,rfl⟩
  obtain ⟨M,hM,hcard⟩ := Nat.find_spec hExist
  refine ⟨M,hM,?_⟩
  intro K hK hKM
  by_contra hne
  have hlt := subgroup_card_lt K M hKM hne
  rw [hcard] at hlt
  exact Nat.find_min hExist hlt ⟨K,hK,rfl⟩

end FaberR227

namespace FaberR229

open Subgroup

/-- The subgroup H acts transitively on the left cosets of S exactly
when every ambient element is a product of an H-element and an S-element. -/
def coversCosets {G : Type*} [Group G] (H S : Subgroup G) : Prop :=
  ∀ g : G, ∃ h : H, ∃ s : S, h.val*s.val=g

/-- Abstract inclusion-minimal transitivity of the coset action. -/
def minimalCosetTransitive {G : Type*} [Group G] (S : Subgroup G) : Prop :=
  ∀ H : Subgroup G, coversCosets H S → H = ⊤

/-- The coset-product characterization follows from an actual transitive
action. No faithfulness or finiteness is needed here. -/
theorem coversCosets_of_transitive_action {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (x : X) (htrans : ∀ y : X,∃ h:H,h.val • x=y) :
    coversCosets H (MulAction.stabilizer G x) := by
  intro g
  obtain ⟨h,hh⟩ := htrans (g • x)
  have hs : h.val⁻¹*g ∈ MulAction.stabilizer G x := by
    change (h.val⁻¹*g) • x=x
    rw [mul_smul,←hh,inv_smul_smul]
  refine ⟨h,⟨h.val⁻¹*g,hs⟩,?_⟩
  change h.val*(h.val⁻¹*g)=g
  rw [←mul_assoc,mul_inv_cancel,one_mul]

/-- Conversely, coset-product coverage forces H to be transitive on a
transitive ambient orbit. -/
theorem transitive_action_of_coversCosets {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (x : X) (hG : ∀ y:X,∃ g:G,g • x=y)
    (hc : coversCosets H (MulAction.stabilizer G x)) :
    ∀ y:X,∃ h:H,h.val • x=y := by
  intro y
  obtain ⟨g,hg⟩ := hG y
  obtain ⟨h,s,he⟩ := hc g
  have hs : s.val • x=x := s.property
  refine ⟨h,?_⟩
  rw [←he,mul_smul,hs] at hg
  exact hg

/-- If the subgroup indices are coprime, the corresponding left coset
projection from P is surjective. In particular P covers all S-cosets.
This requires no normality. -/
theorem coversCosets_of_coprime_indices {G : Type*} [Group G] [Finite G]
    (P S : Subgroup G) (hc : Nat.Coprime S.index P.index) :
    coversCosets P S := by
  have hmult : S.relIndex P * P.index = (S⊓P).index := by
    rw [← Subgroup.inf_relIndex_right S P]
    exact Subgroup.relIndex_mul_index inf_le_right
  have hd : S.index ∣ S.relIndex P * P.index := by
    rw [hmult]
    exact Subgroup.index_dvd_of_le inf_le_left
  have hdiv : S.index ∣ S.relIndex P := hc.dvd_mul_right.mp hd
  have hrpos : 0 < S.relIndex P := by
    exact Nat.pos_of_ne_zero ((S.subgroupOf P).index_ne_zero_of_finite)
  have hle : S.relIndex P ≤ S.index := by
    rw [← S.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top
      (by simpa only [Subgroup.relIndex_top_right] using S.index_ne_zero_of_finite)
  have hcard : S.relIndex P=S.index := le_antisymm hle (Nat.le_of_dvd hrpos hdiv)
  let e := Subgroup.quotientSubgroupOfEmbeddingOfLE S (show P ≤ (⊤:Subgroup G) from le_top)
  have hecard : Nat.card (P ⧸ S.subgroupOf P)=Nat.card ((⊤:Subgroup G) ⧸ S.subgroupOf ⊤) := by
    change S.relIndex P=S.relIndex ⊤
    rw [S.relIndex_top_right,hcard]
  have hes : Function.Surjective e :=
    ((Nat.bijective_iff_injective_and_card e).mpr ⟨e.injective,hecard⟩).2
  intro g
  let gtop : (⊤:Subgroup G) := ⟨g,trivial⟩
  obtain ⟨q,hq⟩ := hes (gtop : (⊤:Subgroup G) ⧸ S.subgroupOf ⊤)
  let a : P := Quotient.out q
  have haq : (a : P ⧸ S.subgroupOf P)=q := Quotient.out_eq q
  rw [←haq] at hq
  have hq' := Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk
    S (show P ≤ (⊤:Subgroup G) from le_top) a
  have he : ((Subgroup.inclusion (show P ≤ (⊤:Subgroup G) from le_top) a : (⊤:Subgroup G)) :
      (⊤:Subgroup G) ⧸ S.subgroupOf ⊤)=(gtop : (⊤:Subgroup G) ⧸ S.subgroupOf ⊤) :=
    hq'.symm.trans hq
  have hs' : (Subgroup.inclusion (show P ≤ (⊤:Subgroup G) from le_top) a)⁻¹*gtop ∈ S.subgroupOf ⊤ := QuotientGroup.eq.mp he
  have hs : a.val⁻¹*g ∈ S := hs'
  refine ⟨a,⟨a.val⁻¹*g,hs⟩,?_⟩
  change a.val*(a.val⁻¹*g)=g
  rw [←mul_assoc,mul_inv_cancel,one_mul]

/-- Prime-power degree forces EVERY Sylow subgroup of that prime to be
transitive on the cosets, not just a specially chosen Sylow. -/
theorem prime_power_index_sylow_covers {G : Type*} [Group G] [Finite G]
    (S : Subgroup G) {p a : ℕ} (hp : p.Prime) (hindex : S.index=p^a)
    (P : Sylow p G) :
    coversCosets (P : Subgroup G) S := by
  letI : Fact p.Prime := ⟨hp⟩
  apply coversCosets_of_coprime_indices
  rw [hindex]
  exact (hp.coprime_pow_of_not_dvd P.not_dvd_index).symm

/-- Inclusion-minimal transitivity descends through every surjective
homomorphism. No normal-cover assumptions are needed for this part. -/
theorem minimalCosetTransitive_map {G Q : Type*} [Group G] [Group Q]
    (S : Subgroup G) (hmin : minimalCosetTransitive S)
    (φ : G →* Q) (hφ : Function.Surjective φ) :
    minimalCosetTransitive (S.map φ) := by
  intro H hcover
  let K := H.comap φ
  have hK : coversCosets K S := by
    intro g
    obtain ⟨h,s,he⟩ := hcover (φ g)
    obtain ⟨s₀,hs₀,hφs⟩ := s.property
    let k := g*s₀⁻¹
    have hkφ : φ k=h.val := by
      change φ (g*s₀⁻¹)=h.val
      rw [map_mul,map_inv,hφs,←he,mul_assoc,mul_inv_cancel,mul_one]
    have hk : k ∈ K := by
      change φ k ∈ H
      rw [hkφ]
      exact h.property
    refine ⟨⟨k,hk⟩,⟨s₀,hs₀⟩,?_⟩
    change (g*s₀⁻¹)*s₀=g
    rw [mul_assoc,inv_mul_cancel,mul_one]
  have hKtop : K=⊤ := hmin K hK
  apply top_unique
  intro q _
  obtain ⟨g,rfl⟩ := hφ q
  have hg : g ∈ K := by rw [hKtop]; trivial
  exact hg

/-- A quotient of a perfect group is perfect. -/
theorem perfect_of_surjective {G Q : Type*} [Group G] [Group Q]
    (hperf : commutator G=⊤) (φ : G →* Q) (hφ : Function.Surjective φ) :
    commutator Q=⊤ := by
  have h := map_derivedSeries_eq hφ 1
  simp only [derivedSeries_one] at h
  rw [hperf,Subgroup.map_top_of_surjective φ hφ] at h
  exact h.symm

/-- A finite perfect group with inclusion-minimal coset transitivity
cannot have a nontrivial prime-power coset degree. Sylow transitivity
would make the entire group a p-group, hence solvable; perfection then
forces it trivial. -/
theorem minimal_perfect_not_prime_power_index {G : Type*} [Group G] [Finite G]
    (S : Subgroup G) (hmin : minimalCosetTransitive S)
    (hperf : commutator G=⊤) (hn : 1<S.index)
    {p a : ℕ} (hp : p.Prime) :
    S.index ≠ p^a := by
  classical
  intro hidx
  letI : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.choice (show Nonempty (Sylow p G) from inferInstance)
  have hPtop : (P : Subgroup G)=⊤ :=
    hmin P (prime_power_index_sylow_covers S hp hidx P)
  letI : Group.IsNilpotent P := P.isPGroup'.isNilpotent
  have hPs : Function.Surjective (P : Subgroup G).subtype := by
    intro g
    exact ⟨⟨g,by rw [hPtop]; trivial⟩,rfl⟩
  letI : Group.IsSolvable G := Group.isSolvable_of_surjective hPs
  have hd : ∀ n : ℕ,derivedSeries G n=⊤ := by
    intro n
    induction n with
    | zero => exact derivedSeries_zero G
    | succ n ih =>
      rw [derivedSeries_succ,ih]
      exact hperf
  obtain ⟨b,hb⟩ := Group.IsSolvable.solvable (G:=G)
  have hG : (⊤:Subgroup G)=⊥ := (hd b).symm.trans hb
  have hS : S=⊤ := le_antisymm le_top (by rw [hG]; exact bot_le)
  rw [hS,Subgroup.index_top] at hn
  exact (lt_irrefl 1) hn

/-- A semiregular normal subgroup has disjoint point-stabilizer intersection.
For disjoint N,S the degree of the normal quotient coset action is the
original degree divided by |N|, proved as an exact integer product identity. -/
theorem disjoint_normal_quotient_index {G : Type*} [Group G] [Finite G]
    (N S : Subgroup G) [N.Normal] (hdis : Disjoint N S) :
    Nat.card N * (S.map (QuotientGroup.mk' N)).index = S.index := by
  let φ := QuotientGroup.mk' N
  let f : S → S.map φ := fun s => ⟨φ s.val,⟨s.val,s.property,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      have hq : φ a.val=φ b.val := congrArg Subtype.val he
      have hN : a.val⁻¹*b.val ∈ N := QuotientGroup.eq.mp hq
      have hS : a.val⁻¹*b.val ∈ S := S.mul_mem (S.inv_mem a.property) b.property
      have h1 : a.val⁻¹*b.val=1 := Subgroup.mem_bot.mp (hdis.le_bot ⟨hN,hS⟩)
      exact Subtype.ext (inv_mul_eq_one.mp h1)
    · rintro ⟨q,⟨g,hg,rfl⟩⟩
      exact ⟨⟨g,hg⟩,rfl⟩
  have hcard : Nat.card (S.map φ) = Nat.card S := (Nat.card_eq_of_bijective f hf).symm
  have heq : Nat.card S * (Nat.card N * (S.map φ).index)=Nat.card S * S.index := by
    calc
      Nat.card S * (Nat.card N * (S.map φ).index) =
          Nat.card N * (Nat.card (S.map φ) * (S.map φ).index) := by rw [hcard]; ac_rfl
      _ = Nat.card N * Nat.card (G ⧸ N) := by rw [(S.map φ).card_mul_index]
      _ = Nat.card G := N.card_mul_index
      _ = Nat.card S * S.index := S.card_mul_index.symm
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos heq

/-- In any minimal perfect action, a disjoint normal subgroup with
nontrivial quotient coset degree cannot have prime-power quotient degree. -/
theorem minimal_perfect_normal_quotient_not_prime_power
    {G : Type*} [Group G] [Finite G]
    (S N : Subgroup G) [N.Normal]
    (hmin : minimalCosetTransitive S) (hperf : commutator G=⊤)
    (hn : 1<(S.map (QuotientGroup.mk' N)).index)
    {p a : ℕ} (hp : p.Prime) :
    (S.map (QuotientGroup.mk' N)).index ≠ p^a :=
  minimal_perfect_not_prime_power_index (S.map (QuotientGroup.mk' N))
    (minimalCosetTransitive_map S hmin _ (QuotientGroup.mk'_surjective N))
    (perfect_of_surjective hperf _ (QuotientGroup.mk'_surjective N)) hn hp

/-- Quotient coset degree one is equivalent to the normal subgroup
covering the original cosets; this connects minimality to nontrivial degree. -/
theorem normal_quotient_index_one_covers {G : Type*} [Group G]
    (S N : Subgroup G) [N.Normal]
    (hidx : (S.map (QuotientGroup.mk' N)).index=1) :
    coversCosets N S := by
  intro g
  let φ := QuotientGroup.mk' N
  have htop : S.map φ=⊤ := Subgroup.index_eq_one.mp hidx
  have hg : φ g ∈ S.map φ := by rw [htop]; trivial
  obtain ⟨s,hs,he⟩ := hg
  have hn : g*s⁻¹ ∈ N := by
    have hk : φ (g*s⁻¹)=1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff _).mp hk
  refine ⟨⟨g*s⁻¹,hn⟩,⟨s,hs⟩,?_⟩
  change (g*s⁻¹)*s=g
  rw [mul_assoc,inv_mul_cancel,mul_one]


end FaberR229

-- Credit: @TheBeems
theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n hn A T E V G S hconn hvt hVF hnoProof hnoCompact
  obtain ⟨F,hFV⟩ := hVF
  let Aut : Subgroup T :=
    { carrier := {g | ∀ x y,E x y ↔ E (g x) (g y)}
      one_mem' := by
        intro x y
        rfl
      mul_mem' := by
        intro g h hg hh x y
        exact (hh x y).trans (hg (h x) (h y))
      inv_mem' := by
        intro g hg x y
        have hh := (hg (g⁻¹ x) (g⁻¹ y)).symm
        change E (g (g.symm x)) (g (g.symm y)) ↔ E (g.symm x) (g.symm y) at hh
        rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hh
        exact hh }
  have hAut : S Aut := by
    constructor
    · intro g x y
      exact g.property x y
    · intro x y
      obtain ⟨g,hxy,hg⟩ := hvt x y
      exact ⟨⟨g,fun u v => (hg u v).symm⟩,hxy⟩
  obtain ⟨B,hSB,hmin⟩ := FaberR227.exists_min_card_subgroup S ⟨Aut,hAut⟩
  have hnoCommon : ¬ ∃ k m : ℕ, 1 < k ∧ k < n ∧ 1 < m ∧
      ∃ (e : A ≃ Fin k × Fin m) (q : Equiv.Perm (Fin k)),
        ∀ i x, (e (F i x)).1 = q (e x).1 := by
    rintro ⟨k,m,hk,hkn,hm,e,q,hφ⟩
    exact hnoCompact ⟨F,hFV,k,m,hk,hkn,hm,e,q,fun i x=>Or.inr (hφ i x),0,hφ 0⟩
  have hProper (K : Subgroup B) (hK : K ≠ ⊤) :
      ¬ ∀ x y : A,∃ g : K,g.val.val x=y := by
    intro htrans
    let L := K.map B.subtype
    have hLB : L ≤ B := by
      rintro a ⟨g,hg,rfl⟩
      exact g.property
    have hSL : S L := by
      constructor
      · intro a x y
        exact hSB.1 ⟨a.val,hLB a.property⟩ x y
      · intro x y
        obtain ⟨g,hg⟩ := htrans x y
        exact ⟨⟨g.val.val,⟨g.val,g.property,rfl⟩⟩,hg⟩
    have hL := hmin L hSL hLB
    apply hK
    apply (Subgroup.map_subtype_inj (H:=B)).mp
    rw [←MonoidHom.range_eq_map,Subgroup.range_subtype]
    exact hL
  have hperf : commutator B = ⊤ := by
    by_contra hnp
    rcases FaberR224Derived.not_derived_transitive (by omega) E F hFV.1 hFV.2 hconn
        B hSB.1 hSB.2 (hProper (commutator B) hnp) with h|h
    · obtain ⟨P,hp,hpu,R,hR⟩ := h
      exact hnoProof ⟨P,⟨hp,hpu⟩,R,hR⟩
    · exact hnoCommon h
  have harc : ∀ x y z w,E x y → E z w → ∃ g:B,g.val x=z∧g.val y=w := by
    by_contra hh
    obtain ⟨P,hp,hpu,R,hR⟩ :=
      FaberR223.nonarc_completion (by omega) E F hFV.1 hFV.2 hconn B hSB.1 hSB.2 hh
    exact hnoProof ⟨P,⟨hp,hpu⟩,R,hR⟩
  refine ⟨B,hSB,hperf,fun K hKB hSK => hmin K hSK hKB,harc,?_⟩
  intro N hN hNb hNt
  letI := hN
  have hfree := (FaberR225.residual_normal_fibers (by omega) E F hFV.1 hFV.2
      hconn B hSB.1 hSB.2 harc N (hProper N hNt) hnoCommon).1
  refine ⟨hfree,?_⟩
  let x : A := ⟨0,by omega⟩
  let S0 := MulAction.stabilizer B x
  have hG : ∀ y : A,∃ g:B,g • x=y := hSB.2 x
  have hmin0 : FaberR229.minimalCosetTransitive S0 := by
    intro K hk
    have hK := FaberR229.transitive_action_of_coversCosets K x hG hk
    have htrans : ∀ u v:A,∃ g:K,g.val.val u=v := by
      intro u v
      obtain ⟨g,hg⟩ := hK u
      obtain ⟨h,hh⟩ := hK v
      refine ⟨h*g⁻¹,?_⟩
      change h.val.val (g.val.val.symm u)=v
      change g.val.val x=u at hg
      change h.val.val x=v at hh
      rw [←hg,Equiv.symm_apply_apply,hh]
    by_contra hne
    exact hProper K hne htrans
  have hidx : S0.index=n := by
    let e := MulAction.orbitEquivQuotientStabilizer B x
    have horbit : ∀ y:A,y∈MulAction.orbit B x := hG
    let e' : A ≃ MulAction.orbit B x :=
      { toFun := fun y => ⟨y,horbit y⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc
      S0.index = Nat.card (B ⧸ S0) := rfl
      _ = Nat.card A := Nat.card_congr (e.symm.trans e'.symm)
      _ = n := Nat.card_fin n
  have hdis : Disjoint N S0 := by
    rw [disjoint_iff_inf_le]
    intro g hg
    have hgfix : g • x=x := hg.2
    have h1 := hfree ⟨g,hg.1⟩ x hgfix
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val h1)
  have hqidx : 1 < (S0.map (QuotientGroup.mk' N)).index := by
    have hpos : 0 < (S0.map (QuotientGroup.mk' N)).index :=
      Nat.pos_of_ne_zero ((S0.map (QuotientGroup.mk' N)).index_ne_zero_of_finite)
    by_contra hh
    have h1 : (S0.map (QuotientGroup.mk' N)).index=1 := by omega
    exact hNt (hmin0 N (FaberR229.normal_quotient_index_one_covers S0 N h1))
  rintro ⟨p,a,hp,he⟩
  have hprod := (FaberR229.disjoint_normal_quotient_index N S0 hdis).trans hidx
  have hqeq : (S0.map (QuotientGroup.mk' N)).index = p^a :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos (hprod.trans he)
  exact FaberR229.minimal_perfect_normal_quotient_not_prime_power S0 N hmin0 hperf hqidx hp hqeq
