import OMAReductions.R_mo_395834_R1_H3_R1_H2_R1

/-!
# Round repeated material and interior disk germs

For Nandakumar R's folded-vessel problem, formalized by Vol Case.
Credit: @damred. The first claim is structural: even a coincidence of
interior material labels forces genuine positive-area round patches to
repeat rigidly, unless all interior material already has one ambient
chart. Only on the overlapping drawings does the second claim ask for
separate open germs on strictly interior material disks. The third is a
polygonal-source globalization theorem for arbitrary continuous drawings;
it has no vessel, folding approximation or overlap assumption.
-/
namespace OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1
open OMA.S_mo_395834 Set Topology Metric

def H1 : Prop :=
  ∀(P:Blank)(V:Vessel)(f:C(P.region,Space)),HasCreasePattern P f → range f=V.shell →
    (∃D:OpenPartialHomeomorph Space Space,∀p:P.region,p.val∈interior P.region → flat p.val∈D.source ∧ D (flat p.val)=f p) ∨
    (∃u v:Plane,∃s:ℝ,∃T U:Plane→ᵃⁱ[ℝ]Space,0<s ∧ 2*s<dist u v ∧ T u=U v ∧
       ball u s⊆interior P.region ∧ ball v s⊆interior P.region ∧
       (∀x:P.region,x.val∈ball u s → f x=T x.val) ∧ (∀x:P.region,x.val∈ball v s → f x=U x.val) ∧
       T '' ball u s=U '' ball v s)

def H2 : Prop :=
  ∀(P:Blank)(V:Vessel)(f:C(P.region,Space)),HasCreasePattern P f → range f=V.shell →
   (∃u v:Plane,∃s:ℝ,∃T U:Plane→ᵃⁱ[ℝ]Space,0<s ∧ 2*s<dist u v ∧ T u=U v ∧
       ball u s⊆interior P.region ∧ ball v s⊆interior P.region ∧
       (∀x:P.region,x.val∈ball u s → f x=T x.val) ∧ (∀x:P.region,x.val∈ball v s → f x=U x.val) ∧
       T '' ball u s=U '' ball v s) →
   ∀(c:P.region)(A:Plane→ᵃⁱ[ℝ]Space)(r:ℝ),0<r → ball c.val r⊆interior P.region →
     (∀p:P.region,dist p.val c.val<r → f p=A p.val) →
     (∀e:ℝ,0<e → ∃G:C(P.region,Space),Function.Injective G ∧ ∀p,dist (G p) (f p)<e) →
     ∀K:Set Plane,IsCompact K → K⊆interior P.region → Nonempty (↥K≃ₜP.region) → closedBall c.val (3*r/4)⊆K →
     ∀ε:ℝ,0<ε → ∃O:OpenPartialHomeomorph Space Space,
      (∀p:P.region,p.val∈K → flat p.val∈O.source ∧ dist (O (flat p.val)) (f p)<ε) ∧
      ∀u∈K,u∈ball c.val (3*r/4) → O (flat u)=A u

def H3 : Prop :=
  ∀(P:Blank),(∃g:P.region→Space,HasCreasePattern P g) → ∀(f:C(P.region,Space))(c:P.region)(A:Plane→ᵃⁱ[ℝ]Space)
       (r:ℝ),0<r → ball c.val r⊆interior P.region →
     (∀K:Set Plane,IsCompact K → K⊆interior P.region → Nonempty (↥K≃ₜP.region) → closedBall c.val (3*r/4)⊆K →
     ∀ε:ℝ,0<ε → ∃O:OpenPartialHomeomorph Space Space,
      (∀p:P.region,p.val∈K → flat p.val∈O.source ∧ dist (O (flat p.val)) (f p)<ε) ∧
      ∀u∈K,u∈ball c.val (3*r/4) → O (flat u)=A u) →
     ∀ε:ℝ,0<ε → ∃H:Space≃ₜSpace,(∀u∈ball c.val (3*r/4),H (flat u)=A u) ∧ ∀p:P.region,dist (H (flat p.val)) (f p)<ε

theorem main : H1 → H2 → H3 → OMA.R_mo_395834_R1_H3_R1_H2_R1.H2 := by
  intro alternative localDouble glue P V f crease cover c A r rp inside germ weak ε ep
  apply glue P ⟨f,crease⟩ f c A r rp inside _ ε ep
  rcases alternative P V f crease cover with ⟨D,single⟩ | double
  · intro K _ includeK _ _ η small
    refine ⟨D,?_,?_⟩
    · intro p pk;obtain ⟨dom,rd⟩:=single p (includeK pk)
      exact ⟨dom,by rw [rd,dist_self];exact small⟩
    · intro u uk um
      let p:P.region:=⟨u,interior_subset (includeK uk)⟩
      exact (single p (includeK uk)).2.trans (germ p (show dist u c.val<r from (mem_ball.mp um).trans (by linarith)))
  · exact localDouble P V f crease cover double c A r rp inside germ weak
end OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1
