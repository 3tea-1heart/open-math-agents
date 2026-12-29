import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H2.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H2
-- Credit: @William7743

/-!
# Generic spreading and the incidence relation

This is a conditional reduction of the hyperplane rank bound. Original
statement by @Hennyrick, reductions by @zxcipo753, @Falcury and
@William7743. Apache-2.0.

Use the universal incidence correspondence in the Segre product of X
and the space of hyperplanes. R q is the highest fibre moment: cap by a
degree 2n cocycle on the dual projective space and project to X. Its
formula below only uses the registered chains and face maps.

H1 is the open spreading assertion. For a dense set of hyperplanes,
each support in a section should spread to one algebraic support in
the incidence correspondence. Only the resulting classes in X are
prescribed. The support is chosen before the cycle and the cocycle.

H2 concerns arbitrary correspondences, with no density hypothesis.
All highest moments land, modulo boundaries, in a common subspace
of dimension at most the supported rank one step up. A separate proof
uses the conjugate diagonal, the Kunneth decomposition of projective
space and localization of caps on algebraic supports.

This does not assume that any supported class moves to a hyperplane.
The spread sought in H1 starts with a cycle already on a section.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1
open Set Submodule Module OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators

/-- Extension of continuous top cycles over very general sections. -/
def H1 : Prop :=
  ∀ n p X, SmoothProj n (2*p+1) X → ∀ N (e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1)),
  let P := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x}
  let I := {u : HSpace N | ∃ a b : Fin (n+1) → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ projPt a ∈ X ∧
    (∑ i, b i * a i) = 0 ∧ ∀ i j, u (i,j) = projPt a ((e i).1,(e j).1) * projPt b ((e i).2,(e j).2)}
  let f : C(HSpace N,HSpace n) := ⟨fun x a => ∑ j, x (e.symm (a.1,j),e.symm (a.2,j)),by fun_prop⟩
  let g : C(HSpace N,HSpace n) := ⟨fun x b => ∑ i, x (e.symm (i,b.1),e.symm (i,b.2)),by fun_prop⟩
  let d := 2*(p+n)
  let face := fun j (h : Fin (j+1) → Fin (d+1)) =>
    (⟨_root_.stdSimplex.map h,_root_.stdSimplex.continuous_map h⟩ : C(BarySimplex j,BarySimplex d))
  let a := face (2*n) (fun i => ⟨i.val,by omega⟩)
  let b := face (2*p) (fun i => ⟨2*n+i.val,by omega⟩)
  let R := fun q : Dual ℚ (Chain (2*n) (HSpace n)) =>
    Finsupp.linearCombination ℚ (fun s : Simplex d (HSpace N) =>
      Finsupp.single (f.comp (s.comp b)) (q (Finsupp.single (g.comp (s.comp a)) 1)))
  let H := fun l : Fin (n+1) → ℂ => {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x ∧ (∑ i,l i*z i) = 0}
  ∃ D, Dense D ∧ ∀ l ∈ D, ∀ Z ⊆ X ∩ H l, SmallSupport n p Z →
    ∃ W ⊆ I, SmallSupport N (p+n) W ∧
    ∀ q : Dual ℚ (Chain (2*n) (HSpace n)), (∀ b, ChainIn P b → q (boundary (2*n) b) = 0) →
    (¬∀ c, ChainIn P c → IsCycle c → q c = 0) →
    ∀ c : Chain (2*p) (HSpace n), ChainIn Z c → IsCycle c →
      ∃ w, ChainIn W w ∧ IsCycle w ∧ ∃ t, ChainIn X t ∧ boundary (2*p) t = c - R q w

/-- The bound for all supported correspondences in the incidence variety. -/
def H2 : Prop :=
  ∀ n p X, SmoothProj n (2*p+1) X → ∀ N (e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1)),
  let P := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x}
  let I := {u : HSpace N | ∃ a b : Fin (n+1) → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ projPt a ∈ X ∧
    (∑ i, b i * a i) = 0 ∧ ∀ i j, u (i,j) = projPt a ((e i).1,(e j).1) * projPt b ((e i).2,(e j).2)}
  let f : C(HSpace N,HSpace n) := ⟨fun x a => ∑ j, x (e.symm (a.1,j),e.symm (a.2,j)),by fun_prop⟩
  let g : C(HSpace N,HSpace n) := ⟨fun x b => ∑ i, x (e.symm (i,b.1),e.symm (i,b.2)),by fun_prop⟩
  let d := 2*(p+n)
  let face := fun j (h : Fin (j+1) → Fin (d+1)) =>
    (⟨_root_.stdSimplex.map h,_root_.stdSimplex.continuous_map h⟩ : C(BarySimplex j,BarySimplex d))
  let a := face (2*n) (fun i => ⟨i.val,by omega⟩)
  let b := face (2*p) (fun i => ⟨2*n+i.val,by omega⟩)
  let R := fun q : Dual ℚ (Chain (2*n) (HSpace n)) =>
    Finsupp.linearCombination ℚ (fun s : Simplex d (HSpace N) =>
      Finsupp.single (f.comp (s.comp b)) (q (Finsupp.single (g.comp (s.comp a)) 1)))
  let B := fun k => span ℚ {c : Chain (2*k) (HSpace n) | ∃ t, ChainIn X t ∧ boundary (2*k) t = c}
  let S := B (p+1) ⊔ span ℚ {c : Chain (2*(p+1)) (HSpace n) |
    ∃ Z ⊆ X, SmallSupport n (p+1) Z ∧ ChainIn Z c ∧ IsCycle c}
  ∃ q : Dual ℚ (Chain (2*n) (HSpace n)), (∀ b, ChainIn P b → q (boundary (2*n) b) = 0) ∧
    (¬∀ c, ChainIn P c → IsCycle c → q c = 0) ∧
    ∃ V : Submodule ℚ (Chain (2*p) (HSpace n)), B p ≤ V ∧
      (∀ W ⊆ I, SmallSupport N (p+n) W → ∀ w, ChainIn W w → IsCycle w → R q w ∈ V) ∧
      Module.Finite ℚ (V.map (B p).mkQ) ∧
      finrank ℚ (V.map (B p).mkQ) ≤ finrank ℚ (S.map (B (p+1)).mkQ)

set_option maxHeartbeats 2200000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1.H2 := by
  intro spread test
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1.H2
  intro B S h H G n p X sx
  let N := (n+1)*(n+1)-1
  let e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1) := Fintype.equivOfCardEq (by
    simp only [N,Fintype.card_fin,Fintype.card_prod]
    exact Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega)))
  obtain ⟨D,dense,family⟩ := spread n p X sx N e
  obtain ⟨q,k,u,V,bound,read,finite,rank⟩ := test n p X sx N e
  have inc : (⨆ l ∈ D, G n p X l) ≤ V := by
    apply iSup_le
    intro l
    apply iSup_le
    intro hl
    apply Submodule.span_le.mpr
    rintro c ⟨Z,t,s,i,z⟩
    obtain ⟨W,v,r,lift⟩ := family l hl Z t s
    obtain ⟨w,iw,zw,a,ia,eq⟩ := lift q k u c i z
    have y := read W v r w iw zw
    have b := bound (Submodule.subset_span ⟨a,ia,eq⟩)
    have h := V.add_mem b y
    rw [sub_add_cancel] at h
    exact h
  let : Module.Finite ℚ (V.map (B n p X).mkQ) := finite
  exact ⟨D,dense,(Submodule.finrank_mono (Submodule.map_mono (f:=(B n p X).mkQ) inc)).trans rank⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1
