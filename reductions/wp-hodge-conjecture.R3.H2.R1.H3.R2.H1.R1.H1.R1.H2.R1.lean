import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H1.R1.H2.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H1.R1.H2
-- Credit: @William7743

/-!
# Detection on smooth sources of variable dimension

The original problem is due to @Hennyrick. The preceding reductions
are by @zxcipo753, @Falcury and @William7743.

H1 asks for a test of ordinary rational cohomology. A class of the
smooth ambient variety detected on the singular support should be
detected after pullback to some smooth projective source mapping
into that support. The dimension of the source is only bounded above.
The map is regular on the source in local homogeneous coordinates.
There are no Hodge conditions, smooth representatives or prescribed
cycles on the source. A possible approach is to resolve the irreducible
components and compare the pure part of the cohomology with that of
the resolutions. This cohomological detection statement remains open.

H2 is a separate compatibility assertion for regular maps. It allows
the source to be increased to any intermediate dimension without
enlarging the image. Use a projective space factor, a section at a
point and a smooth ambient extension. The dimension bound on images
of supports and the two directions of transfer for forms need checking
on the actual projectors and chains in the statement.

Separate a missing class by a covector, use H1 to detect it, and
push through the section supplied by H2. The composite pushforward
is unchanged as a chain even when the detecting cycle is not smooth.
No resolution or comparison with weights is asserted by this reduction.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1_H2_R1
open Set Submodule Module OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators

/-- Detection of the image of ordinary cohomology on a singular support. -/
def H1 : Prop :=
  let B := fun n k (X : Set (HSpace n)) =>
    span ℚ {x : Chain (2*k) (HSpace n) | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
  let push := fun j n N (F : C(HSpace n,HSpace N)) =>
    Finsupp.lmapDomain ℚ ℚ (fun v : Simplex j (HSpace n) => F.comp v)
  let regular := fun n N (T : Set (HSpace n)) (F : C(HSpace n,HSpace N)) =>
    ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ T →
      ∃ (e : ℕ) (P : Fin (N+1) → MvPolynomial (Fin (n+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (n+1) → ℂ, w ≠ 0 → projPt w ∈ T →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)
  ∀ p N Y, SmoothProj N (2*(p+1)) Y →
    ∀ Z ⊆ Y, SmallSupport N (2*p+1) Z →
    let k := p+1
    let j := 2*k
    ∀ q : Dual ℚ (Chain j (HSpace N)), B N k Y ≤ q.ker →
      (∃ c, ChainIn Z c ∧ IsCycle c ∧ q c ≠ 0) →
      ∃ (n d : ℕ) (T : Set (HSpace n)), d ≤ 2*p+1 ∧ SmoothProj n d T ∧
        ∃ F : C(HSpace n,HSpace N), MapsTo F T Z ∧ regular n N T F ∧
          ∃ b, ChainIn T b ∧ IsCycle b ∧ q (push j n N F b) ≠ 0

/-- Increase source dimension and preserve support bounds, periods and diagonal rows. -/
def H2 : Prop :=
  let V (n : ℕ) := HSpace n
  let B := fun n k (X : Set (V n)) =>
    span ℚ {x : Chain (2*k) (V n) | ∃ b, ChainIn X b ∧ boundary (2*k) b=x}
  let W := fun n d k (X : Set (V n)) =>
    span ℚ {x : Chain (2*k) (V n) | ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x ∧
      ∀ η, OffDiagonalTest X d k η → period η x=0}
  let D := fun n d k (X : Set (V n)) (f : Dual ℚ (Chain (2*k) (V n))) =>
    B n k X ≤ f.ker ∧ ∃ η : AmbientForm (V n) (2*k),
      (∀ r : ℕ, ContDiff ℝ r η) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ x ∈ U,
        let a := fun y => projPt (g y)
        let D := fderiv ℝ a x
        (∀ v, extDeriv η (a x) (D ∘ v)=0) ∧ ∀ z : ℂ, ‖z‖=1 → ∀ v,
        η (a x) (fun i => D (z • v i)) = z^k*star z^k*η (a x) (D ∘ v)) ∧
      ∀ x, (ChainIn X x ∧ IsSmoothChain x ∧ IsCycle x) → (f x:ℂ)=period η x
  let S := fun n k (X : Set (V n)) => B n k X ⊔
    span ℚ {c : Chain (2*k) (V n) | ∃ Z ⊆ X, SmallSupport n k Z ∧ ChainIn Z c ∧ IsCycle c}
  let push := fun j n N (F : C(V n,V N)) =>
    Finsupp.lmapDomain ℚ ℚ (fun v : Simplex j (V n) => F.comp v)
  let regular := fun n N (T : Set (V n)) (F : C(V n,V N)) =>
    ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ T →
      ∃ (e : ℕ) (P : Fin (N+1) → MvPolynomial (Fin (n+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (n+1) → ℂ, w ≠ 0 → projPt w ∈ T →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)
  ∀ n d u m N T Y, SmoothProj n d T → d ≤ u → u ≤ m →
    ∀ F : C(V n,V N), MapsTo F T Y → regular n N T F → ∀ k,
      let j := 2*k
      ∃ (M : ℕ) (U : Set (V M)), SmoothProj M u U ∧
        ∃ (G : C(V M,V N)) (σ : C(V n,V M)),
          MapsTo σ T U ∧ G '' U ⊆ F '' T ∧ (∀ x ∈ T, G (σ x) = F x) ∧
          (∀ b∈S M k U, push j M N G b∈S N k Y) ∧
          (∀ b∈W M u k U, push j M N G b∈W N m k Y) ∧
          ∀ q, D N m k Y q → D M u k U (q.comp (push j M N G))

open Route04.Sections

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1.H2 := by
  intro h₁ h₂
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1.H2
  intro B W D S push p N Y sy Z sub sz k j c ic zc
  by_contra bad
  obtain ⟨q,nq,l⟩ := Submodule.exists_le_ker_of_notMem bad
  have closed : B N k Y ≤ q.ker := le_sup_left.trans l
  obtain ⟨n,d,T,le,st,F,f,r,b,ib,zb,v⟩ :=
    h₁ p N Y sy Z sub sz q closed ⟨c,ic,zc,nq⟩
  obtain ⟨M,U,su,G,σ,iσ,g,e,m,w,t⟩ :=
    h₂ n d (2*p+1) (2*k) N T Y st le (by unfold k; omega) F
      (f.mono_right sub) r k
  have into : MapsTo G U Z := image_subset_iff.mp (g.trans f.image_subset)
  have eq : push j M N G (push j n M σ b) = push j n N F b := by
    simp only [push,Finsupp.lmapDomain_apply,← Finsupp.mapDomain_comp]
    apply Finsupp.mapDomain_congr
    intro a ha
    exact ContinuousMap.ext fun u => e _ (ib a (Finsupp.mem_support_iff.mp ha) u)
  exact v (LinearMap.mem_ker.mp (l (Submodule.mem_sup_right (Submodule.subset_span
    ⟨M,U,su,G,into,m,w,t,_,push_inside σ iσ ib,project_cycle σ zb,eq⟩))))

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1_H2_R1
end
