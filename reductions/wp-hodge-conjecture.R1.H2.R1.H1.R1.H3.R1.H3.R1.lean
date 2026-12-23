import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1

section

/-!
# Dividing an off-diagonal form and correcting the quotient

Reduction of wp-hodge-conjecture.R1.H2.R1.H1.R1.H3.R1.H3 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

Here the dimension is r+2. A pointwise quotient of a closed
high-degree form by r powers of the projective two-form
need not itself be closed. H1 asks for a coclosed quotient,
of pure weight in the first slot. The sign can depend on the
input. H2 is a degree-two analytic problem about an arbitrary
coclosed form of this weight. It asks for a closed part of
the same weight, with a coexact remainder. H3 has no closedness
condition on the seed. It asks that raising an anti-invariant
coexact form gives a differential. H4 is ordinary multiplication
of closed forms. These are four separate hypotheses.

I show how the single-slot condition implies the circle action
of bidegree (2,0) or (0,2), including the action in the second
slot by skew symmetry. I subtract the two product sequences,
verify the anti-invariance of the difference, and transfer the
resulting differential from projected tuples to all holomorphic
lifts. There is no use of an inverse period map.

The conventions for the product and tangent projection are
those of my earlier reductions. For the Kähler identities and
Lefschetz theory in the background see Voisin, Hodge structures
and the topology of algebraic varieties, section 2.

https://cmsa.fas.harvard.edu/media/Voisin_HSTAVharvardrevision.pdf
https://github.com/William7743/open-math-agents/commit/b1ab4df58c35741a134fbc530e49292d4773a0e9
https://github.com/William7743/open-math-agents/commit/50c49852b87f0715d6b995ad7ae0c959a1421e3a
-/

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter
open scoped ContDiff Topology BigOperators Matrix
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1
/-- Pointwise division into a coclosed horizontal form of a single weight. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (X : Set (HSpace n)), SmoothProj n (r+2) X → 1 ≤ r →
    let d := r+2
    let E := HSpace n
    let I := Fin (n+1) × Fin (n+1)
    let e : I ⊕ I → E := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
    ∀ W : AmbientForm (E) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) →
    ContDiff ℝ ∞ W →
    let G := fun (T : ∀ m, AmbientForm E (2*(m+1))) =>
      ∀ m < r, let q := 2*(m+1)
               ∀ x v, T (m+1) x v = ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
                 (W x ![v i.castSucc,v j.succ] * T m x (j.removeNth (i.castSucc.removeNth v)))
    ∀ η, OffDiagonalTest X d (r+1) η →
    let h := fun u v : E => ∑ i, (u i * star (v i)).re
    ∃ P : E → E →L[ℝ] E, (ContDiff ℝ ∞ P ∧
      (∀ x ∈ X, (∀ u v, h (P x u) v = h u (P x v)) ∧
        ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
          let D := fderiv ℝ (fun s => projPt (g s)) t
          projPt (g t) = x ∧ Injective D ∧ (∀ u, P x (D u) = D u) ∧
            ∀ v, ∃ u, P x v = D u)) ∧
    (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
      let D := fderiv ℝ (fun s => projPt (g s)) t
      ∀ u, P (projPt (g t)) (D u) = D u) ∧
    ∃ (T : ∀ m, AmbientForm E (2*(m+1))) (a : ℂ), G T ∧ (∀ x ∈ X, ∀ v : Fin (2*(r+1)) → E, η x (fun i => P x (v i)) = T r x (fun i => P x (v i))) ∧
      let A := T 0
      ContDiff ℝ ∞ A ∧ (∀ x ∈ X, ∀ u v, A x ![P x u,P x v] = A x ![u,v]) ∧
      (∀ x ∈ X, ∀ v, ∑ i, fderiv ℝ A x (P x (e i)) ![P x (e i),P x v] = 0) ∧
      (a = Complex.I ∨ a = -Complex.I) ∧ (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let x := projPt (g t)
        let D := fderiv ℝ (fun s => projPt (g s)) t
        ∀ u v, A x ![D (Complex.I • u),D v] = a * A x ![D u,D v])

/-- Splitting such a form into a closed form of that weight and a coexact form. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (X : Set (HSpace n)), SmoothProj n (r+2) X → 1 ≤ r →
    let d := r+2
    let E := HSpace n
    let I := Fin (n+1) × Fin (n+1)
    let e : I ⊕ I → E := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
    let h := fun u v : E => ∑ i, (u i * star (v i)).re
    ∀ P : E → E →L[ℝ] E, (ContDiff ℝ ∞ P ∧
      (∀ x ∈ X, (∀ u v, h (P x u) v = h u (P x v)) ∧
        ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
          let D := fderiv ℝ (fun s => projPt (g s)) t
          projPt (g t) = x ∧ Injective D ∧ (∀ u, P x (D u) = D u) ∧
            ∀ v, ∃ u, P x v = D u)) →
    ∀ (A : AmbientForm E 2) (a : ℂ), ContDiff ℝ ∞ A → (∀ x ∈ X, ∀ u v, A x ![P x u,P x v] = A x ![u,v]) →
      (∀ x ∈ X, ∀ v, ∑ i, fderiv ℝ A x (P x (e i)) ![P x (e i),P x v] = 0) →
      (a = Complex.I ∨ a = -Complex.I) → (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let x := projPt (g t)
        let D := fderiv ℝ (fun s => projPt (g s)) t
        ∀ u v, A x ![D (Complex.I • u),D v] = a * A x ![D u,D v]) →
    ∃ (H : AmbientForm E 2) (B : AmbientForm E 3),
      ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ B ∧
      (∀ x ∈ X, ∀ u v, H x ![P x u,P x v] = H x ![u,v]) ∧
      (∀ x ∈ X, ∀ u v w, B x ![P x u,P x v,P x w] = B x ![u,v,w]) ∧
      (∀ x ∈ X, ∀ u v, (A-H) x ![u,v] =
        ∑ i, fderiv ℝ B x (P x (e i)) ![P x (e i),P x u,P x v]) ∧
      (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let x := projPt (g t)
        let D := fderiv ℝ (fun s => projPt (g s)) t
        (∀ v : Fin 3 → HChartSpace d, extDeriv H x (fun i => D (v i)) = 0) ∧
        ∀ u v, H x ![D (Complex.I • u),D v] = a * H x ![D u,D v])

/-- Raising an anti-invariant coexact form gives a tangential differential. -/
def H3 : Prop :=
  ∀ (n r : ℕ) (X : Set (HSpace n)), SmoothProj n (r+2) X → 1 ≤ r →
    let d := r+2
    let E := HSpace n
    let I := Fin (n+1) × Fin (n+1)
    let e : I ⊕ I → E := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
    ∀ W : AmbientForm (E) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) →
    ContDiff ℝ ∞ W →
    let G := fun (T : ∀ m, AmbientForm E (2*(m+1))) =>
      ∀ m < r, let q := 2*(m+1)
               ∀ x v, T (m+1) x v = ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
                 (W x ![v i.castSucc,v j.succ] * T m x (j.removeNth (i.castSucc.removeNth v)))
    let h := fun u v : E => ∑ i, (u i * star (v i)).re
    ∀ P : E → E →L[ℝ] E, (ContDiff ℝ ∞ P ∧
      (∀ x ∈ X, (∀ u v, h (P x u) v = h u (P x v)) ∧
        ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
          let D := fderiv ℝ (fun s => projPt (g s)) t
          projPt (g t) = x ∧ Injective D ∧ (∀ u, P x (D u) = D u) ∧
            ∀ v, ∃ u, P x v = D u)) →
    ∀ (T : ∀ m, AmbientForm E (2*(m+1))) (B : AmbientForm E 3), G T →
      let A := T 0
      ContDiff ℝ ∞ B → (∀ x ∈ X, ∀ u v w, B x ![P x u,P x v,P x w] = B x ![u,v,w]) →
      (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let x := projPt (g t)
        let D := fderiv ℝ (fun s => projPt (g s)) t
        ∀ u v, A x ![D (Complex.I • u),D (Complex.I • v)] = -A x ![D u,D v]) →
      (∀ x ∈ X, ∀ u v, A x ![u,v] =
        ∑ i, fderiv ℝ B x (P x (e i)) ![P x (e i),P x u,P x v]) →
      ∃ F : AmbientForm E (2*r+1), ContDiff ℝ ∞ F ∧
        ∀ x ∈ X, ∀ v : Fin (2*(r+1)) → E, extDeriv F x (fun i => P x (v i)) = T r x (fun i => P x (v i))

/-- Iterating the product preserves tangential closedness. -/
def H4 : Prop :=
  ∀ (n r : ℕ) (X : Set (HSpace n)), SmoothProj n (r+2) X → 1 ≤ r →
    let d := r+2
    let E := HSpace n
    let Z := fun {m : ℕ} (A : AmbientForm E m) =>
      ContDiff ℝ ∞ A ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let f := fun u => projPt (g u)
        ∀ v : Fin (m+1) → HChartSpace d,
          extDeriv A (f t) (fun i => fderiv ℝ f t (v i)) = 0
    ∀ W : AmbientForm (E) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) →
    Z W →
    let G := fun (T : ∀ m, AmbientForm E (2*(m+1))) =>
      ∀ m < r, let q := 2*(m+1)
               ∀ x v, T (m+1) x v = ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
                 (W x ![v i.castSucc,v j.succ] * T m x (j.removeNth (i.castSucc.removeNth v)))
    ∀ H : AmbientForm E 2, Z H →
    ∃ T : ∀ m, AmbientForm E (2*(m+1)), T 0 = H ∧ G T ∧ ∀ m ≤ r, Z (T m)

variable {n d : ℕ} {X : Set (HSpace n)} {a : ℂ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

lemma skew (a : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) : a ![v,u] = -a ![u,v] := by
  have e : ![v,u] = ![u,v] ∘ Equiv.swap (0:Fin 2) 1 := by
    ext i
    fin_cases i <;> simp
  rw [e]
  exact a.toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)


lemma one_slot (L : F →L[ℝ] ℂ) (h : ∀ u, L (Complex.I • u) = a * L u) (z : ℂ) (u : F) :
    L (z • u) = (z.re + z.im * a) * L u := by
  have e : z • u = z.re • u + z.im • (Complex.I • u) := by
    conv_lhs => rw [←Complex.re_add_im z]
    have m (c : ℝ) (v : F) : (c : ℂ) • v = c • v := by
      rw [show (c : ℂ) = c • (1:ℂ) by simp,smul_assoc,one_smul]
    rw [add_smul,mul_smul,m,m]
  rw [e,map_add,map_smul,map_smul,h,Complex.real_smul,Complex.real_smul]
  ring

lemma rotate_pair (D : F →L[ℝ] E) (A : E [⋀^Fin 2]→L[ℝ] ℂ)
    (p : ∀ u v, A ![D (Complex.I • u),D v] = a * A ![D u,D v]) (z : ℂ) (u v : F) :
    A ![D (z • u),D (z • v)] = (z.re + z.im * a)^2 * A ![D u,D v] := by
  have t (v : F) : A ![D (z • u),D v] = (z.re + z.im * a) * A ![D u,D v] := by
    let L : F →L[ℝ] ℂ := ((ContinuousAlternatingMap.apply ℝ _ ℂ ![D v]).comp
      (A.curryLeft)).comp D
    exact one_slot L (fun w => p w v) z u
  have y : A ![D (z • v),D u] = (z.re + z.im * a) * A ![D v,D u] := by
    let L : F →L[ℝ] ℂ := ((ContinuousAlternatingMap.apply ℝ _ ℂ ![D u]).comp
      (A.curryLeft)).comp D
    exact one_slot L (fun w => p w u) z v
  rw [t,skew A (D (z • v)),y,skew A (D u)]
  ring

lemma anti (D : F →L[ℝ] E) (A : E [⋀^Fin 2]→L[ℝ] ℂ)
    (p : ∀ u v, A ![D (Complex.I • u),D v] = a * A ![D u,D v])
    (s : a = Complex.I ∨ a = -Complex.I) (u v : F) :
    A ![D (Complex.I • u),D (Complex.I • v)] = -A ![D u,D v] := by
  rw [rotate_pair D A p]
  rcases s with rfl|rfl <;> simp [Complex.I_sq]

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter
open scoped ContDiff Topology BigOperators Matrix
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1
variable {n d : ℕ} {X : Set (HSpace n)} {a : ℂ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

lemma character (s : a = Complex.I ∨ a = -Complex.I) {H : AmbientForm (HSpace n) 2}
    (sm : ContDiff ℝ ∞ H)
    (h : ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let x := projPt (g t)
        let D := fderiv ℝ (fun s => projPt (g s)) t
        (∀ v : Fin 3 → HChartSpace d, extDeriv H x (fun i => D (v i)) = 0) ∧
        ∀ u v, H x ![D (Complex.I • u),D v] = a * H x ![D u,D v]) :
    OffDiagonalTest X d 1 H := by
  have k : ∃ l m : ℕ, l+m = 2 ∧ l ≠ m ∧
      ∀ z : ℂ, (z.re + z.im * a)^2 = z^l * (star z)^m := by
    rcases s with rfl|rfl
    · exact ⟨2,0,rfl,by decide,fun z => by rw [Complex.re_add_im,pow_zero,mul_one]⟩
    · refine ⟨0,2,rfl,by decide,fun z => ?_⟩
      have e : (z.re : ℂ) + z.im * -Complex.I = star z := by
        apply Complex.ext <;> simp [Complex.star_def]
      rw [e,pow_zero,one_mul]
  obtain ⟨l,m,tot,ne,r⟩ := k
  refine ⟨contDiff_infty.mp sm,l,m,tot,ne,fun U g hg t ht =>
    ⟨(h U g hg t ht).1,fun z _ v => ?_⟩⟩
  let D := fderiv ℝ (fun t => projPt (g t)) t
  have e : (fun j => D (v j)) = ![D (v 0),D (v 1)] := by funext i; fin_cases i <;> rfl
  have e' : (fun j => D (z • v j)) = ![D (z • v 0),D (z • v 1)] := by
    funext i; fin_cases i <;> rfl
  rw [e',e,←r]
  exact rotate_pair D _ (h U g hg t ht).2 z (v 0) (v 1)

lemma minus_power {r : ℕ} (W : AmbientForm E 2) :
    let G := fun (T : ∀ m, AmbientForm E (2*(m+1))) =>
      ∀ m < r, let q := 2*(m+1)
               ∀ x v, T (m+1) x v = ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
                 (W x ![v i.castSucc,v j.succ] * T m x (j.removeNth (i.castSucc.removeNth v)))
    ∀ (A B : ∀ m, AmbientForm E (2*(m+1))), G A → G B → G (fun m => A m - B m) := by
  intro G A B h g m hm q x v
  simp only [Pi.sub_apply,ContinuousAlternatingMap.sub_apply,h m hm,g m hm,
    mul_sub,smul_sub,Finset.sum_sub_distrib]
  rfl

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter
open scoped ContDiff Topology BigOperators Matrix
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1
variable {n d : ℕ} {X : Set (HSpace n)} {a : ℂ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro lift split exactness powers n r X hx hr d Z W hw zw η hη
  obtain ⟨P,p,fix,T,a,g,top,sm,horiz,co,s,pure⟩ := lift n r X hx hr W hw zw.1 η hη
  obtain ⟨H,B,h,b,_,hb,diff,closed⟩ := split n r X hx hr P p (T 0) a sm horiz co s pure
  obtain ⟨R,r0,w,z⟩ := powers n r X hx hr W hw zw H
    ⟨h,fun U f hf t ht => (closed U f hf t ht).1⟩
  have off : OffDiagonalTest X d 1 H := character s h closed
  refine ⟨R,by rw [r0]; exact off,z,w,?_⟩
  have step := minus_power (r:=r) W T R g w
  have inv : ∀ (U : Set (HChartSpace d)) f, HolLiftInto X U f → ∀ t ∈ U,
      let x := projPt (f t)
      let D := fderiv ℝ (fun s => projPt (f s)) t
      ∀ u v, (T 0-R 0) x ![D (Complex.I • u),D (Complex.I • v)] =
        -(T 0-R 0) x ![D u,D v] := by
    intro U f hf t ht x D u v
    rw [r0]
    refine anti D ((T 0-H) x) ?_ s u v
    intro u' v'
    simp only [Pi.sub_apply,ContinuousAlternatingMap.sub_apply,mul_sub]
    exact congrArg₂ (· - ·) (pure U f hf t ht u' v') ((closed U f hf t ht).2 u' v')
  obtain ⟨F,df,eq⟩ := exactness n r X hx hr W hw zw.1 P p (fun i => T i - R i) B
    step b hb inv (by rw [r0]; exact diff)
  refine ⟨F,df,?_⟩
  intro U f hf t ht x v
  let y := x t
  let D := fderiv ℝ x t
  have my : y ∈ X := (hf.2.2 t ht).2
  have id : (fun i => P y (D (v i))) = fun i => D (v i) :=
    funext fun _ => fix U f hf t ht _
  have e := eq y my (fun i => D (v i))
  have htop := top y my (fun i => D (v i))
  have id' : (fun i : Fin (2*(r+1)) => P y (D (v i))) = fun i => D (v i) := id
  rw [id,id'] at e
  rw [id'] at htop
  simp only [Pi.sub_apply,ContinuousAlternatingMap.sub_apply] at e ⊢
  exact e.trans (congrArg (fun z => z - R r y (fun i => D (v i))) htop.symm)

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1

end
