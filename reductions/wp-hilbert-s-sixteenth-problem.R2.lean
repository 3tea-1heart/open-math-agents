import OMAStatements.S_wp_hilbert_s_sixteenth_problem
/-!
-- Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD, Alex Gerko 2026)
-- Source: https://github.com/rkirov/jordan_pick (Apache-2.0, commit 7905cd4c75038b823a8204e5474996905dd50800)
-- Credit: @laurilehtinen (Lean 4.33.1 port, lint adaptation, and statement bridge)

Closed 26-reduction (53-file) chain proving `OMA.S_wp_hilbert_s_sixteenth_problem.main`
(Hilbert's sixteenth problem, second part: uniform finite upper bound H(n) on the number
of limit cycles of planar polynomial vector fields of degree <= n) via
`Hilbert16.ODE.uniform`.

Modifications from upstream: stripped Lean 4.35 `module`/`@[expose]`/`public` headers,
expanded simple `local notation` macros, replaced `attribute [instance]` with explicit
`instance` declarations, fixed Lean 4.33 API renames and namespace shadows, packed the
3,146-module closure into 26 <=512 KiB files, and added `h16_to_oma` bridge in the final
`H2` leaf.
-/
/-! 0BSD (agerko1729/hilbert-16-uniform) + Apache-2.0 (rkirov/jordan_pick @ 7905cd4c). Ported to Lean v4.33.1. -/

section -- module Dulac.Trajectory



/-!
# The statement of Dulac finiteness (Theorem 1.1)

An orbit is a subset of the plane. Isolation means there is an open
neighbourhood containing no other whole nonconstant periodic trajectory.
-/

namespace Dulac

public abbrev Plane := ℝ × ℝ

public abbrev Poly := MvPolynomial (Fin 2) ℝ

public noncomputable def eval (P : Poly) (z : Plane) : ℝ :=
  MvPolynomial.eval ![z.1, z.2] P

public noncomputable def field (P Q : Poly) (z : Plane) : Plane :=
  (eval P z, eval Q z)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The image of an entire nonconstant ODE solution with positive period. -/
public def IsPeriodicOrbit (X : E → E) (s : Set E) : Prop :=
  ∃ γ : ℝ → E, (∀ t, HasDerivAt γ (X (γ t)) t) ∧
    (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧
    (∃ a b, γ a ≠ γ b) ∧ Set.range γ = s

/-- A periodic orbit isolated among periodic orbits of the same field. -/
public def IsLimitCycle (X : E → E) (s : Set E) : Prop :=
  IsPeriodicOrbit X s ∧ ∃ U : Set E, IsOpen U ∧ s ⊆ U ∧
    ∀ s', IsPeriodicOrbit X s' → s' ⊆ U → s' = s

/-- Counting images identifies different parametrizations of one trajectory. -/
public def limitCycles (X : E → E) : Set (Set E) := {s | IsLimitCycle X s}

/-- The proposition to be proved. There is no restriction on degrees or coefficients. -/
public def DulacFiniteness : Prop := ∀ P Q : Poly, (limitCycles (field P Q)).Finite

end Dulac
end -- module Dulac.Trajectory

section -- module Dulac.AffineZeros



/-!
# Common affine zeros (Lemma 7.2)

Eliminating one variable and then the other traps the common zeros in a finite
product of root sets. The elimination identities are constructed over the
ground field and can be evaluated in every extension field.
-/

namespace Dulac

open Polynomial

section Resultant

variable {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid (Polynomial R)]

/-- A Sylvester matrix with relatively prime inputs has zero kernel over
the coefficient domain. A kernel vector would give a polynomial divisible
by the first input but of strictly smaller degree. -/
private theorem resultant_ne_zero_of_relPrime {f g : Polynomial R}
    (hf : f ≠ 0) (h : IsRelPrime f g) : f.resultant g ≠ 0 := by
  classical
  let L := sylvesterMap f g le_rfl le_rfl
  let b := ((degreeLT.basis R f.natDegree).prod
    (degreeLT.basis R g.natDegree)).reindex finSumFinEquiv
  let c := degreeLT.basis R (f.natDegree + g.natDegree)
  intro hzero
  have hdet : (L.toMatrix b c).det = 0 := by
    rw [show L.toMatrix b c = f.sylvester g f.natDegree g.natDegree from
      toMatrix_sylvesterMap' f g le_rfl le_rfl]
    exact hzero
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let w := b.equivFun.symm v
  have hnz : w ≠ 0 := b.equivFun.symm.map_ne_zero_iff.mpr hv
  have hz : L w = 0 := by
    apply c.equivFun.injective
    rw [map_zero]
    change ⇑(c.repr (L w)) = 0
    rw [← L.toMatrix_mulVec_repr b c w]
    have hw : ⇑(b.repr w) = v := b.equivFun.apply_symm_apply v
    rwa [hw]
  have hpq : f * w.2.val + g * w.1.val = 0 := congrArg Subtype.val hz
  have hdiv : f ∣ g * w.1.val := by
    rw [eq_neg_of_add_eq_zero_right hpq]
    exact dvd_neg.mpr (dvd_mul_right f _)
  have hp : w.1.val = 0 := eq_zero_of_dvd_of_degree_lt (h.dvd_of_dvd_mul_left hdiv)
    (by rw [degree_eq_natDegree hf]; exact mem_degreeLT.mp w.1.property)
  have hq : w.2.val = 0 := by
    rw [hp, mul_zero, add_zero, mul_eq_zero] at hpq
    exact hpq.resolve_left hf
  exact hnz (Prod.ext (Subtype.ext hp) (Subtype.ext hq))

private theorem eliminate_of_ne_zero {f g : Polynomial R} (hf : f ≠ 0)
    (h : IsRelPrime f g) :
    ∃ d : R, d ≠ 0 ∧ ∃ p q, f * p + g * q = C d := by
  by_cases hd : f.natDegree = 0
  · refine ⟨f.coeff 0, ?_, 1, 0, ?_⟩
    · intro he
      exact hf (by rw [eq_C_of_natDegree_eq_zero hd, he, map_zero])
    · simpa using eq_C_of_natDegree_eq_zero hd
  obtain ⟨p, q, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hd)
  exact ⟨_, resultant_ne_zero_of_relPrime hf h, p, q, he⟩

/-- A linear combination of the two polynomials eliminates their variable
and is still nonzero, even if one of the polynomials is zero or constant. -/
theorem exists_eliminator {f g : Polynomial R} (h : IsRelPrime f g) :
    ∃ d : R, d ≠ 0 ∧ ∃ p q, f * p + g * q = C d := by
  rcases h.ne_zero_or_ne_zero with hf | hg
  · exact eliminate_of_ne_zero hf h
  · obtain ⟨d, hd, p, q, he⟩ := eliminate_of_ne_zero hg h.symm
    exact ⟨d, hd, q, p, (add_comm _ _).trans he⟩

end Resultant

theorem relPrime_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {p q : R} (h : IsRelPrime p q) : IsRelPrime (e p) (e q) := by
  intro d h₁ h₂
  have h₁' : e.symm d ∣ p := by simpa using map_dvd e.symm h₁
  have h₂' : e.symm d ∣ q := by simpa using map_dvd e.symm h₂
  simpa using (h h₁' h₂').map e

section Bivariate

variable {K A : Type*} [Field K] [Field A] [Algebra K A]

private theorem split_rename (d : MvPolynomial (Fin 1) K) :
    MvPolynomial.finSuccEquiv K 1 (MvPolynomial.rename Fin.succ d) = C d := by
  induction d using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.finSuccEquiv_apply]
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | mul_X _ i hp => simp only [map_mul, hp, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ]

/-- The ideal generated by the inputs contains a nonzero polynomial in the
second coordinate. This identity is over the ground field. -/
theorem eliminate_first_variable {P Q : MvPolynomial (Fin 2) K} (h : IsRelPrime P Q) :
    ∃ d : MvPolynomial (Fin 1) K, d ≠ 0 ∧
      ∃ p q, P * p + Q * q = MvPolynomial.rename Fin.succ d := by
  let e := MvPolynomial.finSuccEquiv K 1
  have hr : IsRelPrime (e P) (e Q) := relPrime_ringEquiv e.toRingEquiv h
  obtain ⟨d, hd, p, q, he⟩ := exists_eliminator hr
  refine ⟨d, hd, e.symm p, e.symm q, ?_⟩
  apply e.injective
  rw [map_add, map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply, he]
  exact (split_rename d).symm

private theorem finite_second_coordinates {P Q : MvPolynomial (Fin 2) K}
    (h : IsRelPrime P Q) :
    ∃ Y : Set A, Y.Finite ∧ ∀ x y : A,
      MvPolynomial.eval₂ (algebraMap K A) ![x, y] P = 0 →
      MvPolynomial.eval₂ (algebraMap K A) ![x, y] Q = 0 → y ∈ Y := by
  obtain ⟨d, hd, p, q, he⟩ := eliminate_first_variable h
  let r := MvPolynomial.uniqueAlgEquiv K (Fin 1) d
  have hr : r ≠ 0 := (MvPolynomial.uniqueAlgEquiv K (Fin 1)).map_ne_zero_iff.mpr hd
  let r' := r.map (algebraMap K A)
  have hr' : r' ≠ 0 := map_ne_zero hr
  refine ⟨{y | r'.IsRoot y}, finite_setOfPred_isRoot hr', ?_⟩
  intro x y hP hQ
  have hv := congrArg (MvPolynomial.eval₂ (algebraMap K A) ![x, y]) he
  simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, hP, hQ, zero_mul, zero_add,
    MvPolynomial.eval₂_rename] at hv
  change r'.eval y = 0
  rw [show r'.eval y = r.eval₂ (algebraMap K A) y from eval_map _ _]
  rw [show r.eval₂ (algebraMap K A) y =
      MvPolynomial.eval₂ (algebraMap K A) (fun _ => y) d from
    MvPolynomial.eval₂_const_uniqueAlgEquiv]
  have hv' : ![x, y] ∘ Fin.succ = (fun _ : Fin 1 => y) := by
    funext i
    fin_cases i
    rfl
  rwa [hv', eq_comm] at hv

/-- Finiteness of the common affine zeros, over *any* field extension. -/
theorem finite_affine_zeros_over {P Q : MvPolynomial (Fin 2) K} (h : IsRelPrime P Q) :
    {z : A × A | MvPolynomial.eval₂ (algebraMap K A) ![z.1, z.2] P = 0 ∧
      MvPolynomial.eval₂ (algebraMap K A) ![z.1, z.2] Q = 0}.Finite := by
  obtain ⟨Y, hY, h₂⟩ := finite_second_coordinates (A := A) h
  let e := MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
  have he (p : MvPolynomial (Fin 2) K) (x y : A) :
      MvPolynomial.eval₂ (algebraMap K A) ![y, x] (e p) =
        MvPolynomial.eval₂ (algebraMap K A) ![x, y] p := by
    rw [show e p = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p from rfl,
      MvPolynomial.eval₂_rename]
    congr 1
    funext i
    fin_cases i <;> simp
  have hr : IsRelPrime (e P) (e Q) := relPrime_ringEquiv e.toRingEquiv h
  obtain ⟨X, hX, h₁⟩ := finite_second_coordinates (A := A) hr
  refine (hX.prod hY).subset ?_
  rintro ⟨x, y⟩ ⟨hP, hQ⟩
  exact ⟨h₁ y x ((he P x y).trans hP) ((he Q x y).trans hQ), h₂ x y hP hQ⟩

private theorem degreeOf_first_eq_zero_of_dvd_map
    {P Q : MvPolynomial (Fin 2) K} (h : IsRelPrime P Q)
    {D : MvPolynomial (Fin 2) A}
    (hp : D ∣ MvPolynomial.map (algebraMap K A) P)
    (hq : D ∣ MvPolynomial.map (algebraMap K A) Q) :
    D ≠ 0 ∧ D.degreeOf 0 = 0 := by
  let e := MvPolynomial.finSuccEquiv A 1
  let φ := algebraMap K A
  obtain ⟨d, hd, p, q, he⟩ := eliminate_first_variable h
  have hmap : MvPolynomial.map φ d ≠ 0 := by
    simpa only [map_zero] using (MvPolynomial.map_injective φ φ.injective).ne hd
  have hD : D ∣ MvPolynomial.rename Fin.succ (MvPolynomial.map φ d) := by
    rw [← MvPolynomial.map_rename, ← he, map_add, map_mul, map_mul]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_left hq _)
  have hdvd := map_dvd e hD
  rw [show e (MvPolynomial.rename Fin.succ (MvPolynomial.map φ d)) = _ from
    split_rename (MvPolynomial.map φ d)] at hdvd
  have hc : C (MvPolynomial.map φ d) ≠ 0 := C_ne_zero.mpr hmap
  constructor
  · intro hz
    rw [hz, map_zero, zero_dvd_iff] at hdvd
    exact hc hdvd
  · have hh := natDegree_le_of_dvd hdvd hc
    simpa only [e, MvPolynomial.natDegree_finSuccEquiv, natDegree_C, Nat.le_zero] using hh

/-- An extension of the ground field, in particular complexification,
preserves relative primality of two bivariate polynomials. -/
theorem relPrime_over {P Q : MvPolynomial (Fin 2) K} (h : IsRelPrime P Q) :
    IsRelPrime (MvPolynomial.map (algebraMap K A) P) (MvPolynomial.map (algebraMap K A) Q) := by
  intro D hp hq
  obtain ⟨hD, h₀⟩ := degreeOf_first_eq_zero_of_dvd_map h hp hq
  let τ := Equiv.swap (0 : Fin 2) 1
  have hr : IsRelPrime (MvPolynomial.rename τ P) (MvPolynomial.rename τ Q) :=
    relPrime_ringEquiv (MvPolynomial.renameEquiv K τ).toRingEquiv h
  have hr' (p : MvPolynomial (Fin 2) K) (hd : D ∣ MvPolynomial.map (algebraMap K A) p) :
      MvPolynomial.rename τ D ∣ MvPolynomial.map (algebraMap K A) (MvPolynomial.rename τ p) := by
    rw [MvPolynomial.map_rename]
    exact map_dvd (MvPolynomial.rename τ) hd
  have hh := (degreeOf_first_eq_zero_of_dvd_map hr (hr' P hp) (hr' Q hq)).2
  have h₁ : D.degreeOf 1 = 0 := by
    rw [← MvPolynomial.degreeOf_rename_of_injective τ.injective 1]
    simpa only [τ, Equiv.swap_apply_right] using hh
  have hv : D.vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hz := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
    fin_cases i
    · exact hz h₀
    · exact hz h₁
  rw [MvPolynomial.vars_eq_empty_iff_eq_C.mp hv] at hD ⊢
  exact (isUnit_iff_ne_zero.mpr (fun h => hD (by rw [h, map_zero]))).map MvPolynomial.C

end Bivariate

/-- A relatively prime planar field has only finitely many equilibria. -/
theorem finite_affine_zeros {P Q : Poly} (h : IsRelPrime P Q) :
    {z : Plane | field P Q z = 0}.Finite := by
  refine (finite_affine_zeros_over (A := ℝ) h).subset ?_
  intro z hz
  exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩

end Dulac
end -- module Dulac.AffineZeros

section -- module Dulac.Uniqueness



/-!
# Regularity and uniqueness of entire orbits

The uniqueness argument only uses a local Lipschitz constant. In particular
there is no global growth or completeness hypothesis on the polynomial field.
-/

namespace Dulac

open Set Filter
open scoped Topology

theorem analytic_eval (P : Poly) : AnalyticOnNhd ℝ (eval P) univ := by
  intro z _
  apply AnalyticAt.aeval_mvPolynomial (f := fun x : Plane => ![x.1, x.2]) _ P
  intro i
  fin_cases i
  · exact analyticAt_fst
  · exact analyticAt_snd

theorem analytic_field (P Q : Poly) : AnalyticOnNhd ℝ (field P Q) univ :=
  (analytic_eval P).prod (analytic_eval Q)

theorem contDiff_eval (P : Poly) : ContDiff ℝ 1 (eval P) :=
  (analytic_eval P).contDiff

theorem contDiff_field (P Q : Poly) : ContDiff ℝ 1 (field P Q) :=
  (analytic_field P Q).contDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : E → E} {γ η : ℝ → E} {s s' : Set E}

/-- Two entire solutions agreeing at one time agree everywhere. -/
theorem solution_eq (hX : LocallyLipschitz X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (hη : ∀ t, HasDerivAt η (X (η t)) t)
    {a : ℝ} (ha : γ a = η a) : γ = η := by
  have hcγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hcη : Continuous η := continuous_iff_continuousAt.mpr fun t => (hη t).continuousAt
  have hu : IsClopen {t | γ t = η t} := by
    refine ⟨isClosed_eq hcγ hcη, isOpen_iff_mem_nhds.mpr ?_⟩
    intro t ht
    change γ t = η t at ht
    obtain ⟨K, U, hU, hL⟩ := hX (γ t)
    have h₁ : ∀ᶠ u in 𝓝 t, γ u ∈ U := hcγ.continuousAt hU
    have h₂ : ∀ᶠ u in 𝓝 t, η u ∈ U := hcη.continuousAt (ht ▸ hU)
    exact ODE_solution_unique_of_eventually (v := fun _ => X) (s := fun _ => U)
      (Eventually.of_forall fun _ => hL) (h₁.mono fun u hu => ⟨hγ u, hu⟩)
      (h₂.mono fun u hu => ⟨hη u, hu⟩) ht
  have hall : {t | γ t = η t} = univ := hu.eq_univ ⟨a, ha⟩
  funext t
  exact show t ∈ {t | γ t = η t} from hall.symm ▸ mem_univ t

theorem IsPeriodicOrbit.isCompact (hs : IsPeriodicOrbit X s) : IsCompact s := by
  obtain ⟨γ, hγ, ⟨T, hT, hp⟩, _, rfl⟩ := hs
  exact hp.compact_of_continuous hT.ne'
    (continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt)

theorem IsPeriodicOrbit.isConnected (hs : IsPeriodicOrbit X s) : IsConnected s := by
  obtain ⟨γ, hγ, _, _, rfl⟩ := hs
  exact isConnected_range (continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt)

theorem IsPeriodicOrbit.ne_zero (hs : IsPeriodicOrbit X s) (hX : ContDiff ℝ 1 X)
    {x : E} (hx : x ∈ s) : X x ≠ 0 := by
  obtain ⟨γ, hγ, _, ⟨b, c, hbc⟩, rfl⟩ := hs
  obtain ⟨a, ha⟩ := hx
  intro hzero
  have hc : ∀ t : ℝ, HasDerivAt (fun _ => x) (X x) t := by
    rw [hzero]
    exact fun t => hasDerivAt_const t x
  have he := solution_eq hX.locallyLipschitz hγ hc ha
  exact hbc ((congrFun he b).trans (congrFun he c).symm)

theorem limitCycles_zero : limitCycles (fun _ : E => (0 : E)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨x, hx⟩ := hs.1.isConnected.nonempty
  exact hs.1.ne_zero contDiff_const hx rfl

theorem solution_shift (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (a t : ℝ) :
    HasDerivAt (fun u => γ (u + a)) (X (γ (t + a))) t := by
  simpa only [one_smul, Function.comp_def, id_eq] using
    (hγ (t + a)).scomp t ((hasDerivAt_id t).add_const a)

/-- Nonconstant periodic trajectories of a locally Lipschitz field cannot cross. -/
theorem IsPeriodicOrbit.eq_of_meet (hs : IsPeriodicOrbit X s) (hs' : IsPeriodicOrbit X s')
    (hX : LocallyLipschitz X) (h : (s ∩ s').Nonempty) : s = s' := by
  obtain ⟨γ, hγ, _, _, rfl⟩ := hs
  obtain ⟨η, hη, _, _, rfl⟩ := hs'
  obtain ⟨x, ⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have he : (fun u => γ (u + a)) = (fun u => η (u + b)) :=
    solution_eq hX (solution_shift hγ a) (solution_shift hη b)
      (a := 0) (by simpa using ha.trans hb.symm)
  have hr (f : ℝ → E) (c : ℝ) : range (fun u => f (u + c)) = range f := by
    apply Subset.antisymm
    · rintro _ ⟨u, rfl⟩
      exact ⟨u + c, rfl⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨u - c, congrArg f (sub_add_cancel u c)⟩
  rw [← hr γ a, ← hr η b, he]

end Dulac
end -- module Dulac.Uniqueness

section -- module Dulac.Dynamics.Circle



/-!
# Periodic trajectories are embedded circles (Section 8.1)

Uniqueness gives one period for every repeated point of a solution.
A continuous nonconstant function cannot have a dense subgroup of periods.
Hence the periods of a periodic solution form a nonzero cyclic subgroup,
and the solution descends to a homeomorphism from the corresponding circle.
-/

namespace Dulac

open Set Function AddSubgroup

/-- A continuous loop of real numbers has equal values at two
opposite points. -/
theorem equal_half_shift {θ : ℝ → ℝ} {T : ℝ}
    (hc : Continuous θ) (hp : Periodic θ T) : ∃ t, θ (t + T / 2) = θ t := by
  let D := fun t => θ (t + T / 2) - θ t
  have hd : Continuous D := (hc.comp (continuous_id.add continuous_const)).sub hc
  have he : D (T / 2) = -D 0 := by
    simp [D, hp.eq, neg_sub]
  have hz : 0 ∈ range D := by
    rcases le_total 0 (D 0) with h | h
    · exact intermediate_value_univ (T / 2) 0 hd ⟨he.trans_le (neg_nonpos.mpr h), h⟩
    · exact intermediate_value_univ 0 (T / 2) hd ⟨h, he.symm ▸ neg_nonneg.mpr h⟩
  obtain ⟨t, ht⟩ := hz
  exact ⟨t, sub_eq_zero.mp ht⟩

/-- The additive subgroup of all periods, including negative periods. -/
public def periods {E : Type*} (γ : ℝ → E) : AddSubgroup ℝ where
  carrier := {t | Periodic γ t}
  zero_mem' := fun _ => by rw [add_zero]
  add_mem' := Periodic.add_period
  neg_mem' := Periodic.neg

/-- The full subgroup of periods is generated by a single positive period. -/
theorem periods_eq_zmultiples {E : Type*} [TopologicalSpace E] [T2Space E] {γ : ℝ → E}
    (hc : Continuous γ) (hn : ∃ a b, γ a ≠ γ b) (hp : ∃ t : ℝ, 0 < t ∧ Periodic γ t) :
    ∃ T : ℝ, 0 < T ∧ periods γ = zmultiples T := by
  have hd : ¬Dense (periods γ : Set ℝ) := by
    intro h
    have hs : (periods γ : Set ℝ) ⊆ {t | γ t = γ 0} := fun _ ht => Periodic.eq ht
    have hh (t : ℝ) : γ t = γ 0 := closure_minimal hs (isClosed_eq hc continuous_const) (h t)
    obtain ⟨a, b, hab⟩ := hn
    exact hab ((hh a).trans (hh b).symm)
  have hi := (periods γ).dense_or_cyclic.resolve_left hd
  obtain ⟨T, he0⟩ := hi
  have he : zmultiples T = periods γ := by rw [he0, AddSubgroup.zmultiples_eq_closure]
  have hT : T ≠ 0 := by
    intro hzero
    obtain ⟨t, ht, hper⟩ := hp
    have ht' : t ∈ periods γ := hper
    rw [← he, hzero, mem_zmultiples_iff] at ht'
    obtain ⟨k, hk⟩ := ht'
    exact ht.ne' (by simpa only [smul_zero] using hk.symm)
  rcases lt_or_gt_of_ne hT with hneg | hpos
  · exact ⟨-T, neg_pos.mpr hneg, he.symm.trans zmultiples_neg.symm⟩
  · exact ⟨T, hpos, he.symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {s : Set E} {γ : ℝ → E}

/-- A repeated value of a solution yields a period by uniqueness. -/
theorem solution_eq_iff_period (hX : LocallyLipschitz X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (a b : ℝ) :
    γ a = γ b ↔ a - b ∈ periods γ := by
  have hab : b + (a - b) = a := by rw [add_comm, sub_add_cancel]
  constructor
  · intro h
    have he := solution_eq hX (solution_shift hγ (a - b)) hγ
      (a := b) (by rw [hab]; exact h)
    exact fun t => congrFun he t
  · intro h
    simpa only [hab] using (show Periodic γ (a - b) from h) b

/-- The solution parametrizes its image without repetitions modulo the
fundamental period. -/
theorem solution_circle (hX : LocallyLipschitz X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    (hp : ∃ T : ℝ, 0 < T ∧ Periodic γ T) (hn : ∃ a b, γ a ≠ γ b) (hs : range γ = s) :
    ∃ T : ℝ, 0 < T ∧ periods γ = zmultiples T ∧
      ∃ e : AddCircle T ≃ₜ s, ∀ t : ℝ, (e (t : AddCircle T) : E) = γ t := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨T, hT, he⟩ := periods_eq_zmultiples hc hn hp
  have : Fact (0 < T) := ⟨hT⟩
  have hm (t : ℝ) : γ t ∈ s := hs ▸ mem_range_self t
  let z : ℝ → s := fun t => ⟨γ t, hm t⟩
  have hper : Periodic γ T := show T ∈ periods γ from he.symm ▸ mem_zmultiples T
  have hz : Periodic z T := fun t => Subtype.ext (hper t)
  let f : AddCircle T → s := hz.lift
  have hfc : Continuous f := continuous_coinduced_dom.mpr (hc.subtype_mk _)
  have hfi : Injective f := by
    intro u v
    induction u using QuotientAddGroup.induction_on with | _ a =>
    induction v using QuotientAddGroup.induction_on with | _ b =>
    intro h
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [← he]
    exact (solution_eq_iff_period hX hγ a b).mp (congrArg Subtype.val h)
  have hfs : Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨t, ht⟩ := hs.symm ▸ hx
    exact ⟨t, Subtype.ext ht⟩
  let e := Equiv.ofBijective f ⟨hfi, hfs⟩
  exact ⟨T, hT, he, Continuous.homeoOfEquivCompactToT2 (f := e) hfc, fun _ => rfl⟩

/-- Injectivity on every half-open interval of one fundamental period. -/
theorem solution_injOn_period (hX : LocallyLipschitz X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    {T : ℝ} (hT : 0 < T) (he : periods γ = zmultiples T) (a : ℝ) :
    InjOn γ (Ico a (a + T)) := by
  have : Fact (0 < T) := ⟨hT⟩
  intro x hx y hy h
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [← he]
  exact (solution_eq_iff_period hX hγ x y).mp h

/-- A periodic orbit of a locally Lipschitz autonomous field is a simple
closed curve, expressed as a homeomorphism from the unit circle. -/
theorem IsPeriodicOrbit.homeomorphic_circle (hs : IsPeriodicOrbit X s)
    (hX : LocallyLipschitz X) : Nonempty (Circle ≃ₜ s) := by
  obtain ⟨γ, hγ, hp, hn, hs⟩ := hs
  obtain ⟨T, hT, _, e, _⟩ := solution_circle hX hγ hp hn hs
  exact ⟨(AddCircle.homeomorphCircle hT.ne').symm.trans e⟩

end Dulac
end -- module Dulac.Dynamics.Circle

section -- module Dulac.Dynamics.Hausdorff



/-!
# Hausdorff limits of continua (Lemma 7.6)

The metric on `NonemptyCompacts M` is the Hausdorff metric
(`NonemptyCompacts.dist_eq`). The ambient space need not be compact if
the sets in the sequence are contained in a common compact subset.
-/

namespace Dulac.Hausdorff

open Set Filter TopologicalSpace
open scoped Topology

variable {M : Type*} [MetricSpace M] {C : Set M}

/-- Blaschke selection inside a compact subset of a metric space. -/
theorem exists_subseq (hC : IsCompact C) {K : ℕ → NonemptyCompacts M}
    (hK : ∀ i, (K i : Set M) ⊆ C) :
    ∃ G : NonemptyCompacts M, (G : Set M) ⊆ C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (K ∘ φ) atTop (𝓝 G) :=
  (NonemptyCompacts.isCompact_subsets_of_isCompact hC).tendsto_subseq hK

section Limit

variable {ι : Type*} {l : Filter ι} [NeBot l]
  {K : ι → NonemptyCompacts M} {G : NonemptyCompacts M} {x : M}

/-- Closed constraints on each set survive passage to the limit. -/
theorem subset_closed (h : Tendsto K l (𝓝 G)) (hc : IsClosed C)
    (hk : ∀ i, (K i : Set M) ⊆ C) : (G : Set M) ⊆ C :=
  (NonemptyCompacts.isClosed_subsets_of_isClosed hc).mem_of_tendsto h (.of_forall hk)

/-- This applies to any subsequence or finer nontrivial filter as well. -/
theorem mem_of_tendsto (h : Tendsto K l (𝓝 G)) {z : ι → M}
    (hz : ∀ i, z i ∈ K i) (ht : Tendsto z l (𝓝 x)) : x ∈ G := by
  refine (G.isCompact.isClosed.mem_iff_infDist_zero G.nonempty).mpr ?_
  have hH : Tendsto (fun i => Metric.hausdorffDist (K i : Set M) (G : Set M)) l (𝓝 0) := by
    simpa only [show ∀ A B : NonemptyCompacts M, dist A B = Metric.hausdorffDist (A : Set M) (B : Set M) from fun _ _ => rfl] using tendsto_iff_dist_tendsto_zero.mp h
  have hne (i : ι) : Metric.hausdorffEDist (K i : Set M) (G : Set M) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (K i).nonempty G.nonempty
      (K i).isCompact.isBounded G.isCompact.isBounded
  have hbnd : ∀ i, 0 ≤ Metric.infDist x (G : Set M) ∧ Metric.infDist x (G : Set M) ≤ dist x (z i) + Metric.hausdorffDist (K i : Set M) (G : Set M) := fun i => ⟨Metric.infDist_nonneg, by
    have h1 := Metric.infDist_le_infDist_add_hausdorffDist (x := x) (hne i)
    have h2 : Metric.infDist x (K i : Set M) ≤ dist x (z i) := Metric.infDist_le_dist_of_mem (hz i)
    linarith⟩
  have ht0 : Tendsto (fun i => dist x (z i) + Metric.hausdorffDist (K i : Set M) (G : Set M)) l (𝓝 0) := by
    simpa only [add_zero] using (tendsto_iff_dist_tendsto_zero.mp ht).congr (fun i => dist_comm _ _) |>.add hH
  exact le_antisymm (ge_of_tendsto ht0 (.of_forall fun i => (hbnd i).2)) Metric.infDist_nonneg

/-- Every point of the limit can be approximated along the full sequence. -/
theorem mem_iff (h : Tendsto K l (𝓝 G)) :
    x ∈ G ↔ ∃ z : ι → M, (∀ i, z i ∈ K i) ∧ Tendsto z l (𝓝 x) := by
  constructor
  · intro hx
    choose z hz hd using fun i => (K i).isCompact.exists_infDist_eq_dist (K i).nonempty x
    refine ⟨z, hz, ?_⟩
    have hH : Tendsto (fun i => Metric.hausdorffDist (G : Set M) (K i : Set M)) l (𝓝 0) := by
      simpa only [show ∀ A B : NonemptyCompacts M, dist A B = Metric.hausdorffDist (A : Set M) (B : Set M) from fun _ _ => rfl, Metric.hausdorffDist_comm] using tendsto_iff_dist_tendsto_zero.mp h
    have hne (i : ι) : Metric.hausdorffEDist (G : Set M) (K i : Set M) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded G.nonempty (K i).nonempty
        G.isCompact.isBounded (K i).isCompact.isBounded
    have hi : Tendsto (fun i => Metric.infDist x (K i)) l (𝓝 0) :=
      squeeze_zero (fun _ => Metric.infDist_nonneg) (fun i => by
        have h1 := Metric.infDist_le_infDist_add_hausdorffDist (x := x) (hne i)
        rwa [Metric.infDist_zero_of_mem hx, zero_add] at h1) hH
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [hd, dist_comm x] using hi
  · rintro ⟨z, hz, ht⟩
    exact mem_of_tendsto h hz ht

theorem connected (h : Tendsto K l (𝓝 G))
    (hc : ∀ i, IsConnected (K i : Set M)) : IsConnected (G : Set M) := by
  refine ⟨G.nonempty, (isPreconnected_iff_subset_of_fully_disjoint_closed
    G.isCompact.isClosed).mpr ?_⟩
  intro a b ha hb hab hd
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := normal_separation ha hb hd
  by_contra! hn
  obtain ⟨x, hx, hxb⟩ := not_subset.mp hn.2
  obtain ⟨y, hy, hya⟩ := not_subset.mp hn.1
  have hgu : ((G : Set M) ∩ u).Nonempty := ⟨x, hx, hau ((hab hx).resolve_right hxb)⟩
  have hgv : ((G : Set M) ∩ v).Nonempty := ⟨y, hy, hbv ((hab hy).resolve_left hya)⟩
  have hg : (G : Set M) ⊆ u ∪ v := hab.trans (union_subset_union hau hbv)
  have he : ∀ᶠ i in l, (K i : Set M) ⊆ u ∪ v :=
    h ((NonemptyCompacts.isOpen_subsets_of_isOpen (hu.union hv)).mem_nhds hg)
  have heu : ∀ᶠ i in l, ((K i : Set M) ∩ u).Nonempty :=
    h ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hu).mem_nhds hgu)
  have hev : ∀ᶠ i in l, ((K i : Set M) ∩ v).Nonempty :=
    h ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hv).mem_nhds hgv)
  obtain ⟨i, hi, hiu, hiv⟩ := (he.and (heu.and hev)).exists
  obtain ⟨z, _, hzu, hzv⟩ := (hc i).isPreconnected u v hu hv hi hiu hiv
  exact disjoint_left.mp huv hzu hzv

/-- Invariance passes to the limit. This applies separately to each time map
of a continuous flow, including negative times. -/
theorem mapsTo (h : Tendsto K l (𝓝 G)) {f : M → M} (hf : Continuous f)
    (hm : ∀ i, MapsTo f (K i) (K i)) : MapsTo f G G := by
  intro x hx
  obtain ⟨z, hz, ht⟩ := (mem_iff h).mp hx
  exact mem_of_tendsto h (fun i => hm i (hz i)) (hf.continuousAt.tendsto.comp ht)

end Limit

/-- Infinitely many distinct continua in a compact set yield a convergent
sequence of distinct continua and a connected nonempty limit. -/
theorem extract {S : Set (Set M)} (hS : S.Infinite) (hC : IsCompact C)
    (hk : ∀ s ∈ S, IsCompact s) (hc : ∀ s ∈ S, IsConnected s) (hs : ∀ s ∈ S, s ⊆ C) :
    ∃ (K : ℕ → NonemptyCompacts M) (G : NonemptyCompacts M),
      Function.Injective K ∧ (∀ i, (K i : Set M) ∈ S) ∧
      Tendsto K atTop (𝓝 G) ∧ (G : Set M) ⊆ C ∧ IsConnected (G : Set M) := by
  let f := hS.natEmbedding S
  let A (n : ℕ) : NonemptyCompacts M :=
    ⟨⟨(f n).val, hk _ (f n).property⟩, (hc _ (f n).property).nonempty⟩
  have hinj : Function.Injective A := by
    intro i j hij
    apply f.injective
    exact Subtype.ext (congrArg (fun s : NonemptyCompacts M => (s : Set M)) hij)
  have hA (i : ℕ) : (A i : Set M) ∈ S := (f i).property
  obtain ⟨G, hG, φ, hφ, ht⟩ := exists_subseq (K := A) hC (fun i => hs _ (hA i))
  exact ⟨A ∘ φ, G, hinj.comp hφ.injective, fun i => hA (φ i), ht, hG,
    connected ht (fun i => hc _ (hA (φ i)))⟩

end Dulac.Hausdorff
end -- module Dulac.Dynamics.Hausdorff

section -- module Dulac.Dynamics.Invariant



/-!
# Limits of complete integral curves

An ambient polynomial vector field need not be complete. For invariance
of a Hausdorff limit we take the pointwise limit of entire solutions in
a compact set along an ultrafilter. The bound on the vector field gives
equicontinuity, so convergence of the velocities is locally uniform.
-/

namespace Dulac

open Set Filter TopologicalSpace
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {C : Set E}

/-- Every initial point has a complete solution in the set. For locally
Lipschitz fields, uniqueness makes this two-sided invariance. -/
public def OrbitInvariant (X : E → E) (s : Set E) : Prop :=
  ∀ x ∈ s, ∃ γ : ℝ → E, γ 0 = x ∧ (∀ t, HasDerivAt γ (X (γ t)) t) ∧ ∀ t, γ t ∈ s

theorem IsPeriodicOrbit.orbitInvariant {s : Set E} (h : IsPeriodicOrbit X s) :
    OrbitInvariant X s := by
  obtain ⟨γ, hγ, _, _, rfl⟩ := h
  rintro _ ⟨a, rfl⟩
  exact ⟨fun t => γ (t + a), by simp, solution_shift hγ a, fun t => mem_range_self (t + a)⟩

theorem OrbitInvariant.mem {s : Set E} (h : OrbitInvariant X s) (hX : LocallyLipschitz X)
    {γ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) {a : ℝ} (ha : γ a ∈ s)
    (t : ℝ) : γ t ∈ s := by
  obtain ⟨η, h₀, hη, hmem⟩ := h _ ha
  have he := solution_eq hX (solution_shift hγ a) hη (a := 0) (by simpa using h₀.symm)
  rw [← he] at hmem
  simpa only [sub_add_cancel] using hmem (t - a)

section Curves

variable {ι : Type*} {l : Filter ι} {γ : ι → ℝ → E} {η : ℝ → E}

theorem uniform_speed_bound (hC : IsCompact C) (hX : ContinuousOn X C)
    (hγ : ∀ i t, HasDerivAt (γ i) (X (γ i t)) t) (hmem : ∀ i t, γ i t ∈ C) :
    ∃ B : ℝ≥0, ∀ i, LipschitzWith B (γ i) := by
  obtain ⟨B, hB⟩ := hC.bddAbove_image hX.nnnorm
  refine ⟨B, fun i => lipschitzWith_of_nnnorm_deriv_le
    (fun t => (hγ i t).differentiableAt) ?_⟩
  intro t
  rw [(hγ i t).deriv]
  exact hB ⟨γ i t, hmem i t, rfl⟩

omit [NormedSpace ℝ E] in
/-- At a time where a family with bounded speed converges, it converges
to the same limit even when the time varies. -/
theorem tendsto_time_of_lipschitz {t : ℝ} {x : E} {B : ℝ≥0}
    (hB : ∀ i, LipschitzWith B (γ i)) (ht : Tendsto (fun i => γ i t) l (𝓝 x)) :
    Tendsto (fun p : ι × ℝ => γ p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h₁ : Tendsto (fun p : ι × ℝ => dist p.2 t) (l ×ˢ 𝓝 t) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp tendsto_snd
  have h₂ : Tendsto (fun p : ι × ℝ => dist (γ p.1 t) x) (l ×ˢ 𝓝 t) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (ht.comp tendsto_fst)
  have hsum := (h₁.const_mul (B : ℝ)).add h₂
  rw [mul_zero, add_zero] at hsum
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hsum
  intro p
  exact (dist_triangle _ (γ p.1 t) _).trans
    (add_le_add_left ((hB p.1).dist_le_mul _ _) _)

/-- Pointwise limits of solutions in a compact set are solutions. -/
theorem hasDerivAt_solution_limit [NeBot l] (hC : IsCompact C) (hX : ContinuousOn X C)
    (hγ : ∀ i t, HasDerivAt (γ i) (X (γ i t)) t) (hmem : ∀ i t, γ i t ∈ C)
    (ht : ∀ t, Tendsto (fun i => γ i t) l (𝓝 (η t))) (t : ℝ) :
    HasDerivAt η (X (η t)) t := by
  obtain ⟨B, hB⟩ := uniform_speed_bound hC hX hγ hmem
  have hη (s : ℝ) : η s ∈ C :=
    hC.isClosed.mem_of_tendsto (ht s) (.of_forall fun i => hmem i s)
  have hlip : LipschitzWith B η := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    exact le_of_tendsto ((ht a).dist (ht b))
      (.of_forall fun i => (hB i).dist_le_mul a b)
  have happ := tendsto_time_of_lipschitz hB (ht t)
  have hXη : Tendsto (fun p : ι × ℝ => X (η p.2)) (l ×ˢ 𝓝 t) (𝓝 (X (η t))) :=
    ((hX.comp_continuous hlip.continuous hη).tendsto t).comp tendsto_snd
  have hXγ : Tendsto (fun p : ι × ℝ => X (γ p.1 p.2)) (l ×ˢ 𝓝 t) (𝓝 (X (η t))) :=
    (hX _ (hη t)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨happ, .of_forall fun p => hmem p.1 p.2⟩)
  have hd : TendstoUniformlyOnFilter (fun i s => X (γ i s)) (fun s => X (η s)) l (𝓝 t) :=
    tendstoUniformlyOnFilter_iff_tendsto.mpr
      ((hXη.prodMk_nhds hXγ).mono_right (nhds_le_uniformity _))
  exact hasDerivAt_of_tendstoUniformlyOnFilter hd (.of_forall fun p => hγ p.1 p.2)
    (.of_forall ht)

private theorem exists_solution_ultralimit (u : Ultrafilter ι)
    (hC : IsCompact C) (hX : ContinuousOn X C)
    (hγ : ∀ i t, HasDerivAt (γ i) (X (γ i t)) t) (hmem : ∀ i t, γ i t ∈ C) :
    ∃ η : ℝ → E, (∀ t, HasDerivAt η (X (η t)) t) ∧
      ∀ t, Tendsto (fun i => γ i t) u (𝓝 (η t)) := by
  have he (t : ℝ) : ∃ x ∈ C, Tendsto (fun i => γ i t) u (𝓝 x) := by
    apply hC.ultrafilter_le_nhds' (u.map (fun i => γ i t))
    change ∀ᶠ i in (u : Filter ι), γ i t ∈ C
    exact Eventually.of_forall (fun i => hmem i t)
  choose η _ ht using he
  exact ⟨η, hasDerivAt_solution_limit hC hX hγ hmem ht, ht⟩

/-- Continuous dependence on an initial value for a family of complete
solutions confined to a common compact set. -/
theorem tendsto_solution (hC : IsCompact C) (hX : LocallyLipschitz X)
    (hγ : ∀ i t, HasDerivAt (γ i) (X (γ i t)) t) (hmem : ∀ i t, γ i t ∈ C)
    (hη : ∀ t, HasDerivAt η (X (η t)) t)
    {a : ℝ} (ha : Tendsto (fun i => γ i a) l (𝓝 (η a))) (t : ℝ) :
    Tendsto (fun i => γ i t) l (𝓝 (η t)) := by
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun u hu => ?_
  obtain ⟨z, hz, ht⟩ := exists_solution_ultralimit u hC hX.continuous.continuousOn hγ hmem
  have he : z = η := solution_eq hX hz hη (tendsto_nhds_unique (ht a) (ha.mono_left hu))
  rw [he] at ht
  exact ht t

end Curves

/-- Invariance of a Hausdorff limit without assuming that the ambient field
has a complete flow. -/
theorem Hausdorff.orbitInvariant {ι : Type*} {l : Filter ι} [NeBot l]
    {K : ι → NonemptyCompacts E} {G : NonemptyCompacts E}
    (h : Tendsto K l (𝓝 G)) (hC : IsCompact C) (hX : ContinuousOn X C)
    (hK : ∀ i, (K i : Set E) ⊆ C) (hI : ∀ i, OrbitInvariant X (K i)) :
    OrbitInvariant X G := by
  intro x hx
  obtain ⟨z, hz, ht⟩ := (Hausdorff.mem_iff h).mp hx
  choose γ h₀ hγ hm using fun i => hI i (z i) (hz i)
  let u := Ultrafilter.of l
  have hu : (u : Filter ι) ≤ l := Ultrafilter.of_le l
  obtain ⟨η, hη, hh⟩ := exists_solution_ultralimit u hC hX hγ (fun i t => hK i (hm i t))
  refine ⟨η, ?_, hη, ?_⟩
  · apply tendsto_nhds_unique (hh 0)
    simpa only [h₀] using ht.mono_left hu
  · exact fun t => Hausdorff.mem_of_tendsto (h.mono_left hu) (fun i => hm i t) (hh t)

/-- At a minimum of a differentiable height on an invariant set its
derivative in the field direction vanishes. -/
theorem OrbitInvariant.velocity_tangent {s : Set E} (h : OrbitInvariant X s)
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hx : x ∈ s)
    (hd : HasFDerivAt f f' x) (hm : ∀ y ∈ s, f x ≤ f y) : f' (X x) = 0 := by
  obtain ⟨γ, h₀, hγ, hs⟩ := h x hx
  subst x
  have hmn : IsLocalMin (f ∘ γ) 0 := Eventually.of_forall fun t => hm _ (hs t)
  exact hmn.hasDerivAt_eq_zero (hd.comp_hasDerivAt 0 (hγ 0))

/-- Distinct compact periodic orbits confined to a compact region have an
invariant connected Hausdorff limit. The family may consist of limit cycles. -/
theorem Hausdorff.extract_orbits {S : Set (Set E)} (hS : S.Infinite) (hC : IsCompact C)
    (hX : ContinuousOn X C) (hper : ∀ s ∈ S, IsPeriodicOrbit X s) (hs : ∀ s ∈ S, s ⊆ C) :
    ∃ (K : ℕ → NonemptyCompacts E) (G : NonemptyCompacts E),
      Function.Injective K ∧ (∀ i, (K i : Set E) ∈ S) ∧
      Tendsto K atTop (𝓝 G) ∧ (G : Set E) ⊆ C ∧ IsConnected (G : Set E) ∧
      OrbitInvariant X G := by
  obtain ⟨K, G, hi, hKS, ht, hG, hc⟩ :=
    extract hS hC (fun s h => (hper s h).isCompact) (fun s h => (hper s h).isConnected) hs
  exact ⟨K, G, hi, hKS, ht, hG, hc, orbitInvariant ht hC hX (fun i => hs _ (hKS i))
    fun i => (hper _ (hKS i)).orbitInvariant⟩

end Dulac
end -- module Dulac.Dynamics.Invariant

section -- module Dulac.Dynamics.ClosedSegment

/-
Copyright (C) 2026 by Alex Gerko. See docs/FourCycles-LICENSE.txt.
The periodic extension is adapted from FourCycles/FirstHit.lean.
-/


/-!
# Finite segments of autonomous trajectories
-/

namespace Dulac

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {f : ℝ → E}

/-- Extend a closed solution segment by its period. At the seam the two
derivatives match because the equation is autonomous. -/
theorem extend_closed {T : ℝ} (hT : 0 < T) (he : f T = f 0)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (X (f t)) t) :
    ∃ g : ℝ → E, (∀ t, HasDerivAt g (X (g t)) t) ∧ Function.Periodic g T ∧
      EqOn g f (Icc 0 T) ∧ range g = f '' Ico 0 T := by
  let g (t : ℝ) := f (toIcoMod hT 0 t)
  have hp : Function.Periodic g T := fun t => congrArg f (toIcoMod_add_right hT 0 t)
  have hc : EqOn g f (Ico 0 T) := by
    intro t ht
    exact congrArg f ((toIcoMod_eq_self hT).mpr (by simpa using ht))
  have h₀ := hc (left_mem_Ico.mpr hT)
  have hcc : EqOn g f (Icc 0 T) := by
    intro t ht
    rcases ht.2.lt_or_eq with hh | rfl
    · exact hc ⟨ht.1, hh⟩
    · simpa [he, h₀] using hp 0
  have hright (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt g (X (g t)) (Icc 0 T) t := by
    rw [hcc ht]
    exact (hf t ht).hasDerivWithinAt.congr_of_mem (fun _ hu => hcc hu) ht
  have hleft : HasDerivWithinAt g (X (g 0)) (Icc (-T) 0) 0 := by
    have hg : HasDerivAt (fun t => f (t + T)) (X (g 0)) 0 := by
      apply HasDerivAt.comp_add_const
      rw [zero_add, h₀, ← he]
      exact hf T (right_mem_Icc.mpr hT.le)
    refine hg.hasDerivWithinAt.congr_of_mem ?_ ⟨neg_nonpos.mpr hT.le, le_rfl⟩
    intro t ht
    exact (hp t).symm.trans (hcc ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hd (t) (ht : t ∈ Ico 0 T) : HasDerivAt g (X (g t)) t := by
    rcases ht.1.eq_or_lt with rfl | hpos
    · have hu := hleft.union (hright 0 (left_mem_Icc.mpr hT.le))
      rw [Icc_union_Icc_eq_Icc (neg_nonpos.mpr hT.le) hT.le] at hu
      exact hu.hasDerivAt (Icc_mem_nhds (neg_neg_of_pos hT) hT)
    · exact (hright t (Ico_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds hpos ht.2)
  refine ⟨g, ?_, hp, hcc, ?_⟩
  · intro t
    let m : ℤ := toIcoDiv hT 0 t
    have hm (s : ℝ) : g (s - m • T) = g s := congrArg f (toIcoMod_sub_zsmul hT 0 s m)
    have ha := hd _ (toIcoMod_mem_Ico' hT t)
    change HasDerivAt g (X (g (t - m • T))) (t - m • T) at ha
    rw [hm] at ha
    simpa only [hm] using ha.comp_sub_const t (m • T)
  · apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩; exact ⟨_, toIcoMod_mem_Ico' hT t, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩; exact ⟨t, hc ht⟩

/-- Any closed positive-time segment starting at a regular point traces
a periodic orbit, even when the segment runs through several periods. -/
theorem periodicOrbit_of_closed {T : ℝ} (hT : 0 < T) (he : f T = f 0)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (X (f t)) t) (hn : X (f 0) ≠ 0) :
    IsPeriodicOrbit X (f '' Ico 0 T) := by
  obtain ⟨g, hg, hp, hc, hr⟩ := extend_closed hT he hf
  refine ⟨g, hg, ⟨T, hT, hp⟩, ?_, hr⟩
  by_contra! h
  have hconst : g = fun _ => g 0 := funext fun t => h t 0
  have hd := hg 0
  rw [hc (left_mem_Icc.mpr hT.le), hconst] at hd
  exact hn (hd.unique (hasDerivAt_const 0 _))

/-- A segment starting in an invariant set remains there throughout
its interval of definition. -/
theorem OrbitInvariant.mem_Icc {s : Set E} (hs : OrbitInvariant X s) (hX : LocallyLipschitz X)
    {T : ℝ} (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (X (f t)) t) (h₀ : f 0 ∈ s) :
    ∀ t ∈ Icc 0 T, f t ∈ s := by
  obtain ⟨g, he, hg, hm⟩ := hs _ h₀
  have cf : ContinuousOn f (Icc 0 T) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc 0 T) := fun t _ => (hg t).continuousAt.continuousWithinAt
  obtain ⟨k, hk⟩ := hX.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn cf).union (isCompact_Icc.image_of_continuousOn cg))
  have eq : EqOn f g (Icc 0 T) := ODE_solution_unique_of_mem_Icc_right (v := fun _ => X)
    (s := fun _ => f '' Icc 0 T ∪ g '' Icc 0 T) (fun _ _ => hk) cf
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) cg
    (fun t _ => (hg t).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) he.symm
  intro t ht
  rw [eq ht]
  exact hm t

end Dulac
end -- module Dulac.Dynamics.ClosedSegment

section -- module Dulac.Dynamics.Collar



/-!
# Uniform normal strips about a planar periodic orbit

Local normal coordinates from the inverse function theorem and the
embeddedness of a periodic orbit give a uniform strip on either side
of it. The images of the strips are connected and avoid the orbit.
-/

namespace Dulac

open Filter Set Function
open scoped Topology

/-- The signed area of the ordered pair of planar vectors. -/
public def det (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

namespace Collar

noncomputable section

variable {X : Plane → Plane} {s : Set Plane} {γ : ℝ → Plane}

private theorem sqnorm_pos {v : Plane} (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  by_cases hx : v.1 = 0
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (fun hy => hv (Prod.ext hx hy)))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

public def rotate : Plane →L[ℝ] Plane :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- A frame with first vector `v` and second vector its positive quarter turn. -/
public def frame (v : Plane) (hv : v ≠ 0) : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => p.1 • v + p.2 • rotate v
      invFun := fun p => ((v.1 * p.1 + v.2 * p.2) / (v.1 ^ 2 + v.2 ^ 2),
        det v p / (v.1 ^ 2 + v.2 ^ 2))
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := by
        intro r p
        simp [smul_add, smul_smul]
      left_inv := by
        intro p
        have hn := (sqnorm_pos hv).ne'
        apply Prod.ext <;> simp [det, rotate] <;> field_simp <;> ring
      right_inv := by
        intro p
        have hn := (sqnorm_pos hv).ne'
        apply Prod.ext <;> simp [det, rotate] <;> field_simp <;> ring }

theorem frame_inv_snd (v : Plane) (hv : v ≠ 0) (w : Plane) :
    ((frame v hv).symm w).2 = det v w / (v.1 ^ 2 + v.2 ^ 2) := rfl

/-- Normal coordinates, parametrized by orbit time and signed offset. -/
public def normal (X : Plane → Plane) (γ : ℝ → Plane) (p : Plane) : Plane :=
  γ p.1 + p.2 • rotate (X (γ p.1))

@[simp] theorem normal_zero (t : ℝ) : normal X γ (t, 0) = γ t := by simp [normal]

theorem continuous_normal (hX : Continuous X) (hc : Continuous γ) : Continuous (normal X γ) :=
  (hc.comp continuous_fst).add
    (continuous_snd.smul (rotate.continuous.comp (hX.comp (hc.comp continuous_fst))))

theorem derivative (hX : ContDiff ℝ 1 X) (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    (t : ℝ) (hv : X (γ t) ≠ 0) :
    HasStrictFDerivAt (normal X γ) (frame (X (γ t)) hv : Plane →L[ℝ] Plane) (t, 0) := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun a => (hγ a).continuousAt
  have hs : HasStrictDerivAt γ (X (γ t)) t := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (.of_forall hγ) (hX.continuous.comp hc).continuousAt
  have h₁ := hs.hasStrictFDerivAt.comp (t, (0 : ℝ)) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt
  have h₂ := (rotate.hasStrictFDerivAt.comp (γ t) (hX.hasStrictFDerivAt one_ne_zero)).comp
    (t, (0 : ℝ)) h₁
  have h₃ := h₁.add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.smul h₂)
  refine h₃.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  change _ = p.1 • X (γ t) + p.2 • rotate (X (γ t))
  simp

theorem solution_nhds {T : ℝ} (hT : 0 < T) (e : AddCircle T ≃ₜ s)
    (he : ∀ t : ℝ, (e (t : AddCircle T) : Plane) = γ t) (t : ℝ) :
    map γ (𝓝 t) = 𝓝[s] (γ t) := by
  have : Fact (0 < T) := ⟨hT⟩
  let q : ℝ → AddCircle T := (↑)
  have hq : map q (𝓝 t) = 𝓝 (q t) := (AddCircle.isLocalHomeomorph_coe T).map_nhds_eq t
  have he' : γ = Subtype.val ∘ e ∘ q := (funext he).symm
  rw [he', ← map_map, ← map_map, hq, e.map_nhds_eq, map_nhds_subtype_val]
  rfl

private theorem local_strip (hX : ContDiff ℝ 1 X) (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    (t : ℝ) (hv : X (γ t) ≠ 0) (hn : map γ (𝓝 t) = 𝓝[s] (γ t)) :
    ∀ᶠ p in 𝓝 (t, (0 : ℝ)), normal X γ p ∈ s → p.2 = 0 := by
  have hd := derivative hX hγ t hv
  let e := hd.toOpenPartialHomeomorph (normal X γ)
  have hs : e.source ∈ 𝓝 (t, (0 : ℝ)) :=
    e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source
  have he : ∀ᶠ x in 𝓝 (γ t), x ∈ s → ∃ a : ℝ, (a, 0) ∈ e.source ∧ γ a = x := by
    rw [← eventually_nhdsWithin_iff, ← hn, eventually_map]
    have he' : ∀ᶠ a in 𝓝 t, (a, (0 : ℝ)) ∈ e.source :=
      (continuous_id.prodMk continuous_const).continuousAt hs
    exact he'.mono fun a ha => ⟨a, ha, rfl⟩
  have hf : Tendsto (normal X γ) (𝓝 (t, 0)) (𝓝 (γ t)) := by
    simpa using hd.continuousAt.tendsto
  filter_upwards [hs, hf.eventually he] with p hp h
  intro hmem
  obtain ⟨a, ha, heq⟩ := h hmem
  have h' : e (a, 0) = e p := (normal_zero a).trans heq
  exact congrArg Prod.snd (e.injOn hp ha h'.symm)

/-- The normal strips have a common positive width over an entire
period. This assertion only separates the strips from the curve. -/
theorem uniform_width (hX : ContDiff ℝ 1 X) (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    (hp : ∃ T : ℝ, 0 < T ∧ Periodic γ T) (hn : ∃ a b, γ a ≠ γ b) (hs : range γ = s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t u, |u| < ε → normal X γ (t, u) ∈ s → u = 0 := by
  have horb : IsPeriodicOrbit X s := ⟨γ, hγ, hp, hn, hs⟩
  obtain ⟨T, hT, _, e, he⟩ := solution_circle hX.locallyLipschitz hγ hp hn hs
  obtain ⟨L, hL, hper⟩ := hp
  let W := {p | normal X γ p ∈ s → p.2 = 0}
  have hW : W ∈ 𝓝ˢ (Icc 0 L) ×ˢ 𝓝 (0 : ℝ) := by
    apply isCompact_Icc.mem_nhdsSet_prod_of_forall
    intro t _
    rw [← nhds_prod_eq]
    exact local_strip hX hγ t (horb.ne_zero hX (hs ▸ mem_range_self t)) (solution_nhds hT e he t)
  obtain ⟨A, hA, B, hB, hsub⟩ := Filter.mem_prod_iff.mp hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨ε, hε, fun t u hu hm => ?_⟩
  have him : γ '' Icc 0 L = range γ := by simpa using hper.image_Icc hL 0
  obtain ⟨a, ha, heq⟩ := him.symm ▸ mem_range_self t
  have hu' : u ∈ B := hball (by simpa using hu)
  have hh := hsub (show (a, u) ∈ A ×ˢ B from ⟨subset_of_mem_nhdsSet hA ha, hu'⟩)
  apply hh
  simpa only [normal, heq] using hm

/-- The normal strip associated to an interval of offsets. -/
public def strip (X : Plane → Plane) (γ : ℝ → Plane) (J : Set ℝ) : Set Plane :=
  normal X γ '' (univ ×ˢ J)

theorem strip_connected (hX : Continuous X) (hc : Continuous γ)
    {J : Set ℝ} (hJ : IsPreconnected J) : IsPreconnected (strip X γ J) :=
  (isPreconnected_univ.prod hJ).image _ (continuous_normal hX hc).continuousOn

theorem strip_nhds (hX : ContDiff ℝ 1 X) (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    (t : ℝ) (hv : X (γ t) ≠ 0) {J : Set ℝ} (hJ : J ∈ 𝓝 0) : strip X γ J ∈ 𝓝 (γ t) := by
  have hd := derivative hX hγ t hv
  have h := hd.map_nhds_eq_of_equiv
  rw [normal_zero] at h
  rw [← h, mem_map, nhds_prod_eq]
  exact mem_of_superset (prod_mem_prod univ_mem hJ) (subset_preimage_image _ _)

/-- The sign of the normal coordinate along an arc crossing the orbit. -/
theorem crossing (hX : ContDiff ℝ 1 X) (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    {σ : ℝ → Plane} {v : Plane} {a t ε : ℝ} (hσ : HasDerivAt σ v a)
    (heq : σ a = γ t) (hv : X (γ t) ≠ 0) (hε : 0 < ε) :
    (0 < det (X (σ a)) v → ∀ᶠ b in 𝓝 a,
      (a < b → σ b ∈ strip X γ (Ioo 0 ε)) ∧ (b < a → σ b ∈ strip X γ (Ioo (-ε) 0))) ∧
    (det (X (σ a)) v < 0 → ∀ᶠ b in 𝓝 a,
      (a < b → σ b ∈ strip X γ (Ioo (-ε) 0)) ∧ (b < a → σ b ∈ strip X γ (Ioo 0 ε))) := by
  have hd := derivative hX hγ t hv
  let g := hd.localInverse (normal X γ) (frame (X (γ t)) hv) (t, 0)
  let f := fun b => (g (σ b)).2
  have he : normal X γ (t, 0) = σ a := (normal_zero t).trans heq.symm
  have h₀ : f a = 0 := by
    unfold f g
    rw [← he, hd.localInverse_apply_image]
  have hi := hd.to_localInverse.hasFDerivAt
  rw [he] at hi
  have hf : HasDerivAt f (det (X (γ t)) v / ((X (γ t)).1 ^ 2 + (X (γ t)).2 ^ 2)) a :=
    hi.snd.comp_hasDerivAt a hσ
  have he' : ∀ᶠ b in 𝓝 a, normal X γ (g (σ b)) = σ b := by
    have hr := hd.eventually_right_inverse
    rw [he] at hr
    exact hσ.continuousAt.eventually hr
  have hn : ∀ᶠ b in 𝓝 a, f b ∈ Ioo (-ε) ε :=
    hf.continuousAt (h₀.symm ▸ Ioo_mem_nhds (neg_neg_of_pos hε) hε)
  rw [heq]
  constructor
  · intro hp
    have hs := hf.tendsto_slope.eventually_const_lt (div_pos hp (sqnorm_pos hv))
    filter_upwards [he', hn, eventually_nhdsWithin_iff.mp hs] with b hbe hbn hs
    constructor
    · intro hab
      have hh := (slope_pos_iff_of_le hab.le).mp (hs hab.ne')
      rw [h₀] at hh
      exact ⟨g (σ b), ⟨mem_univ _, hh, hbn.2⟩, hbe⟩
    · intro hba
      have hh := (slope_pos_iff_of_le hba.le).mp (slope_comm f a b ▸ hs hba.ne)
      rw [h₀] at hh
      exact ⟨g (σ b), ⟨mem_univ _, hbn.1, hh⟩, hbe⟩
  · intro hp
    have hs := hf.tendsto_slope.eventually_lt_const (div_neg_of_neg_of_pos hp (sqnorm_pos hv))
    filter_upwards [he', hn, eventually_nhdsWithin_iff.mp hs] with b hbe hbn hs
    constructor
    · intro hab
      have hh := (slope_neg_iff_of_le hab.le).mp (hs hab.ne')
      rw [h₀] at hh
      exact ⟨g (σ b), ⟨mem_univ _, hbn.1, hh⟩, hbe⟩
    · intro hba
      have hh := (slope_neg_iff_of_le hba.le).mp (slope_comm f a b ▸ hs hba.ne)
      rw [h₀] at hh
      exact ⟨g (σ b), ⟨mem_univ _, hh, hbn.2⟩, hbe⟩

end
end Collar
end Dulac
end -- module Dulac.Dynamics.Collar

section -- module Dulac.Dynamics.Crossing



/-!
# The two sides of an oriented closed trajectory

This file only needs the separation conclusion from the Jordan
curve theorem. The positive and negative normal strips each have
one global side, and the sides are distinct because both meet
the curve in their closure. An arc crossing in one orientation
cannot escape from the side it enters.
-/

namespace Dulac

open Set Function Filter
open scoped Topology

/-- Two complementary open sides, each adjacent to the curve. -/
public structure SeparatedSides (s A B : Set Plane) : Prop where
  open_left : IsOpen A
  open_right : IsOpen B
  disj : Disjoint A B
  cover : A ∪ B = sᶜ
  left_meets : (closure A ∩ s).Nonempty
  right_meets : (closure B ∩ s).Nonempty

namespace SeparatedSides

variable {s A B : Set Plane} {X : Plane → Plane} {γ : ℝ → Plane}

theorem symm (h : SeparatedSides s A B) : SeparatedSides s B A :=
  ⟨h.open_right, h.open_left, h.disj.symm, (union_comm _ _).trans h.cover,
    h.right_meets, h.left_meets⟩

theorem excludes (h : SeparatedSides s A B) {p : Plane} (hp : p ∈ A) : p ∉ s :=
  show p ∈ sᶜ from h.cover ▸ mem_union_left _ hp

open Collar

private theorem not_both (h : SeparatedSides s A B) (hX : ContDiff ℝ 1 X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (hs : range γ = s) (hn : ∀ t, X (γ t) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hl : strip X γ (Ioo 0 ε) ⊆ A) (hr : strip X γ (Ioo (-ε) 0) ⊆ A) :
    False := by
  obtain ⟨x, hx, hxs⟩ := h.right_meets
  obtain ⟨t, rfl⟩ := hs.symm ▸ hxs
  have hN := strip_nhds hX hγ t (hn t) (Ioo_mem_nhds (neg_neg_of_pos hε) hε)
  obtain ⟨U, hu, ho, hm⟩ := mem_nhds_iff.mp hN
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hx U ho hm
  obtain ⟨⟨a, b⟩, ⟨_, hb, hb'⟩, he⟩ := hu hy
  rcases lt_trichotomy b 0 with hn | hz | hp
  · exact disjoint_left.mp h.disj (hr ⟨(a, b), ⟨mem_univ _, hb, hn⟩, he⟩) hy'
  · subst b
    rw [normal_zero] at he
    exact h.symm.excludes hy' (hs ▸ ⟨a, he⟩)
  · exact disjoint_left.mp h.disj (hl ⟨(a, b), ⟨mem_univ _, hp, hb'⟩, he⟩) hy'

/-- The two strips occupy opposite sides, with a label independent
of the point on the trajectory. -/
theorem strips (h : SeparatedSides s A B) (hX : ContDiff ℝ 1 X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    (hp : ∃ T : ℝ, 0 < T ∧ Periodic γ T) (hn : ∃ a b, γ a ≠ γ b) (hs : range γ = s) :
    ∃ ε : ℝ, 0 < ε ∧
      ((strip X γ (Ioo 0 ε) ⊆ A ∧ strip X γ (Ioo (-ε) 0) ⊆ B) ∨
       (strip X γ (Ioo 0 ε) ⊆ B ∧ strip X γ (Ioo (-ε) 0) ⊆ A)) := by
  have horb : IsPeriodicOrbit X s := ⟨γ, hγ, hp, hn, hs⟩
  have hv (t : ℝ) : X (γ t) ≠ 0 := horb.ne_zero hX (hs ▸ mem_range_self t)
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨ε, hε, hw⟩ := uniform_width hX hγ hp hn hs
  have hchoose (I : Set ℝ) (hI : IsPreconnected I) (hnz : ∀ u ∈ I, u ≠ 0 ∧ |u| < ε) :
      strip X γ I ⊆ A ∨ strip X γ I ⊆ B := by
    apply (strip_connected hX.continuous hc hI).subset_or_subset h.open_left h.open_right h.disj
    rw [h.cover]
    rintro _ ⟨⟨t, u⟩, ⟨_, hu⟩, rfl⟩ hmem
    exact (hnz u hu).1 (hw t u (hnz u hu).2 hmem)
  have hplus := hchoose (Ioo 0 ε) isPreconnected_Ioo
    (fun u hu => ⟨hu.1.ne', by rw [abs_of_pos hu.1]; exact hu.2⟩)
  have hminus := hchoose (Ioo (-ε) 0) isPreconnected_Ioo
    (fun u hu => ⟨hu.2.ne, abs_lt.mpr ⟨hu.1, hu.2.trans hε⟩⟩)
  refine ⟨ε, hε, ?_⟩
  rcases hplus with ha | hb <;> rcases hminus with ha' | hb'
  · exact (h.not_both hX hγ hs hv hε ha ha').elim
  · exact Or.inl ⟨ha, hb'⟩
  · exact Or.inr ⟨hb, ha'⟩
  · exact (h.symm.not_both hX hγ hs hv hε hb hb').elim

/-- Every crossing enters the same open component and leaves the
other one. A first exit from the component would be a crossing in
the opposite direction. -/
theorem at_most_one (h : SeparatedSides s A B) {σ : ℝ → Plane} {I : Set ℝ}
    (hI : I.OrdConnected) (hc : ContinuousOn σ I)
    (hside : ∀ t ∈ I, σ t ∈ s → ∀ᶠ u in 𝓝 t,
      (t < u → σ u ∈ A) ∧ (u < t → σ u ∈ B)) :
    (I ∩ σ ⁻¹' s).Subsingleton := by
  suffices hn : ∀ a ∈ I ∩ σ ⁻¹' s, ∀ b ∈ I ∩ σ ⁻¹' s, ¬a < b by
    exact fun a ha b hb => le_antisymm (not_lt.mp (hn b hb a ha)) (not_lt.mp (hn a ha b hb))
  intro a ha b hb hab
  have hr : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b ∧ σ t ∈ A := by
    filter_upwards [Ioo_mem_nhdsGT hab, (hside a ha.1 ha.2).filter_mono nhdsWithin_le_nhds]
      with t ht hu
    exact ⟨ht, hu.1 ht.1⟩
  obtain ⟨r, hr, hrA⟩ := hr.exists
  have hsub : Icc r b ⊆ I := (Icc_subset_Icc_left hr.1.le).trans (hI.out ha.1 hb.1)
  let S := Icc r b ∩ σ ⁻¹' Aᶜ
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc h.open_left.isClosed_compl)
    inter_subset_left
  obtain ⟨v, hv, hvmin⟩ := hS.exists_isLeast
    ⟨b, ⟨hr.2.le, le_rfl⟩, fun h' => h.excludes h' hb.2⟩
  have hrv : r < v := hv.1.1.lt_of_ne (fun he => hv.2 (he ▸ hrA))
  have hleft : ∀ᶠ t in 𝓝[<] v, σ t ∈ A := by
    filter_upwards [Ioo_mem_nhdsLT hrv] with t ht
    by_contra hn
    exact ht.2.not_ge (hvmin ⟨⟨ht.1.le, ht.2.le.trans hv.1.2⟩, hn⟩)
  have hright : ∀ᶠ t in 𝓝[<] v, σ t ∈ B := by
    by_cases hs : σ v ∈ s
    · filter_upwards [(hside v (hsub hv.1) hs).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t ht ht'
      exact ht.2 ht'
    have hB : σ v ∈ B := (show σ v ∈ A ∪ B from h.cover.symm ▸ hs).resolve_left hv.2
    have hI' : I ∈ 𝓝[<] v := mem_of_superset (Ioo_mem_nhdsLT hrv)
      (fun t ht => hsub ⟨ht.1.le, ht.2.le.trans hv.1.2⟩)
    exact ((hc v (hsub hv.1)).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hI')))
      (h.open_right.mem_nhds hB)
  obtain ⟨t, ht, ht'⟩ := (hleft.and hright).exists
  exact disjoint_left.mp h.disj ht ht'

/-- At most one parameter of the transverse arc belongs to the orbit.
The determinant is evaluated only where the arc intersects the orbit. -/
theorem one_crossing (h : SeparatedSides s A B) (hX : ContDiff ℝ 1 X)
    (hs : IsPeriodicOrbit X s) {σ v : ℝ → Plane} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : ContinuousOn σ I) (hd : ∀ t ∈ I, σ t ∈ s → HasDerivAt σ (v t) t)
    (hsign : (∀ t ∈ I, σ t ∈ s → 0 < det (X (σ t)) (v t)) ∨
      (∀ t ∈ I, σ t ∈ s → det (X (σ t)) (v t) < 0)) :
    (I ∩ σ ⁻¹' s).Subsingleton := by
  obtain ⟨γ, hγ, hp, hn, hgs⟩ := hs
  have horb : IsPeriodicOrbit X s := ⟨γ, hγ, hp, hn, hgs⟩
  obtain ⟨ε, hε, hstrips⟩ := h.strips hX hγ hp hn hgs
  obtain ⟨C, D, hsep, hplus, hminus⟩ : ∃ C D : Set Plane, SeparatedSides s C D ∧
      strip X γ (Ioo 0 ε) ⊆ C ∧ strip X γ (Ioo (-ε) 0) ⊆ D := by
    rcases hstrips with h₁ | h₂
    · exact ⟨A, B, h, h₁⟩
    · exact ⟨B, A, h.symm, h₂⟩
  rcases hsign with hp | hn
  · apply hsep.at_most_one hI hc
    intro t ht hs
    obtain ⟨u, hu⟩ := hgs.symm ▸ hs
    have hh := (crossing hX hγ (hd t ht hs) hu.symm (horb.ne_zero hX (hu.symm ▸ hs))
      hε).1 (hp t ht hs)
    exact hh.mono fun _ he => ⟨fun hl => hplus (he.1 hl), fun hl => hminus (he.2 hl)⟩
  · apply hsep.symm.at_most_one hI hc
    intro t ht hs
    obtain ⟨u, hu⟩ := hgs.symm ▸ hs
    have hh := (crossing hX hγ (hd t ht hs) hu.symm (horb.ne_zero hX (hu.symm ▸ hs))
      hε).2 (hn t ht hs)
    exact hh.mono fun _ he => ⟨fun hl => hminus (he.1 hl), fun hl => hplus (he.2 hl)⟩

theorem one_crossing_of_transverse (h : SeparatedSides s A B) (hX : ContDiff ℝ 1 X)
    (hs : IsPeriodicOrbit X s) {σ v : ℝ → Plane} {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ t ∈ I, HasDerivAt σ (v t) t) (hv : ContinuousOn v I)
    (htr : ∀ t ∈ I, det (X (σ t)) (v t) ≠ 0) :
    (I ∩ σ ⁻¹' s).Subsingleton := by
  have hc : ContinuousOn σ I := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hcX := hX.continuous.comp_continuousOn hc
  have hcont : ContinuousOn (fun t => det (X (σ t)) (v t)) I :=
    (hcX.fst.mul hv.snd).sub (hcX.snd.mul hv.fst)
  apply h.one_crossing hX hs hI hc (fun t ht _ => hd t ht)
  by_cases hp : ∀ t ∈ I, 0 < det (X (σ t)) (v t)
  · exact Or.inl fun t ht _ => hp t ht
  push Not at hp
  obtain ⟨a, ha, hnonpos⟩ := hp
  right
  intro t ht _
  by_contra! hn
  obtain ⟨z, hz, he⟩ := hI.isPreconnected.intermediate_value ha ht hcont ⟨hnonpos, hn⟩
  exact htr z hz he

end SeparatedSides
end Dulac
end -- module Dulac.Dynamics.Crossing

section -- module Dulac.Flow.AnalyticCurve

/-
Copyright (C) 2026 by Alex Gerko. See docs/FourCycles-LICENSE.txt.
Adapted from FourCycles/AnalyticCurve.lean in the H(2) project.
-/


/-!
# Lifting an analytic germ to continuous arcs

Each Taylor coefficient acts pointwise on arcs. Its operator
norm can only decrease, so the lifted series converges at
least on the original ball.
-/

open Set Filter Function
open scoped Topology
namespace Dulac.AnalyticCurve
noncomputable section

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [CompactSpace X] {n : ℕ}

public def lift₀ (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (u : Fin n → C(X,E)) : C(X,F) :=
  ⟨fun t => f (fun i => u i t),f.cont.comp (continuous_pi (fun i => (u i).continuous))⟩

omit [CompactSpace X] [NormedSpace ℝ E] in
private theorem update_value [DecidableEq (Fin n)] (u : Fin n → C(X,E)) (i : Fin n) (v : C(X,E)) (t : X) :
    (fun j => update u i v j t) = update (fun j => u j t) i (v t) := by
  funext j
  by_cases h : j = i
  · subst j; rw [update_self,update_self]
  rw [update_of_ne h,update_of_ne h]

public def liftLin (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    MultilinearMap ℝ (fun _ : Fin n => C(X,E)) C(X,F) where
  toFun := lift₀ f
  map_update_add' u i x y := by
    apply ContinuousMap.ext; intro t
    change f (fun j => update u i (x+y) j t) = f (fun j => update u i x j t)+f (fun j => update u i y j t)
    rw [update_value,update_value,update_value]
    exact f.map_update_add _ _ _ _
  map_update_smul' u i c x := by
    apply ContinuousMap.ext; intro t
    change f (fun j => update u i (c • x) j t) = c • f (fun j => update u i x j t)
    rw [update_value,update_value]
    exact f.map_update_smul _ _ _ _

theorem bound (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) (u : Fin n → C(X,E)) :
    ‖liftLin f u‖ ≤ ‖f‖ * ∏ i, ‖u i‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  exact fun t => f.le_opNorm_mul_prod_of_le (fun i => (u i).norm_coe_le_norm t)

public def lift (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => C(X,E)) C(X,F) :=
  (liftLin (X := X) f).mkContinuous ‖f‖ (bound (X := X) f)

theorem lift_le (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) : ‖lift (X := X) f‖ ≤ ‖f‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) (bound (X := X) f)

public def series (p : FormalMultilinearSeries ℝ E F) : FormalMultilinearSeries ℝ C(X,E) C(X,F) :=
  fun n => lift (p n)

theorem radius (p : FormalMultilinearSeries ℝ E F) : p.radius ≤ (series (X := X) p).radius :=
  FormalMultilinearSeries.radius_le_of_le (fun n => lift_le (p n))

theorem local_lift [CompleteSpace F] {f : E → F} {y : E} (hf : AnalyticAt ℝ f y) :
    ∃ g : C(X,E) → C(X,F), AnalyticAt ℝ g (ContinuousMap.const X y) ∧
      ∀ᶠ u in 𝓝 (ContinuousMap.const X y), ∀ t, g u t = f (u t) := by
  obtain ⟨p,r,hp⟩ := hf
  let q := series (X := X) p
  have hrad : r ≤ q.radius := hp.r_le.trans (radius p)
  have hq := q.hasFPowerSeriesOnBall (hp.r_pos.trans_le hrad)
  let u₀ := ContinuousMap.const X y
  let g := fun u : C(X,E) => q.sum (u-u₀)
  have h₀ : AnalyticAt ℝ q.sum (u₀-u₀) := by rw [sub_self]; exact hq.analyticAt
  refine ⟨g,h₀.comp (f := fun u => u-u₀) (analyticAt_id.sub analyticAt_const),?_⟩
  filter_upwards [Metric.eball_mem_nhds u₀ hp.r_pos] with u hu t
  let v := u-u₀
  have hv : v ∈ Metric.eball 0 r := by simpa [v,Metric.mem_eball,edist_eq_enorm_sub] using hu
  have ht : v t ∈ Metric.eball 0 r := by
    rw [Metric.mem_eball,edist_zero_right] at hv ⊢
    exact (enorm_le_iff_norm_le.mpr (v.norm_coe_le_norm t)).trans_lt hv
  have he := (ContinuousMap.evalCLM ℝ (M := F) t).hasSum
    (hq.hasSum (Metric.eball_subset_eball hrad hv))
  rw [zero_add] at he
  have h : HasSum (fun n => p n (fun _ => v t)) (g u t) := he
  rw [h.unique (hp.hasSum ht)]
  change f (y + (u t-y)) = f (u t)
  rw [add_sub_cancel]

end
end Dulac.AnalyticCurve
end -- module Dulac.Flow.AnalyticCurve

section -- module Dulac.Flow.GermFlow

/-
Copyright (C) 2026 by Alex Gerko. See docs/FourCycles-LICENSE.txt.
Adapted from FourCycles/GermFlow.lean in the H(2) project.
-/


/-!
# Analytic local flow for an analytic vector field

The parameter, initial state and time vary jointly. Analyticity
is required only at the specified parameter and initial state.
-/

open Filter Set
open scoped Topology ContDiff

namespace Dulac.GermFlow

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
public abbrev Data (A E : Type*) := A × E

public abbrev J := Icc (-1 : ℝ) 1
public abbrev Curve (E : Type*) [TopologicalSpace E] := C(J, E)

private def clip : ℝ → J := projIcc (-1 : ℝ) 1 (by norm_num)
private theorem clip_eq {t : ℝ} (ht : t ∈ J) : clip t = ⟨t, ht⟩ :=
  projIcc_of_mem _ ht

private def run (u : (Curve E)) (s : ℝ) : E := u (clip s)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem continuous_run (u : (Curve E)) : Continuous (run u) :=
  u.continuous.comp continuous_projIcc

private def primitiveL : (Curve E) →ₗ[ℝ] (Curve E) where
  toFun u := ⟨fun s => ∫ t in 0..(s : ℝ), run u t,
    (intervalIntegral.continuous_primitive (continuous_run u).intervalIntegrable 0).comp
      continuous_subtype_val⟩
  map_add' u v := by
    apply ContinuousMap.ext
    intro s
    exact intervalIntegral.integral_add ((continuous_run u).intervalIntegrable _ _)
      ((continuous_run v).intervalIntegrable _ _)
  map_smul' a u := by
    apply ContinuousMap.ext
    intro s
    exact intervalIntegral.integral_smul a (run u)

private def primitive : (Curve E) →L[ℝ] (Curve E) := primitiveL.mkContinuous 1 (by
  intro u
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
  intro s
  calc
    ‖primitiveL u s‖ ≤ ‖u‖ * |(s : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => u.norm_coe_le_norm (clip t))
    _ ≤ ‖u‖ := by
      rw [sub_zero]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr s.property))


public def constant : E →L[ℝ] (Curve E) := ContinuousLinearMap.const ℝ J

private def bundle : A × (Curve E) →L[ℝ] C(J,Data A E) :=
  ((ContinuousLinearMap.const ℝ J).comp ((ContinuousLinearMap.inl ℝ A E).comp
    (ContinuousLinearMap.fst ℝ A (Curve E)))) + (ContinuousLinearMap.compLeftContinuous ℝ J
      (ContinuousLinearMap.inr ℝ A E)).comp (ContinuousLinearMap.snd ℝ A (Curve E))

omit [CompleteSpace A] [CompleteSpace E] in
private theorem bundle_eq (q : A × (Curve E)) (s : J) : bundle q s = (q.1,q.2 s) := by
  change (q.1,0)+(0,q.2 s) = _
  simp

variable {F : Data A E → E} {d : Data A E}

public structure Lift (F : Data A E → E) (d : Data A E) where
  g : A × (Curve E) → (Curve E)
  analytic : AnalyticAt ℝ g (d.1,constant d.2)
  ε : ℝ
  pos : 0 < ε
  eval : ∀ q ∈ Metric.ball (d.1,constant d.2) ε, ∀ s, g q s = F (q.1,q.2 s)

omit [CompleteSpace A] in
private theorem lift_of_analytic (hf : AnalyticAt ℝ F d) : Nonempty (Lift F d) := by
  obtain ⟨g,hg,he⟩ := AnalyticCurve.local_lift (X := J) hf
  have hx : bundle (d.1,constant d.2) = ContinuousMap.const J d := by
    apply ContinuousMap.ext; intro s
    rw [bundle_eq]; rfl
  rw [←hx] at hg he
  have h₁ := hg.comp (bundle.analyticAt (d.1,constant d.2))
  have h₂ := (bundle.continuous.tendsto (d.1,constant d.2)).eventually he
  obtain ⟨ε,hε,hu⟩ := Metric.eventually_nhds_iff.mp h₂
  exact ⟨⟨g ∘ bundle,h₁,ε,hε,fun q hq s => (hu hq s).trans (congrArg F (bundle_eq _ _))⟩⟩

namespace Lift
variable (L : Lift F d)

private def eqn (p : (Data A E × ℝ) × (Curve E)) : (Curve E) :=
  p.2 - (constant p.1.1.2 + p.1.2 • primitive (L.g (p.1.1.1,p.2)))

omit [CompleteSpace A] in
private theorem eqn_smooth : ContDiffAt ℝ ω L.eqn ((d,0),constant d.2) := by
  have he : ContDiffAt ℝ ω (fun p : (Data A E × ℝ) × (Curve E) => L.g (p.1.1.1,p.2)) ((d,0),constant d.2) :=
    (L.analytic.contDiffAt (n := ω)).comp ((d,0),constant d.2)
      (f := fun p : (Data A E × ℝ) × (Curve E) => (p.1.1.1,p.2)) (by fun_prop)
  exact contDiffAt_snd.sub ((constant.contDiff.contDiffAt.comp _ contDiffAt_fst.fst.snd).add
    (contDiffAt_fst.snd.smul (primitive.contDiff.contDiffAt.comp _ he)))

omit [CompleteSpace A] in
private theorem eqn_right :
    (fderiv ℝ L.eqn ((d,0),constant d.2) ∘L .inr ℝ (Data A E × ℝ) (Curve E)).IsInvertible := by
  let u := constant d.2
  have hf := (L.eqn_smooth.differentiableAt (by simp)).hasFDerivAt
  have hi : HasFDerivAt (fun v : (Curve E) => ((d, (0 : ℝ)), v))
      (.inr ℝ (Data A E × ℝ) (Curve E)) u :=
    (hasFDerivAt_const (d, (0 : ℝ)) u).prodMk (hasFDerivAt_id u)
  have hc := hf.comp u hi
  have hh : L.eqn ∘ (fun v : (Curve E) => ((d, (0 : ℝ)), v)) = fun v => v - constant d.2 := by
    funext v
    simp [eqn]
  rw [hh] at hc
  exact ⟨ContinuousLinearEquiv.refl ℝ (Curve E),
    ((hasFDerivAt_id u).sub_const (constant d.2)).unique hc⟩

private theorem analytic_arcs :
    ∃ ψ : Data A E × ℝ → (Curve E), ψ (d, 0) = constant d.2 ∧ AnalyticAt ℝ ψ (d, 0) ∧
      (∀ᶠ a in 𝓝 (d, 0), L.eqn (a, ψ a) = 0) ∧
      (∀ᶠ p in 𝓝 ((d, 0), constant d.2), L.eqn p = 0 → ψ p.1 = p.2) := by
  have hc : ContDiffAt ℝ ω L.eqn ((d, 0), constant d.2) := L.eqn_smooth
  have h₀ : L.eqn ((d, 0), constant d.2) = 0 := by simp [eqn]
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hi := L.eqn_right
  refine ⟨hc.implicitFunction hn hi, hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt, ?_, ?_⟩
  · simpa only [h₀] using hc.eventually_apply_implicitFunction hn hi
  · filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hn hi] with p hp h
    exact hp.mp (h.trans h₀.symm)


omit [CompleteSpace A] in
private theorem eqn_apply {p : Data A E} {h : ℝ} {u : (Curve E)} (hu : L.eqn ((p,h),u) = 0)
    (t : J) : u t = p.2 + h • ∫ s in 0..(t : ℝ), run (L.g (p.1,u)) s :=
  congrArg (fun v : (Curve E) => v t) (sub_eq_zero.mp hu)

private def scale (u : (Curve E)) (a : ℝ) : (Curve E) :=
  ⟨fun s => run u (a * s), (continuous_run u).comp (continuous_const.mul continuous_subtype_val)⟩

private theorem dist_scale (u : (Curve E)) (a : ℝ) (y : E) :
    dist (scale u a) (constant y) ≤ dist u (constant y) := by
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro t
  exact (ContinuousMap.dist_le (f := u) (g := constant y) dist_nonneg).mp le_rfl (clip (a * t))


omit [CompleteSpace A] in
private theorem scale_solve {p : Data A E} {h : ℝ} {u : (Curve E)} (hu : L.eqn ((p,h),u) = 0)
    (hp : (p.1,u) ∈ Metric.ball (d.1,constant d.2) L.ε)
    {a : ℝ} (ha : a ∈ J) : L.eqn ((p,h*a),scale u a) = 0 := by
  have hp' : (p.1,scale u a) ∈ Metric.ball (d.1,constant d.2) L.ε := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hp ⊢
    exact ⟨hp.1,(dist_scale _ _ _).trans_lt hp.2⟩
  apply sub_eq_zero.mpr
  apply ContinuousMap.ext
  intro t
  have ht : a * (t : ℝ) ∈ J :=
    abs_le.mp (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ha)).trans (abs_le.mpr t.property))
  have hsub := ordConnected_Icc.uIcc_subset (show (0 : ℝ) ∈ J by norm_num [J]) t.property
  have he : (∫ s in 0..(t : ℝ), run (L.g (p.1,scale u a)) s) =
      ∫ s in 0..(t : ℝ), run (L.g (p.1,u)) (a*s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only [run]
    rw [L.eval _ hp',L.eval _ hp,clip_eq (hsub hs)]
    rfl
  change run u (a*t) = p.2 + (h*a) • ∫ s in 0..(t : ℝ), run (L.g (p.1,scale u a)) s
  rw [he,mul_smul,intervalIntegral.smul_integral_comp_mul_left (run (L.g (p.1,u))),mul_zero]
  rw [run,clip_eq ht]
  exact L.eqn_apply hu _

omit [CompleteSpace A] in
private theorem eqn_deriv {p : Data A E} {h : ℝ} {u : (Curve E)} (hu : L.eqn ((p,h),u) = 0)
    (hp : (p.1,u) ∈ Metric.ball (d.1,constant d.2) L.ε)
    {t : ℝ} (ht : t ∈ Ioo (-1) 1) : HasDerivAt (run u) (h • F (p.1,run u t)) t := by
  have hc := continuous_run (L.g (p.1,u))
  have he : run (L.g (p.1,u)) t = F (p.1,run u t) := L.eval _ hp _
  rw [←he]
  apply (((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_smul h).const_add p.2).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [run, clip_eq (Ioo_subset_Icc_self hs)]
  exact L.eqn_apply hu _

end Lift
open Lift

/-- Analytic local flow in the parameters, initial condition and time,
with a single interval of existence for all sufficiently nearby data. -/
theorem analytic_local (hF : AnalyticAt ℝ F d) :
    ∃ f : Data A E × ℝ → E, ∃ U ∈ 𝓝 d, ∃ δ > (0 : ℝ), ∀ p ∈ U, f (p, 0) = p.2 ∧
      ∀ t ∈ Ioo (-δ) δ, AnalyticAt ℝ f (p, t) ∧
        HasDerivAt (fun s => f (p, s)) (F (p.1,f (p,t))) t := by
  obtain ⟨L⟩ := lift_of_analytic hF
  obtain ⟨ψ, h₀, han, he, hu⟩ := L.analytic_arcs
  let f : Data A E × ℝ → E := fun p => run (ψ p) 1
  have hf : AnalyticAt ℝ f (d, 0) :=
    ((ContinuousMap.evalCLM ℝ (M := E) (clip 1)).analyticAt (ψ (d, 0))).comp han
  obtain ⟨ε', hε', hu'⟩ := Metric.eventually_nhds_iff.mp hu
  let ε := min ε' L.ε
  have hε : 0 < ε := lt_min hε' L.pos
  have hb : ∀ᶠ p in 𝓝 (d, 0), dist (ψ p) (constant d.2) < ε := by
    rw [← h₀]
    exact han.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨η, hη, hh⟩ := Metric.eventually_nhds_iff.mp (hf.eventually_analyticAt.and (he.and hb))
  obtain ⟨δ, hd, hd'⟩ := exists_between (lt_min hε hη)
  refine ⟨f, Metric.ball d δ, Metric.ball_mem_nhds _ hd, δ, hd, ?_⟩
  intro p hp
  have hdist (t : ℝ) (ht : |t| ≤ δ) : dist (p, t) (d, 0) < min ε η := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨lt_trans hp hd', ht.trans_lt hd'⟩
  let u := ψ (p, δ)
  obtain ⟨_, heδ, hsmall⟩ := hh (lt_of_lt_of_le (hdist δ (abs_of_pos hd).le) (min_le_right _ _))
  have harg : (p.1,u) ∈ Metric.ball (d.1,constant d.2) L.ε := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    have he : dist p.1 d.1 ≤ dist p d := by rw [Prod.dist_eq]; exact le_max_left _ _
    exact ⟨(he.trans_lt hp).trans_le (hd'.le.trans ((min_le_left _ _).trans (min_le_right _ _))),
      hsmall.trans_le (min_le_right _ _)⟩
  have hrep (t : ℝ) (ht : |t| ≤ δ) : f (p, t) = run u (t / δ) := by
    have hrat : t / δ ∈ J := by
      apply abs_le.mp
      rw [abs_div, abs_of_pos hd, div_le_one hd]
      exact ht
    have hsol := L.scale_solve heδ harg hrat
    rw [mul_div_cancel₀ _ hd.ne'] at hsol
    have hclose : dist ((p, t), scale u (t / δ)) ((d, 0), constant d.2) < ε := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (hdist t ht) (min_le_left _ _), (dist_scale _ _ _).trans_lt hsmall⟩
    have hit := hu' (hclose.trans_le (min_le_left _ _)) hsol
    change ψ (p, t) = scale u (t / δ) at hit
    unfold f
    rw [hit, run, clip_eq (show (1 : ℝ) ∈ J by norm_num [J])]
    change run u (t / δ * 1) = _
    rw [mul_one]
  constructor
  · rw [hrep 0 (by simpa using hd.le), zero_div, run, clip_eq (show (0 : ℝ) ∈ J by norm_num [J])]
    simpa using L.eqn_apply heδ ⟨0, by norm_num [J]⟩
  · intro t ht
    have ht' : |t| ≤ δ := (abs_lt.mpr ht).le
    refine ⟨(hh (lt_of_lt_of_le (hdist t ht') (min_le_right _ _))).1, ?_⟩
    have ht'' : t / δ ∈ Ioo (-1) 1 := by
      apply abs_lt.mp
      rw [abs_div, abs_of_pos hd, div_lt_one hd]
      exact abs_lt.mpr ht
    have heq : (fun s => f (p, s)) =ᶠ[𝓝 t] (run u ∘ fun s => s / δ) :=
      (isOpen_Ioo.eventually_mem ht).mono (fun s hs => hrep s (abs_lt.mpr hs).le)
    have hder := (L.eqn_deriv heδ harg ht'').scomp t ((hasDerivAt_id t).div_const δ)
    rw [smul_smul, div_mul_cancel₀ _ hd.ne', one_smul] at hder
    rw [hrep t ht']
    exact hder.congr_of_eventuallyEq heq

end
end Dulac.GermFlow

end -- module Dulac.Flow.GermFlow

section -- module Dulac.Flow.GermAlong

/-
Copyright (C) 2026 by Alex Gerko. See docs/FourCycles-LICENSE.txt.
Adapted from FourCycles/GermAlong.lean in the H(2) project.
-/


/-!
# Analytic dependence along a finite arc

A reference trajectory is required only on the given compact time interval.
Short analytic solutions agree on their overlap by ODE uniqueness, giving a
common time interval for all nearby initial points and parameters.
-/

open Filter Set
open scoped Topology ContDiff

namespace Dulac.GermFlow

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {F : Data P E → E}

public def Solution (F : Data P E → E) (c : P) (z : ℝ → E) (t : ℝ) : Prop :=
  HasDerivAt z (F (c,z t)) t ∧ AnalyticAt ℝ F (c,z t)

namespace Solution
variable {c : P} {a b : ℝ} {f g : ℝ → E}

omit [CompleteSpace P] in
theorem lipschitz {s : Set E} (hc : IsCompact s) (h : ∀ x ∈ s, AnalyticAt ℝ F (c,x)) :
    ∃ K, LipschitzOnWith K (fun x => F (c,x)) s := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  intro x hx
  have hf : ContDiffAt ℝ 1 (fun y => F (c,y)) x :=
    (h x hx).contDiffAt.comp x (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨k,U,hU,hk⟩ := hf.exists_lipschitzOnWith
  exact ⟨k,U,nhdsWithin_le_nhds hU,hk⟩

omit [CompleteSpace P] in
theorem unique (hf : ∀ t ∈ Icc a b, Solution F c f t)
    (hg : ∀ t ∈ Icc a b, Solution F c g t) (h : f a = g a) :
    EqOn f g (Icc a b) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).1.continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).1.continuousAt.continuousWithinAt
  have hs := (isCompact_Icc.image_of_continuousOn cf).union (isCompact_Icc.image_of_continuousOn cg)
  obtain ⟨K,hK⟩ := lipschitz (F := F) (c := c) hs (by
    rintro x (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · exact (hf t ht).2
    exact (hg t ht).2)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ x => F (c,x))
    (s := fun _ => f '' Icc a b ∪ g '' Icc a b) (fun _ _ => hK) cf
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) cg
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) h

end Solution

private abbrev Family (P E : Type*) := Data P E × ℝ → E

private def Regular (F : Data P E → E) (f : Family P E) (p : Data P E) (t : ℝ) : Prop :=
  AnalyticAt ℝ f (p, t) ∧ Solution F p.1 (fun s => f (p,s)) t

omit [CompleteSpace P] in
private theorem Regular.congr {f g : Family P E} {p : Data P E} {t : ℝ}
    (hf : Regular F f p t) (h : g =ᶠ[𝓝 (p, t)] f) : Regular F g p t := by
  have he : (fun s => g (p, s)) =ᶠ[𝓝 t] (fun s => f (p, s)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually h
  refine ⟨(hf.1.contDiffAt (n := ω) |>.congr_of_eventuallyEq h).analyticAt, ?_⟩
  change HasDerivAt _ (F (p.1,g (p,t))) t ∧ AnalyticAt ℝ F (p.1,g (p,t))
  rw [h.eq_of_nhds]
  exact ⟨hf.2.1.congr_of_eventuallyEq he,hf.2.2⟩

private def Span (F : Data P E → E) (d : Data P E) (b : ℝ) : Prop :=
  ∃ f : Family P E, ∃ U ∈ 𝓝 d, ∃ δ > (0 : ℝ), ∀ p ∈ U, f (p, 0) = p.2 ∧
    ∀ t ∈ Ioo (-δ) (b + δ), Regular F f p t

private theorem near {d : Data P E} (hF : AnalyticAt ℝ F d) :
    ∃ f : Family P E, ∃ U ∈ 𝓝 d, ∃ δ > (0:ℝ), ∀ p ∈ U, f (p,0) = p.2 ∧
      ∀ t ∈ Ioo (-δ) δ, Regular F f p t := by
  obtain ⟨f,U,hU,δ,hδ,hf⟩ := analytic_local hF
  have he := hf d (mem_of_mem_nhds hU)
  have hg : ContinuousAt (fun q : Data P E × ℝ => (q.1.1,f q)) (d,0) :=
    continuousAt_fst.fst.prodMk ((he.2 _ ⟨neg_neg_of_pos hδ,hδ⟩).1.continuousAt)
  have hv : ∀ᶠ q : Data P E × ℝ in 𝓝 (d,0), AnalyticAt ℝ F (q.1.1,f q) := by
    apply hg.tendsto.eventually
    change ∀ᶠ p in 𝓝 (d.1,f (d,0)), AnalyticAt ℝ F p
    rw [he.1]
    exact hF.eventually_analyticAt
  obtain ⟨ε,hε,hs⟩ := Metric.eventually_nhds_iff.mp hv
  refine ⟨f,U ∩ Metric.ball d ε,inter_mem hU (Metric.ball_mem_nhds d hε),min δ ε,lt_min hδ hε,?_⟩
  intro p hp
  refine ⟨(hf p hp.1).1,?_⟩
  intro t ht
  have hlt := abs_lt.mpr ht
  obtain ⟨h₁,h₂⟩ := (hf p hp.1).2 _ (abs_lt.mp (hlt.trans_le (min_le_left _ _)))
  refine ⟨h₁,h₂,hs (y := (p,t)) ?_⟩
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
  exact ⟨hp.2,hlt.trans_le (min_le_right _ _)⟩

private theorem span_zero {d : Data P E} (hF : AnalyticAt ℝ F d) : Span F d 0 := by
  obtain ⟨f,U,hU,δ,hδ,hf⟩ := near hF
  exact ⟨f,U,hU,δ,hδ,by simpa only [zero_add] using hf⟩

private def restart (f : Family P E) (a : ℝ) (p : Data P E) : Data P E := (p.1, f (p, a))
private def tailFlow (f g : Family P E) (a : ℝ) (q : Data P E × ℝ) :=
  g (restart f a q.1, q.2 - a)

omit [CompleteSpace P] in
private theorem restart_smooth {f : Family P E} {p : Data P E} {a : ℝ} (hf : Regular F f p a) :
    ContDiffAt ℝ ω (restart f a) p := by
  have h : ContDiffAt ℝ ω (fun q : Data P E => (q, a)) p := by fun_prop
  exact contDiffAt_fst.prodMk (hf.1.contDiffAt.comp p h)

omit [CompleteSpace P] in
private theorem tail_regular {f g : Family P E} {p : Data P E} {a t : ℝ}
    (hf : Regular F f p a) (hg : Regular F g (restart f a p) (t - a)) :
    Regular F (tailFlow f g a) p t := by
  have h : ContDiffAt ℝ ω (fun q : Data P E × ℝ => (restart f a q.1, q.2 - a)) (p, t) :=
    ((restart_smooth hf).comp (p, t) contDiffAt_fst).prodMk (contDiffAt_snd.sub contDiffAt_const)
  refine ⟨(hg.1.contDiffAt.comp (p, t) h).analyticAt, ?_⟩
  have hd := hg.2.1.scomp t ((hasDerivAt_id t).sub_const a)
  rw [one_smul] at hd
  exact ⟨hd,hg.2.2⟩

omit [CompleteSpace P] in
/-- Extend an analytic family up to the end of a nearby local chart. -/
private theorem span_extend {d : Data P E} {z : ℝ → E} {a b ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (he : b < a + ε) (h₀ : z 0 = d.2)
    (hz : ∀ t ∈ Icc 0 a, Solution F d.1 z t)
    (hf : Span F d a) {g : Family P E} {V : Set (Data P E)} (hV : V ∈ 𝓝 (d.1, z a))
    (hg : ∀ p ∈ V, g (p, 0) = p.2 ∧ ∀ t ∈ Ioo (-ε) ε, Regular F g p t) :
    Span F d b := by
  obtain ⟨f, U, hU, η, hη, hf⟩ := hf
  have hd : d ∈ U := mem_of_mem_nhds hU
  have he' : 0 < ε := by linarith
  have ha' : a ∈ Ioo (-η) (a + η) := by constructor <;> linarith
  have hfa : f (d, a) = z a := by
    apply Solution.unique (F := F) (c := d.1) (f := fun t => f (d, t))
      _ hz ((hf d hd).1.trans h₀.symm) ⟨ha, le_rfl⟩
    intro t ht
    exact ((hf d hd).2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
  let W := interior (U ∩ (restart f a) ⁻¹' V)
  have hW : W ∈ 𝓝 d := by
    have hv' : V ∈ 𝓝 (restart f a d) := by simpa only [restart, hfa] using hV
    exact interior_mem_nhds.mpr (inter_mem hU
      ((restart_smooth ((hf d hd).2 a ha')).continuousAt.preimage_mem_nhds hv'))
  have hreg (p : Data P E) (hp : p ∈ W) (t : ℝ) (ht : t ∈ Ioo (a - ε) (a + ε)) :
      Regular F (tailFlow f g a) p t := by
    obtain ⟨hp', hv⟩ := interior_subset hp
    exact tail_regular ((hf p hp').2 a ha')
      ((hg _ hv).2 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hagree (p : Data P E) (hp : p ∈ W) (t : ℝ) (hat : a ≤ t)
      (ht : t < a + η) (ht' : t < a + ε) : tailFlow f g a (p, t) = f (p, t) := by
    obtain ⟨hp', hv⟩ := interior_subset hp
    have hstart : tailFlow f g a (p, a) = f (p, a) := by
      simpa only [tailFlow, sub_self, restart] using (hg _ hv).1
    apply Solution.unique (F := F) (c := p.1) (f := fun s => tailFlow f g a (p, s))
      (g := fun s => f (p, s)) _ _ hstart ⟨hat, le_rfl⟩
    · intro s hs
      exact (hreg p hp s ⟨by linarith [hs.1], hs.2.trans_lt ht'⟩).2
    · intro s hs
      exact ((hf p hp').2 s ⟨ha'.1.trans_le hs.1, hs.2.trans_lt ht⟩).2
  let k := fun q : Data P E × ℝ => if q.2 ≤ a then f q else tailFlow f g a q
  let δ := min η (a + ε - b)
  have hδ : 0 < δ := lt_min hη (sub_pos.mpr he)
  refine ⟨k, W, hW, δ, hδ, ?_⟩
  intro p hp
  have hp' : p ∈ U := (interior_subset hp).1
  refine ⟨by simpa only [k, if_pos ha] using (hf p hp').1, ?_⟩
  intro t ht
  have htlo : -η < t := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1
  have hthi : t < a + ε := by
    have : δ ≤ a + ε - b := min_le_right _ _
    linarith [ht.2]
  by_cases hta : t ≤ a
  · have htη : t < a + η := hta.trans_lt ha'.2
    apply ((hf p hp').2 t ⟨htlo, htη⟩).congr
    filter_upwards [prod_mem_nhds (isOpen_interior.mem_nhds hp)
      (Iio_mem_nhds (lt_min htη hthi))] with q hq
    rcases q with ⟨q, s⟩
    unfold k
    split
    · rfl
    · rename_i hs
      exact hagree q hq.1 s (le_of_not_ge hs) (lt_of_lt_of_le hq.2 (min_le_left _ _))
        (lt_of_lt_of_le hq.2 (min_le_right _ _))
  · apply (hreg p hp t ⟨by linarith, hthi⟩).congr
    filter_upwards [prod_mem_nhds (univ_mem : Set.univ ∈ 𝓝 p) (Ioi_mem_nhds (lt_of_not_ge hta))] with q hq
    exact if_neg (not_le.mpr hq.2)

private theorem span_compact {d : Data P E} {T : ℝ} (hT : 0 ≤ T) {z : ℝ → E}
    (h₀ : z 0 = d.2) (hz : ∀ t ∈ Icc 0 T, Solution F d.1 z t) :
    Span F d T := by
  let A := {t : ℝ | t ∈ Icc 0 T ∧ Span F d t}
  have h0 : 0 ∈ A := ⟨⟨le_rfl, hT⟩, span_zero (by simpa only [h₀,Prod.mk.eta] using (hz 0 ⟨le_rfl,hT⟩).2)⟩
  have hA : A.Nonempty := ⟨0, h0⟩
  have hbound : BddAbove A := ⟨T, fun _ h => h.1.2⟩
  let b := sSup A
  have hb : b ∈ Icc 0 T := ⟨le_csSup hbound h0, csSup_le hA (fun _ h => h.1.2)⟩
  obtain ⟨g, V, hV, ε, he, hg⟩ := near (hz b hb).2
  have hcont : ContinuousAt (fun s => (d.1, z s)) b :=
    continuousAt_const.prodMk (hz b hb).1.continuousAt
  have hnear : ∀ᶠ a in 𝓝 b, V ∈ 𝓝 (d.1, z a) ∧ b - ε / 2 < a := by
    filter_upwards [hcont.preimage_mem_nhds (interior_mem_nhds.mpr hV),
      Ioi_mem_nhds (show b - ε / 2 < b by linarith)] with a ha ha'
    exact ⟨mem_interior_iff_mem_nhds.mp ha, ha'⟩
  obtain ⟨l, u, hbu, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  obtain ⟨a, ha, hla⟩ := exists_lt_of_lt_csSup hA hbu.1
  have hab : a ≤ b := le_csSup hbound ha
  obtain ⟨hVa, hba⟩ := hlu ⟨hla, hab.trans_lt hbu.2⟩
  let c := min T (b + ε / 2)
  have hbc : b ≤ c := le_min hb.2 (by linarith)
  have hc : Span F d c := by
    have hca : c < a + ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact span_extend ha.1.1 (hab.trans hbc) hca h₀
      (fun t ht => hz t ⟨ht.1, ht.2.trans ha.1.2⟩) ha.2 hVa hg
  have hcb : c ≤ b := le_csSup hbound (show c ∈ A from ⟨⟨hb.1.trans hbc, min_le_left _ _⟩, hc⟩)
  have hct : c = T := by
    apply min_eq_left
    by_contra! hn
    rw [show c = b + ε / 2 from min_eq_right hn.le] at hcb
    linarith
  exact hct ▸ hc

/-- Jointly analytic dependence on parameters, initial condition
and elapsed time along a given trajectory segment. The open time interval
contains the full closed segment, even for the perturbed fields. -/
theorem analytic_along (c : P) {T : ℝ} (hT : 0 ≤ T) {z : ℝ → E}
    (hz : ∀ t ∈ Icc 0 T, Solution F c z t) :
    ∃ f : Data P E × ℝ → E, ∃ U ∈ 𝓝 (c, z 0), ∃ δ > (0 : ℝ),
      (∀ t ∈ Icc 0 T, f ((c, z 0), t) = z t) ∧
      ∀ p ∈ U, f (p, 0) = p.2 ∧ ∀ t ∈ Ioo (-δ) (T + δ), AnalyticAt ℝ f (p, t) ∧
        Solution F p.1 (fun s => f (p,s)) t := by
  obtain ⟨f, U, hU, δ, hδ, hf⟩ := span_compact (d := (c, z 0)) hT rfl hz
  refine ⟨f, U, hU, δ, hδ, ?_, hf⟩
  have h := hf (c, z 0) (mem_of_mem_nhds hU)
  exact Solution.unique (f := fun t => f ((c, z 0), t))
    (fun t ht => (h.2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2) hz h.1

end
end Dulac.GermFlow
end -- module Dulac.Flow.GermAlong

section -- module Dulac.Dynamics.Passage

/-
Copyright (C) 2026 by Alex Gerko. See docs/FourCycles-LICENSE.txt.
The implicit event time is adapted from FourCycles/AnalyticRay.lean.
-/


/-!
# Analytic transition along a finite regular arc

Given a reference trajectory and a transverse analytic level set at
its end, perturbing the initial point analytically gives analytic
dependence of both a hitting time and the endpoint. No minimal-time
condition is imposed.
-/

namespace Dulac

open Set Function Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An analytic trajectory family along the interval from zero to
`τ r`. The parameter and the elapsed time are joint variables. -/
public structure Travels (X : E → E) (σ : ℝ → E) (ψ : ℝ × ℝ → E) (τ : ℝ → ℝ) (r : ℝ) : Prop where
  pos : 0 < τ r
  time : AnalyticAt ℝ τ r
  start : ψ (r,0) = σ r
  analytic : ∀ t ∈ Icc 0 (τ r), AnalyticAt ℝ ψ (r,t)
  ode : ∀ t ∈ Icc 0 (τ r), HasDerivAt (fun s => ψ (r,s)) (X (ψ (r,t))) t

variable {X : E → E} {σ : ℝ → E} {ψ : ℝ × ℝ → E} {τ : ℝ → ℝ} {r : ℝ}

theorem Travels.endpoint (h : Travels X σ ψ τ r) :
    AnalyticAt ℝ (fun a => ψ (a,τ a)) r :=
  (h.analytic _ (right_mem_Icc.mpr h.pos.le)).comp_of_eq (analyticAt_id.prod h.time) rfl

theorem Travels.mem (h : Travels X σ ψ τ r) (hX : LocallyLipschitz X)
    {C : Set E} (hC : OrbitInvariant X C) (hx : σ r ∈ C) :
    ∀ t ∈ Icc 0 (τ r), ψ (r,t) ∈ C :=
  hC.mem_Icc hX h.ode (h.start.symm ▸ hx)

theorem Travels.closed (h : Travels X σ ψ τ r)
    (he : ψ (r, τ r) = σ r) (hn : X (σ r) ≠ 0) :
    IsPeriodicOrbit X ((fun t => ψ (r,t)) '' Ico 0 (τ r)) :=
  periodicOrbit_of_closed h.pos (he.trans h.start.symm) h.ode (h.start.symm ▸ hn)

/-- Nearby arcs remain inside any prescribed open neighbourhood of
the reference arc, even when the terminal time varies. -/
theorem Travels.eventually_subset (h : Travels X σ ψ τ r) {U : Set E} (ho : IsOpen U)
    (hm : ∀ t ∈ Icc 0 (τ r), ψ (r,t) ∈ U) :
    ∀ᶠ a in 𝓝 r, ∀ t ∈ Icc 0 (τ a), ψ (a,t) ∈ U := by
  have he : ∀ᶠ a in 𝓝 r, ∀ b ∈ Icc (0 : ℝ) 1, ψ (a, b * τ a) ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro b hb
    have hb' : b * τ r ∈ Icc 0 (τ r) :=
      ⟨mul_nonneg hb.1 h.pos.le, mul_le_of_le_one_left h.pos.le hb.2⟩
    have hh : ContinuousAt (fun p : ℝ × ℝ => (p.1, p.2 * τ p.1)) (r,b) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (h.time.continuousAt.comp continuousAt_fst))
    exact ((h.analytic _ hb').continuousAt.comp_of_eq hh rfl) (ho.mem_nhds (hm _ hb'))
  filter_upwards [he, h.time.continuousAt (Ioi_mem_nhds h.pos)] with a ha hp
  intro t ht
  change 0 < τ a at hp
  have ht' : t / τ a ∈ Icc 0 1 := ⟨div_nonneg ht.1 hp.le, (div_le_one hp).mpr ht.2⟩
  simpa only [div_mul_cancel₀ _ hp.ne'] using ha _ ht'

theorem analytic_event [CompleteSpace E] {f : E × ℝ → ℝ} {a : E} {t : ℝ}
    (hf : AnalyticAt ℝ f (a, t)) (hd : deriv (fun s => f (a, s)) t ≠ 0) :
    ∃ τ : E → ℝ, τ a = t ∧ AnalyticAt ℝ τ a ∧
      (∀ᶠ b in 𝓝 a, f (b, τ b) = f (a, t)) ∧
      (∀ᶠ p in 𝓝 (a, t), f p = f (a, t) ↔ τ p.1 = p.2) := by
  have hc := hf.contDiffAt (n := ω)
  have hh : HasDerivAt (fun s => f (a, s)) (fderiv ℝ f (a, t) (0, 1)) t :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))
  rw [hh.deriv] at hd
  have hi : (fderiv ℝ f (a, t) ∘L .inr ℝ E ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd), ?_⟩
    ext
    simp
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨hc.implicitFunction hn hi, hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt, hc.eventually_apply_implicitFunction hn hi,
    hc.eventually_apply_eq_iff_implicitFunction hn hi⟩

variable [CompleteSpace E]

/-- Analytic passage between an initial arc and a final level set. -/
theorem analytic_passage {γ : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt γ (X (γ t)) t)
    (hX : ∀ t ∈ Icc 0 T, AnalyticAt ℝ X (γ t))
    (hσ : AnalyticAt ℝ σ r) (he : σ r = γ 0) {g : E → ℝ}
    (hg : AnalyticAt ℝ g (γ T)) (htr : fderiv ℝ g (γ T) (X (γ T)) ≠ 0) :
    ∃ (ψ : ℝ × ℝ → E) (τ : ℝ → ℝ), τ r = T ∧
      (∀ t ∈ Icc 0 T, ψ (r,t) = γ t) ∧
      ∀ᶠ a in 𝓝 r, Travels X σ ψ τ a ∧ g (ψ (a,τ a)) = g (γ T) := by
  let F (p : ℝ × E) := X p.2
  have hγ : ∀ t ∈ Icc 0 T, GermFlow.Solution F 0 γ t :=
    fun t ht => ⟨hd t ht, (hX t ht).comp_of_eq analyticAt_snd rfl⟩
  obtain ⟨f, U, hU, δ, hδ, href, hf⟩ := GermFlow.analytic_along (0 : ℝ) hT.le hγ
  let ψ (p : ℝ × ℝ) := f ((0, σ p.1),p.2)
  have hbase (t : ℝ) (ht : t ∈ Icc 0 T) : ψ (r,t) = γ t := by
    simpa only [ψ, he] using href t ht
  have hU' : ∀ᶠ a in 𝓝 r, (0, σ a) ∈ U :=
    (continuousAt_const.prodMk hσ.continuousAt) (show U ∈ 𝓝 (0, σ r) from he.symm ▸ hU)
  have hall : ∀ᶠ a in 𝓝 r, ψ (a,0) = σ a ∧ ∀ t ∈ Ioo (-δ) (T + δ),
      AnalyticAt ℝ ψ (a,t) ∧ HasDerivAt (fun s => ψ (a,s)) (X (ψ (a,t))) t := by
    filter_upwards [hU', hσ.eventually_analyticAt] with a ha hσ'
    refine ⟨(hf _ ha).1, fun t ht => ?_⟩
    obtain ⟨han, hsol, _⟩ := (hf _ ha).2 t ht
    exact ⟨han.comp_of_eq ((analyticAt_const.prod (hσ'.comp_of_eq analyticAt_fst rfl)).prod analyticAt_snd) rfl, hsol⟩
  have hT' : T ∈ Ioo (-δ) (T + δ) := by constructor <;> linarith
  obtain ⟨han, hsol⟩ := hall.self_of_nhds.2 T hT'
  have hfinal := hbase T (right_mem_Icc.mpr hT.le)
  rw [← hfinal] at hg htr
  have hder : deriv (fun s => g (ψ (r,s))) T ≠ 0 := by
    rw [show deriv (fun s => g (ψ (r,s))) T = _ from
      (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt T hsol).deriv]
    exact htr
  obtain ⟨τ, heτ, hτ, hev, _⟩ := analytic_event (hg.comp han) hder
  refine ⟨ψ, τ, heτ, hbase, ?_⟩
  have ht : ∀ᶠ a in 𝓝 r, τ a ∈ Ioo 0 (T + δ) :=
    hτ.continuousAt (isOpen_Ioo.mem_nhds (heτ.symm ▸ ⟨hT, hT'.2⟩))
  filter_upwards [hall, ht, hev, hτ.eventually_analyticAt] with a ha ht' hev' haτ
  have hs : Icc 0 (τ a) ⊆ Ioo (-δ) (T + δ) :=
    fun _ h => ⟨(neg_neg_of_pos hδ).trans_le h.1, h.2.trans_lt ht'.2⟩
  exact ⟨⟨ht'.1, haτ, ha.1, fun t h => (ha.2 t (hs h)).1, fun t h => (ha.2 t (hs h)).2⟩,
    hev'.trans (congrArg g hfinal)⟩

end Dulac
end -- module Dulac.Dynamics.Passage

section -- module Dulac.Dynamics.Turning



/-!
# A simple periodic trajectory has no periodic tangent angle

For the index argument of Section 8.1 it suffices to detect nonzero
turning. Average the velocity over a variable fraction of the period.
This continuously deforms the velocity into the half-period secant
without meeting zero. A periodic angle for the velocity would lift
this deformation to periodic angles. The half-period secants at
opposite parameters are negatives of each other, whereas a continuous
periodic real function takes the same value at some pair of opposite
parameters.
-/

namespace Dulac

open Set Function

noncomputable section

/-- Unit direction of a nonzero planar vector. -/
public def unitDirection (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, mem_sphere_zero_iff_norm.mpr (by simp [hz])⟩

theorem continuous_unitDirection {α : Type*} [TopologicalSpace α] {v : α → ℂ}
    (hc : Continuous v) (hn : ∀ t, v t ≠ 0) :
    Continuous (fun t => unitDirection (v t) (hn t)) := by
  exact (hc.div (Complex.continuous_ofReal.comp hc.norm)
    (fun t => by simpa using hn t)).subtype_mk _

/-- Periodicity in the first coordinate of a continuous family of
direction maps passes to a lift if it holds at height zero. -/
private theorem lift_periodic_angles {F : Plane → Circle} (hF : Continuous F)
    {T : ℝ} (hp : ∀ t r, F (t + T, r) = F (t, r))
    {θ : ℝ → ℝ} (hc : Continuous θ) (ht : Periodic θ T)
    (he : ∀ t, Circle.exp (θ t) = F (t, 0)) (r : ℝ) :
    ∃ η : ℝ → ℝ, Continuous η ∧ Periodic η T ∧ ∀ t, Circle.exp (η t) = F (t, r) := by
  have cov := Circle.isCoveringMap_exp
  obtain ⟨G, ⟨h₀, hG⟩, _⟩ :=
    cov.existsUnique_continuousMap_lifts ⟨F, hF⟩ (0, 0) (θ 0) (he 0)
  have hFG (p : Plane) : Circle.exp (G p) = F p := congrFun hG p
  have hGr (u : ℝ) : Continuous (fun t => G (t, u)) :=
    G.continuous.comp (continuous_id.prodMk continuous_const)
  have hb : (fun t => G (t, 0)) = θ :=
    cov.eq_of_comp_eq (hGr 0) hc (funext fun t => (hFG _).trans (he t).symm) 0 h₀
  let H : Plane → ℝ := fun p => G (p.1 + T, p.2)
  have hH : Continuous H :=
    G.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
  have heq : H = G := by
    refine cov.eq_of_comp_eq hH G.continuous ?_ (0, 0) ?_
    · funext p
      exact (hFG _).trans ((hp _ _).trans (hFG _).symm)
    · exact (congrFun hb (0 + T)).trans ((ht 0).trans (congrFun hb 0).symm)
  exact ⟨fun t => G (t, r), hGr r, fun t => congrFun heq (t, r), fun t => hFG (t, r)⟩

/-- The averaged velocity extends the divided secant to step size zero. -/
private def averageVelocity (v : ℝ → ℂ) (t u : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, v (t + u * x)

private theorem continuous_averageVelocity {v : ℝ → ℂ} (hc : Continuous v) :
    Continuous (fun p : Plane => averageVelocity v p.1 p.2) := by
  unfold averageVelocity
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hc.comp (continuous_fst.fst.add (continuous_fst.snd.mul continuous_snd))

private theorem averageVelocity_zero (v : ℝ → ℂ) (t : ℝ) :
    averageVelocity v t 0 = v t := by simp [averageVelocity]

private theorem averageVelocity_eq {v γ : ℝ → ℂ} (hc : Continuous v)
    (hd : ∀ t, HasDerivAt γ (v t) t) (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    averageVelocity v t u = u⁻¹ • (γ (t + u) - γ t) := by
  unfold averageVelocity
  rw [intervalIntegral.integral_comp_add_mul v hu t, mul_zero, add_zero, mul_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]

/-- A regular simple periodic curve does not have a continuous
periodic real lift of its tangent directions. -/
theorem no_periodic_angle {γ v : ℝ → ℂ} {T : ℝ}
    (hT : 0 < T) (hper : Periodic γ T)
    (hd : ∀ t, HasDerivAt γ (v t) t) (hc : Continuous v) (hv : ∀ t, v t ≠ 0)
    (hinj : ∀ a, InjOn γ (Ico a (a + T))) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hp : Periodic θ T) (he : ∀ t, Circle.exp (θ t) = unitDirection (v t) (hv t)) :
    False := by
  have hh : 0 < T / 2 := half_pos hT
  let step := fun u : ℝ => min (T / 2) (max 0 u)
  have hstep (u : ℝ) : 0 ≤ step u ∧ step u ≤ T / 2 :=
    ⟨le_min hh.le (le_max_left _ _), min_le_left _ _⟩
  have h₀ : step 0 = 0 := by simp [step, hh.le]
  have h₁ : step (T / 2) = T / 2 := by simp [step, hh.le]
  let A := fun p : Plane => averageVelocity v p.1 (step p.2)
  have hA : Continuous A := by
    have hst : Continuous step := continuous_const.min (continuous_const.max continuous_id)
    exact (continuous_averageVelocity hc).comp (continuous_fst.prodMk (hst.comp continuous_snd))
  have hne (p : Plane) : A p ≠ 0 := by
    rcases p with ⟨t, u⟩
    change averageVelocity v t (step u) ≠ 0
    rcases (hstep u).1.eq_or_lt with hz | hpos
    · rw [← hz, averageVelocity_zero]
      exact hv t
    rw [averageVelocity_eq hc hd t hpos.ne']
    apply smul_ne_zero (inv_ne_zero hpos.ne')
    apply sub_ne_zero.mpr
    have hlt : step u < T := (hstep u).2.trans_lt (half_lt_self hT)
    intro heq
    have h := hinj t ⟨le_add_of_nonneg_right hpos.le, add_lt_add_right hlt t⟩
      ⟨le_rfl, lt_add_of_pos_right t hT⟩ heq
    exact (lt_add_of_pos_right t hpos).ne' h
  let F := fun p => unitDirection (A p) (hne p)
  have hbase (t u : ℝ) (hu : step u = 0) : Circle.exp (θ t) = F (t, u) := by
    simpa only [F, A, hu, averageVelocity_zero] using he t
  have hperiod (t u : ℝ) : F (t + T, u) = F (t, u) := by
    by_cases hz : step u = 0
    · rw [← hbase _ _ hz, ← hbase _ _ hz, hp]
    have heq : A (t + T, u) = A (t, u) := by
      simp only [A, averageVelocity_eq hc hd _ hz, add_right_comm t T, hper (t + step u), hper t]
    simp only [F, heq]
  have hodd (t : ℝ) : F (t + T / 2, T / 2) = -F (t, T / 2) := by
    have heq : A (t + T / 2, T / 2) = -A (t, T / 2) := by
      simp only [A, h₁, averageVelocity_eq hc hd _ hh.ne', add_assoc, add_halves, hper t,
        ← smul_neg, neg_sub]
    apply Circle.ext
    rw [Circle.coe_neg]
    simp only [F, unitDirection, heq, norm_neg, neg_div]
  obtain ⟨η, hη, hpη, heη⟩ := lift_periodic_angles (continuous_unitDirection hA hne)
    hperiod hθ hp (fun t => hbase t 0 h₀) (T / 2)
  obtain ⟨t, ht⟩ := equal_half_shift hη hpη
  apply Circle.neg_ne_self (F (t, T / 2))
  exact (hodd t).symm.trans ((heη _).symm.trans ((congrArg Circle.exp ht).trans (heη _)))

/-- The restriction of a planar vector field to a periodic trajectory
cannot extend to a continuous zero-free field on the plane. -/
theorem IsPeriodicOrbit.no_nonvanishing_extension {X : Plane → Plane} {s : Set Plane}
    (hs : IsPeriodicOrbit X s) (hX : ContDiff ℝ 1 X)
    {Y : Plane → Plane} (hc : Continuous Y) (hn : ∀ y, Y y ≠ 0) (he : EqOn Y X s) :
    False := by
  obtain ⟨γ, hγ, hp, hnc, hr⟩ := hs
  have hcg : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨T, hT, hg⟩ := periods_eq_zmultiples hcg hnc hp
  have hper : Periodic γ T := show T ∈ periods γ from hg.symm ▸ AddSubgroup.mem_zmultiples T
  let e := Complex.equivRealProdCLM.symm
  let v := e ∘ Y
  have hv : Continuous v := e.continuous.comp hc
  have hvn (x : Plane) : v x ≠ 0 := e.map_ne_zero_iff.mpr (hn x)
  let F := fun p => unitDirection (v p) (hvn p)
  have hF : Continuous F := continuous_unitDirection hv hvn
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (F 0)
  obtain ⟨θ, ⟨_, hθ⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨F, hF⟩ 0 θ₀ hθ₀
  have hd (t : ℝ) : HasDerivAt (e ∘ γ) (v (γ t)) t := by
    have hY := he (show γ t ∈ s from hr ▸ mem_range_self t)
    change HasDerivAt (e ∘ γ) (e (Y (γ t))) t
    rw [hY]
    exact e.hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hi (a : ℝ) : InjOn (e ∘ γ) (Ico a (a + T)) := fun _ hx _ hy heq =>
    solution_injOn_period hX.locallyLipschitz hγ hT hg a hx hy (e.injective heq)
  exact no_periodic_angle hT (hper.comp e) hd (hv.comp hcg) (fun t => hvn (γ t)) hi
    (θ.continuous.comp hcg) (hper.comp θ) (fun t => congrFun hθ (γ t))

end

end Dulac
end -- module Dulac.Dynamics.Turning

section -- module Dulac.Geometry.Move



/-!
# Moving a point in a connected open set

This is used to move a zero outside a bounded region while keeping an
entire periodic orbit fixed. Only continuous injections are needed.
-/

namespace Dulac.Geometry

open Set Function Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

public def CanMove (U : Set E) (x y : E) : Prop :=
  ∃ f : E → E, Continuous f ∧ Injective f ∧ EqOn f id Uᶜ ∧ f x = y

variable {U : Set E} {x y z : E}

omit [NormedSpace ℝ E] in
theorem CanMove.trans (h : CanMove U x y) (k : CanMove U y z) : CanMove U x z := by
  obtain ⟨f, hf, hfi, hfo, rfl⟩ := h
  obtain ⟨g, hg, hgi, hgo, rfl⟩ := k
  exact ⟨g ∘ f, hg.comp hf, hgi.comp hfi,
    fun a ha => (congrArg g (hfo ha)).trans (hgo ha), rfl⟩

theorem canMove_ball {r : ℝ} (hy : y ∈ ball x r) (hU : ball x r ⊆ U) : CanMove U x y := by
  have hd : dist y x < r := hy
  have hr : 0 < r := dist_nonneg.trans_lt hd
  let b : E → ℝ := fun u => max (r - dist u x) 0
  let w := r⁻¹ • (y - x)
  have hw : ‖w‖ < 1 := by
    rw [show ‖w‖ = r⁻¹ * dist y x by simp [w, norm_smul, abs_of_pos hr, dist_eq_norm]]
    rw [← div_eq_inv_mul, div_lt_one hr]
    exact hd
  have hl : LipschitzWith 1 b := by
    apply LipschitzWith.max_const
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rw [abs_le]
    constructor <;> linarith [dist_triangle u v x, dist_triangle v u x, dist_comm u v]
  let f := fun u => u + b u • w
  refine ⟨f, continuous_id.add (hl.continuous.smul continuous_const), ?_, ?_, ?_⟩
  · intro u v he
    by_contra hn
    have hd' := dist_pos.mpr hn
    have he' : u - v = (b v - b u) • w := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add]
      simpa [f, add_comm] using he
    have hb : |b v - b u| ≤ dist u v := by
      simpa [Real.dist_eq, dist_comm v u] using hl.dist_le_mul v u
    have : dist u v < dist u v := calc
      _ = |b v - b u| * ‖w‖ := by rw [dist_eq_norm, he', norm_smul, Real.norm_eq_abs]
      _ ≤ dist u v * ‖w‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ < dist u v := mul_lt_of_lt_one_right hd' hw
    exact lt_irrefl _ this
  · intro a ha
    have hda : r ≤ dist a x := le_of_not_gt fun h => ha (hU h)
    simp [f, b, max_eq_right (sub_nonpos.mpr hda)]
  · simp [f, b, hr.le, w, smul_smul, hr.ne']

theorem canMove_of_preconnected (hU : IsOpen U) (hc : IsPreconnected U)
    (hx : x ∈ U) (hy : y ∈ U) : CanMove U x y := by
  refine hc.induction₂' (CanMove U) ?_ (fun _ _ _ _ _ _ h k => h.trans k) hx hy
  intro a ha
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU a ha
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (half_pos hr))] with u hu
  have hd : dist u a < r/2 := hu
  refine ⟨canMove_ball (hd.trans (half_lt_self hr)) hsub, canMove_ball (r := r/2) ?_ ?_⟩
  · simpa [dist_comm] using hu
  · intro v hv
    apply hsub
    have h : dist v u < r/2 := hv
    change dist v a < r
    linarith [dist_triangle v u a]

end Dulac.Geometry
end -- module Dulac.Geometry.Move

section -- module Dulac.Geometry.Avoid



/-!
# Removing finitely many obstructions in the unbounded components

Given a bounded set K and a finite set Z of points reachable from infinity
off K, we construct a continuous map of the ambient space to the complement
of Z fixing K. This will allow a zero-free extension of a vector field from
a periodic orbit unless a zero is trapped in a bounded component.
-/

namespace Dulac.Geometry

open Set Function Bornology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

public noncomputable def clamp (r : ℝ) (u : E) := (r / max r ‖u‖) • u

theorem continuous_clamp {r : ℝ} (hr : 0 < r) : Continuous (clamp r : E → E) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    (fun u => (hr.trans_le (le_max_left _ ‖u‖)).ne')).smul continuous_id

theorem clamp_small {r : ℝ} (hr : 0 < r) {u : E} (hu : ‖u‖ ≤ r) : clamp r u = u := by
  simp [clamp, max_eq_left hu, hr.ne']

theorem clamp_large {r : ℝ} (hr : 0 < r) {u : E} (hu : r ≤ ‖u‖) : ‖clamp r u‖ = r := by
  rw [clamp, max_eq_right hu, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (hr.trans_le hu)),
    div_mul_cancel₀ _ (hr.trans_le hu).ne']

public def ReachableFromInfinity (K : Set E) (x : E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ IsPreconnected U ∧ U ⊆ Kᶜ ∧ ¬ IsBounded U ∧ x ∈ U

/-- All preimages of the obstructing points are still reachable from infinity.
The moved point has no preimage after clamping. -/
theorem avoid_finite {K Z : Set E} (hK : IsBounded K) (hZ : Z.Finite)
    (h : ∀ z ∈ Z, ReachableFromInfinity K z) :
    ∃ f : E → E, Continuous f ∧ EqOn f id K ∧ ∀ x, f x ∉ Z := by
  classical
  obtain ⟨R, hR, hKR⟩ := hK.exists_pos_norm_lt
  generalize heq : Z.ncard = n
  induction n using Nat.strong_induction_on generalizing Z with
  | h n ih =>
    rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨id, continuous_id, fun _ _ => rfl, by simp⟩
    obtain ⟨U, ho, hc, hd, hu, hxU⟩ := h x hx
    have hy : ∃ y ∈ U, R < ‖y‖ := by
      by_contra! hle
      exact hu (isBounded_iff_forall_norm_le.mpr ⟨R, hle⟩)
    obtain ⟨y, hyU, hyR⟩ := hy
    obtain ⟨g, hg, hgi, hgfix, hgy⟩ := canMove_of_preconnected ho hc hyU hxU
    let A := g ⁻¹' Z
    have hA : A.Finite := hZ.preimage hgi.injOn
    obtain ⟨r, ⟨hr, hry⟩, hnorm⟩ := (Ioo_infinite hyR).exists_notMem_finite (hA.image norm)
    have hr0 := hR.trans hr
    let B := {u ∈ A | ‖u‖ < r}
    have hBA : B ⊆ A := fun _ hv => hv.1
    have hyA : y ∈ A := by change g y ∈ Z; rwa [hgy]
    have hyB : y ∉ B := fun ht => (not_lt.mpr hry.le) ht.2
    have hlt : B.ncard < n := calc
      _ < A.ncard := ncard_lt_ncard (ssubset_of_subset_of_ne hBA
        (fun he => hyB (he.symm ▸ hyA))) hA
      _ ≤ Z.ncard := ncard_le_ncard_of_injOn g (fun _ hz => hz) hgi.injOn hZ
      _ = n := heq
    have hreach : ∀ z ∈ B, ReachableFromInfinity K z := by
      intro z hz
      by_cases hzu : z ∈ U
      · exact ⟨U, ho, hc, hd, hu, hzu⟩
      · have hgz : g z = z := hgfix hzu
        have hzZ : g z ∈ Z := hz.1
        exact h z (hgz ▸ hzZ)
    obtain ⟨f, hf, hfix, hfB⟩ := ih _ hlt (hA.subset hBA) hreach rfl
    refine ⟨g ∘ clamp r ∘ f, hg.comp ((continuous_clamp hr0).comp hf), ?_, ?_⟩
    · intro u huK
      simp only [comp_apply, hfix huK, id_eq, clamp_small hr0 ((hKR u huK).trans hr).le]
      exact hgfix (fun hU => hd hU huK)
    · intro u huZ
      have ha : clamp r (f u) ∈ A := huZ
      rcases lt_or_ge ‖f u‖ r with hsmall | hlarge
      · rw [clamp_small hr0 hsmall.le] at ha
        exact hfB u ⟨ha, hsmall⟩
      · exact hnorm ⟨_, ha, clamp_large hr0 hlarge⟩

end Dulac.Geometry
end -- module Dulac.Geometry.Avoid

section -- module JordanPick.JordanCurve.Arcs



/-!
# Arc scaffolding for the (continuous) Jordan curve theorem

Reusable topology lemmas that split a topological circle into closed arcs, each
homeomorphic to the unit interval.  These feed Maehara's proof of the Jordan
curve theorem.

`Plane := EuclideanSpace ℝ (Fin 2)` and the circle is `Metric.sphere (0:Plane) 1`.

Main deliverables:
* `circleHomeoSphere` / `spherePlaneHomeoCircle` — the bridge between Mathlib's
  `Circle` (unit circle in `ℂ`) and `sphere (0:Plane) 1`.
* `param` — the angle parametrization `ℝ → sphere (0:Plane) 1`, continuous,
  `2π`-periodic, with explicit fibers and surjective.
* `arcHomeoUnitInterval` — a closed arc `param '' Icc a b` (with `a < b`,
  `b - a < 2π`) is homeomorphic to `unitInterval`.
* `sphere_split` — two distinct points cut the circle into two closed arcs, each
  `≃ₜ unitInterval`, with union the whole circle and intersection the two points.
* `jordanCurve_split` — transport of `sphere_split` across a homeomorphism
  `sphere (0:Plane) 1 ≃ₜ K`.
* `exists_proper_arc` — a proper closed subset of the circle sits inside a proper
  closed arc `≃ₜ unitInterval`.
-/

namespace JordanCurve.Arcs

open Metric Set Function Real

/-- The plane `ℝ²`. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ## 1. The circle model bridge -/

/-- A linear isometry equivalence `ℂ ≃ₗᵢ[ℝ] Plane`, from the standard orthonormal
basis of `EuclideanSpace ℝ (Fin 2)`. -/
public noncomputable def complexLIE : ℂ ≃ₗᵢ[ℝ] Plane :=
  Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- The underlying `Equiv` between Mathlib's `Circle` and the unit sphere of the
plane, induced by `complexLIE`. -/
public noncomputable def circleEquivSphere : Circle ≃ sphere (0 : Plane) 1 where
  toFun z := ⟨complexLIE z, by
    rw [mem_sphere_zero_iff_norm, complexLIE.norm_map]; exact z.norm_coe⟩
  invFun w := ⟨complexLIE.symm w, by
    show complexLIE.symm w ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, complexLIE.symm.norm_map, ← mem_sphere_zero_iff_norm]
    exact w.2⟩
  left_inv z := by ext; simp [complexLIE.symm_apply_apply]
  right_inv w := by ext; simp [complexLIE.apply_symm_apply]

/-- **Circle model bridge.** `Circle ≃ₜ sphere (0:Plane) 1`. -/
public noncomputable def circleHomeoSphere : Circle ≃ₜ sphere (0 : Plane) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := circleEquivSphere) <| by
    apply Continuous.subtype_mk
    exact complexLIE.continuous.comp continuous_subtype_val

/-- **Circle model bridge** (as requested): `sphere (0:Plane) 1 ≃ₜ Circle`. -/
public noncomputable def spherePlaneHomeoCircle : sphere (0 : Plane) 1 ≃ₜ Circle :=
  circleHomeoSphere.symm

@[simp] lemma circleHomeoSphere_coe (z : Circle) :
    (circleHomeoSphere z : Plane) = complexLIE z := rfl

/-! ## 2. The angle parametrization -/

/-- The angle parametrization `ℝ → sphere (0:Plane) 1`, `θ ↦` the plane point at
angle `θ` on the unit circle. -/
public noncomputable def param (θ : ℝ) : sphere (0 : Plane) 1 := circleHomeoSphere (Circle.exp θ)

lemma continuous_param : Continuous param :=
  circleHomeoSphere.continuous.comp Circle.exp.continuous

/-- Two angles give the same point iff they differ by an integer multiple of `2π`. -/
lemma param_eq_iff {s t : ℝ} : param s = param t ↔ ∃ m : ℤ, s = t + m * (2 * π) := by
  unfold param
  rw [circleHomeoSphere.injective.eq_iff, Circle.exp_eq_exp]

/-- The parametrization is surjective. -/
lemma param_surjective : Surjective param :=
  circleHomeoSphere.surjective.comp Circle.exp_surjective

/-- The parametrization is `2π`-periodic. -/
lemma param_periodic : Function.Periodic param (2 * π) := by
  intro θ
  rw [param_eq_iff]
  exact ⟨1, by push_cast; ring⟩

/-! ## 2. Closed arc ≃ₜ unitInterval -/

/-- On a closed interval shorter than a full turn, `param` is injective. -/
lemma param_injOn {a b : ℝ} (h : b - a < 2 * π) : InjOn param (Icc a b) := by
  intro s hs t ht hst
  obtain ⟨m, hm⟩ := param_eq_iff.1 hst
  have hp : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨hαs, hsβ⟩ := hs
  obtain ⟨hat, htb⟩ := ht
  have e : s - t = (m : ℝ) * (2 * π) := by linarith
  have hlt : (m : ℝ) * (2 * π) < 1 * (2 * π) := by rw [one_mul, ← e]; linarith
  have hgt : (-1 : ℝ) * (2 * π) < (m : ℝ) * (2 * π) := by rw [neg_one_mul, ← e]; linarith
  have u1 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right hlt hp.le
  have u2 : (-1 : ℝ) < (m : ℝ) := lt_of_mul_lt_mul_right hgt hp.le
  have hm0 : m = 0 := by
    have b1 : m < (1 : ℤ) := by exact_mod_cast u1
    have b2 : (-1 : ℤ) < m := by exact_mod_cast u2
    omega
  rw [hm0] at hm; push_cast at hm; linarith

/-- Image of a closed interval of angles under `param` (a "closed arc"). -/
lemma isClosed_arc (a b : ℝ) : IsClosed (param '' Icc a b) :=
  (isCompact_Icc.image continuous_param).isClosed

/-- On a short closed interval `param` restricts to a homeomorphism onto its
image (the arc). -/
public noncomputable def arcHomeoIcc {a b : ℝ} (h : b - a < 2 * π) :
    (Icc a b) ≃ₜ (param '' Icc a b) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn param (Icc a b) (param_injOn h))
    (continuous_induced_rng.2 (continuous_param.comp continuous_subtype_val))

/-- **Closed arc ≃ₜ unitInterval.** A closed arc `param '' Icc a b` with
`a < b` and `b - a < 2π` is homeomorphic to the unit interval. -/
public noncomputable def arcHomeoUnitInterval {a b : ℝ} (hab : a < b) (h : b - a < 2 * π) :
    (param '' Icc a b) ≃ₜ unitInterval :=
  (arcHomeoIcc h).symm.trans (iccHomeoI a b hab)

/-- The left endpoint `param a` of the arc maps to `0` under `arcHomeoUnitInterval`. -/
lemma arcHomeoUnitInterval_apply_left {a b : ℝ} (hab : a < b) (h : b - a < 2 * π)
    (hmem : param a ∈ param '' Icc a b) :
    arcHomeoUnitInterval hab h ⟨param a, hmem⟩ = 0 := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have key : (arcHomeoIcc h) ⟨a, ha⟩ = ⟨param a, hmem⟩ := Subtype.ext rfl
  have hsymm : (arcHomeoIcc h).symm ⟨param a, hmem⟩ = ⟨a, ha⟩ := by
    rw [← key, Homeomorph.symm_apply_apply]
  apply Subtype.ext
  show ((arcHomeoIcc h).symm.trans (iccHomeoI a b hab) ⟨param a, hmem⟩ : ℝ)
      = ((0 : unitInterval) : ℝ)
  rw [Homeomorph.trans_apply, hsymm, iccHomeoI_apply_coe, Set.Icc.coe_zero]
  show (a - a) / (b - a) = 0
  rw [sub_self, zero_div]

/-- The right endpoint `param b` of the arc maps to `1` under `arcHomeoUnitInterval`. -/
lemma arcHomeoUnitInterval_apply_right {a b : ℝ} (hab : a < b) (h : b - a < 2 * π)
    (hmem : param b ∈ param '' Icc a b) :
    arcHomeoUnitInterval hab h ⟨param b, hmem⟩ = 1 := by
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have key : (arcHomeoIcc h) ⟨b, hb⟩ = ⟨param b, hmem⟩ := Subtype.ext rfl
  have hsymm : (arcHomeoIcc h).symm ⟨param b, hmem⟩ = ⟨b, hb⟩ := by
    rw [← key, Homeomorph.symm_apply_apply]
  apply Subtype.ext
  show ((arcHomeoIcc h).symm.trans (iccHomeoI a b hab) ⟨param b, hmem⟩ : ℝ)
      = ((1 : unitInterval) : ℝ)
  rw [Homeomorph.trans_apply, hsymm, iccHomeoI_apply_coe, Set.Icc.coe_one]
  show (b - a) / (b - a) = 1
  rw [div_self (by linarith : b - a ≠ 0)]

/-! ## 2b. Interior of an arc is path-connected -/

/-- **Interior of an arc is path-connected.** If `A ≃ₜ unitInterval` via `e` and two
points `x, y ∈ A` are the endpoints (`{e x, e y} = {0, 1}`), then `A \ {x, y}` — the
arc with its endpoints removed — is path-connected. -/
theorem arc_interior_isPathConnected {X : Type*} [TopologicalSpace X] {A : Set X}
    (e : A ≃ₜ unitInterval) {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (he : ({e ⟨x, hx⟩, e ⟨y, hy⟩} : Set unitInterval) = {0, 1}) :
    IsPathConnected (A \ {x, y}) := by
  -- endpoint values, extracted from the set equality
  have hmx : e ⟨x, hx⟩ ∈ ({0, 1} : Set unitInterval) := by
    rw [← he]; exact Set.mem_insert _ _
  have hmy : e ⟨y, hy⟩ ∈ ({0, 1} : Set unitInterval) := by
    rw [← he]; exact Set.mem_insert_of_mem _ rfl
  have h0 : (0 : unitInterval) ∈ ({e ⟨x, hx⟩, e ⟨y, hy⟩} : Set unitInterval) := by
    rw [he]; exact Set.mem_insert _ _
  have h1 : (1 : unitInterval) ∈ ({e ⟨x, hx⟩, e ⟨y, hy⟩} : Set unitInterval) := by
    rw [he]; exact Set.mem_insert_of_mem _ rfl
  -- the parametrizing map from `Ioo 0 1 ⊆ ℝ`
  set g : ℝ → X := fun s => ((e.symm (Set.projIcc 0 1 (by norm_num) s) : A) : X) with hg
  have hgcont : Continuous g :=
    continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc)
  have hIoo : IsPathConnected (Set.Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num⟩
  have himg : g '' Set.Ioo (0 : ℝ) 1 = A \ {x, y} := by
    ext p
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
      have hproj : Set.projIcc (0 : ℝ) 1 (by norm_num) s = ⟨s, hsI⟩ :=
        Set.projIcc_of_mem _ hsI
      refine ⟨(e.symm _).2, ?_⟩
      rintro (hgx | hgy)
      · -- g s = x is impossible
        have heq : e.symm (Set.projIcc (0 : ℝ) 1 (by norm_num) s) = ⟨x, hx⟩ :=
          Subtype.ext hgx
        have hval : Set.projIcc (0 : ℝ) 1 (by norm_num) s = e ⟨x, hx⟩ := by
          rw [← heq, Homeomorph.apply_symm_apply]
        rw [hproj] at hval
        rcases hmx with hxe | hxe
        · rw [hxe] at hval
          exact absurd (congrArg Subtype.val hval) (by simpa using hs.1.ne')
        · rw [Set.mem_singleton_iff] at hxe; rw [hxe] at hval
          exact absurd (congrArg Subtype.val hval) (by simpa using hs.2.ne)
      · -- g s = y is impossible
        have heq : e.symm (Set.projIcc (0 : ℝ) 1 (by norm_num) s) = ⟨y, hy⟩ :=
          Subtype.ext hgy
        have hval : Set.projIcc (0 : ℝ) 1 (by norm_num) s = e ⟨y, hy⟩ := by
          rw [← heq, Homeomorph.apply_symm_apply]
        rw [hproj] at hval
        rcases hmy with hye | hye
        · rw [hye] at hval
          exact absurd (congrArg Subtype.val hval) (by simpa using hs.1.ne')
        · rw [Set.mem_singleton_iff] at hye; rw [hye] at hval
          exact absurd (congrArg Subtype.val hval) (by simpa using hs.2.ne)
    · rintro ⟨hpA, hpxy⟩
      have hpx : p ≠ x := fun h => hpxy (Or.inl h)
      have hpy : p ≠ y := fun h => hpxy (Or.inr h)
      set t : unitInterval := e ⟨p, hpA⟩ with ht
      have htne0 : t ≠ 0 := by
        intro h; apply hpx
        rcases h0 with h0e | h0e
        · have : e ⟨p, hpA⟩ = e ⟨x, hx⟩ := by rw [← ht, h, h0e]
          exact congrArg Subtype.val (e.injective this)
        · rw [Set.mem_singleton_iff] at h0e
          have : e ⟨p, hpA⟩ = e ⟨y, hy⟩ := by rw [← ht, h, h0e]
          exact absurd (congrArg Subtype.val (e.injective this)) hpy
      have htne1 : t ≠ 1 := by
        intro h; apply hpx
        rcases h1 with h1e | h1e
        · have : e ⟨p, hpA⟩ = e ⟨x, hx⟩ := by rw [← ht, h, h1e]
          exact congrArg Subtype.val (e.injective this)
        · rw [Set.mem_singleton_iff] at h1e
          have : e ⟨p, hpA⟩ = e ⟨y, hy⟩ := by rw [← ht, h, h1e]
          exact absurd (congrArg Subtype.val (e.injective this)) hpy
      have htmem : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne t.2.1 ?_, lt_of_le_of_ne t.2.2 ?_⟩
        · intro h; exact htne0 (Subtype.ext h.symm)
        · intro h; exact htne1 (Subtype.ext h)
      refine ⟨(t : ℝ), htmem, ?_⟩
      have hproj : Set.projIcc (0 : ℝ) 1 (by norm_num) (t : ℝ) = t :=
        Set.projIcc_val _ t
      show ((e.symm (Set.projIcc (0 : ℝ) 1 (by norm_num) (t : ℝ)) : A) : X) = p
      rw [hproj, ht, Homeomorph.symm_apply_apply]
  rw [← himg]
  exact hIoo.image hgcont

/-- **`arc_interior_joinedIn`.** For an arc `A ≃ₜ unitInterval` via `e` whose two
endpoints are `x, y` (`{e x, e y} = {0, 1}`), any two interior points `u, v ∈ A`
(neither equal to `x` nor `y`) are joined by a path inside `A \ {x, y}`. -/
theorem arc_interior_joinedIn {X : Type*} [TopologicalSpace X] {A : Set X}
    (e : A ≃ₜ unitInterval) {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (he : ({e ⟨x, hx⟩, e ⟨y, hy⟩} : Set unitInterval) = {0, 1})
    {u v : X} (hu : u ∈ A) (hv : v ∈ A)
    (hux : u ∉ ({x, y} : Set X)) (hvx : v ∉ ({x, y} : Set X)) :
    JoinedIn (A \ {x, y}) u v :=
  (arc_interior_isPathConnected e hx hy he).joinedIn u ⟨hu, hux⟩ v ⟨hv, hvx⟩

/-! ## 3. The two-point split -/

/-- **Two-point split.** Two distinct points `x`, `y` on the circle cut it into
two closed arcs `A₁`, `A₂`, each homeomorphic to the unit interval, whose union
is the whole circle and whose intersection is exactly `{x, y}`. -/
theorem sphere_split {x y : sphere (0 : Plane) 1} (hxy : x ≠ y) :
    ∃ A₁ A₂ : Set (sphere (0 : Plane) 1),
      IsClosed A₁ ∧ IsClosed A₂ ∧ A₁ ∪ A₂ = univ ∧ A₁ ∩ A₂ = {x, y} ∧
      Nonempty (A₁ ≃ₜ unitInterval) ∧ Nonempty (A₂ ≃ₜ unitInterval) ∧
      IsPathConnected (A₁ \ {x, y}) ∧ IsPathConnected (A₂ \ {x, y}) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨α, hα⟩ := param_surjective x
  obtain ⟨β₀, hβ₀⟩ := param_surjective y
  set β := toIocMod hp α β₀ with hβdef
  have hmemβ : β ∈ Ioc α (α + 2 * π) := toIocMod_mem_Ioc hp α β₀
  -- `param β = y`
  have hpar_β : param β = y := by
    have hz : β₀ - β = (toIocDiv hp α β₀ : ℤ) • (2 * π) := self_sub_toIocMod hp α β₀
    rw [zsmul_eq_mul] at hz
    have hpp : param β = param β₀ := by
      rw [param_eq_iff]; exact ⟨-(toIocDiv hp α β₀), by push_cast; linarith⟩
    rw [hpp, hβ₀]
  -- `β < α + 2π` (else `y = x`)
  have hβlt : β < α + 2 * π := by
    rcases lt_or_eq_of_le hmemβ.2 with h | h
    · exact h
    · exact absurd (by rw [← hpar_β, h, param_periodic, hα] : y = x).symm hxy
  have hlen1 : β - α < 2 * π := by linarith [hβlt]
  have hlen2 : (α + 2 * π) - β < 2 * π := by linarith [hmemβ.1]
  -- union is everything
  have hunion : (param '' Icc α β) ∪ (param '' Icc β (α + 2 * π)) = univ := by
    rw [← image_union, Icc_union_Icc_eq_Icc hmemβ.1.le hβlt.le,
      param_periodic.image_Icc hp α, param_surjective.range_eq]
  -- intersection is `{x, y}`
  have hinter : (param '' Icc α β) ∩ (param '' Icc β (α + 2 * π)) = {x, y} := by
    ext z
    simp only [mem_inter_iff, mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨s, hs, hsz⟩, ⟨t, ht, htz⟩⟩
      have hst : param s = param t := hsz.trans htz.symm
      obtain ⟨m, hm⟩ := param_eq_iff.1 hst
      obtain ⟨hαs, hsβ⟩ := hs
      obtain ⟨hβt, htα⟩ := ht
      have e : s - t = (m : ℝ) * (2 * π) := by linarith
      have hm_ub : (m : ℝ) ≤ 0 := by
        have h2 : (m : ℝ) * (2 * π) ≤ 0 * (2 * π) := by rw [zero_mul, ← e]; linarith
        exact le_of_mul_le_mul_right h2 hp
      have hm_lb : (-1 : ℝ) ≤ (m : ℝ) := by
        have h2 : (-1 : ℝ) * (2 * π) ≤ (m : ℝ) * (2 * π) := by
          rw [neg_one_mul, ← e]; linarith
        exact le_of_mul_le_mul_right h2 hp
      have hcase : m = 0 ∨ m = -1 := by
        have a0 : m ≤ (0 : ℤ) := by exact_mod_cast hm_ub
        have a1 : (-1 : ℤ) ≤ m := by exact_mod_cast hm_lb
        omega
      rcases hcase with h0 | h1
      · right
        have hst2 : s = t := by rw [h0] at hm; push_cast at hm; linarith
        have hsβeq : s = β := le_antisymm hsβ (by rw [hst2]; exact hβt)
        rw [← hsz, hsβeq]; exact hpar_β
      · left
        have hst2 : s = t - 2 * π := by rw [h1] at hm; push_cast at hm; linarith
        have hsαeq : s = α := le_antisymm (by rw [hst2]; linarith) hαs
        rw [← hsz, hsαeq]; exact hα
    · rintro (rfl | rfl)
      · exact ⟨⟨α, ⟨le_refl α, hmemβ.1.le⟩, hα⟩,
          ⟨α + 2 * π, ⟨hβlt.le, le_refl _⟩, by rw [param_periodic]; exact hα⟩⟩
      · exact ⟨⟨β, ⟨hmemβ.1.le, le_refl β⟩, hpar_β⟩,
          ⟨β, ⟨le_refl β, hβlt.le⟩, hpar_β⟩⟩
  -- path-connectedness of the two arcs with their shared endpoints removed
  have hmem_α₁ : param α ∈ param '' Icc α β := ⟨α, left_mem_Icc.2 hmemβ.1.le, rfl⟩
  have hmem_β₁ : param β ∈ param '' Icc α β := ⟨β, right_mem_Icc.2 hmemβ.1.le, rfl⟩
  have hxA1 : x ∈ param '' Icc α β := hα ▸ hmem_α₁
  have hyA1 : y ∈ param '' Icc α β := hpar_β ▸ hmem_β₁
  have hpc1 : IsPathConnected (param '' Icc α β \ {x, y}) := by
    refine arc_interior_isPathConnected (arcHomeoUnitInterval hmemβ.1 hlen1) hxA1 hyA1 ?_
    have hex : arcHomeoUnitInterval hmemβ.1 hlen1 ⟨x, hxA1⟩ = 0 := by
      rw [show (⟨x, hxA1⟩ : ↥(param '' Icc α β)) = ⟨param α, hmem_α₁⟩ from
        Subtype.ext hα.symm]
      exact arcHomeoUnitInterval_apply_left hmemβ.1 hlen1 hmem_α₁
    have hey : arcHomeoUnitInterval hmemβ.1 hlen1 ⟨y, hyA1⟩ = 1 := by
      rw [show (⟨y, hyA1⟩ : ↥(param '' Icc α β)) = ⟨param β, hmem_β₁⟩ from
        Subtype.ext hpar_β.symm]
      exact arcHomeoUnitInterval_apply_right hmemβ.1 hlen1 hmem_β₁
    rw [hex, hey]
  have hmem_β₂ : param β ∈ param '' Icc β (α + 2 * π) :=
    ⟨β, left_mem_Icc.2 hβlt.le, rfl⟩
  have hmem_α₂ : param (α + 2 * π) ∈ param '' Icc β (α + 2 * π) :=
    ⟨α + 2 * π, right_mem_Icc.2 hβlt.le, rfl⟩
  have hxeq : param (α + 2 * π) = x := by rw [param_periodic]; exact hα
  have hxA2 : x ∈ param '' Icc β (α + 2 * π) := hxeq ▸ hmem_α₂
  have hyA2 : y ∈ param '' Icc β (α + 2 * π) := hpar_β ▸ hmem_β₂
  have hpc2 : IsPathConnected (param '' Icc β (α + 2 * π) \ {x, y}) := by
    refine arc_interior_isPathConnected (arcHomeoUnitInterval hβlt hlen2) hxA2 hyA2 ?_
    have hex : arcHomeoUnitInterval hβlt hlen2 ⟨x, hxA2⟩ = 1 := by
      rw [show (⟨x, hxA2⟩ : ↥(param '' Icc β (α + 2 * π))) = ⟨param (α + 2 * π), hmem_α₂⟩
        from Subtype.ext hxeq.symm]
      exact arcHomeoUnitInterval_apply_right hβlt hlen2 hmem_α₂
    have hey : arcHomeoUnitInterval hβlt hlen2 ⟨y, hyA2⟩ = 0 := by
      rw [show (⟨y, hyA2⟩ : ↥(param '' Icc β (α + 2 * π))) = ⟨param β, hmem_β₂⟩ from
        Subtype.ext hpar_β.symm]
      exact arcHomeoUnitInterval_apply_left hβlt hlen2 hmem_β₂
    rw [hex, hey]; exact Set.pair_comm 1 0
  exact ⟨param '' Icc α β, param '' Icc β (α + 2 * π),
    isClosed_arc α β, isClosed_arc β (α + 2 * π), hunion, hinter,
    ⟨arcHomeoUnitInterval hmemβ.1 hlen1⟩, ⟨arcHomeoUnitInterval hβlt hlen2⟩, hpc1, hpc2⟩

/-! ## 4. Transport across a homeomorphism to a Jordan curve -/

/-- **Transport to a Jordan curve.** Given a homeomorphism `f` from the circle to
a space `K` and two distinct points, the images of the two arcs split `K` into two
closed arcs `≃ₜ unitInterval` meeting exactly at `{f x, f y}`. -/
theorem jordanCurve_split {K : Type*} [TopologicalSpace K]
    (f : sphere (0 : Plane) 1 ≃ₜ K) {x y : sphere (0 : Plane) 1} (hxy : x ≠ y) :
    ∃ A₁ A₂ : Set K,
      IsClosed A₁ ∧ IsClosed A₂ ∧ A₁ ∪ A₂ = univ ∧ A₁ ∩ A₂ = {f x, f y} ∧
      Nonempty (A₁ ≃ₜ unitInterval) ∧ Nonempty (A₂ ≃ₜ unitInterval) ∧
      IsPathConnected (A₁ \ {f x, f y}) ∧ IsPathConnected (A₂ \ {f x, f y}) := by
  obtain ⟨A₁, A₂, hc1, hc2, hu, hi, ⟨e1⟩, ⟨e2⟩, hpc1, hpc2⟩ := sphere_split hxy
  have himg1 : f '' (A₁ \ {x, y}) = f '' A₁ \ {f x, f y} := by
    rw [Set.image_sdiff f.injective, Set.image_insert_eq, Set.image_singleton]
  have himg2 : f '' (A₂ \ {x, y}) = f '' A₂ \ {f x, f y} := by
    rw [Set.image_sdiff f.injective, Set.image_insert_eq, Set.image_singleton]
  refine ⟨f '' A₁, f '' A₂, f.isClosedMap _ hc1, f.isClosedMap _ hc2, ?_, ?_,
    ⟨(f.image A₁).symm.trans e1⟩, ⟨(f.image A₂).symm.trans e2⟩,
    himg1 ▸ hpc1.image f.continuous, himg2 ▸ hpc2.image f.continuous⟩
  · rw [← image_union, hu, image_univ, f.surjective.range_eq]
  · rw [← Set.image_inter f.injective, hi, Set.image_insert_eq, Set.image_singleton]

/-! ## 5. A proper closed arc containing a proper closed set -/

/-- **Proper arc containing a set.** A proper closed subset `C` of the circle is
contained in a proper closed arc `A` (homeomorphic to the unit interval). -/
theorem exists_proper_arc {C : Set (sphere (0 : Plane) 1)}
    (hC : IsClosed C) (hCne : C ≠ univ) :
    ∃ A : Set (sphere (0 : Plane) 1),
      C ⊆ A ∧ A ≠ univ ∧ IsClosed A ∧ Nonempty (A ≃ₜ unitInterval) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem C).1 hCne
  obtain ⟨γ, hγ⟩ := param_surjective z
  have hopen : IsOpen (param ⁻¹' Cᶜ) := hC.isOpen_compl.preimage continuous_param
  have hmemγ : γ ∈ param ⁻¹' Cᶜ := by rw [mem_preimage, hγ]; exact hz
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.1 hopen γ hmemγ
  set δ := min (ε / 2) (π / 2) with hδdef
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδπ : δ < π := lt_of_le_of_lt (min_le_right _ _) (by linarith [pi_pos])
  have hδε : δ ≤ ε := le_trans (min_le_left _ _) (by linarith)
  have hsub : Ioo (γ - δ) (γ + δ) ⊆ param ⁻¹' Cᶜ := by
    intro w hw
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨hw1, hw2⟩ := hw
    constructor <;> linarith
  -- `z ∉ A`, so `A ≠ univ`
  have hzA : z ∉ param '' Icc (γ + δ) (γ + 2 * π - δ) := by
    rintro ⟨θ, hθ, hθz⟩
    have hpe : param θ = param γ := by rw [hθz, hγ]
    obtain ⟨m, hm⟩ := param_eq_iff.1 hpe
    obtain ⟨hθ1, hθ2⟩ := hθ
    have e : (m : ℝ) * (2 * π) = θ - γ := by linarith
    have hpos : (0 : ℝ) < (m : ℝ) * (2 * π) := by rw [e]; linarith
    have hlt : (m : ℝ) * (2 * π) < 2 * π := by rw [e]; linarith
    have m1 : (0 : ℝ) < (m : ℝ) :=
      lt_of_mul_lt_mul_right (by rw [zero_mul]; exact hpos) hp.le
    have m2 : (m : ℝ) < 1 :=
      lt_of_mul_lt_mul_right (by rw [one_mul]; exact hlt) hp.le
    have a0 : (0 : ℤ) < m := by exact_mod_cast m1
    have a1 : m < (1 : ℤ) := by exact_mod_cast m2
    omega
  refine ⟨param '' Icc (γ + δ) (γ + 2 * π - δ), ?_,
    (Set.ne_univ_iff_exists_notMem _).2 ⟨z, hzA⟩, isClosed_arc _ _,
    ⟨arcHomeoUnitInterval (by linarith) (by linarith)⟩⟩
  -- `C ⊆ A`
  intro c hc
  obtain ⟨θc, hθc⟩ := param_surjective c
  set θ' := toIcoMod hp (γ + δ) θc with hθ'def
  have hmem' : θ' ∈ Ico (γ + δ) (γ + δ + 2 * π) := toIcoMod_mem_Ico hp (γ + δ) θc
  have hpar' : param θ' = c := by
    have hz2 : θc - θ' = (toIcoDiv hp (γ + δ) θc : ℤ) • (2 * π) :=
      self_sub_toIcoMod hp (γ + δ) θc
    rw [zsmul_eq_mul] at hz2
    have : param θ' = param θc := by
      rw [param_eq_iff]; exact ⟨-(toIcoDiv hp (γ + δ) θc), by push_cast; linarith⟩
    rw [this, hθc]
  have hθ'ub : θ' ≤ γ + 2 * π - δ := by
    by_contra h
    rw [not_le] at h
    have hmem2 : θ' - 2 * π ∈ Ioo (γ - δ) (γ + δ) := by
      constructor
      · linarith
      · linarith [hmem'.2]
    have hpre : (θ' - 2 * π) ∈ param ⁻¹' Cᶜ := hsub hmem2
    rw [mem_preimage] at hpre
    have hpc : param (θ' - 2 * π) = c := by
      rw [show θ' = (θ' - 2 * π) + 2 * π by ring, param_periodic] at hpar'
      exact hpar'
    rw [hpc] at hpre
    exact hpre hc
  exact ⟨θ', ⟨hmem'.1, hθ'ub⟩, hpar'⟩

end JordanCurve.Arcs
end -- module JordanPick.JordanCurve.Arcs

section -- module JordanPick.JordanCurve.Brouwer



/-!
# Toward the 2D Brouwer fixed point theorem

We build the classical topological proof of the two-dimensional Brouwer fixed
point theorem, in four phases:

* **Phase 1** — the once-around loop on `AddCircle 1` is not homotopic (rel
  endpoints) to the constant loop.  This is the mathematical heart: it is proved
  from the covering `ℝ → AddCircle 1` via unique path lifting
  (`IsCoveringMap.liftPath_apply_one_eq_of_homotopicRel`).
* **Phase 1.5** — transport of Phase 1 across `AddCircle 1 ≃ₜ Circle ≃ₜ
  sphere (0:ℝ²) 1` to obtain a non-nullhomotopic loop on the geometric circle.
* **Phase 2** — no retraction of the disk onto its boundary circle: a retraction
  would give a null-homotopy of the Phase 1.5 loop.
* **Phase 3** — Brouwer for the closed unit disk (`brouwer_disk`): a
  fixed-point-free self-map yields a retraction (ray construction).
* **Phase 4** — the general convex/compact/nonempty statement `brouwerFPT`.
-/

namespace JordanCurve.Brouwer

open Metric Set Function unitInterval Topology
open scoped RealInnerProductSpace

/-- The plane `ℝ²`. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ## Phase 1 — the once-around loop on `AddCircle 1` is not nullhomotopic -/

/-- The covering map `ℝ → AddCircle 1`. -/
theorem cover : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) :=
  AddCircle.isCoveringMap_coe 1

/-- The once-around loop `t ↦ ↑t` in `AddCircle 1`. -/
public noncomputable def acLoop : C(I, AddCircle (1 : ℝ)) :=
  ⟨fun t => ((t : ℝ) : AddCircle (1 : ℝ)), cover.continuous.comp continuous_subtype_val⟩

/-- The lift of `acLoop` to `ℝ` starting at `0`: the identity `t ↦ ↑t`. -/
public noncomputable def idLift : C(I, ℝ) := ⟨fun t => (t : ℝ), continuous_subtype_val⟩

@[simp] lemma acLoop_apply (t : I) : acLoop t = ((t : ℝ) : AddCircle (1 : ℝ)) := rfl
@[simp] lemma idLift_apply (t : I) : idLift t = (t : ℝ) := rfl

/-- **Phase 1.** The once-around loop is not homotopic rel endpoints to the
constant loop. -/
theorem acLoop_not_homotopic :
    ¬ acLoop.HomotopicRel (ContinuousMap.const I (0 : AddCircle (1 : ℝ))) {0, 1} := by
  intro h
  have h0 : acLoop 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := by simp
  have h1 : (ContinuousMap.const I (0 : AddCircle (1 : ℝ))) 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    simp
  have key := cover.liftPath_apply_one_eq_of_homotopicRel h (0 : ℝ) h0 h1
  -- Identify the two lifts.
  have e1 : cover.liftPath acLoop (0 : ℝ) h0 = idLift := by
    refine ((cover.eq_liftPath_iff' h0).mpr ⟨?_, ?_⟩).symm
    · ext t; simp
    · simp
  have e2 : cover.liftPath (ContinuousMap.const I (0 : AddCircle (1 : ℝ))) (0 : ℝ) h1
      = ContinuousMap.const I (0 : ℝ) := cover.liftPath_const h1
  rw [e1, e2] at key
  simp at key

/-! ## Phase 1.5 — transport to the geometric circle `sphere (0:ℝ²) 1` -/

/-- The homeomorphism `AddCircle 1 ≃ₜ sphere (0:ℝ²) 1`, via `Circle`. -/
public noncomputable def acToSphere : AddCircle (1 : ℝ) ≃ₜ sphere (0 : Plane) 1 :=
  (AddCircle.homeomorphCircle (one_ne_zero)).trans Arcs.circleHomeoSphere

/-- The base point of the sphere loop. -/
public noncomputable def sBase : sphere (0 : Plane) 1 := acToSphere 0

/-- The once-around loop on the geometric circle `sphere (0:ℝ²) 1`. -/
public noncomputable def sLoop : C(I, sphere (0 : Plane) 1) :=
  (⟨acToSphere, acToSphere.continuous⟩ : C(AddCircle (1 : ℝ), sphere (0 : Plane) 1)).comp acLoop

@[simp] lemma sLoop_apply (t : I) : sLoop t = acToSphere (acLoop t) := rfl

lemma sLoop_zero : sLoop 0 = sBase := by simp [sBase]

/-- **Phase 1.5.** The once-around loop on the geometric circle is not homotopic
rel endpoints to the constant loop. -/
theorem sLoop_not_homotopic :
    ¬ sLoop.HomotopicRel (ContinuousMap.const I sBase) {0, 1} := by
  intro h
  apply acLoop_not_homotopic
  have hh := h.comp_continuousMap
    (⟨acToSphere.symm, acToSphere.symm.continuous⟩ : C(sphere (0 : Plane) 1, AddCircle (1 : ℝ)))
  have e1 : (⟨acToSphere.symm, acToSphere.symm.continuous⟩ :
      C(sphere (0 : Plane) 1, AddCircle (1 : ℝ))).comp sLoop = acLoop := by
    ext t; simp [sLoop, acToSphere.symm_apply_apply]
  have e2 : (⟨acToSphere.symm, acToSphere.symm.continuous⟩ :
      C(sphere (0 : Plane) 1, AddCircle (1 : ℝ))).comp (ContinuousMap.const I sBase)
      = ContinuousMap.const I (0 : AddCircle (1 : ℝ)) := by
    ext t; simp [sBase, acToSphere.symm_apply_apply]
  rwa [e1, e2] at hh

lemma sLoop_one : sLoop 1 = sBase := by
  have : acLoop 1 = (0 : AddCircle (1 : ℝ)) := by
    simp only [acLoop_apply]
    have : ((1 : I) : ℝ) = (1 : ℝ) := rfl
    rw [this]; exact AddCircle.coe_period 1
  simp [sBase, this]

/-! ## Phase 2 — no retraction of the disk onto its boundary circle -/

/-- The straight-line contraction point `(1-t)·(loop s) + t·base` in the disk. -/
public noncomputable def diskPt (t s : I) : Plane :=
  (1 - (t : ℝ)) • (sLoop s : Plane) + (t : ℝ) • (sBase : Plane)

lemma diskPt_mem (t s : I) : diskPt t s ∈ closedBall (0 : Plane) 1 := by
  have hv : (sLoop s : Plane) ∈ closedBall (0 : Plane) 1 :=
    sphere_subset_closedBall (sLoop s).2
  have hw : (sBase : Plane) ∈ closedBall (0 : Plane) 1 :=
    sphere_subset_closedBall sBase.2
  exact convex_closedBall 0 1 hv hw (by unit_interval) (by unit_interval) (by ring)

lemma continuous_diskPt : Continuous (fun p : I × I => diskPt p.1 p.2) := by
  unfold diskPt
  fun_prop

/-- The contraction as a continuous map into the disk. -/
public noncomputable def diskMap : C(I × I, closedBall (0 : Plane) 1) :=
  ⟨fun p => ⟨diskPt p.1 p.2, diskPt_mem p.1 p.2⟩,
    (continuous_diskPt).subtype_mk _⟩

/-- **Phase 2.** There is no retraction of the closed disk onto its boundary
circle. -/
theorem no_retraction (ρ : C(closedBall (0 : Plane) 1, closedBall (0 : Plane) 1))
    (hrange : ∀ x, (ρ x : Plane) ∈ sphere (0 : Plane) 1)
    (hid : ∀ x : closedBall (0 : Plane) 1,
      (x : Plane) ∈ sphere (0 : Plane) 1 → (ρ x : Plane) = (x : Plane)) :
    False := by
  apply sLoop_not_homotopic
  -- The homotopy `H t s = ρ ((1-t)·loop s + t·base)`, valued in the sphere.
  set H : C(I × I, sphere (0 : Plane) 1) :=
    ⟨fun p => ⟨(ρ (diskMap p) : Plane), hrange _⟩,
      (map_continuous ρ |>.comp (map_continuous diskMap)).subtype_val.subtype_mk _⟩ with hH
  refine ⟨{
    toContinuousMap := H
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · -- H (0, s) = sLoop s
    intro s
    have hmem : (diskMap (0, s) : Plane) ∈ sphere (0 : Plane) 1 := by
      show diskPt 0 s ∈ _
      simp only [diskPt, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact (sLoop s).2
    apply Subtype.ext
    show (ρ (diskMap (0, s)) : Plane) = (sLoop s : Plane)
    rw [hid _ hmem]
    show (diskMap (0, s) : Plane) = (sLoop s : Plane)
    show diskPt 0 s = (sLoop s : Plane)
    simp [diskPt]
  · -- H (1, s) = base
    intro s
    have hmem : (diskMap (1, s) : Plane) ∈ sphere (0 : Plane) 1 := by
      show diskPt 1 s ∈ _
      simp only [diskPt, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      exact sBase.2
    apply Subtype.ext
    show (ρ (diskMap (1, s)) : Plane) = (sBase : Plane)
    rw [hid _ hmem]
    show (diskMap (1, s) : Plane) = (sBase : Plane)
    show diskPt 1 s = (sBase : Plane)
    simp [diskPt]
  · -- rel endpoints: for s ∈ {0,1}, H t s = sLoop s = base
    intro t s hs
    have hs' : (sLoop s : Plane) = (sBase : Plane) := by
      rcases hs with h | h
      · rw [show s = (0 : I) from h, sLoop_zero]
      · rw [show s = (1 : I) from h, sLoop_one]
    have hmem : (diskMap (t, s) : Plane) ∈ sphere (0 : Plane) 1 := by
      show diskPt t s ∈ _
      simp only [diskPt, hs', ← add_smul, sub_add_cancel, one_smul]
      exact sBase.2
    apply Subtype.ext
    show (ρ (diskMap (t, s)) : Plane) = (sLoop s : Plane)
    rw [hid _ hmem, hs']
    show (diskMap (t, s) : Plane) = (sBase : Plane)
    show diskPt t s = (sBase : Plane)
    simp only [diskPt, hs', ← add_smul, sub_add_cancel, one_smul]

/-! ## Phase 3 — Brouwer for the closed unit disk

Given a fixed-point-free self-map `f` of the disk, the ray from `f x` through `x`
exits the boundary circle at a point `ρ x`; this `ρ` is a retraction, forbidden
by Phase 2. -/

section Disk

variable (f : C(closedBall (0 : Plane) 1, closedBall (0 : Plane) 1))

/-- The direction vector `x - f x` of the ray. -/
public noncomputable def dvec (x : closedBall (0 : Plane) 1) : Plane := (x : Plane) - (f x : Plane)

/-- Quadratic coefficient `A = ‖x - f x‖²`. -/
public noncomputable def Acoef (x : closedBall (0 : Plane) 1) : ℝ := ⟪dvec f x, dvec f x⟫
/-- Coefficient `B = ⟪f x, x - f x⟫`. -/
public noncomputable def Bcoef (x : closedBall (0 : Plane) 1) : ℝ := ⟪(f x : Plane), dvec f x⟫
/-- Coefficient `C = ‖f x‖² - 1 ≤ 0`. -/
public noncomputable def Ccoef (x : closedBall (0 : Plane) 1) : ℝ := ‖(f x : Plane)‖ ^ 2 - 1
/-- Discriminant `B² - A·C ≥ 0`. -/
public noncomputable def discr (x : closedBall (0 : Plane) 1) : ℝ := (Bcoef f x) ^ 2 - Acoef f x * Ccoef f x
/-- The (larger) root parameter `t = (-B + √disc)/A`. -/
public noncomputable def tparam (x : closedBall (0 : Plane) 1) : ℝ :=
  (- Bcoef f x + Real.sqrt (discr f x)) / Acoef f x
/-- The exit point `ρ x = f x + t·(x - f x)` on the boundary circle. -/
public noncomputable def rhoPt (x : closedBall (0 : Plane) 1) : Plane :=
  (f x : Plane) + tparam f x • dvec f x

variable (hf : ∀ x, (f x : Plane) ≠ (x : Plane))
include hf

lemma dvec_ne (x) : dvec f x ≠ 0 := by
  simp only [dvec, sub_ne_zero]; exact fun h => hf x h.symm

lemma Acoef_pos (x) : 0 < Acoef f x := by
  rw [Acoef, real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (dvec_ne f hf x)) 2

omit hf in
lemma Ccoef_nonpos (x) : Ccoef f x ≤ 0 := by
  rw [Ccoef, sub_nonpos]
  have : ‖(f x : Plane)‖ ≤ 1 := by
    have := (f x).2; rw [mem_closedBall, dist_zero_right] at this; exact this
  nlinarith [norm_nonneg (f x : Plane)]

lemma discr_nonneg (x) : 0 ≤ discr f x := by
  have hA := (Acoef_pos f hf x).le
  have hC := Ccoef_nonpos f x
  have : 0 ≤ Acoef f x * (- Ccoef f x) := mul_nonneg hA (by linarith)
  rw [discr]; nlinarith [sq_nonneg (Bcoef f x)]

/-- The exit point lies on the unit circle. -/
lemma norm_rhoPt (x) : ‖rhoPt f x‖ = 1 := by
  have hA := Acoef_pos f hf x
  have hsq : (Real.sqrt (discr f x)) ^ 2 = discr f x :=
    Real.sq_sqrt (discr_nonneg f hf x)
  have hnormsq : ‖rhoPt f x‖ ^ 2 = 1 := by
    rw [rhoPt, norm_add_sq_real, norm_smul, real_inner_smul_right]
    have hAe : ⟪dvec f x, dvec f x⟫ = Acoef f x := rfl
    have hBe : ⟪(f x : Plane), dvec f x⟫ = Bcoef f x := rfl
    have hCe : ‖(f x : Plane)‖ ^ 2 = Ccoef f x + 1 := by rw [Ccoef]; ring
    rw [hBe, hCe]
    have hnd : ‖dvec f x‖ ^ 2 = Acoef f x := by
      rw [← real_inner_self_eq_norm_sq]; rfl
    rw [Real.norm_eq_abs, mul_pow, sq_abs, hnd]
    -- Now: (C+1) + 2*(t*B) + t^2 * A = 1, with t = (-B+√disc)/A
    rw [tparam]
    field_simp
    rw [discr] at hsq ⊢
    nlinarith [hsq, hA]
  have := norm_nonneg (rhoPt f x)
  nlinarith [hnormsq, this]

/-- On the boundary circle, `ρ` is the identity. -/
lemma rhoPt_of_mem_sphere (x : closedBall (0 : Plane) 1)
    (hx : (x : Plane) ∈ sphere (0 : Plane) 1) :
    rhoPt f x = (x : Plane) := by
  have hxn : ‖(x : Plane)‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hx
  have hA := Acoef_pos f hf x
  have eA : Acoef f x = ‖dvec f x‖ ^ 2 := real_inner_self_eq_norm_sq _
  have eC : Ccoef f x = ‖(f x : Plane)‖ ^ 2 - 1 := rfl
  have hAdd : dvec f x + (f x : Plane) = (x : Plane) := by rw [dvec]; abel
  have hcomm : ⟪dvec f x, (f x : Plane)⟫ = Bcoef f x := by rw [Bcoef, real_inner_comm]
  have hexp : ‖(x : Plane)‖ ^ 2
      = ‖dvec f x‖ ^ 2 + 2 * ⟪dvec f x, (f x : Plane)⟫ + ‖(f x : Plane)‖ ^ 2 := by
    rw [← hAdd, norm_add_sq_real]
  rw [hxn, hcomm] at hexp
  -- A + 2B + C = 0
  have hkey : Acoef f x + 2 * Bcoef f x + Ccoef f x = 0 := by
    rw [eA, eC]; linear_combination -hexp
  -- A + B = ⟪x, x - f x⟫ = 1 - ⟪x, f x⟫ ≥ 0
  have hApB : Acoef f x + Bcoef f x = ⟪(x : Plane), dvec f x⟫ := by
    rw [Acoef, Bcoef, ← inner_add_left, hAdd]
  have hxd : ⟪(x : Plane), dvec f x⟫ = 1 - ⟪(x : Plane), (f x : Plane)⟫ := by
    rw [dvec, inner_sub_right, real_inner_self_eq_norm_sq, hxn]; norm_num
  have hcs : ⟪(x : Plane), (f x : Plane)⟫ ≤ 1 := by
    have hfn : ‖(f x : Plane)‖ ≤ 1 := by
      have := (f x).2; rwa [mem_closedBall, dist_zero_right] at this
    calc ⟪(x : Plane), (f x : Plane)⟫ ≤ ‖(x : Plane)‖ * ‖(f x : Plane)‖ := real_inner_le_norm _ _
      _ ≤ 1 * 1 := by rw [hxn]; exact mul_le_mul le_rfl hfn (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hAB : 0 ≤ Acoef f x + Bcoef f x := by rw [hApB, hxd]; linarith
  -- disc = (A+B)², so √disc = A+B, t = 1
  have hdisc : discr f x = (Acoef f x + Bcoef f x) ^ 2 := by
    rw [discr]; linear_combination (-Acoef f x) * hkey
  have hsqrt : Real.sqrt (discr f x) = Acoef f x + Bcoef f x := by
    rw [hdisc, Real.sqrt_sq hAB]
  have ht1 : tparam f x = 1 := by
    have hnum : -Bcoef f x + (Acoef f x + Bcoef f x) = Acoef f x := by ring
    rw [tparam, hsqrt, hnum, div_self hA.ne']
  rw [rhoPt, ht1, one_smul, dvec]; abel

/-! ### Continuity of the retraction -/

omit hf in
lemma continuous_fval : Continuous fun x : closedBall (0 : Plane) 1 => (f x : Plane) :=
  continuous_subtype_val.comp (map_continuous f)

omit hf in
lemma continuous_dvec : Continuous (dvec f) :=
  continuous_subtype_val.sub (continuous_fval f)

omit hf in
lemma continuous_Acoef : Continuous (Acoef f) :=
  (continuous_dvec f).inner (continuous_dvec f)

omit hf in
lemma continuous_Bcoef : Continuous (Bcoef f) :=
  (continuous_fval f).inner (continuous_dvec f)

omit hf in
lemma continuous_Ccoef : Continuous (Ccoef f) :=
  ((continuous_fval f).norm.pow 2).sub continuous_const

omit hf in
lemma continuous_discr : Continuous (discr f) :=
  ((continuous_Bcoef f).pow 2).sub ((continuous_Acoef f).mul (continuous_Ccoef f))

lemma continuous_tparam : Continuous (tparam f) :=
  Continuous.div (((continuous_Bcoef f).neg).add (continuous_discr f).sqrt)
    (continuous_Acoef f) (fun x => (Acoef_pos f hf x).ne')

lemma continuous_rhoPt : Continuous (rhoPt f) :=
  (continuous_fval f).add ((continuous_tparam f hf).smul (continuous_dvec f))

end Disk

/-- **Phase 3.** Brouwer's fixed point theorem for the closed unit disk. -/
theorem brouwer_disk (f : C(closedBall (0 : Plane) 1, closedBall (0 : Plane) 1)) :
    ∃ x, f x = x := by
  by_contra hcon
  push Not at hcon
  have hf : ∀ x, (f x : Plane) ≠ (x : Plane) := fun x h => hcon x (Subtype.ext h)
  have hρmem : ∀ x, rhoPt f x ∈ closedBall (0 : Plane) 1 := fun x => by
    rw [mem_closedBall, dist_zero_right, norm_rhoPt f hf x]
  refine no_retraction ⟨fun x => ⟨rhoPt f x, hρmem x⟩, (continuous_rhoPt f hf).subtype_mk _⟩
    (fun x => ?_) (fun x hx => ?_)
  · show rhoPt f x ∈ sphere (0 : Plane) 1
    rw [mem_sphere_zero_iff_norm]; exact norm_rhoPt f hf x
  · show rhoPt f x = (x : Plane)
    exact rhoPt_of_mem_sphere f hf x hx

/-! ## Phase 4 — general nonempty compact convex sets -/

/-- Transfer of the fixed-point property along a homeomorphism. -/
theorem fixedPoint_transfer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X ≃ₜ Y) (hY : ∀ g : C(Y, Y), ∃ y, g y = y) (f : C(X, X)) : ∃ x, f x = x := by
  obtain ⟨y, hy⟩ := hY ((⟨φ, φ.continuous⟩ : C(X, Y)).comp
      (f.comp (⟨φ.symm, φ.symm.continuous⟩ : C(Y, X))))
  refine ⟨φ.symm y, ?_⟩
  have hfy : φ (f (φ.symm y)) = y := hy
  calc f (φ.symm y) = φ.symm (φ (f (φ.symm y))) := (φ.symm_apply_apply _).symm
    _ = φ.symm y := by rw [hfy]

/-! ### Brouwer on an arbitrary closed ball (by rescaling) -/

/-- Rescaling homeomorphism `closedBall 0 R ≃ₜ closedBall 0 1` (`x ↦ R⁻¹ • x`). -/
public noncomputable def ballScale (R : ℝ) (hR : 0 < R) :
    closedBall (0 : Plane) R ≃ₜ closedBall (0 : Plane) 1 where
  toFun x := ⟨R⁻¹ • (x : Plane), by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have hx : ‖(x : Plane)‖ ≤ R := by have := x.2; rwa [mem_closedBall, dist_zero_right] at this
    rw [inv_mul_le_iff₀ hR]; simpa using hx⟩
  invFun y := ⟨R • (y : Plane), by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have hy : ‖(y : Plane)‖ ≤ 1 := by have := y.2; rwa [mem_closedBall, dist_zero_right] at this
    nlinarith [norm_nonneg (y : Plane)]⟩
  left_inv x := by ext; simp [smul_smul, mul_inv_cancel₀ hR.ne']
  right_inv y := by ext; simp [smul_smul, inv_mul_cancel₀ hR.ne']
  -- `fun_prop` rather than term-mode `Continuous.subtype_mk`: since Mathlib
  -- `905b9581`, unifying `Continuous.subtype_mk _ ?hp` against the `continuous_invFun`
  -- field of this `where` block diverges (it exhausts even a 1M heartbeat budget in
  -- `isDefEq`). Not a proof-size problem — hoisting the membership obligations into
  -- standalone lemmas does not help; only avoiding that unification does.
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Brouwer for a closed ball of arbitrary positive radius.** -/
theorem brouwer_ball (R : ℝ) (hR : 0 < R)
    (f : C(closedBall (0 : Plane) R, closedBall (0 : Plane) R)) : ∃ x, f x = x :=
  fixedPoint_transfer (ballScale R hR) (fun g => brouwer_disk g) f

/-! ### Nearest-point projection onto a nonempty compact convex set

Any nonempty compact convex set `s ⊆ ℝ²` is a retract of any closed ball
containing it, via the (nonexpansive, hence continuous) nearest-point
projection.  This yields Brouwer for all such `s` uniformly — in particular the
degenerate empty-interior case is handled without any dimension reduction. -/

section Projection

variable {s : Set Plane} (hconv : Convex ℝ s) (hcomp : IsCompact s) (hne : s.Nonempty)

/-- Nearest-point projection of `u` onto the nonempty compact convex set `s`. -/
public noncomputable def projFun (u : Plane) : Plane :=
  (exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete hconv u).choose

lemma projFun_mem (u : Plane) : projFun hconv hcomp hne u ∈ s :=
  (exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete hconv u).choose_spec.1

/-- The variational characterization of the projection. -/
lemma projFun_inner_le (u : Plane) {w : Plane} (hw : w ∈ s) :
    ⟪u - projFun hconv hcomp hne u, w - projFun hconv hcomp hne u⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hconv (projFun_mem hconv hcomp hne u)).mp
    (exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete hconv u).choose_spec.2 w hw

/-- The projection fixes the points of `s`. -/
lemma projFun_eq_self {u : Plane} (hu : u ∈ s) : projFun hconv hcomp hne u = u := by
  have h := projFun_inner_le hconv hcomp hne u hu
  rw [real_inner_self_eq_norm_sq] at h
  have hz : u - projFun hconv hcomp hne u = 0 := by
    have hn := norm_nonneg (u - projFun hconv hcomp hne u)
    have : ‖u - projFun hconv hcomp hne u‖ = 0 := by nlinarith
    rwa [norm_eq_zero] at this
  rw [sub_eq_zero] at hz; exact hz.symm

/-- The projection is nonexpansive. -/
lemma projFun_dist_le (u₁ u₂ : Plane) :
    ‖projFun hconv hcomp hne u₁ - projFun hconv hcomp hne u₂‖ ≤ ‖u₁ - u₂‖ := by
  set v₁ := projFun hconv hcomp hne u₁
  set v₂ := projFun hconv hcomp hne u₂
  have hb1 : 0 ≤ ⟪u₁ - v₁, v₁ - v₂⟫ := by
    have h := projFun_inner_le hconv hcomp hne u₁ (projFun_mem hconv hcomp hne u₂)
    rw [show v₂ - v₁ = -(v₁ - v₂) by abel, inner_neg_right] at h
    linarith
  have hb2 : ⟪u₂ - v₂, v₁ - v₂⟫ ≤ 0 :=
    projFun_inner_le hconv hcomp hne u₂ (projFun_mem hconv hcomp hne u₁)
  have decomp : ⟪u₁ - u₂, v₁ - v₂⟫
      = ⟪u₁ - v₁, v₁ - v₂⟫ - ⟪u₂ - v₂, v₁ - v₂⟫ + ⟪v₁ - v₂, v₁ - v₂⟫ := by
    have hsum : u₁ - u₂ = (u₁ - v₁ - (u₂ - v₂)) + (v₁ - v₂) := by abel
    rw [← inner_sub_left, ← inner_add_left, ← hsum]
  have key : ‖v₁ - v₂‖ ^ 2 ≤ ⟪u₁ - u₂, v₁ - v₂⟫ := by
    rw [decomp, ← real_inner_self_eq_norm_sq]; linarith
  have hcs : ⟪u₁ - u₂, v₁ - v₂⟫ ≤ ‖u₁ - u₂‖ * ‖v₁ - v₂‖ := real_inner_le_norm _ _
  rcases (norm_nonneg (v₁ - v₂)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · have hsq : ‖v₁ - v₂‖ * ‖v₁ - v₂‖ ≤ ‖u₁ - u₂‖ * ‖v₁ - v₂‖ := by
      rw [← pow_two]; exact le_trans key hcs
    exact le_of_mul_le_mul_right hsq hpos

lemma continuous_projFun : Continuous (projFun hconv hcomp hne) :=
  (LipschitzWith.mk_one (fun u₁ u₂ => by
    rw [dist_eq_norm, dist_eq_norm]; exact projFun_dist_le hconv hcomp hne u₁ u₂)).continuous

end Projection

/-- **The 2D Brouwer fixed point theorem.** Every continuous self-map of a
nonempty compact convex subset of `ℝ²` has a fixed point.  This matches the
`JordanCurve.BrouwerFPT` interface used to discharge the Jordan curve theorem.

The set `s` is contained in a closed ball `closedBall 0 R`; the nearest-point
projection `r : closedBall 0 R → s` is a continuous retraction, so the self-map
`incl ∘ f ∘ r` of the ball has (by `brouwer_ball`) a fixed point `x`, whose
coordinates lie in `s`, whence `r x` is a fixed point of `f`. -/
theorem brouwerFPT : ∀ s : Set Plane, Convex ℝ s → IsCompact s → s.Nonempty →
    ∀ f : C(s, s), ∃ x, f x = x := by
  intro s hconv hcomp hne f
  obtain ⟨R, hR, hsub⟩ := hcomp.isBounded.subset_closedBall_lt 0 0
  let incl : C(s, closedBall (0 : Plane) R) :=
    ⟨fun y => ⟨(y : Plane), hsub y.2⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C(closedBall (0 : Plane) R, s) :=
    ⟨fun x => ⟨projFun hconv hcomp hne (x : Plane), projFun_mem hconv hcomp hne (x : Plane)⟩,
      ((continuous_projFun hconv hcomp hne).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_ball R hR (incl.comp (f.comp r))
  refine ⟨r x, ?_⟩
  apply Subtype.ext
  have hval : (f (r x) : Plane) = (x : Plane) := congrArg Subtype.val hx
  have hxs : (x : Plane) ∈ s := by rw [← hval]; exact (f (r x)).2
  have hrx : ((r x : s) : Plane) = (x : Plane) := projFun_eq_self hconv hcomp hne hxs
  show (f (r x) : Plane) = ((r x : s) : Plane)
  rw [hval, hrx]
end JordanCurve.Brouwer
end -- module JordanPick.JordanCurve.Brouwer

section -- module JordanPick.JordanCurve.Counting



/-!
# Counting plumbing for the Jordan curve theorem

Pure-topology lemmas, independent of any geometry, used to turn the statement
"the complement of the curve has exactly two connected components" into the
numerical fact `Nat.card (ConnectedComponents …) = 2`.

The geometry side works with `connectedComponentIn S x` for `S : Set Plane` the
(open, nonempty) complement of the curve, and with two distinguished points in
the two components.  This file provides:

* `nat_card_connectedComponents_eq_two` — from two points in distinct components
  together covering everything, conclude `Nat.card (ConnectedComponents X) = 2`.
* `connectedComponents_subtype_eq_iff` — the bridge identifying equality of
  classes of subtype points with equality of `connectedComponentIn`.
-/

namespace JordanCurve.Counting

open Set

variable {X : Type*} [TopologicalSpace X]

/-- If a space `X` has two points `a`, `b` lying in distinct connected components
and every point's component is one of those two, then `X` has exactly two
connected components. -/
theorem nat_card_connectedComponents_eq_two
    (a b : X) (hab : ConnectedComponents.mk a ≠ ConnectedComponents.mk b)
    (hcover : ∀ x : X, ConnectedComponents.mk x = ConnectedComponents.mk a
                     ∨ ConnectedComponents.mk x = ConnectedComponents.mk b) :
    Nat.card (ConnectedComponents X) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨ConnectedComponents.mk a, ConnectedComponents.mk b, hab, ?_⟩
  rw [eq_univ_iff_forall]
  intro z
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
  rcases hcover x with h | h
  · exact mem_insert_iff.mpr (Or.inl h)
  · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr h))

/-- Bridge lemma.  For two points `x`, `y` of a subset `S`, the connected
components of the corresponding subtype points agree iff their
`connectedComponentIn S` subsets agree.  This lets the geometry side, which
phrases things via `connectedComponentIn S`, feed
`nat_card_connectedComponents_eq_two`. -/
theorem connectedComponents_subtype_eq_iff {S : Set X} {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) :
    ConnectedComponents.mk (⟨x, hx⟩ : S) = ConnectedComponents.mk (⟨y, hy⟩ : S)
      ↔ connectedComponentIn S x = connectedComponentIn S y := by
  rw [connectedComponentIn_eq_image hx, connectedComponentIn_eq_image hy,
    (image_injective.mpr Subtype.coe_injective).eq_iff,
    ← ConnectedComponents.coe_eq_coe]

end JordanCurve.Counting
end -- module JordanPick.JordanCurve.Counting

section -- module JordanPick.JordanCurve



/-!
# The (continuous) Jordan Curve Theorem, via Brouwer — Maehara's proof

Target (lean-eval `jordan_curve`, pure Mathlib): a continuous injection
`r : S¹ → ℝ²` has a complement with exactly two connected components.

**Strategy (Maehara, *The Jordan curve theorem via the Brouwer fixed point
theorem*, Amer. Math. Monthly 1984).** Reduce to the Brouwer fixed point theorem,
taken here as an explicit interface `BrouwerFPT` (to be discharged from upstream
Mathlib — PR #36770 is landing Brouwer — or built separately). The reduction uses:

* **Lemma 2 (crossing)** — two transversal paths in a rectangle must meet; proved
  directly from Brouwer via an explicit map of the square to its boundary.
* **Lemma 1** — if `ℝ²∖J` is disconnected, each component has `J` as its
  boundary; via the Tietze extension theorem + Brouwer.
* **Main construction** — using the farthest pair `a,b ∈ J` and the points
  `l,m,p,q` on a vertical segment, show `ℝ²∖J` has exactly one bounded component;
  with the unique unbounded component that gives exactly two.

This file is imported by the top-level `JordanPick` module and is complete:
sorry-free, with `#print axioms JordanCurve.jordan_curve` reporting only
`[propext, Classical.choice, Quot.sound]`.
-/

namespace JordanCurve

open Metric Set Function Bornology

/-- The plane `ℝ²` as used by the eval problem. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- **Brouwer fixed point theorem** (interface). Every continuous self-map of a
nonempty convex compact subset of the plane has a fixed point. Discharged
separately (upstream Mathlib PR #36770, or a standalone build). All of Maehara's
argument is `BrouwerFPT → …`. -/
public def BrouwerFPT : Prop :=
  ∀ s : Set Plane, Convex ℝ s → IsCompact s → s.Nonempty →
    ∀ f : C(s, s), ∃ x, f x = x

/-- **Lemma 2 (crossing lemma, Maehara).** Two continuous paths in a rectangle
`[a,b]×[c,d]`, one running from the left edge to the right edge (`h`), the other
from the bottom edge to the top edge (`v`), must meet. Proved directly from
Brouwer: if they were disjoint, the explicit normalized map
`F(s,t) = ((v₁ t − h₁ s)/N, (h₂ s − v₂ t)/N)` (with `N` the sup-norm of
`h s − v t`) sends the parameter square `[-1,1]²` to its boundary with no fixed
point. Coordinates are `p 0`, `p 1` of `p : Plane`. -/
theorem crossing (hbr : BrouwerFPT) {a b c d : ℝ} (_hab : a ≤ b) (_hcd : c ≤ d)
    (h v : ℝ → Plane)
    (hh : ContinuousOn h (Icc (-1) 1)) (hv : ContinuousOn v (Icc (-1) 1))
    (hhE : ∀ t ∈ Icc (-1:ℝ) 1, h t 0 ∈ Icc a b ∧ h t 1 ∈ Icc c d)
    (hvE : ∀ t ∈ Icc (-1:ℝ) 1, v t 0 ∈ Icc a b ∧ v t 1 ∈ Icc c d)
    (hh1 : h (-1) 0 = a) (hh2 : h 1 0 = b)
    (hv1 : v (-1) 1 = c) (hv2 : v 1 1 = d) :
    ∃ s ∈ Icc (-1:ℝ) 1, ∃ t ∈ Icc (-1:ℝ) 1, h s = v t := by
  by_contra hcon
  push Not at hcon
  -- `hcon : ∀ s ∈ Icc (-1) 1, ∀ t ∈ Icc (-1) 1, h s ≠ v t`
  -- The parameter square `Q = [-1,1]²`.
  set Q : Set Plane := {p | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-1:ℝ) 1} with hQdef
  have hQ0 : ∀ p ∈ Q, p 0 ∈ Icc (-1:ℝ) 1 := fun p hp => hp.1
  have hQ1 : ∀ p ∈ Q, p 1 ∈ Icc (-1:ℝ) 1 := fun p hp => hp.2
  -- `Q` is convex.
  have hconv : Convex ℝ Q := by
    have c0 : Convex ℝ {p : Plane | p 0 ∈ Icc (-1:ℝ) 1} := by
      exact (convex_Icc (-1:ℝ) 1).is_linear_preimage (EuclideanSpace.proj (0:Fin 2)).isLinear
    have c1 : Convex ℝ {p : Plane | p 1 ∈ Icc (-1:ℝ) 1} := by
      exact (convex_Icc (-1:ℝ) 1).is_linear_preimage (EuclideanSpace.proj (1:Fin 2)).isLinear
    exact c0.inter c1
  -- `Q` is compact (closed and bounded in a finite-dimensional space).
  have hcomp : IsCompact Q := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have d0 : IsClosed {p : Plane | p 0 ∈ Icc (-1:ℝ) 1} :=
        isClosed_Icc.preimage (EuclideanSpace.proj (0:Fin 2)).continuous
      have d1 : IsClosed {p : Plane | p 1 ∈ Icc (-1:ℝ) 1} :=
        isClosed_Icc.preimage (EuclideanSpace.proj (1:Fin 2)).continuous
      exact d0.inter d1
    · apply (Metric.isBounded_closedBall (x := (0:Plane)) (r := 2)).subset
      intro p hp
      simp only [mem_closedBall, dist_zero_right]
      have h0 : |p 0| ≤ 1 := abs_le.2 ⟨hp.1.1, hp.1.2⟩
      have h1 : |p 1| ≤ 1 := abs_le.2 ⟨hp.2.1, hp.2.2⟩
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by ring, Real.sqrt_sq]; norm_num]
      apply Real.sqrt_le_sqrt
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
  have hne0 : Q.Nonempty := by
    refine ⟨0, ?_, ?_⟩ <;>
      · simp only [mem_Icc, show (0:Plane) 0 = 0 from rfl, show (0:Plane) 1 = 0 from rfl]
        norm_num
  -- The sup-norm distance and the normalized boundary map.
  let N : Plane → ℝ := fun p => max |h (p 0) 0 - v (p 1) 0| |h (p 0) 1 - v (p 1) 1|
  let n0 : Plane → ℝ := fun p => (v (p 1) 0 - h (p 0) 0) / N p
  let n1 : Plane → ℝ := fun p => (h (p 0) 1 - v (p 1) 1) / N p
  let F : Plane → Plane := fun p => !₂[n0 p, n1 p]
  have hNnn : ∀ p, 0 ≤ N p := fun p => le_trans (abs_nonneg _) (le_max_left _ _)
  -- `N > 0` on `Q`: otherwise `h (p 0) = v (p 1)`, contradicting `hcon`.
  have hNpos : ∀ p ∈ Q, 0 < N p := by
    intro p hp
    rcases (hNnn p).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hNz : N p = 0 := heq.symm
      have hA0 : |h (p 0) 0 - v (p 1) 0| ≤ N p := le_max_left _ _
      have hB0 : |h (p 0) 1 - v (p 1) 1| ≤ N p := le_max_right _ _
      rw [hNz] at hA0 hB0
      have eA : h (p 0) 0 = v (p 1) 0 := by
        have := le_antisymm hA0 (abs_nonneg _); rwa [abs_eq_zero, sub_eq_zero] at this
      have eB : h (p 0) 1 = v (p 1) 1 := by
        have := le_antisymm hB0 (abs_nonneg _); rwa [abs_eq_zero, sub_eq_zero] at this
      refine hcon (p 0) (hQ0 p hp) (p 1) (hQ1 p hp) ?_
      ext i; fin_cases i
      · exact eA
      · exact eB
  -- Continuity ingredients.
  have hc0 : Continuous (fun p : Plane => p 0) := by fun_prop
  have hc1 : Continuous (fun p : Plane => p 1) := by fun_prop
  have mt0 : MapsTo (fun p : Plane => p 0) Q (Icc (-1:ℝ) 1) := fun p hp => hQ0 p hp
  have mt1 : MapsTo (fun p : Plane => p 1) Q (Icc (-1:ℝ) 1) := fun p hp => hQ1 p hp
  have hHx0 : ContinuousOn (fun p : Plane => h (p 0) 0) Q :=
    (hc0.comp_continuousOn hh).comp hc0.continuousOn mt0
  have hHx1 : ContinuousOn (fun p : Plane => h (p 0) 1) Q :=
    (hc1.comp_continuousOn hh).comp hc0.continuousOn mt0
  have hVx0 : ContinuousOn (fun p : Plane => v (p 1) 0) Q :=
    (hc0.comp_continuousOn hv).comp hc1.continuousOn mt1
  have hVx1 : ContinuousOn (fun p : Plane => v (p 1) 1) Q :=
    (hc1.comp_continuousOn hv).comp hc1.continuousOn mt1
  have hNcont : ContinuousOn N Q :=
    ContinuousOn.sup ((hHx0.sub hVx0).abs) ((hHx1.sub hVx1).abs)
  have hn0c : ContinuousOn n0 Q :=
    (hVx0.sub hHx0).div hNcont (fun p hp => (hNpos p hp).ne')
  have hn1c : ContinuousOn n1 Q :=
    (hHx1.sub hVx1).div hNcont (fun p hp => (hNpos p hp).ne')
  have hFcont : ContinuousOn F Q := by
    have hG : ContinuousOn (fun p : Plane => (![n0 p, n1 p] : Fin 2 → ℝ)) Q := by
      rw [continuousOn_pi]
      intro i; fin_cases i
      · simpa using hn0c
      · simpa using hn1c
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn hG
  -- `F` maps `Q` into `Q`: each coordinate has absolute value `≤ 1`.
  have hbound : ∀ p ∈ Q, |n0 p| ≤ 1 ∧ |n1 p| ≤ 1 := by
    intro p hp
    have hN := hNpos p hp
    refine ⟨?_, ?_⟩
    · show |(v (p 1) 0 - h (p 0) 0) / N p| ≤ 1
      rw [abs_div, abs_of_pos hN, div_le_one hN]
      calc |v (p 1) 0 - h (p 0) 0| = |h (p 0) 0 - v (p 1) 0| := abs_sub_comm _ _
        _ ≤ N p := le_max_left _ _
    · show |(h (p 0) 1 - v (p 1) 1) / N p| ≤ 1
      rw [abs_div, abs_of_pos hN, div_le_one hN]
      exact le_max_right _ _
  have hmaps : MapsTo F Q Q := by
    intro p hp
    obtain ⟨hb0, hb1⟩ := hbound p hp
    exact ⟨mem_Icc.2 (abs_le.1 hb0), mem_Icc.2 (abs_le.1 hb1)⟩
  -- Package as a self-map of `Q` and apply Brouwer.
  let f : C(Q, Q) := ⟨fun p => ⟨F p.1, hmaps p.2⟩, by
    apply Continuous.subtype_mk; exact hFcont.domRestrict⟩
  obtain ⟨x, hx⟩ := hbr Q hconv hcomp hne0 f
  set p₀ : Plane := (x : Plane) with hp0def
  have hp0Q : p₀ ∈ Q := x.2
  have hN := hNpos p₀ hp0Q
  have hfix : F p₀ = p₀ := congrArg Subtype.val hx
  have hfix0 : p₀ 0 = (v (p₀ 1) 0 - h (p₀ 0) 0) / N p₀ := by
    have e : (F p₀) 0 = (v (p₀ 1) 0 - h (p₀ 0) 0) / N p₀ := rfl
    rw [← e, hfix]
  have hfix1 : p₀ 1 = (h (p₀ 0) 1 - v (p₀ 1) 1) / N p₀ := by
    have e : (F p₀) 1 = (h (p₀ 0) 1 - v (p₀ 1) 1) / N p₀ := rfl
    rw [← e, hfix]
  -- The fixed point lies on the boundary: `|p₀ 0| = 1` or `|p₀ 1| = 1`.
  have a0 : |p₀ 0| = |h (p₀ 0) 0 - v (p₀ 1) 0| / N p₀ := by
    conv_lhs => rw [hfix0]
    rw [abs_div, abs_of_pos hN, abs_sub_comm]
  have a1 : |p₀ 1| = |h (p₀ 0) 1 - v (p₀ 1) 1| / N p₀ := by
    conv_lhs => rw [hfix1]
    rw [abs_div, abs_of_pos hN]
  have hbdry : |p₀ 0| = 1 ∨ |p₀ 1| = 1 := by
    rcases le_total |h (p₀ 0) 1 - v (p₀ 1) 1| |h (p₀ 0) 0 - v (p₀ 1) 0| with hle | hle
    · left
      have hNA : N p₀ = |h (p₀ 0) 0 - v (p₀ 1) 0| := max_eq_left hle
      rw [a0, hNA]; exact div_self (by rw [← hNA]; exact hN.ne')
    · right
      have hNB : N p₀ = |h (p₀ 0) 1 - v (p₀ 1) 1| := max_eq_right hle
      rw [a1, hNB]; exact div_self (by rw [← hNB]; exact hN.ne')
  -- Boundary contradiction in each of the four cases.
  rcases hbdry with hb | hb
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 hb with hpos | hneg
    · -- `p₀ 0 = 1`: then `h (p₀ 0) 0 = b ≥ v (p₀ 1) 0`, so `p₀ 0 ≤ 0`.
      have hh0b : h (p₀ 0) 0 = b := by rw [hpos]; exact hh2
      have hvle : v (p₀ 1) 0 ≤ b := (hvE (p₀ 1) (hQ1 p₀ hp0Q)).1.2
      have : p₀ 0 ≤ 0 := by
        rw [hfix0]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le
      linarith
    · -- `p₀ 0 = -1`: then `h (p₀ 0) 0 = a ≤ v (p₀ 1) 0`, so `p₀ 0 ≥ 0`.
      have hh0a : h (p₀ 0) 0 = a := by rw [hneg]; exact hh1
      have hvge : a ≤ v (p₀ 1) 0 := (hvE (p₀ 1) (hQ1 p₀ hp0Q)).1.1
      have : 0 ≤ p₀ 0 := by rw [hfix0]; exact div_nonneg (by linarith) hN.le
      linarith
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 hb with hpos | hneg
    · -- `p₀ 1 = 1`: then `v (p₀ 1) 1 = d ≥ h (p₀ 0) 1`, so `p₀ 1 ≤ 0`.
      have hv1d : v (p₀ 1) 1 = d := by rw [hpos]; exact hv2
      have hhle : h (p₀ 0) 1 ≤ d := (hhE (p₀ 0) (hQ0 p₀ hp0Q)).2.2
      have : p₀ 1 ≤ 0 := by
        rw [hfix1]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le
      linarith
    · -- `p₀ 1 = -1`: then `v (p₀ 1) 1 = c ≤ h (p₀ 0) 1`, so `p₀ 1 ≥ 0`.
      have hv1c : v (p₀ 1) 1 = c := by rw [hneg]; exact hv1
      have hhge : c ≤ h (p₀ 0) 1 := (hhE (p₀ 0) (hQ0 p₀ hp0Q)).2.1
      have : 0 ≤ p₀ 1 := by rw [hfix1]; exact div_nonneg (by linarith) hN.le
      linarith

/-! ### Foundational topology of a Jordan curve `J = range r`

A Jordan curve is `J = range r` for `r : S¹ → ℝ²` continuous and injective. Here we
collect the purely topological facts about `J` and its complement that Maehara's
argument needs, independent of Brouwer:

* `J` is compact and closed, its complement `Jᶜ` is open (tasks 1-2);
* `r` is a (closed) embedding, so `J ≃ₜ S¹` (task 3);
* `Jᶜ` has exactly one unbounded connected component (PRELIM (a));
* each connected component of `Jᶜ` is open and path-connected (PRELIM (b)).
-/

/-- The plane has rank `2 > 1`; the engine for connectivity of ball-complements. -/
theorem one_lt_rank_plane : 1 < Module.rank ℝ Plane := by
  have h : Module.rank ℝ Plane = 2 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  rw [h]; norm_num

/-- The exterior `{x | R < ‖x‖}` of a closed ball is connected in the plane
(dimension `2 > 1`). Proved as the continuous image of the connected set
`sphere 0 1 ×ˢ Ioi R` under `(s, t) ↦ t • s`. -/
theorem isConnected_compl_closedBall {R : ℝ} (hR : 0 ≤ R) :
    IsConnected {x : Plane | R < ‖x‖} := by
  have hconn : IsConnected ((sphere (0 : Plane) 1) ×ˢ (Ioi R)) :=
    (isConnected_sphere one_lt_rank_plane 0 zero_le_one).prod isConnected_Ioi
  have himg := hconn.image (fun p : Plane × ℝ => p.2 • p.1)
    (continuous_snd.smul continuous_fst).continuousOn
  have hset : {x : Plane | R < ‖x‖}
      = (fun p : Plane × ℝ => p.2 • p.1) '' ((sphere (0 : Plane) 1) ×ˢ (Ioi R)) := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_prod, mem_Ioi, Prod.exists]
    constructor
    · intro hx
      have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hR hx
      refine ⟨‖x‖⁻¹ • x, ‖x‖, ⟨?_, hx⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (ne_of_gt hxpos)]
      · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hxpos), one_smul]
    · rintro ⟨s, t, ⟨hs, ht⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hs
      rw [norm_smul, hs, mul_one, Real.norm_eq_abs, abs_of_pos (lt_of_le_of_lt hR ht)]
      exact ht
  rw [hset]; exact himg

section JordanCurveData

variable (r : sphere (0 : Plane) 1 → Plane)

/-- **Task 1.** The Jordan curve `J = range r` is compact (continuous image of the
compact circle `S¹`). -/
theorem jordanCurve_isCompact (hcont : Continuous r) : IsCompact (range r) :=
  isCompact_range hcont

/-- **Task 1.** The Jordan curve `J = range r` is closed (compact in a Hausdorff
space). -/
theorem jordanCurve_isClosed (hcont : Continuous r) : IsClosed (range r) :=
  (jordanCurve_isCompact r hcont).isClosed

/-- **Task 2.** The complement of the Jordan curve is open. -/
theorem isOpen_compl_jordanCurve (hcont : Continuous r) : IsOpen (range r)ᶜ :=
  (jordanCurve_isClosed r hcont).isOpen_compl

/-- **Task 3.** A continuous injection of the compact circle into the plane is a
closed embedding. -/
theorem r_isClosedEmbedding (hcont : Continuous r) (hinj : Injective r) :
    Topology.IsClosedEmbedding r :=
  hcont.isClosedEmbedding hinj

/-- **Task 3.** `r` is a topological embedding. -/
theorem r_isEmbedding (hcont : Continuous r) (hinj : Injective r) :
    Topology.IsEmbedding r :=
  (r_isClosedEmbedding r hcont hinj).isEmbedding

/-- **Task 3.** The Jordan curve `J = range r` is homeomorphic to the circle `S¹`. -/
public noncomputable def jordanCurveHomeo (hcont : Continuous r) (hinj : Injective r) :
    sphere (0 : Plane) 1 ≃ₜ (range r) :=
  (r_isEmbedding r hcont hinj).toHomeomorph

/-- A radius `R ≥ 0` with `range r ⊆ closedBall 0 R` (compact ⇒ bounded). -/
private theorem exists_jordanCurve_bound (hcont : Continuous r) :
    ∃ R : ℝ, 0 ≤ R ∧ range r ⊆ closedBall (0 : Plane) R := by
  obtain ⟨R, hR⟩ := (jordanCurve_isCompact r hcont).isBounded.subset_closedBall 0
  exact ⟨max R 0, le_max_right R 0,
    hR.trans (closedBall_subset_closedBall (le_max_left R 0))⟩

/-- **PRELIM (a).** `Jᶜ` has an unbounded connected component: pick any point in the
cobounded exterior `{x | R < ‖x‖}` of a ball containing `J`; that exterior is
connected, lies in `Jᶜ`, and is unbounded, so the component containing it is
unbounded. -/
theorem exists_unbounded_component (hcont : Continuous r) :
    ∃ x ∈ (range r)ᶜ, ¬ IsBounded (connectedComponentIn (range r)ᶜ x) := by
  obtain ⟨R, hR0, hsub⟩ := exists_jordanCurve_bound r hcont
  have hEconn : IsConnected {z : Plane | R < ‖z‖} := isConnected_compl_closedBall hR0
  have hEsub : {z : Plane | R < ‖z‖} ⊆ (range r)ᶜ := by
    intro z hz hzr
    have := hsub hzr
    rw [mem_closedBall_zero_iff] at this
    exact absurd this (not_le.2 hz)
  have hEnb : ¬ IsBounded {z : Plane | R < ‖z‖} := by
    intro hb
    obtain ⟨M, hM⟩ := hb.subset_closedBall 0
    obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℝ Plane (max M R)
    have hzE : z ∈ {z : Plane | R < ‖z‖} := lt_of_le_of_lt (le_max_right M R) hz
    have hzM := hM hzE
    rw [mem_closedBall_zero_iff] at hzM
    exact absurd (le_max_left M R) (not_le.2 (lt_of_lt_of_le hz hzM))
  obtain ⟨x, hxE⟩ := hEconn.nonempty
  refine ⟨x, hEsub hxE, ?_⟩
  have hEcomp : {z : Plane | R < ‖z‖} ⊆ connectedComponentIn (range r)ᶜ x :=
    hEconn.isPreconnected.subset_connectedComponentIn hxE hEsub
  exact fun hbdd => hEnb (hbdd.subset hEcomp)

/-- **PRELIM (a).** Any two unbounded components of `Jᶜ` coincide: each unbounded
component must meet the connected cobounded exterior `{x | R < ‖x‖}`, which therefore
lies in a single component. -/
theorem unbounded_component_unique (hcont : Continuous r) {x y : Plane}
    (hxu : ¬ IsBounded (connectedComponentIn (range r)ᶜ x))
    (hyu : ¬ IsBounded (connectedComponentIn (range r)ᶜ y)) :
    connectedComponentIn (range r)ᶜ x = connectedComponentIn (range r)ᶜ y := by
  obtain ⟨R, hR0, hsub⟩ := exists_jordanCurve_bound r hcont
  set E : Set Plane := {z : Plane | R < ‖z‖} with hE
  have hEconn : IsConnected E := isConnected_compl_closedBall hR0
  have hEsub : E ⊆ (range r)ᶜ := by
    intro z hz hzr
    have := hsub hzr
    rw [mem_closedBall_zero_iff] at this
    exact absurd this (not_le.2 hz)
  -- An unbounded component meets `E`.
  have meetsE : ∀ z : Plane,
      ¬ IsBounded (connectedComponentIn (range r)ᶜ z) →
      ∃ w ∈ E, w ∈ connectedComponentIn (range r)ᶜ z := by
    intro z hz
    by_contra hcon
    push Not at hcon
    apply hz
    have hsubBall : connectedComponentIn (range r)ᶜ z ⊆ closedBall (0 : Plane) R := by
      intro w hw
      rw [mem_closedBall_zero_iff]
      by_contra hwn
      exact hcon w (not_le.1 hwn) hw
    exact isBounded_closedBall.subset hsubBall
  obtain ⟨p, hpE⟩ := hEconn.nonempty
  have hEcomp : E ⊆ connectedComponentIn (range r)ᶜ p :=
    hEconn.isPreconnected.subset_connectedComponentIn hpE hEsub
  -- Both components equal the component of `p`.
  obtain ⟨wx, hwxE, hwxc⟩ := meetsE x hxu
  obtain ⟨wy, hwyE, hwyc⟩ := meetsE y hyu
  have hx : connectedComponentIn (range r)ᶜ x = connectedComponentIn (range r)ᶜ p := by
    rw [connectedComponentIn_eq hwxc, ← connectedComponentIn_eq (hEcomp hwxE)]
  have hy : connectedComponentIn (range r)ᶜ y = connectedComponentIn (range r)ᶜ p := by
    rw [connectedComponentIn_eq hwyc, ← connectedComponentIn_eq (hEcomp hwyE)]
  rw [hx, hy]

/-- **PRELIM (b).** Each connected component of `Jᶜ` is open (`Jᶜ` is open and the
plane is locally connected). -/
theorem isOpen_component (hcont : Continuous r) (x : Plane) :
    IsOpen (connectedComponentIn (range r)ᶜ x) :=
  (isOpen_compl_jordanCurve r hcont).connectedComponentIn

/-- **PRELIM (b).** Each connected component of `Jᶜ` is path-connected (it is open
and connected in the locally path-connected plane). -/
theorem isPathConnected_component (hcont : Continuous r) {x : Plane}
    (hx : x ∈ (range r)ᶜ) :
    IsPathConnected (connectedComponentIn (range r)ᶜ x) :=
  ((isOpen_component r hcont x).isConnected_iff_isPathConnected).mp
    (isConnected_connectedComponentIn_iff.mpr hx)

end JordanCurveData

/-- **Maehara's Lemma 1 core: "an arc does not separate the plane".** If `A ⊆ ℝ²`
is an arc (homeomorphic to the unit interval `[0,1]`) then its complement `Aᶜ` is
connected.

Proof (Brouwer + Tietze). If `Aᶜ` were disconnected it would have a bounded
component (there is a unique unbounded one, containing the cobounded exterior of a
disc through `A`); pick a point `o` in it. Since `A ≃ₜ [0,1]` and `[0,1]` is an
absolute retract (`TietzeExtension`), the identity `A → A` extends to a retraction
`ρ : ℝ² → A`. Glue `ρ` on the component `K ∋ o` with the identity elsewhere: the two
pieces agree on `frontier K ⊆ A` where `ρ = id`, giving a continuous
`Q : ℝ² → ℝ²∖{o}` that is the identity outside `K`. On a large disc `D = closedBall o R`
containing `A` and `K`, the map `z ↦ o - R·(Q z - o)/‖Q z - o‖` (antipodal radial
projection about `o`) is a fixed-point-free continuous self-map of `D`, contradicting
Brouwer. -/
theorem arc_not_separates (hbr : BrouwerFPT) {A : Set Plane}
    (φ : A ≃ₜ unitInterval) : IsConnected Aᶜ := by
  classical
  -- `A` is compact, hence closed, bounded, and `Aᶜ` is open.
  have : CompactSpace ↥unitInterval := inferInstance
  have hcsA : CompactSpace ↥A := φ.symm.compactSpace
  have hAcpt : IsCompact A := isCompact_iff_compactSpace.mpr hcsA
  have hAcl : IsClosed A := hAcpt.isClosed
  have hAbd : IsBounded A := hAcpt.isBounded
  have hAopen : IsOpen Aᶜ := hAcl.isOpen_compl
  -- Tietze retraction `ρ : ℝ² → ℝ²`, `range ρ ⊆ A`, `ρ = id` on `A`.
  have : TietzeExtension ↥A := TietzeExtension.of_homeo φ
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hAcl (ContinuousMap.id ↥A)
  set ρ : Plane → Plane := fun x => (g x : Plane) with hρdef
  have hρcont : Continuous ρ := continuous_subtype_val.comp g.continuous
  have hρmem : ∀ x, ρ x ∈ A := fun x => (g x).2
  have hρid : ∀ a ∈ A, ρ a = a := by
    intro a ha
    have h1 := DFunLike.congr_fun hg ⟨a, ha⟩
    simp only [ContinuousMap.restrict_apply, ContinuousMap.id_apply] at h1
    show (g a : Plane) = a
    exact congrArg Subtype.val h1
  -- A radius `R0 ≥ 0` with `A ⊆ closedBall 0 R0`; the cobounded exterior `E`.
  obtain ⟨R0, hR0, hAsub⟩ : ∃ R0 : ℝ, 0 ≤ R0 ∧ A ⊆ closedBall (0 : Plane) R0 := by
    obtain ⟨R, hR⟩ := hAbd.subset_closedBall (0 : Plane)
    exact ⟨max R 0, le_max_right R 0,
      hR.trans (closedBall_subset_closedBall (le_max_left R 0))⟩
  set E : Set Plane := {z : Plane | R0 < ‖z‖} with hEdef
  have hEconn : IsConnected E := isConnected_compl_closedBall hR0
  have hEsub : E ⊆ Aᶜ := by
    intro z hz hzA
    have := hAsub hzA
    rw [mem_closedBall_zero_iff] at this
    exact absurd this (not_le.2 hz)
  obtain ⟨p, hpE⟩ := hEconn.nonempty
  have hpAc : p ∈ Aᶜ := hEsub hpE
  have hEcomp : E ⊆ connectedComponentIn Aᶜ p :=
    hEconn.isPreconnected.subset_connectedComponentIn hpE hEsub
  -- An unbounded component meets `E`.
  have meetsE : ∀ z, z ∈ Aᶜ → ¬ IsBounded (connectedComponentIn Aᶜ z) →
      ∃ w ∈ E, w ∈ connectedComponentIn Aᶜ z := by
    intro z _ hzu
    by_contra hcon
    push Not at hcon
    apply hzu
    have hsubBall : connectedComponentIn Aᶜ z ⊆ closedBall (0 : Plane) R0 := by
      intro w hw
      rw [mem_closedBall_zero_iff]
      by_contra hwn
      exact hcon w (not_le.1 hwn) hw
    exact isBounded_closedBall.subset hsubBall
  refine ⟨⟨p, hpAc⟩, ?_⟩
  -- `IsPreconnected Aᶜ`: either every component is unbounded (⇒ connected), or a
  -- bounded one exists (⇒ Brouwer contradiction).
  by_cases hbdd : ∃ o ∈ Aᶜ, IsBounded (connectedComponentIn Aᶜ o)
  · -- Bounded component: derive a contradiction via Brouwer.
    exfalso
    obtain ⟨o, hoAc, hKbd⟩ := hbdd
    set K : Set Plane := connectedComponentIn Aᶜ o with hKdef
    have hoK : o ∈ K := mem_connectedComponentIn hoAc
    have hKopen : IsOpen K := hAopen.connectedComponentIn
    have hoA : o ∉ A := hoAc
    -- `frontier K ⊆ A`.
    have hfrontier : frontier K ⊆ A := by
      intro x hx
      by_contra hxA
      have hxAc : x ∈ Aᶜ := hxA
      have hxcl : x ∈ closure K := frontier_subset_closure hx
      have hxnK : x ∉ K := by
        intro hxK
        have : x ∈ K ∩ frontier K := ⟨hxK, hx⟩
        rw [hKopen.inter_frontier_eq] at this
        exact absurd this (Set.notMem_empty x)
      have hCxopen : IsOpen (connectedComponentIn Aᶜ x) := hAopen.connectedComponentIn
      have hxCx : x ∈ connectedComponentIn Aᶜ x := mem_connectedComponentIn hxAc
      rw [_root_.mem_closure_iff] at hxcl
      obtain ⟨w, hwCx, hwK⟩ := hxcl _ hCxopen hxCx
      have e1 : connectedComponentIn Aᶜ x = connectedComponentIn Aᶜ w :=
        connectedComponentIn_eq hwCx
      rw [hKdef] at hwK
      have e2 : connectedComponentIn Aᶜ o = connectedComponentIn Aᶜ w :=
        connectedComponentIn_eq hwK
      rw [e1, ← e2] at hxCx
      rw [← hKdef] at hxCx
      exact hxnK hxCx
    -- A radius `R > 0` with `A ⊆ ball o R` and `K ⊆ ball o R`.
    obtain ⟨R, hRpos, hAR, hKR⟩ :
        ∃ R : ℝ, 0 < R ∧ A ⊆ ball o R ∧ K ⊆ ball o R := by
      obtain ⟨rA, hrA⟩ := hAbd.subset_closedBall o
      obtain ⟨rK, hrK⟩ := hKbd.subset_closedBall o
      refine ⟨max (max rA rK) 0 + 1, by positivity, ?_, ?_⟩
      · exact hrA.trans (closedBall_subset_ball
          (lt_of_le_of_lt ((le_max_left rA rK).trans (le_max_left _ 0)) (lt_add_one _)))
      · exact hrK.trans (closedBall_subset_ball
          (lt_of_le_of_lt ((le_max_right rA rK).trans (le_max_left _ 0)) (lt_add_one _)))
    -- The glued map `Q` and its properties.
    set Q : Plane → Plane := K.piecewise ρ id with hQdef
    have hQcont : Continuous Q := by
      refine Continuous.piecewise ?_ hρcont continuous_id
      intro a ha
      show ρ a = id a
      simpa using hρid a (hfrontier ha)
    have hQA : ∀ z ∈ K, Q z = ρ z := fun z hz => by
      rw [hQdef]; exact Set.piecewise_eq_of_mem _ _ _ hz
    have hQid : ∀ z, z ∉ K → Q z = z := fun z hz => by
      rw [hQdef]; exact Set.piecewise_eq_of_notMem _ _ _ hz
    have hQne : ∀ z, Q z ≠ o := by
      intro z
      by_cases hz : z ∈ K
      · rw [hQA z hz]; intro h; exact hoA (h ▸ hρmem z)
      · rw [hQid z hz]; intro h; apply hz; rw [h]; exact hoK
    -- The antipodal radial projection about `o`.
    set Φ : Plane → Plane := fun z => o - R • (‖Q z - o‖⁻¹ • (Q z - o)) with hΦdef
    have hΦcont : Continuous Φ := by
      have h1 : Continuous (fun z => Q z - o) := hQcont.sub continuous_const
      have h2 : Continuous (fun z => (‖Q z - o‖)⁻¹) :=
        h1.norm.inv₀ (fun z => by
          simp only [ne_eq, norm_eq_zero, sub_eq_zero]; exact hQne z)
      -- Each step is ascribed explicitly, and the scalar is passed to `const_smul`
      -- rather than inferred: since Mathlib `905b9581`, `continuous_const.smul _`
      -- leaves the scalar an undetermined metavariable, because unifying the `Pi`-level
      -- `f • g` of `Continuous.smul` against `fun z ↦ R • …` no longer solves for it.
      have h3 : Continuous (fun z => (‖Q z - o‖)⁻¹ • (Q z - o)) := h2.smul h1
      have h4 : Continuous (fun z => R • ((‖Q z - o‖)⁻¹ • (Q z - o))) := h3.const_smul R
      exact continuous_const.sub h4
    have hΦsphere : ∀ z, ‖Φ z - o‖ = R := by
      intro z
      have hne : Q z - o ≠ 0 := sub_ne_zero.mpr (hQne z)
      have hw1 : ‖‖Q z - o‖⁻¹ • (Q z - o)‖ = 1 := norm_smul_inv_norm hne
      have he : Φ z - o = -(R • (‖Q z - o‖⁻¹ • (Q z - o))) := by
        simp only [hΦdef]; abel
      rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hRpos.le, hw1,
        mul_one]
    -- `Φ` maps `D = closedBall o R` into `D`.
    set D : Set Plane := closedBall o R with hDdef
    have hΦD : ∀ z ∈ D, Φ z ∈ D := by
      intro z _
      rw [hDdef, mem_closedBall]
      exact le_of_eq (by rw [dist_eq_norm]; exact hΦsphere z)
    have hDconv : Convex ℝ D := convex_closedBall o R
    have hDcomp : IsCompact D := isCompact_closedBall o R
    have hDne : D.Nonempty := ⟨o, by rw [hDdef]; exact mem_closedBall_self hRpos.le⟩
    -- Package as a self-map of `D` and apply Brouwer.
    let F : C(↥D, ↥D) :=
      ⟨fun z => ⟨Φ z.1, hΦD z.1 z.2⟩,
        Continuous.subtype_mk (hΦcont.comp continuous_subtype_val) _⟩
    obtain ⟨x, hx⟩ := hbr D hDconv hDcomp hDne F
    set x0 : Plane := (x : Plane) with hx0
    have hfix : Φ x0 = x0 := congrArg Subtype.val hx
    have hx0R : ‖x0 - o‖ = R := by rw [← hfix]; exact hΦsphere x0
    have hx0nK : x0 ∉ K := by
      intro hk
      have hin := hKR hk
      rw [mem_ball, dist_eq_norm, hx0R] at hin
      exact lt_irrefl R hin
    have hQx0 : Q x0 = x0 := hQid x0 hx0nK
    have hcompute : Φ x0 = o - (x0 - o) := by
      simp only [hΦdef]
      rw [hQx0, hx0R, smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
    rw [hcompute] at hfix
    have hz : x0 - o = 0 := by
      have e : (2 : ℝ) • (x0 - o) = x0 - (o - (x0 - o)) := by rw [two_smul]; abel
      have h20 : (2 : ℝ) • (x0 - o) = 0 := by rw [e, hfix]; abel
      exact (smul_eq_zero.mp h20).resolve_left (by norm_num)
    rw [hz, norm_zero] at hx0R
    exact absurd hx0R.symm hRpos.ne'
  · -- No bounded component: every point's component equals that of `p`.
    push Not at hbdd
    have hAeq : Aᶜ ⊆ connectedComponentIn Aᶜ p := by
      intro x hx
      obtain ⟨w, hwE, hwx⟩ := meetsE x hx (hbdd x hx)
      have e1 : connectedComponentIn Aᶜ x = connectedComponentIn Aᶜ w :=
        connectedComponentIn_eq hwx
      have e2 : connectedComponentIn Aᶜ p = connectedComponentIn Aᶜ w :=
        connectedComponentIn_eq (hEcomp hwE)
      have hxc : x ∈ connectedComponentIn Aᶜ x := mem_connectedComponentIn hx
      rw [e1, ← e2] at hxc
      exact hxc
    have hsup : connectedComponentIn Aᶜ p ⊆ Aᶜ := connectedComponentIn_subset Aᶜ p
    rw [Set.Subset.antisymm hAeq hsup]
    exact (isConnected_connectedComponentIn_iff.mpr hpAc).isPreconnected

/-- **Maehara's Lemma 1.** If `ℝ²∖J` is disconnected, each component has the whole
Jordan curve `J = range r` as its boundary. We state (and prove) the sharper
unconditional form: for any `x` in the complement, the frontier of its connected
component equals `range r`.

Proof (arc argument, via `arc_not_separates`). Write `U` for the component of `x`.
Always `frontier U ⊆ range r` (a boundary point outside the curve would lie in some
component of the open complement, forcing it into `U` — impossible for a frontier
point). If `frontier U ⊊ range r`, transport the proper closed set
`C = r⁻¹(frontier U) ⊊ S¹` to a proper closed arc `A₀` (via `exists_proper_arc`) and
push forward to `A = r '' A₀`, a proper arc with `frontier U ⊆ A ⊊ range r`. Then
`Aᶜ` is connected (`arc_not_separates`), yet `U` and `(closure U)ᶜ` split it into two
nonempty relatively open pieces (`x ∈ U`; a point of `range r ∖ A` lies in
`(closure U)ᶜ`) — contradicting connectedness. -/
theorem component_boundary_eq (hbr : BrouwerFPT)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Continuous r) (hinj : Injective r)
    {x : Plane} (hx : x ∈ (range r)ᶜ)
    (_hy : ∃ y ∈ (range r)ᶜ,
      connectedComponentIn (range r)ᶜ y ≠ connectedComponentIn (range r)ᶜ x) :
    frontier (connectedComponentIn (range r)ᶜ x) = range r := by
  classical
  set U := connectedComponentIn (range r)ᶜ x with hUdef
  have hUopen : IsOpen U := isOpen_component r hcont x
  have hxU : x ∈ U := mem_connectedComponentIn hx
  -- **Step 1: `frontier U ⊆ range r`.**
  have hsub : frontier U ⊆ range r := by
    intro w hw
    by_contra hwr
    have hwc : w ∈ (range r)ᶜ := hwr
    have hwcl : w ∈ closure U := frontier_subset_closure hw
    have hWopen : IsOpen (connectedComponentIn (range r)ᶜ w) :=
      isOpen_component r hcont w
    have hwW : w ∈ connectedComponentIn (range r)ᶜ w := mem_connectedComponentIn hwc
    rw [_root_.mem_closure_iff] at hwcl
    obtain ⟨v, hvW, hvU⟩ := hwcl _ hWopen hwW
    have e1 : connectedComponentIn (range r)ᶜ w = connectedComponentIn (range r)ᶜ v :=
      connectedComponentIn_eq hvW
    have e2 : U = connectedComponentIn (range r)ᶜ v := connectedComponentIn_eq hvU
    have hwU : w ∈ U := by rw [e2, ← e1]; exact hwW
    have : w ∈ U ∩ frontier U := ⟨hwU, hw⟩
    rw [hUopen.inter_frontier_eq] at this
    exact absurd this (Set.notMem_empty w)
  -- **Step 2: `frontier U = range r`.**
  by_contra hne
  have hssub : frontier U ⊂ range r := hsub.ssubset_of_ne hne
  -- Pull `frontier U` back to a proper closed subset `C ⊊ S¹`.
  set C : Set (sphere (0 : Plane) 1) := r ⁻¹' frontier U with hCdef
  have hCclosed : IsClosed C := isClosed_frontier.preimage hcont
  have hCne : C ≠ univ := by
    intro h
    apply hne
    refine Set.Subset.antisymm hsub ?_
    intro w hw
    obtain ⟨s, rfl⟩ := hw
    have hsC : s ∈ C := h.symm ▸ mem_univ s
    exact hsC
  obtain ⟨A₀, hCA0, hA0ne, hA0closed, ⟨e0⟩⟩ :=
    JordanCurve.Arcs.exists_proper_arc hCclosed hCne
  set A : Set Plane := r '' A₀ with hAdef
  -- Compactness of the sphere subtype ⇒ of `A₀`, giving `A ≃ₜ unitInterval`.
  have hcsSphere : CompactSpace (sphere (0 : Plane) 1) :=
    JordanCurve.Arcs.circleHomeoSphere.compactSpace
  have hcsA0 : CompactSpace ↥A₀ := isCompact_iff_compactSpace.mp hA0closed.isCompact
  have eImg : (↥A₀) ≃ₜ (↥A) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.image r A₀ hinj)
      (continuous_induced_rng.2 (hcont.comp continuous_subtype_val))
  have eA : A ≃ₜ unitInterval := eImg.symm.trans e0
  -- `A ⊆ range r`, `frontier U ⊆ A`, and a point of `range r ∖ A`.
  have hAr : A ⊆ range r := by
    rw [hAdef]; rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  have hfrA : frontier U ⊆ A := by
    rw [hAdef]
    intro w hw
    obtain ⟨s, rfl⟩ := hsub hw
    exact ⟨s, hCA0 hw, rfl⟩
  obtain ⟨s₀, hs₀⟩ := (Set.ne_univ_iff_exists_notMem A₀).1 hA0ne
  have hq'r : r s₀ ∈ range r := ⟨s₀, rfl⟩
  have hq'A : r s₀ ∉ A := by
    rw [hAdef]
    rintro ⟨s, hsA, hss⟩
    exact hs₀ (hinj hss ▸ hsA)
  -- `Aᶜ` is connected (an arc does not separate the plane).
  have hAconn : IsConnected Aᶜ := arc_not_separates hbr eA
  -- The clopen (preconnectedness) contradiction.
  have hUsub : U ⊆ (range r)ᶜ := connectedComponentIn_subset (range r)ᶜ x
  have hUAc : U ⊆ Aᶜ := hUsub.trans (compl_subset_compl.mpr hAr)
  have hxAc : x ∈ Aᶜ := hUAc hxU
  have hVopen : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
  have hcover : Aᶜ ⊆ U ∪ (closure U)ᶜ := by
    intro w hwAc
    by_cases hwcl : w ∈ closure U
    · left
      by_contra hwU
      have hfr : w ∈ frontier U := by
        refine ⟨hwcl, ?_⟩
        rw [hUopen.interior_eq]; exact hwU
      exact hwAc (hfrA hfr)
    · right; exact hwcl
  have hqV : r s₀ ∈ (closure U)ᶜ := by
    intro hcl
    have hnU : r s₀ ∉ U := fun h => (hUsub h) hq'r
    have hfr : r s₀ ∈ frontier U := by
      refine ⟨hcl, ?_⟩
      rw [hUopen.interior_eq]; exact hnU
    exact hq'A (hfrA hfr)
  obtain ⟨w, _, hwU, hwV⟩ :=
    hAconn.isPreconnected U (closure U)ᶜ hUopen hVopen hcover
      ⟨x, hxAc, hxU⟩ ⟨r s₀, hq'A, hqV⟩
  exact hwV (subset_closure hwU)

/-! ## Normalization foundation (Maehara farthest-pair setup)

We prepare Maehara's WLOG normalization: the diameter of `J = range r` is realized
by a farthest pair `a, b`, and a similarity homeomorphism `T` moves `a ↦ !₂[-1,0]`,
`b ↦ !₂[1,0]`, scaling every distance by the fixed factor `2 / dist a b`.  This
reduces the geometric core (`step_A`, `step_B`) to *normalized* statements in which
the farthest pair sits at `(±1, 0)`. -/

/-- `complexLIE 1 = !₂[1,0]`. -/
private lemma complexLIE_one : Arcs.complexLIE (1 : ℂ) = !₂[(1:ℝ), 0] := by
  have h := Complex.isometryOfOrthonormal_apply (EuclideanSpace.basisFun (Fin 2) ℝ) (1 : ℂ)
  rw [show Arcs.complexLIE
        = Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ) from rfl, h]
  simp only [Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero,
    EuclideanSpace.basisFun_apply]
  ext i; fin_cases i <;>
    simp

/-- `complexLIE (-1) = !₂[-1,0]`. -/
private lemma complexLIE_negOne : Arcs.complexLIE (-1 : ℂ) = !₂[(-1:ℝ), 0] := by
  have h := Complex.isometryOfOrthonormal_apply (EuclideanSpace.basisFun (Fin 2) ℝ) (-1 : ℂ)
  rw [show Arcs.complexLIE
        = Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ) from rfl, h]
  simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero,
    zero_smul, add_zero, EuclideanSpace.basisFun_apply]
  ext i; fin_cases i <;>
    simp

/-- **Task 1 (farthest pair).** The compact curve `range r` contains a pair `a, b`
realizing the diameter of `J`, and `a ≠ b` (as `r` is injective on the sphere, which
has at least two points). -/
theorem exists_farthest_pair {r : sphere (0 : Plane) 1 → Plane}
    (hcont : Continuous r) (hinj : Injective r) :
    ∃ a ∈ range r, ∃ b ∈ range r,
      (∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ dist a b) ∧ a ≠ b := by
  have hcpt : IsCompact (range r) := jordanCurve_isCompact r hcont
  -- two explicit distinct points on the sphere, hence in `range r`
  have hs1 : (!₂[(1:ℝ), 0] : Plane) ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have hs2 : (!₂[(-1:ℝ), 0] : Plane) ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  set s1 : sphere (0 : Plane) 1 := ⟨!₂[(1:ℝ), 0], hs1⟩ with hs1def
  set s2 : sphere (0 : Plane) 1 := ⟨!₂[(-1:ℝ), 0], hs2⟩ with hs2def
  have hs12 : s1 ≠ s2 := by
    intro h
    rw [hs1def, hs2def, Subtype.mk_eq_mk] at h
    have hh : (!₂[(1:ℝ), 0] : Plane) 0 = (!₂[(-1:ℝ), 0] : Plane) 0 := by rw [h]
    norm_num [PiLp.toLp_apply] at hh
  have hne : (range r).Nonempty := ⟨r s1, mem_range_self _⟩
  have hprod : IsCompact ((range r) ×ˢ (range r)) := hcpt.prod hcpt
  have hpne : ((range r) ×ˢ (range r)).Nonempty := hne.prod hne
  obtain ⟨⟨a, b⟩, hmem, hmax⟩ :=
    hprod.exists_isMaxOn hpne
      (continuous_dist.continuousOn (s := (range r) ×ˢ (range r)))
  rw [mem_prod] at hmem
  refine ⟨a, hmem.1, b, hmem.2, ?_, ?_⟩
  · intro z hz w hw
    exact isMaxOn_iff.mp hmax (z, w) (mem_prod.mpr ⟨hz, hw⟩)
  · intro hEq
    have hd0 : dist a b = 0 := by rw [hEq, dist_self]
    have hle : dist (r s1) (r s2) ≤ dist a b :=
      isMaxOn_iff.mp hmax (r s1, r s2) (mem_prod.mpr ⟨mem_range_self _, mem_range_self _⟩)
    rw [hd0] at hle
    exact hs12 (hinj (eq_of_dist_eq_zero (le_antisymm hle dist_nonneg)))

/-- **Task 2 (similarity normalization).** Given `a ≠ b` on the plane there is a
similarity homeomorphism `T : Plane ≃ₜ Plane` scaling every distance by the fixed
positive factor `2 / dist a b`, with `T a = !₂[-1,0]` and `T b = !₂[1,0]`. -/
theorem exists_similarity {a b : Plane} (hab : a ≠ b) :
    ∃ T : Plane ≃ₜ Plane,
      (∀ z w, dist (T z) (T w) = (2 / dist a b) * dist z w) ∧
        T a = !₂[(-1:ℝ), 0] ∧ T b = !₂[(1:ℝ), 0] := by
  set L := Arcs.complexLIE with hL
  set A : ℂ := L.symm a with hA
  set B : ℂ := L.symm b with hB
  have hBAne : B ≠ A := by
    intro h; exact hab (L.symm.injective h).symm
  have hABne : B - A ≠ 0 := sub_ne_zero.mpr hBAne
  set α : ℂ := 2 / (B - A) with hα
  have hαne : α ≠ 0 := by rw [hα]; exact div_ne_zero two_ne_zero hABne
  set β : ℂ := -(A + B) / (B - A) with hβ
  set e : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ α hαne).trans (Homeomorph.addRight β) with he
  have he_apply : ∀ w : ℂ, e w = α * w + β := by
    intro w
    rw [he]
    simp only [Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀, Homeomorph.coe_addRight]
  set T : Plane ≃ₜ Plane := (L.symm.toHomeomorph).trans (e.trans L.toHomeomorph) with hT
  have hT_apply : ∀ w : Plane, T w = L (α * L.symm w + β) := by
    intro w
    rw [hT]
    simp only [Homeomorph.trans_apply, LinearIsometryEquiv.coe_toHomeomorph, he_apply]
  refine ⟨T, ?_, ?_, ?_⟩
  · -- distance scaling
    intro z w
    rw [hT_apply, hT_apply, L.dist_map, dist_eq_norm,
      show (α * L.symm z + β) - (α * L.symm w + β) = α * (L.symm z - L.symm w) by ring,
      norm_mul, ← dist_eq_norm, L.symm.dist_map]
    have hαnorm : ‖α‖ = 2 / dist a b := by
      rw [hα, norm_div]
      rw [show ‖(2:ℂ)‖ = 2 by norm_num]
      congr 1
      rw [hB, hA, ← dist_eq_norm, L.symm.dist_map, dist_comm]
    rw [hαnorm]
  · -- T a = !₂[-1,0]
    have hval : α * A + β = -1 := by rw [hα, hβ]; field_simp; ring
    rw [hT_apply, ← hA, hval, hL]; exact complexLIE_negOne
  · -- T b = !₂[1,0]
    have hval : α * B + β = 1 := by rw [hα, hβ]; field_simp; ring
    rw [hT_apply, ← hB, hval, hL]; exact complexLIE_one

/-- Boundedness is preserved and reflected by a map scaling all distances by a fixed
positive factor. -/
theorem isBounded_image_scaling {T : Plane → Plane} {c : ℝ} (hc : 0 < c)
    (hscale : ∀ z w, dist (T z) (T w) = c * dist z w) (K : Set Plane) :
    IsBounded (T '' K) ↔ IsBounded K := by
  simp only [Metric.isBounded_iff]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / c, fun x hx y hy => ?_⟩
    have h := hC (mem_image_of_mem T hx) (mem_image_of_mem T hy)
    rw [hscale] at h
    rw [le_div_iff₀ hc, mul_comm]; exact h
  · rintro ⟨C, hC⟩
    refine ⟨c * C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hscale]
    exact mul_le_mul_of_nonneg_left (hC hx hy) hc.le

/-! ### Setup lemmas for the normalized frame (Steps A, B) -/

/-- Squared Euclidean distance in `Plane` expanded in coordinates. -/
private lemma dist_sq_coord (z w : Plane) :
    dist z w ^ 2 = (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- **Setup 1 (the "lens").** In the normalized frame with the farthest pair at
`a = !₂[-1,0]`, `b = !₂[1,0]` and diameter `2` (`hfar`), the whole curve lies in
the rectangle `[-1,1] × [-2,2]`.  For `z ∈ range r`, both `dist z a ≤ 2` and
`dist z b ≤ 2`, i.e. `(z 0+1)²+(z 1)² ≤ 4` and `(z 0-1)²+(z 1)² ≤ 4`; these force
`z 0 ∈ [-1,1]` and (adding them) `(z 0)²+(z 1)² ≤ 3`, hence `z 1 ∈ [-2,2]`. -/
theorem normalized_subset_rectangle
    {r : sphere (0 : Plane) 1 → Plane}
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (hfar : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    range r ⊆ {p : Plane | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-2:ℝ) 2} := by
  intro z hz
  have hza : dist z (!₂[(-1:ℝ), 0]) ≤ 2 := hfar z hz _ hm
  have hzb : dist z (!₂[(1:ℝ), 0]) ≤ 2 := hfar z hz _ hp
  have hza2 : dist z (!₂[(-1:ℝ), 0]) ^ 2 ≤ 4 := by
    nlinarith [dist_nonneg (x := z) (y := (!₂[(-1:ℝ), 0] : Plane))]
  have hzb2 : dist z (!₂[(1:ℝ), 0]) ^ 2 ≤ 4 := by
    nlinarith [dist_nonneg (x := z) (y := (!₂[(1:ℝ), 0] : Plane))]
  rw [dist_sq_coord] at hza2 hzb2
  have ea0 : (!₂[(-1:ℝ), 0] : Plane) 0 = -1 := by simp
  have ea1 : (!₂[(-1:ℝ), 0] : Plane) 1 = 0 := by simp
  have eb0 : (!₂[(1:ℝ), 0] : Plane) 0 = 1 := by simp
  have eb1 : (!₂[(1:ℝ), 0] : Plane) 1 = 0 := by simp
  rw [ea0, ea1] at hza2
  rw [eb0, eb1] at hzb2
  simp only [mem_ofPred_eq, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · nlinarith [sq_nonneg (z 1)]
  · nlinarith [sq_nonneg (z 1)]
  · nlinarith [sq_nonneg (z 0), sq_nonneg (z 1 - 2), sq_nonneg (z 1 + 2)]
  · nlinarith [sq_nonneg (z 0), sq_nonneg (z 1 - 2), sq_nonneg (z 1 + 2)]

/-- **`arc_path` (reusable reparametrization).** A path in a set `S ⊆ Plane`
joining `a` to `b` can be reparametrized to a map `h : ℝ → Plane` on the interval
`[-1,1]`, with `h (-1) = a`, `h 1 = b`, continuous on `[-1,1]`, and staying in `S`.
This is exactly the shape required by the `crossing` lemma for the horizontal path
(endpoints on the left/right edges of a rectangle). -/
theorem arc_path {S : Set Plane} {a b : Plane} (hj : JoinedIn S a b) :
    ∃ h : ℝ → Plane, ContinuousOn h (Icc (-1:ℝ) 1) ∧ h (-1) = a ∧ h 1 = b ∧
      ∀ t ∈ Icc (-1:ℝ) 1, h t ∈ S := by
  refine ⟨fun t => hj.somePath (Set.projIcc 0 1 (by norm_num) ((t + 1) / 2)),
    ?_, ?_, ?_, ?_⟩
  · exact (hj.somePath.continuous.comp
      (continuous_projIcc.comp (by fun_prop))).continuousOn
  · show hj.somePath _ = a
    rw [show Set.projIcc (0:ℝ) 1 (by norm_num) (((-1:ℝ) + 1) / 2) = 0 from
      Subtype.ext (by rw [Set.coe_projIcc]; norm_num)]
    exact hj.somePath.source
  · show hj.somePath _ = b
    rw [show Set.projIcc (0:ℝ) 1 (by norm_num) (((1:ℝ) + 1) / 2) = 1 from
      Subtype.ext (by rw [Set.coe_projIcc]; norm_num)]
    exact hj.somePath.target
  · intro t _; exact hj.somePath_mem _

/-- **Setup 2 (segment meets curve).** The vertical segment from `s = !₂[0,-2]` to
`n = !₂[0,2]` meets the curve.  Proof via the `crossing` lemma with horizontal path
`h` a curve-path from `a = !₂[-1,0]` to `b = !₂[1,0]` (the curve is path-connected,
reparametrized by `arc_path`) staying in the rectangle `[-1,1]×[-2,2]`
(`normalized_subset_rectangle`), and vertical path `v t = !₂[0, 2t]` running from the
bottom edge `y=-2` to the top edge `y=2`.  Delivers a curve point on the vertical
axis. -/
theorem segment_meets_curve (hbr : BrouwerFPT)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Continuous r) (_hinj : Injective r)
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (hfar : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∃ p ∈ range r, p 0 = 0 ∧ p 1 ∈ Icc (-2:ℝ) 2 := by
  -- the curve is path-connected (continuous image of the path-connected circle)
  have hsp : IsPathConnected (sphere (0:Plane) 1) :=
    isPathConnected_sphere one_lt_rank_plane 0 (by norm_num)
  have : PathConnectedSpace ↥(sphere (0:Plane) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp hsp
  have h1 : IsPathConnected (univ : Set ↥(sphere (0:Plane) 1)) :=
    pathConnectedSpace_iff_univ.mp ‹_›
  have hpc : IsPathConnected (range r) := by
    have := h1.image hcont; rwa [image_univ] at this
  have hjoin : JoinedIn (range r) (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]) :=
    hpc.joinedIn _ hm _ hp
  obtain ⟨h, hcontOn, hh1, hh2, hhmem⟩ := arc_path hjoin
  have hrect := normalized_subset_rectangle hm hp hfar
  -- vertical path `v t = !₂[0, 2t]`
  set v : ℝ → Plane := fun t => !₂[(0:ℝ), 2 * t] with hvdef
  have hvcont : ContinuousOn v (Icc (-1:ℝ) 1) := by
    apply Continuous.continuousOn
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    refine continuous_pi (fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hv0 : ∀ t : ℝ, v t 0 = 0 := by intro t; simp [hvdef]
  have hv1 : ∀ t : ℝ, v t 1 = 2 * t := by intro t; simp [hvdef]
  -- edge/rectangle conditions
  have hhE : ∀ t ∈ Icc (-1:ℝ) 1, h t 0 ∈ Icc (-1:ℝ) 1 ∧ h t 1 ∈ Icc (-2:ℝ) 2 :=
    fun t ht => hrect (hhmem t ht)
  have hvE : ∀ t ∈ Icc (-1:ℝ) 1, v t 0 ∈ Icc (-1:ℝ) 1 ∧ v t 1 ∈ Icc (-2:ℝ) 2 := by
    intro t ht
    rw [mem_Icc] at ht
    refine ⟨?_, ?_⟩
    · rw [hv0]; simp
    · rw [hv1, mem_Icc]; constructor <;> nlinarith [ht.1, ht.2]
  have hh1' : h (-1) 0 = -1 := by rw [hh1]; simp
  have hh2' : h 1 0 = 1 := by rw [hh2]; simp
  have hv1e : v (-1) 1 = -2 := by rw [hv1]; norm_num
  have hv2e : v 1 1 = 2 := by rw [hv1]; norm_num
  obtain ⟨s, hs, t, ht, heq⟩ := crossing hbr (by norm_num : (-1:ℝ) ≤ 1)
    (by norm_num : (-2:ℝ) ≤ 2) h v hcontOn hvcont hhE hvE hh1' hh2' hv1e hv2e
  refine ⟨h s, hhmem s hs, ?_, ?_⟩
  · rw [heq, hv0]
  · rw [heq]; exact (hvE t ht).2

/-- **Setup 3 (top of the axis).** The intersection of the curve with the vertical
axis `Jax = {p ∈ range r | p 0 = 0}` is compact (closed subset of the compact
curve) and nonempty (`segment_meets_curve`), hence attains its `y`-maximum at some
point `l ∈ range r` with `l 0 = 0`. -/
theorem exists_ymax_on_axis (hbr : BrouwerFPT)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Continuous r) (hinj : Injective r)
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (hfar : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∃ l ∈ range r, l 0 = 0 ∧ ∀ p ∈ range r, p 0 = 0 → p 1 ≤ l 1 := by
  set Jax : Set Plane := {p ∈ range r | p 0 = 0} with hJax
  have hsub : Jax ⊆ range r := fun p hp => hp.1
  have hJaxcl : IsClosed Jax :=
    (jordanCurve_isClosed r hcont).inter (isClosed_eq (by fun_prop) continuous_const)
  have hJaxcpt : IsCompact Jax :=
    (jordanCurve_isCompact r hcont).of_isClosed_subset hJaxcl hsub
  have hne : Jax.Nonempty := by
    obtain ⟨p, hpr, hp0, _⟩ := segment_meets_curve hbr hcont hinj hm hp hfar
    exact ⟨p, hpr, hp0⟩
  have hcy : Continuous (fun p : Plane => p 1) := by fun_prop
  obtain ⟨l, hlJax, hlmax⟩ :=
    hJaxcpt.exists_isMaxOn hne (f := fun p : Plane => p 1) hcy.continuousOn
  refine ⟨l, hlJax.1, hlJax.2, ?_⟩
  intro p hpr hp0
  exact hlmax (show p ∈ Jax from ⟨hpr, hp0⟩)

/-- **Image of an arc under the subtype coercion is again an arc.** If `A ⊆ ↥K`
(a subset of a subtype of `Plane`) is homeomorphic to `unitInterval`, then its image
`(↑) '' A ⊆ Plane` is homeomorphic to `unitInterval`.  The composite coercion
`↥A → Plane` is a continuous injection from a compact space to a Hausdorff space,
hence a (closed) embedding, so `↥A ≃ₜ ↥(range …) = ↥((↑) '' A)`. -/
private lemma planar_arc_homeo {K : Set Plane} {A : Set ↥K}
    (e : A ≃ₜ unitInterval) : Nonempty (((↑) '' A : Set Plane) ≃ₜ unitInterval) := by
  have : CompactSpace ↥A := e.symm.compactSpace
  let k : ↥A → Plane := fun a => ((a : ↥K) : Plane)
  have hkc : Continuous k := continuous_subtype_val.comp continuous_subtype_val
  have hki : Injective k := Subtype.coe_injective.comp Subtype.coe_injective
  have hemb : Topology.IsEmbedding k := (hkc.isClosedEmbedding hki).isEmbedding
  have hrange : Set.range k = ((↑) '' A : Set Plane) := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a.1, a.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  exact ⟨((Homeomorph.setCongr hrange).symm.trans hemb.toHomeomorph.symm).trans e⟩

/-- **Setup 4 (arc split at `a`, `b`).** The curve `range r` splits at the farthest
pair `a = !₂[-1,0]`, `b = !₂[1,0]` into two closed arcs `J_n`, `J_s ⊆ Plane`, each
`≃ₜ unitInterval`, with `J_n ∪ J_s = range r` and `J_n ∩ J_s = {a, b}`, labelled so
that the `y`-topmost axis point `l` lies in `J_n`. -/
theorem jordan_arcs (hbr : BrouwerFPT)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Continuous r) (hinj : Injective r)
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (hfar : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∃ J_n J_s : Set Plane,
      IsClosed J_n ∧ IsClosed J_s ∧
      J_n ∪ J_s = range r ∧
      J_n ∩ J_s = {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} ∧
      Nonempty (J_n ≃ₜ unitInterval) ∧ Nonempty (J_s ≃ₜ unitInterval) ∧
      IsPathConnected (J_n \ {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]}) ∧
      IsPathConnected (J_s \ {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]}) ∧
      ∃ l ∈ range r, l 0 = 0 ∧ (∀ p ∈ range r, p 0 = 0 → p 1 ≤ l 1) ∧ l ∈ J_n := by
  obtain ⟨l, hlr, hl0, hlmax⟩ := exists_ymax_on_axis hbr hcont hinj hm hp hfar
  set J := jordanCurveHomeo r hcont hinj with hJdef
  have hab : (!₂[(-1:ℝ), 0] : Plane) ≠ !₂[(1:ℝ), 0] := by
    intro h
    have h0 : (!₂[(-1:ℝ), 0] : Plane) 0 = (!₂[(1:ℝ), 0] : Plane) 0 := by rw [h]
    rw [show (!₂[(-1:ℝ), 0] : Plane) 0 = -1 from by simp,
        show (!₂[(1:ℝ), 0] : Plane) 0 = 1 from by simp] at h0
    norm_num at h0
  set x : sphere (0 : Plane) 1 := J.symm ⟨_, hm⟩ with hxdef
  set y : sphere (0 : Plane) 1 := J.symm ⟨_, hp⟩ with hydef
  have hxy : x ≠ y := by
    intro h
    exact hab (Subtype.ext_iff.mp (J.symm.injective h))
  obtain ⟨A₁, A₂, hc1, hc2, hu, hi, ⟨e1⟩, ⟨e2⟩, hpcA1, hpcA2⟩ := Arcs.jordanCurve_split J hxy
  -- transported endpoints: `J x = ⟨a,hm⟩`, `J y = ⟨b,hp⟩`
  have hJx : J x = ⟨_, hm⟩ := J.apply_symm_apply _
  have hJy : J y = ⟨_, hp⟩ := J.apply_symm_apply _
  -- planar images of the two arcs
  set B₁ : Set Plane := (↑) '' A₁ with hB1
  set B₂ : Set Plane := (↑) '' A₂ with hB2
  have hBu : B₁ ∪ B₂ = range r := by
    rw [hB1, hB2, ← Set.image_union, hu, Set.image_univ, Subtype.range_coe]
  have hBi : B₁ ∩ B₂ = {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} := by
    rw [hB1, hB2, ← Set.image_inter Subtype.coe_injective, hi, hJx, hJy,
      Set.image_pair]
  have hn1 : Nonempty (B₁ ≃ₜ unitInterval) := planar_arc_homeo e1
  have hn2 : Nonempty (B₂ ≃ₜ unitInterval) := planar_arc_homeo e2
  have hcl1 : IsClosed B₁ :=
    (isCompact_iff_compactSpace.mpr hn1.some.symm.compactSpace).isClosed
  have hcl2 : IsClosed B₂ :=
    (isCompact_iff_compactSpace.mpr hn2.some.symm.compactSpace).isClosed
  -- transport path-connectedness of the arc interiors down to the plane
  have hpcB1 : IsPathConnected (B₁ \ {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]}) := by
    have h := hpcA1.image (continuous_subtype_val (p := fun z => z ∈ range r))
    rwa [Set.image_sdiff Subtype.coe_injective, Set.image_insert_eq, Set.image_singleton,
      hJx, hJy] at h
  have hpcB2 : IsPathConnected (B₂ \ {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]}) := by
    have h := hpcA2.image (continuous_subtype_val (p := fun z => z ∈ range r))
    rwa [Set.image_sdiff Subtype.coe_injective, Set.image_insert_eq, Set.image_singleton,
      hJx, hJy] at h
  -- `l` lies in `range r = B₁ ∪ B₂`; label the containing arc `J_n`
  have hlB : l ∈ B₁ ∪ B₂ := by rw [hBu]; exact hlr
  rcases hlB with hl | hl
  · exact ⟨B₁, B₂, hcl1, hcl2, hBu, hBi, hn1, hn2, hpcB1, hpcB2, l, hlr, hl0, hlmax, hl⟩
  · refine ⟨B₂, B₁, hcl2, hcl1, ?_, ?_, hn2, hn1, hpcB2, hpcB1, l, hlr, hl0, hlmax, hl⟩
    · rw [Set.union_comm]; exact hBu
    · rw [Set.inter_comm]; exact hBi

/-! ### Path-concatenation infrastructure and Maehara's interior points

The tools below package repeated use of the `crossing` lemma: any bottom-to-top
path in the normalized rectangle meets each arc (`vertical_meets_arc`), together with
the plumbing (`concatPath2`, `concatPath3`) that glues path pieces into one
continuous path on `[-1,1]` whose image is the union of the pieces. -/

/-- An arc `J ⊆ Plane` homeomorphic to `unitInterval` is path-connected. -/
theorem arc_isPathConnected {J : Set Plane} (e : ↥J ≃ₜ unitInterval) :
    IsPathConnected J := by
  have : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0:ℝ) 1).isPathConnected (Set.nonempty_Icc.mpr (by norm_num)))
  have h1 : IsPathConnected (univ : Set unitInterval) := isPathConnected_univ
  have h2 := h1.image
    (show Continuous (fun x : unitInterval => ((e.symm x : ↥J) : Plane)) from
      continuous_subtype_val.comp e.symm.continuous)
  rw [Set.image_univ] at h2
  have hrange : (Set.range fun x : unitInterval => ((e.symm x : ↥J) : Plane)) = J := by
    ext p
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩; exact (e.symm x).2
    · intro hp; exact ⟨e ⟨p, hp⟩, by simp⟩
  rwa [hrange] at h2

/-- An arc `J ≃ₜ unitInterval` joins any two of its points inside `J`. -/
theorem arc_joinedIn {J : Set Plane} (e : ↥J ≃ₜ unitInterval)
    {a b : Plane} (ha : a ∈ J) (hb : b ∈ J) : JoinedIn J a b :=
  (arc_isPathConnected e).joinedIn a ha b hb

/-- **Key reusable tool.** Any path `v` running from the bottom edge (`v (-1) 1 = -2`)
to the top edge (`v 1 1 = 2`) of the normalized rectangle `[-1,1]×[-2,2]` must meet an
arc `J` that joins the left point `a = !₂[-1,0]` to the right point `b = !₂[1,0]` inside
the rectangle.  Immediate from `crossing`, using `arc_path` for the horizontal path. -/
theorem vertical_meets_arc (hbr : BrouwerFPT) {J : Set Plane}
    (hJsub : J ⊆ {p : Plane | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-2:ℝ) 2})
    (hJoin : JoinedIn J (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]))
    {v : ℝ → Plane} (hvcont : ContinuousOn v (Icc (-1:ℝ) 1))
    (hvE : ∀ t ∈ Icc (-1:ℝ) 1, v t 0 ∈ Icc (-1:ℝ) 1 ∧ v t 1 ∈ Icc (-2:ℝ) 2)
    (hv1 : v (-1) 1 = -2) (hv2 : v 1 1 = 2) :
    ∃ t ∈ Icc (-1:ℝ) 1, v t ∈ J := by
  obtain ⟨h, hcontOn, hh1, hh2, hhmem⟩ := arc_path hJoin
  have hhE : ∀ t ∈ Icc (-1:ℝ) 1, h t 0 ∈ Icc (-1:ℝ) 1 ∧ h t 1 ∈ Icc (-2:ℝ) 2 :=
    fun t ht => hJsub (hhmem t ht)
  have hh1' : h (-1) 0 = -1 := by rw [hh1]; simp
  have hh2' : h 1 0 = 1 := by rw [hh2]; simp
  obtain ⟨s, hs, t, ht, heq⟩ := crossing hbr (by norm_num : (-1:ℝ) ≤ 1)
    (by norm_num : (-2:ℝ) ≤ 2) h v hcontOn hvcont hhE hvE hh1' hh2' hv1 hv2
  exact ⟨t, ht, heq ▸ hhmem s hs⟩

/-- A path piece `f : ℝ → Plane`, continuous on `[-1,1]`, as a `Path (f (-1)) (f 1)`
over `unitInterval` (reparametrized by `s ↦ 2s-1`). -/
private noncomputable def pathOfPiece {f : ℝ → Plane}
    (hf : ContinuousOn f (Icc (-1:ℝ) 1)) : Path (f (-1)) (f 1) :=
  Path.mk ⟨fun s : unitInterval => f (2 * (s : ℝ) - 1), by
      refine hf.comp_continuous (by fun_prop) (fun s => ?_)
      have hs := s.2; rw [Set.mem_Icc] at hs ⊢
      constructor <;> [linarith [hs.1]; linarith [hs.2]]⟩
    (by norm_num [Set.Icc.coe_zero]) (by norm_num [Set.Icc.coe_one])

private lemma pathOfPiece_range {f : ℝ → Plane}
    (hf : ContinuousOn f (Icc (-1:ℝ) 1)) :
    Set.range (pathOfPiece hf) = f '' Icc (-1:ℝ) 1 := by
  ext p
  simp only [Set.mem_range, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨s, rfl⟩
    have hs := s.2; rw [Set.mem_Icc] at hs
    exact ⟨2 * (s : ℝ) - 1, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    refine ⟨⟨(y + 1) / 2, by rw [Set.mem_Icc]; constructor <;> linarith⟩, ?_⟩
    show f (2 * ((y + 1) / 2) - 1) = f y
    congr 1; ring

/-- **Path concatenation (2 pieces).** Two path pieces on `[-1,1]` that chain up
(`f 1 = g (-1)`) glue to one path `c` on `[-1,1]` from `f (-1)` to `g 1`, whose image
is contained in the union of the pieces' images. -/
theorem concatPath2 {f g : ℝ → Plane}
    (hf : ContinuousOn f (Icc (-1:ℝ) 1)) (hg : ContinuousOn g (Icc (-1:ℝ) 1))
    (hchain : f 1 = g (-1)) :
    ∃ c : ℝ → Plane, ContinuousOn c (Icc (-1:ℝ) 1) ∧ c (-1) = f (-1) ∧ c 1 = g 1 ∧
      ∀ t ∈ Icc (-1:ℝ) 1, c t ∈ f '' Icc (-1:ℝ) 1 ∪ g '' Icc (-1:ℝ) 1 := by
  set P : Path (f (-1)) (g 1) :=
    (pathOfPiece hf).trans ((pathOfPiece hg).cast hchain rfl) with hP
  refine ⟨fun t => P (Set.projIcc 0 1 (by norm_num) ((t + 1) / 2)), ?_, ?_, ?_, ?_⟩
  · exact (P.continuous.comp (continuous_projIcc.comp (by fun_prop))).continuousOn
  · show P _ = f (-1)
    rw [show Set.projIcc (0:ℝ) 1 (by norm_num) (((-1:ℝ) + 1) / 2) = 0 from
      Subtype.ext (by rw [Set.coe_projIcc]; norm_num)]
    exact P.source
  · show P _ = g 1
    rw [show Set.projIcc (0:ℝ) 1 (by norm_num) (((1:ℝ) + 1) / 2) = 1 from
      Subtype.ext (by rw [Set.coe_projIcc]; norm_num)]
    exact P.target
  · intro t _
    have hmem : P (Set.projIcc 0 1 (by norm_num) ((t + 1) / 2)) ∈ Set.range P := ⟨_, rfl⟩
    rw [hP, Path.trans_range] at hmem
    have hr1 : Set.range (pathOfPiece hf) = f '' Icc (-1:ℝ) 1 := pathOfPiece_range hf
    have hr2 : Set.range ((pathOfPiece hg).cast hchain rfl) = g '' Icc (-1:ℝ) 1 := by
      simp only [Path.cast_coe]; exact pathOfPiece_range hg
    rw [hr1, hr2] at hmem
    exact hmem

/-- **Path concatenation (3 pieces).** Three chained path pieces on `[-1,1]` glue to
one path `c` on `[-1,1]` from `f (-1)` to `h 1`, with image in the union of the three
pieces' images. -/
theorem concatPath3 {f g h : ℝ → Plane}
    (hf : ContinuousOn f (Icc (-1:ℝ) 1)) (hg : ContinuousOn g (Icc (-1:ℝ) 1))
    (hh : ContinuousOn h (Icc (-1:ℝ) 1))
    (hfg : f 1 = g (-1)) (hgh : g 1 = h (-1)) :
    ∃ c : ℝ → Plane, ContinuousOn c (Icc (-1:ℝ) 1) ∧ c (-1) = f (-1) ∧ c 1 = h 1 ∧
      ∀ t ∈ Icc (-1:ℝ) 1,
        c t ∈ f '' Icc (-1:ℝ) 1 ∪ g '' Icc (-1:ℝ) 1 ∪ h '' Icc (-1:ℝ) 1 := by
  obtain ⟨c2, hc2cont, hc2a, hc2b, hc2mem⟩ := concatPath2 hf hg hfg
  obtain ⟨c3, hc3cont, hc3a, hc3b, hc3mem⟩ :=
    concatPath2 hc2cont hh (by rw [hc2b]; exact hgh)
  refine ⟨c3, hc3cont, by rw [hc3a, hc2a], hc3b, fun t ht => ?_⟩
  rcases hc3mem t ht with hin | hin
  · obtain ⟨u, hu, huc⟩ := hin
    exact Set.mem_union_left _ (huc ▸ hc2mem u hu)
  · exact Set.mem_union_right _ hin

/-- **Path concatenation (5 pieces).** Five chained path pieces on `[-1,1]` glue to one
path `c` on `[-1,1]` from `f1 (-1)` to `f5 1`, with image in the union of the five
pieces' images. -/
theorem concatPath5 {f1 f2 f3 f4 f5 : ℝ → Plane}
    (h1 : ContinuousOn f1 (Icc (-1:ℝ) 1)) (h2 : ContinuousOn f2 (Icc (-1:ℝ) 1))
    (h3 : ContinuousOn f3 (Icc (-1:ℝ) 1)) (h4 : ContinuousOn f4 (Icc (-1:ℝ) 1))
    (h5 : ContinuousOn f5 (Icc (-1:ℝ) 1))
    (c12 : f1 1 = f2 (-1)) (c23 : f2 1 = f3 (-1)) (c34 : f3 1 = f4 (-1))
    (c45 : f4 1 = f5 (-1)) :
    ∃ c : ℝ → Plane, ContinuousOn c (Icc (-1:ℝ) 1) ∧ c (-1) = f1 (-1) ∧ c 1 = f5 1 ∧
      ∀ t ∈ Icc (-1:ℝ) 1,
        c t ∈ ((((f1 '' Icc (-1:ℝ) 1 ∪ f2 '' Icc (-1:ℝ) 1) ∪ f3 '' Icc (-1:ℝ) 1)
          ∪ f4 '' Icc (-1:ℝ) 1) ∪ f5 '' Icc (-1:ℝ) 1) := by
  obtain ⟨c123, hc123cont, hc123a, hc123b, hc123mem⟩ := concatPath3 h1 h2 h3 c12 c23
  obtain ⟨c45, hc45cont, hc45a, hc45b, hc45mem⟩ := concatPath2 h4 h5 c45
  obtain ⟨c, hccont, hca, hcb, hcmem⟩ :=
    concatPath2 hc123cont hc45cont (by rw [hc123b, hc45a]; exact c34)
  refine ⟨c, hccont, by rw [hca, hc123a], by rw [hcb, hc45b], fun t ht => ?_⟩
  rcases hcmem t ht with hin | hin
  · obtain ⟨u, hu, hue⟩ := hin
    have hmem := hc123mem u hu
    rw [hue] at hmem
    exact Or.inl (Or.inl hmem)
  · obtain ⟨u, hu, hue⟩ := hin
    have hmem := hc45mem u hu
    rw [hue] at hmem
    rcases hmem with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- **Interior point `m`.** The intersection `J_n ∩ axis` (`axis = {p | p 0 = 0}`) is
compact and nonempty (it contains `l`), hence attains its `y`-minimum at a point `m`. -/
theorem exists_ymin_Jn_axis {J_n : Set Plane} (hJncl : IsClosed J_n)
    (hcpt : IsCompact J_n) {l : Plane} (hlJn : l ∈ J_n) (hl0 : l 0 = 0) :
    ∃ m ∈ J_n, m 0 = 0 ∧ ∀ p ∈ J_n, p 0 = 0 → m 1 ≤ p 1 := by
  set Jm : Set Plane := {p ∈ J_n | p 0 = 0} with hJm
  have hsub : Jm ⊆ J_n := fun p hp => hp.1
  have hcl : IsClosed Jm :=
    hJncl.inter (isClosed_eq (by fun_prop) continuous_const)
  have hJmcpt : IsCompact Jm := hcpt.of_isClosed_subset hcl hsub
  have hne : Jm.Nonempty := ⟨l, hlJn, hl0⟩
  have hcy : Continuous (fun p : Plane => p 1) := by fun_prop
  obtain ⟨m, hmJm, hmmin⟩ :=
    hJmcpt.exists_isMinOn hne (f := fun p : Plane => p 1) hcy.continuousOn
  exact ⟨m, hmJm.1, hmJm.2, fun p hpJn hp0 => hmmin (show p ∈ Jm from ⟨hpJn, hp0⟩)⟩

/-- **The vertical segment `m → s` meets `J_s`.** With `s = !₂[0,-2]` (below the
rectangle's bottom edge), the axis segment from the interior point `m ∈ J_n` down to
`s` must cross the southern arc `J_s`.  Proof by contradiction: were it disjoint from
`J_s`, the concatenation `s → m` (axis), `m → l` (a path inside `J_n \ {a,b}`),
`l → n` (axis, `n = !₂[0,2]`) would give a bottom-to-top path in the rectangle
avoiding `J_s`, contradicting `vertical_meets_arc` (`J_s` joins `a` to `b`).  The
crossing point lies on the segment, so it sits on the axis at height `≤ m 1`. -/
theorem ms_meets_Js (hbr : BrouwerFPT)
    {r : sphere (0 : Plane) 1 → Plane} (_hcont : Continuous r) (_hinj : Injective r)
    (hmr : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hpr : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (hfar : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2)
    {J_n J_s : Set Plane}
    (hUnion : J_n ∪ J_s = range r)
    (hInter : J_n ∩ J_s = {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]})
    (eJs : ↥J_s ≃ₜ unitInterval)
    (hpcJn : IsPathConnected (J_n \ {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]}))
    {l : Plane} (hlJn : l ∈ J_n) (hl0 : l 0 = 0)
    (hlmax : ∀ q ∈ range r, q 0 = 0 → q 1 ≤ l 1)
    {m : Plane} (hmJn : m ∈ J_n) (hm0 : m 0 = 0) :
    ∃ w ∈ J_s, w 0 = 0 ∧ w 1 ≤ m 1 := by
  set a : Plane := !₂[(-1:ℝ), 0] with ha_def
  set b : Plane := !₂[(1:ℝ), 0] with hb_def
  -- opaque bottom / top axis points (avoid unfolding `!₂` in later arithmetic)
  obtain ⟨s, hs0, hs1⟩ : ∃ s : Plane, s 0 = 0 ∧ s 1 = -2 :=
    ⟨!₂[(0:ℝ), -2], by simp, by simp⟩
  obtain ⟨nn, hn0, hn1⟩ : ∃ nn : Plane, nn 0 = 0 ∧ nn 1 = 2 :=
    ⟨!₂[(0:ℝ), 2], by simp, by simp⟩
  have ha0 : a 0 = -1 := by simp [ha_def]
  have hb0 : b 0 = 1 := by simp [hb_def]
  -- basic containments and the rectangle bound
  have hJnr : J_n ⊆ range r := by rw [← hUnion]; exact subset_union_left
  have hJsr : J_s ⊆ range r := by rw [← hUnion]; exact subset_union_right
  have hrect := normalized_subset_rectangle hmr hpr hfar
  have hmrange : m ∈ range r := hJnr hmJn
  have hlrange : l ∈ range r := hJnr hlJn
  have hm1lb : (-2 : ℝ) ≤ m 1 := (hrect hmrange).2.1
  have hm1ub : m 1 ≤ 2 := (hrect hmrange).2.2
  have hl1lb : (-2 : ℝ) ≤ l 1 := (hrect hlrange).2.1
  have hl1ub : l 1 ≤ 2 := (hrect hlrange).2.2
  -- `a, b ∈ J_s`; `J_s` joins them
  have haJs : a ∈ J_s := by
    have : a ∈ J_n ∩ J_s := by rw [hInter]; exact Set.mem_insert _ _
    exact this.2
  have hbJs : b ∈ J_s := by
    have : b ∈ J_n ∩ J_s := by rw [hInter]; exact Set.mem_insert_of_mem _ rfl
    exact this.2
  have hJoinJs : JoinedIn J_s a b := arc_joinedIn eJs haJs hbJs
  have hJsrect : J_s ⊆ {p : Plane | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-2:ℝ) 2} :=
    hJsr.trans hrect
  -- `m, l ∉ {a,b}` (they are on the axis `x = 0`, while `a 0 = -1`, `b 0 = 1`)
  have hmab : m ∉ ({a, b} : Set Plane) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;>
      (have hc := congrArg (fun p : Plane => p 0) h;
       simp only [hm0, ha0, hb0] at hc; norm_num at hc)
  have hlab : l ∉ ({a, b} : Set Plane) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;>
      (have hc := congrArg (fun p : Plane => p 0) h;
       simp only [hl0, ha0, hb0] at hc; norm_num at hc)
  by_contra hcon
  push Not at hcon
  -- `hcon : ∀ w ∈ J_s, w 0 = 0 → m 1 < w 1`
  -- three path pieces on `[-1,1]`
  set f1 : ℝ → Plane := fun t => s + ((t + 1) / 2) • (m - s) with hf1def
  set f3 : ℝ → Plane := fun t => l + ((t + 1) / 2) • (nn - l) with hf3def
  obtain ⟨f2, hf2cont, hf2m, hf2l, hf2mem⟩ :=
    arc_path (hpcJn.joinedIn m ⟨hmJn, hmab⟩ l ⟨hlJn, hlab⟩)
  have hf1cont : ContinuousOn f1 (Icc (-1:ℝ) 1) := (by fun_prop : Continuous f1).continuousOn
  have hf3cont : ContinuousOn f3 (Icc (-1:ℝ) 1) := (by fun_prop : Continuous f3).continuousOn
  have hf1_1 : f1 1 = m := by simp [hf1def]
  have hf1_m1 : f1 (-1) = s := by simp [hf1def]
  have hf3_1 : f3 1 = nn := by simp [hf3def]
  have hf3_m1 : f3 (-1) = l := by simp [hf3def]
  have hf1f2 : f1 1 = f2 (-1) := by rw [hf1_1, hf2m]
  have hf2f3 : f2 1 = f3 (-1) := by rw [hf2l, hf3_m1]
  obtain ⟨c, hccont, hcs, hcn, hcmem⟩ := concatPath3 hf1cont hf2cont hf3cont hf1f2 hf2f3
  -- endpoints of the concatenation are on the bottom / top edges
  have hcm1 : c (-1) 1 = -2 := by rw [hcs, hf1_m1]; exact hs1
  have hcn1 : c 1 1 = 2 := by rw [hcn, hf3_1]; exact hn1
  -- the three pieces stay in the rectangle
  have hf1x : ∀ t, f1 t 0 = 0 := fun t => by simp [hf1def, hs0, hm0]
  have hf3x : ∀ t, f3 t 0 = 0 := fun t => by simp [hf3def, hl0, hn0]
  have hf1y_le : ∀ t ∈ Icc (-1:ℝ) 1, f1 t 1 ≤ m 1 := by
    intro t ht; rw [mem_Icc] at ht
    simp only [hf1def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hs1]
    nlinarith [ht.1, ht.2, hm1lb]
  have hf1y_ge : ∀ t ∈ Icc (-1:ℝ) 1, (-2:ℝ) ≤ f1 t 1 := by
    intro t ht; rw [mem_Icc] at ht
    simp only [hf1def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hs1]
    nlinarith [ht.1, ht.2, hm1lb]
  have hf3y_ge : ∀ t ∈ Icc (-1:ℝ) 1, l 1 ≤ f3 t 1 := by
    intro t ht; rw [mem_Icc] at ht
    simp only [hf3def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hn1]
    nlinarith [ht.1, ht.2, hl1ub]
  have hf3y_le : ∀ t ∈ Icc (-1:ℝ) 1, f3 t 1 ≤ 2 := by
    intro t ht; rw [mem_Icc] at ht
    simp only [hf3def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hn1]
    nlinarith [ht.1, ht.2, hl1lb, hl1ub]
  have hbound : ∀ z ∈ (f1 '' Icc (-1:ℝ) 1 ∪ f2 '' Icc (-1:ℝ) 1) ∪ f3 '' Icc (-1:ℝ) 1,
      z 0 ∈ Icc (-1:ℝ) 1 ∧ z 1 ∈ Icc (-2:ℝ) 2 := by
    rintro z ((⟨t1, ht1, rfl⟩ | ⟨t2, ht2, rfl⟩) | ⟨t3, ht3, rfl⟩)
    · exact ⟨by rw [hf1x]; norm_num,
        mem_Icc.2 ⟨hf1y_ge t1 ht1, le_trans (hf1y_le t1 ht1) hm1ub⟩⟩
    · exact hrect (hJnr (hf2mem t2 ht2).1)
    · exact ⟨by rw [hf3x]; norm_num,
        mem_Icc.2 ⟨le_trans hl1lb (hf3y_ge t3 ht3), hf3y_le t3 ht3⟩⟩
  have hcE : ∀ t ∈ Icc (-1:ℝ) 1, c t 0 ∈ Icc (-1:ℝ) 1 ∧ c t 1 ∈ Icc (-2:ℝ) 2 :=
    fun t ht => hbound (c t) (hcmem t ht)
  -- the concatenation is a bottom-to-top path, so it must meet `J_s`
  obtain ⟨t, ht, hctJs⟩ :=
    vertical_meets_arc hbr hJsrect hJoinJs hccont hcE hcm1 hcn1
  rcases hcmem t ht with (⟨t1, ht1, ht1e⟩ | ⟨t2, ht2, ht2e⟩) | ⟨t3, ht3, ht3e⟩
  · -- on the lower axis segment: contradicts `hcon` (height `≤ m 1`)
    have hct0 : c t 0 = 0 := by rw [← ht1e]; exact hf1x t1
    have hcty : c t 1 ≤ m 1 := by rw [← ht1e]; exact hf1y_le t1 ht1
    exact absurd (hcon (c t) hctJs hct0) (not_lt.2 hcty)
  · -- on the middle piece: lands in `J_n \ {a,b}`, disjoint from `J_s`
    have hctJn : c t ∈ J_n := ht2e ▸ (hf2mem t2 ht2).1
    have hctnab : c t ∉ ({a, b} : Set Plane) := ht2e ▸ (hf2mem t2 ht2).2
    have : c t ∈ J_n ∩ J_s := ⟨hctJn, hctJs⟩
    rw [hInter] at this
    exact hctnab this
  · -- on the upper axis segment: forced to equal `l`, but `l ∉ J_s`
    have hct0 : c t 0 = 0 := by rw [← ht3e]; exact hf3x t3
    have hcty_ge : l 1 ≤ c t 1 := by rw [← ht3e]; exact hf3y_ge t3 ht3
    have hcty_le : c t 1 ≤ l 1 := hlmax (c t) (hJsr hctJs) hct0
    have hcty : c t 1 = l 1 := le_antisymm hcty_le hcty_ge
    have hctl : c t = l := by ext i; fin_cases i <;> simp [hct0, hl0, hcty]
    have hlnJs : l ∉ J_s := by
      intro h
      have : l ∈ J_n ∩ J_s := ⟨hlJn, h⟩
      rw [hInter] at this; exact hlab this
    exact hlnJs (hctl ▸ hctJs)

/-- **Maehara's construction points.** Bundles the five points of Maehara's figure
on the vertical axis `x = 0`:
* `l` — the topmost intersection of the axis with the curve (in `J_n`);
* `m` — the lowest point of `J_n` on the axis;
* `p` — the highest point of `J_s` on the axis lying at or below `m` (the top of the
  southern arc on the segment `m → s`, via `ms_meets_Js`);
* `q` — the lowest point of `J_s` on the axis;
* `z₀` — the midpoint `!₂[0,(m 1 + p 1)/2]` of `m` and `p`.

The established `y`-ordering is `q 1 ≤ p 1 ≤ z₀ 1 ≤ m 1 ≤ l 1`.  (Note `p` is the
`J_s`-max **restricted to heights `≤ m 1`**; this is what makes `p 1 ≤ m 1` — hence
the placement of `z₀` between `p` and `m` — provable at this stage.) -/
theorem exists_construction_points (hbr : BrouwerFPT)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Continuous r) (hinj : Injective r)
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (hfar : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∃ (J_n J_s : Set Plane) (l m p q z₀ : Plane),
      J_n ∪ J_s = range r ∧
      J_n ∩ J_s = {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} ∧
      IsPathConnected (J_n \ {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]}) ∧
      (l ∈ J_n ∧ l 0 = 0 ∧ ∀ w ∈ range r, w 0 = 0 → w 1 ≤ l 1) ∧
      (m ∈ J_n ∧ m 0 = 0 ∧ ∀ w ∈ J_n, w 0 = 0 → m 1 ≤ w 1) ∧
      (p ∈ J_s ∧ p 0 = 0 ∧ p 1 ≤ m 1 ∧ ∀ w ∈ J_s, w 0 = 0 → w 1 ≤ m 1 → w 1 ≤ p 1) ∧
      (q ∈ J_s ∧ q 0 = 0 ∧ ∀ w ∈ J_s, w 0 = 0 → q 1 ≤ w 1) ∧
      z₀ = !₂[(0:ℝ), (m 1 + p 1) / 2] ∧
      m 1 ≤ l 1 ∧ q 1 ≤ p 1 ∧ p 1 ≤ z₀ 1 ∧ z₀ 1 ≤ m 1 ∧
      IsPathConnected (J_s \ {!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]}) ∧
      JoinedIn J_n (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]) ∧
      JoinedIn J_s (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]) := by
  obtain ⟨J_n, J_s, hJncl, hJscl, hUnion, hInter, ⟨eJn⟩, ⟨eJs⟩, hpcJn, hpcJs,
    l, hlr, hl0, hlmax, hlJn⟩ := jordan_arcs hbr hcont hinj hm hp hfar
  have hcptr : IsCompact (range r) := jordanCurve_isCompact r hcont
  have hJnr : J_n ⊆ range r := by rw [← hUnion]; exact subset_union_left
  have hJsr : J_s ⊆ range r := by rw [← hUnion]; exact subset_union_right
  have hJncpt : IsCompact J_n := hcptr.of_isClosed_subset hJncl hJnr
  have hJscpt : IsCompact J_s := hcptr.of_isClosed_subset hJscl hJsr
  -- `m` : lowest point of `J_n` on the axis
  obtain ⟨m, hmJn, hm0, hmmin⟩ := exists_ymin_Jn_axis hJncl hJncpt hlJn hl0
  -- `J_s` meets the axis below `m`
  obtain ⟨w₀, hw₀Js, hw₀0, hw₀m⟩ :=
    ms_meets_Js hbr hcont hinj hm hp hfar hUnion hInter eJs hpcJn hlJn hl0 hlmax hmJn hm0
  -- `p` : highest point of `J_s` on the axis at or below `m`
  set Sp : Set Plane := {w ∈ J_s | w 0 = 0 ∧ w 1 ≤ m 1} with hSpdef
  have hSpcl : IsClosed Sp := by
    have hEq : Sp = (J_s ∩ {w : Plane | w 0 = 0}) ∩ {w : Plane | w 1 ≤ m 1} := by
      ext w
      constructor
      · rintro ⟨hJ, h0, hle⟩; exact ⟨⟨hJ, h0⟩, hle⟩
      · rintro ⟨⟨hJ, h0⟩, hle⟩; exact ⟨hJ, h0, hle⟩
    rw [hEq]
    exact (hJscl.inter (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_le (by fun_prop) continuous_const)
  have hSpcpt : IsCompact Sp := hJscpt.of_isClosed_subset hSpcl (fun w hw => hw.1)
  obtain ⟨p, hpSp, hpmax⟩ := hSpcpt.exists_isMaxOn ⟨w₀, hw₀Js, hw₀0, hw₀m⟩
    (f := fun w : Plane => w 1) (by fun_prop : Continuous (fun w : Plane => w 1)).continuousOn
  -- `q` : lowest point of `J_s` on the axis
  set Sq : Set Plane := {w ∈ J_s | w 0 = 0} with hSqdef
  have hSqcl : IsClosed Sq :=
    hJscl.inter (isClosed_eq (by fun_prop) continuous_const)
  have hSqcpt : IsCompact Sq := hJscpt.of_isClosed_subset hSqcl (fun w hw => hw.1)
  obtain ⟨q, hqSq, hqmin⟩ := hSqcpt.exists_isMinOn ⟨w₀, hw₀Js, hw₀0⟩
    (f := fun w : Plane => w 1) (by fun_prop : Continuous (fun w : Plane => w 1)).continuousOn
  -- extract the packaged facts
  have hpm : p 1 ≤ m 1 := hpSp.2.2
  have hml : m 1 ≤ l 1 := hlmax m (hJnr hmJn) hm0
  have hqp : q 1 ≤ p 1 := hqmin ⟨hpSp.1, hpSp.2.1⟩
  have haJn : (!₂[(-1:ℝ), 0] : Plane) ∈ J_n := by
    have : (!₂[(-1:ℝ), 0] : Plane) ∈ J_n ∩ J_s := by rw [hInter]; exact mem_insert _ _
    exact this.1
  have hbJn : (!₂[(1:ℝ), 0] : Plane) ∈ J_n := by
    have : (!₂[(1:ℝ), 0] : Plane) ∈ J_n ∩ J_s := by rw [hInter]; exact mem_insert_of_mem _ rfl
    exact this.1
  have haJs : (!₂[(-1:ℝ), 0] : Plane) ∈ J_s := by
    have : (!₂[(-1:ℝ), 0] : Plane) ∈ J_n ∩ J_s := by rw [hInter]; exact mem_insert _ _
    exact this.2
  have hbJs : (!₂[(1:ℝ), 0] : Plane) ∈ J_s := by
    have : (!₂[(1:ℝ), 0] : Plane) ∈ J_n ∩ J_s := by rw [hInter]; exact mem_insert_of_mem _ rfl
    exact this.2
  have hJoinJn : JoinedIn J_n (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]) := arc_joinedIn eJn haJn hbJn
  have hJoinJs : JoinedIn J_s (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]) := arc_joinedIn eJs haJs hbJs
  refine ⟨J_n, J_s, l, m, p, q, !₂[(0:ℝ), (m 1 + p 1) / 2], hUnion, hInter, hpcJn,
    ⟨hlJn, hl0, hlmax⟩, ⟨hmJn, hm0, hmmin⟩,
    ⟨hpSp.1, hpSp.2.1, hpm, fun w hwJs hw0 hwm => hpmax ⟨hwJs, hw0, hwm⟩⟩,
    ⟨hqSq.1, hqSq.2, fun w hwJs hw0 => hqmin ⟨hwJs, hw0⟩⟩, rfl, hml, hqp, ?_, ?_,
    hpcJs, hJoinJn, hJoinJs⟩
  · rw [show (!₂[(0:ℝ), (m 1 + p 1) / 2] : Plane) 1 = (m 1 + p 1) / 2 from by simp]
    linarith [hpm]
  · rw [show (!₂[(0:ℝ), (m 1 + p 1) / 2] : Plane) 1 = (m 1 + p 1) / 2 from by simp]
    linarith [hpm]

/-- **First-exit lemma (A.1).** A path `α` on `[0,1]` starting inside an open set `O`
and ending outside a closed superset `C ⊇ O` has a *first exit time* `tw ∈ (0,1]`:
`α tw` lies in the frontier layer `C \ O`, and `α u ∈ O` for all `u < tw`. -/
theorem exists_first_exit {α : ℝ → Plane} {O C : Set Plane}
    (hO : IsOpen O) (hC : IsClosed C) (hOC : O ⊆ C)
    (hcont : ContinuousOn α (Icc (0:ℝ) 1))
    (h0 : α 0 ∈ O) (h1 : α 1 ∉ C) :
    ∃ tw ∈ Ioc (0:ℝ) 1, α tw ∈ C ∧ α tw ∉ O ∧ ∀ u ∈ Ico (0:ℝ) tw, α u ∈ O := by
  set S : Set ℝ := {t ∈ Icc (0:ℝ) 1 | α t ∉ O} with hSdef
  -- `S` is closed: it is `Icc 0 1 ∩ α⁻¹(Oᶜ)`
  have hScl : IsClosed S := by
    have hEq : S = Icc (0:ℝ) 1 ∩ α ⁻¹' Oᶜ := by
      ext t; simp only [hSdef, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff]
    rw [hEq]; exact hcont.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl
  have hSne : S.Nonempty :=
    ⟨1, ⟨by norm_num, fun h => h1 (hOC h)⟩⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set tw := sInf S with htw
  have htwS : tw ∈ S := hScl.csInf_mem hSne hSbdd
  have htw01 : tw ∈ Icc (0:ℝ) 1 := htwS.1
  have htwO : α tw ∉ O := htwS.2
  -- `tw > 0` (since `0 ∉ S`)
  have h0S : (0:ℝ) ∉ S := fun h => h.2 h0
  have htwpos : 0 < tw := lt_of_le_of_ne htw01.1 (fun h => h0S (h ▸ htwS))
  -- points strictly below `tw` are still in `O`
  have hbelow : ∀ u ∈ Ico (0:ℝ) tw, α u ∈ O := by
    intro u hu
    by_contra hnot
    have huS : u ∈ S := ⟨⟨hu.1, le_trans hu.2.le htw01.2⟩, hnot⟩
    exact absurd (csInf_le hSbdd huS) (not_le.2 hu.2)
  -- `α tw ∈ C` by closure of the pre-exit segment
  have htwC : α tw ∈ C := by
    have hT : IsClosed (Icc (0:ℝ) 1 ∩ α ⁻¹' C) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc hC
    have hsub : Ico (0:ℝ) tw ⊆ Icc (0:ℝ) 1 ∩ α ⁻¹' C := by
      intro u hu
      exact ⟨⟨hu.1, le_trans hu.2.le htw01.2⟩, hOC (hbelow u hu)⟩
    have : tw ∈ Icc (0:ℝ) 1 ∩ α ⁻¹' C := by
      apply hT.closure_subset_iff.mpr hsub
      rw [closure_Ico (ne_of_lt htwpos)]
      exact ⟨htwpos.le, le_refl tw⟩
    exact this.2
  exact ⟨tw, ⟨htwpos, htw01.2⟩, htwC, htwO, hbelow⟩

/-- A vertical segment `{p | p 0 = c ∧ p 1 ∈ T}` (with `T` path-connected) is
path-connected: it is the image of `T` under `y ↦ !₂[c, y]`. -/
theorem isPathConnected_vertSeg (c : ℝ) {T : Set ℝ} (hT : IsPathConnected T) :
    IsPathConnected {p : Plane | p 0 = c ∧ p 1 ∈ T} := by
  have hfcont : Continuous (fun y : ℝ => (!₂[c, y] : Plane)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    refine continuous_pi (fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have himg := hT.image hfcont
  have hEq : (fun y : ℝ => (!₂[c, y] : Plane)) '' T = {p : Plane | p 0 = c ∧ p 1 ∈ T} := by
    ext p
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨by simp, by simpa using hy⟩
    · rintro ⟨h0, h1⟩
      exact ⟨p 1, h1, by ext i; fin_cases i <;> simp [h0]⟩
  rwa [hEq] at himg

/-- A horizontal segment `{p | p 1 = c ∧ p 0 ∈ T}` is path-connected. -/
theorem isPathConnected_horizSeg (c : ℝ) {T : Set ℝ} (hT : IsPathConnected T) :
    IsPathConnected {p : Plane | p 1 = c ∧ p 0 ∈ T} := by
  have hfcont : Continuous (fun x : ℝ => (!₂[x, c] : Plane)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    refine continuous_pi (fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have himg := hT.image hfcont
  have hEq : (fun x : ℝ => (!₂[x, c] : Plane)) '' T = {p : Plane | p 1 = c ∧ p 0 ∈ T} := by
    ext p
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨by simp, by simpa using hy⟩
    · rintro ⟨h0, h1⟩
      exact ⟨p 0, h1, by ext i; fin_cases i <;> simp [h0]⟩
  rwa [hEq] at himg

/-- **Curve meets the rectangle boundary only on the axis (A.2).** Any curve point on
the frontier of the normalized rectangle `[-1,1]×[-2,2]` has `y = 0` (so it is `a` or
`b`).  The "lens" bound `(p 0±1)²+(p 1)² ≤ 4` rules out the top/bottom edges outright
and pins the left/right edges to `y = 0`. -/
theorem curve_boundary_axis
    {r : sphere (0 : Plane) 1 → Plane}
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (hfar : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∀ p ∈ range r, (p 0 = -1 ∨ p 0 = 1 ∨ p 1 = -2 ∨ p 1 = 2) → p 1 = 0 := by
  intro p hp' hbdry
  have hza : dist p (!₂[(-1:ℝ), 0]) ^ 2 ≤ 4 := by
    have := hfar p hp' _ hm; nlinarith [dist_nonneg (x := p) (y := (!₂[(-1:ℝ),0] : Plane))]
  have hzb : dist p (!₂[(1:ℝ), 0]) ^ 2 ≤ 4 := by
    have := hfar p hp' _ hp; nlinarith [dist_nonneg (x := p) (y := (!₂[(1:ℝ),0] : Plane))]
  rw [dist_sq_coord] at hza hzb
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hza hzb
  rcases hbdry with h | h | h | h
  · have h2 : (p 1)^2 = 0 := le_antisymm (by nlinarith [hzb]) (sq_nonneg _)
    exact pow_eq_zero_iff (by norm_num) |>.mp h2
  · have h2 : (p 1)^2 = 0 := le_antisymm (by nlinarith [hza]) (sq_nonneg _)
    exact pow_eq_zero_iff (by norm_num) |>.mp h2
  · exfalso; nlinarith [hza, hzb, sq_nonneg (p 0 + 1), sq_nonneg (p 0 - 1), h, sq_nonneg (p 1 + 2)]
  · exfalso; nlinarith [hza, hzb, sq_nonneg (p 0 + 1), sq_nonneg (p 0 - 1), h, sq_nonneg (p 1 - 2)]

/-- **Lower boundary arc (A.2).** The part of the rectangle frontier with `y < 0` is
path-connected, contains the bottom axis point `!₂[0,-2]`, lies in the rectangle, and
avoids the curve; moreover any frontier point with `y < 0` lies in it. -/
theorem exists_lower_boundary_path
    {r : sphere (0 : Plane) 1 → Plane}
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (hfar : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∃ G : Set Plane,
      IsPathConnected G ∧
      (!₂[(0:ℝ), -2] : Plane) ∈ G ∧
      G ⊆ {p : Plane | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-2:ℝ) 2} ∧
      (∀ p ∈ G, p ∉ range r) ∧
      (∀ p : Plane, p 0 ∈ Icc (-1:ℝ) 1 → p 1 ∈ Icc (-2:ℝ) 2 →
        ¬(p 0 ∈ Ioo (-1:ℝ) 1 ∧ p 1 ∈ Ioo (-2:ℝ) 2) → p 1 < 0 → p ∈ G) := by
  set L : Set Plane := {p : Plane | p 0 = -1 ∧ p 1 ∈ Ico (-2:ℝ) 0} with hLdef
  set Rt : Set Plane := {p : Plane | p 0 = 1 ∧ p 1 ∈ Ico (-2:ℝ) 0} with hRdef
  set Bot : Set Plane := {p : Plane | p 1 = -2 ∧ p 0 ∈ Icc (-1:ℝ) 1} with hBdef
  have hLpc : IsPathConnected L :=
    isPathConnected_vertSeg (-1) ((convex_Ico _ _).isPathConnected (nonempty_Ico.mpr (by norm_num)))
  have hRpc : IsPathConnected Rt :=
    isPathConnected_vertSeg 1 ((convex_Ico _ _).isPathConnected (nonempty_Ico.mpr (by norm_num)))
  have hBpc : IsPathConnected Bot :=
    isPathConnected_horizSeg (-2) ((convex_Icc _ _).isPathConnected (nonempty_Icc.mpr (by norm_num)))
  have memL : (!₂[(-1:ℝ), -2] : Plane) ∈ L := ⟨by simp, by rw [mem_Ico]; exact ⟨by simp, by norm_num⟩⟩
  have memBotL : (!₂[(-1:ℝ), -2] : Plane) ∈ Bot := ⟨by simp, by rw [mem_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
  have memBotR : (!₂[(1:ℝ), -2] : Plane) ∈ Bot := ⟨by simp, by rw [mem_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
  have memR : (!₂[(1:ℝ), -2] : Plane) ∈ Rt := ⟨by simp, by rw [mem_Ico]; exact ⟨by simp, by norm_num⟩⟩
  have hLB : IsPathConnected (L ∪ Bot) := hLpc.union hBpc ⟨_, memL, memBotL⟩
  have hG : IsPathConnected ((L ∪ Bot) ∪ Rt) := hLB.union hRpc ⟨_, Or.inr memBotR, memR⟩
  refine ⟨(L ∪ Bot) ∪ Rt, hG,
    Or.inl (Or.inr ⟨by simp, by rw [mem_Icc]; exact ⟨by norm_num, by norm_num⟩⟩), ?_, ?_, ?_⟩
  · rintro p ((hpp | hpp) | hpp)
    · obtain ⟨h0, h1⟩ := hpp; rw [mem_Ico] at h1
      exact ⟨by rw [mem_Icc, h0]; norm_num, by rw [mem_Icc]; exact ⟨h1.1, by linarith [h1.2]⟩⟩
    · obtain ⟨h1, h0⟩ := hpp
      exact ⟨h0, by rw [mem_Icc, h1]; norm_num⟩
    · obtain ⟨h0, h1⟩ := hpp; rw [mem_Ico] at h1
      exact ⟨by rw [mem_Icc, h0]; norm_num, by rw [mem_Icc]; exact ⟨h1.1, by linarith [h1.2]⟩⟩
  · rintro p ((hpp | hpp) | hpp) hpr
    · have := curve_boundary_axis hm hp hfar p hpr (Or.inl hpp.1); linarith [hpp.2.2]
    · have := curve_boundary_axis hm hp hfar p hpr (Or.inr (Or.inr (Or.inl hpp.1))); linarith [hpp.1]
    · have := curve_boundary_axis hm hp hfar p hpr (Or.inr (Or.inl hpp.1)); linarith [hpp.2.2]
  · intro p hp0 hp1 hnint hpneg
    rcases not_and_or.mp hnint with hn0 | hn1
    · rw [mem_Ioo, not_and_or] at hn0
      rcases hn0 with h | h
      · exact Or.inl (Or.inl ⟨le_antisymm (not_lt.mp h) hp0.1, mem_Ico.mpr ⟨hp1.1, hpneg⟩⟩)
      · exact Or.inr ⟨le_antisymm hp0.2 (not_lt.mp h), mem_Ico.mpr ⟨hp1.1, hpneg⟩⟩
    · rw [mem_Ioo, not_and_or] at hn1
      rcases hn1 with h | h
      · exact Or.inl (Or.inr ⟨le_antisymm (not_lt.mp h) hp1.1, hp0⟩)
      · exfalso; linarith [not_lt.mp h]

/-- **Upper boundary arc (A.2).** The part of the rectangle frontier with `y > 0` is
path-connected, contains the top axis point `!₂[0,2]`, lies in the rectangle, and
avoids the curve; moreover any frontier point with `y > 0` lies in it. -/
theorem exists_upper_boundary_path
    {r : sphere (0 : Plane) 1 → Plane}
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (hfar : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∃ G : Set Plane,
      IsPathConnected G ∧
      (!₂[(0:ℝ), 2] : Plane) ∈ G ∧
      G ⊆ {p : Plane | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-2:ℝ) 2} ∧
      (∀ p ∈ G, p ∉ range r) ∧
      (∀ p : Plane, p 0 ∈ Icc (-1:ℝ) 1 → p 1 ∈ Icc (-2:ℝ) 2 →
        ¬(p 0 ∈ Ioo (-1:ℝ) 1 ∧ p 1 ∈ Ioo (-2:ℝ) 2) → 0 < p 1 → p ∈ G) := by
  set L : Set Plane := {p : Plane | p 0 = -1 ∧ p 1 ∈ Ioc (0:ℝ) 2} with hLdef
  set Rt : Set Plane := {p : Plane | p 0 = 1 ∧ p 1 ∈ Ioc (0:ℝ) 2} with hRdef
  set Top : Set Plane := {p : Plane | p 1 = 2 ∧ p 0 ∈ Icc (-1:ℝ) 1} with hTdef
  have hLpc : IsPathConnected L :=
    isPathConnected_vertSeg (-1) ((convex_Ioc _ _).isPathConnected (nonempty_Ioc.mpr (by norm_num)))
  have hRpc : IsPathConnected Rt :=
    isPathConnected_vertSeg 1 ((convex_Ioc _ _).isPathConnected (nonempty_Ioc.mpr (by norm_num)))
  have hTpc : IsPathConnected Top :=
    isPathConnected_horizSeg 2 ((convex_Icc _ _).isPathConnected (nonempty_Icc.mpr (by norm_num)))
  have memL : (!₂[(-1:ℝ), 2] : Plane) ∈ L := ⟨by simp, by rw [mem_Ioc]; exact ⟨by norm_num, by simp⟩⟩
  have memTopL : (!₂[(-1:ℝ), 2] : Plane) ∈ Top := ⟨by simp, by rw [mem_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
  have memTopR : (!₂[(1:ℝ), 2] : Plane) ∈ Top := ⟨by simp, by rw [mem_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
  have memR : (!₂[(1:ℝ), 2] : Plane) ∈ Rt := ⟨by simp, by rw [mem_Ioc]; exact ⟨by norm_num, by simp⟩⟩
  have hLT : IsPathConnected (L ∪ Top) := hLpc.union hTpc ⟨_, memL, memTopL⟩
  have hG : IsPathConnected ((L ∪ Top) ∪ Rt) := hLT.union hRpc ⟨_, Or.inr memTopR, memR⟩
  refine ⟨(L ∪ Top) ∪ Rt, hG,
    Or.inl (Or.inr ⟨by simp, by rw [mem_Icc]; exact ⟨by norm_num, by norm_num⟩⟩), ?_, ?_, ?_⟩
  · rintro p ((hpp | hpp) | hpp)
    · obtain ⟨h0, h1⟩ := hpp; rw [mem_Ioc] at h1
      exact ⟨by rw [mem_Icc, h0]; norm_num, by rw [mem_Icc]; exact ⟨by linarith [h1.1], h1.2⟩⟩
    · obtain ⟨h1, h0⟩ := hpp
      exact ⟨h0, by rw [mem_Icc, h1]; norm_num⟩
    · obtain ⟨h0, h1⟩ := hpp; rw [mem_Ioc] at h1
      exact ⟨by rw [mem_Icc, h0]; norm_num, by rw [mem_Icc]; exact ⟨by linarith [h1.1], h1.2⟩⟩
  · rintro p ((hpp | hpp) | hpp) hpr
    · have := curve_boundary_axis hm hp hfar p hpr (Or.inl hpp.1); linarith [hpp.2.1]
    · have := curve_boundary_axis hm hp hfar p hpr (Or.inr (Or.inr (Or.inr hpp.1))); linarith [hpp.1]
    · have := curve_boundary_axis hm hp hfar p hpr (Or.inr (Or.inl hpp.1)); linarith [hpp.2.1]
  · intro p hp0 hp1 hnint hppos
    rcases not_and_or.mp hnint with hn0 | hn1
    · rw [mem_Ioo, not_and_or] at hn0
      rcases hn0 with h | h
      · exact Or.inl (Or.inl ⟨le_antisymm (not_lt.mp h) hp0.1, mem_Ioc.mpr ⟨hppos, hp1.2⟩⟩)
      · exact Or.inr ⟨le_antisymm hp0.2 (not_lt.mp h), mem_Ioc.mpr ⟨hppos, hp1.2⟩⟩
    · rw [mem_Ioo, not_and_or] at hn1
      rcases hn1 with h | h
      · exfalso; linarith [not_lt.mp h]
      · exact Or.inl (Or.inr ⟨le_antisymm hp1.2 (not_lt.mp h), hp0⟩)

/-- Points on the vertical axis are neither `!₂[-1,0]` nor `!₂[1,0]`. -/
private lemma off_axis_endpoints {x : Plane} (hx : x 0 = 0) :
    x ∉ ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h | h) <;>
    (have hc := congrArg (fun w : Plane => w 0) h; simp only [hx] at hc; norm_num at hc)

/-- `tw * u ∈ [0, tw]` for a unit-interval scalar `u`. -/
private lemma mul_unit_mem_Icc {tw u : ℝ} (htw : 0 ≤ tw) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    tw * u ∈ Icc (0:ℝ) tw := by
  rw [mem_Icc]
  refine ⟨mul_nonneg htw h0, ?_⟩
  calc tw * u ≤ tw * 1 := mul_le_mul_of_nonneg_left h1 htw
    _ = tw := mul_one tw

/-- The vertical segment from `x` up to `y` on the axis, parametrized over `[-1,1]`. -/
private lemma axis_segment {x y : Plane} (hx0 : x 0 = 0) (hy0 : y 0 = 0) (hxy : x 1 ≤ y 1) :
    ∃ g : ℝ → Plane, ContinuousOn g (Icc (-1:ℝ) 1) ∧ g (-1) = x ∧ g 1 = y ∧
      (∀ t, g t 0 = 0) ∧ ∀ t ∈ Icc (-1:ℝ) 1, g t 1 ∈ Icc (x 1) (y 1) := by
  refine ⟨fun t => x + ((t + 1) / 2) • (y - x),
    (by fun_prop : Continuous fun t : ℝ => x + ((t + 1) / 2) • (y - x)).continuousOn,
    by show x + (((-1:ℝ) + 1) / 2) • (y - x) = x; module,
    by show x + (((1:ℝ) + 1) / 2) • (y - x) = y; module,
    fun t => by simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hx0, hy0], ?_⟩
  intro t ht; rw [mem_Icc] at ht ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have h0 : (0:ℝ) ≤ (t + 1) / 2 := by linarith [ht.1]
  have h1 : (t + 1) / 2 ≤ 1 := by linarith [ht.2]
  have hd : (0:ℝ) ≤ y 1 - x 1 := by linarith
  constructor
  · linarith [mul_nonneg h0 hd]
  · linarith [mul_le_mul_of_nonneg_right h1 hd]

/-- The closed rectangle `[-1,1] × [-2,2]` is bounded. -/
private lemma isBounded_rectE :
    IsBounded {w : Plane | w 0 ∈ Icc (-1:ℝ) 1 ∧ w 1 ∈ Icc (-2:ℝ) 2} := by
  apply (Metric.isBounded_closedBall (x := (0:Plane)) (r := 3)).subset
  intro z hz
  rw [Metric.mem_closedBall]
  have hz1 := hz.1; have hz2 := hz.2; rw [mem_Icc] at hz1 hz2
  have hsq : dist z (0:Plane) ^ 2 ≤ 9 := by
    rw [dist_sq_coord, show (0:Plane) 0 = 0 from by simp, show (0:Plane) 1 = 0 from by simp]
    nlinarith [hz1.1, hz1.2, hz2.1, hz2.2]
  nlinarith [dist_nonneg (x := z) (y := (0:Plane)), hsq]

/-- The open rectangle `(-1,1) × (-2,2)` is open. -/
private lemma isOpen_rectO :
    IsOpen {w : Plane | w 0 ∈ Ioo (-1:ℝ) 1 ∧ w 1 ∈ Ioo (-2:ℝ) 2} := by
  have hEq : {w : Plane | w 0 ∈ Ioo (-1:ℝ) 1 ∧ w 1 ∈ Ioo (-2:ℝ) 2}
      = (fun w : Plane => w 0) ⁻¹' Ioo (-1:ℝ) 1 ∩ (fun w : Plane => w 1) ⁻¹' Ioo (-2:ℝ) 2 := by
    ext w; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  rw [hEq]
  exact (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))

/-- The closed rectangle `[-1,1] × [-2,2]` is closed. -/
private lemma isClosed_rectE :
    IsClosed {w : Plane | w 0 ∈ Icc (-1:ℝ) 1 ∧ w 1 ∈ Icc (-2:ℝ) 2} := by
  have hEq : {w : Plane | w 0 ∈ Icc (-1:ℝ) 1 ∧ w 1 ∈ Icc (-2:ℝ) 2}
      = (fun w : Plane => w 0) ⁻¹' Icc (-1:ℝ) 1 ∩ (fun w : Plane => w 1) ⁻¹' Icc (-2:ℝ) 2 := by
    ext w; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  rw [hEq]
  exact (isClosed_Icc.preimage (by fun_prop)).inter (isClosed_Icc.preimage (by fun_prop))

/-- A point of the frontier `E ∖ O` on the horizontal axis is one of the endpoints
`!₂[±1, 0]`, hence on the curve. -/
private lemma axis_zero_mem_range {r : sphere (0 : Plane) 1 → Plane}
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    {x : Plane} (hxIcc : x 0 ∈ Icc (-1:ℝ) 1)
    (hxO : ¬(x 0 ∈ Ioo (-1:ℝ) 1 ∧ x 1 ∈ Ioo (-2:ℝ) 2))
    (hx1 : x 1 = 0) : x ∈ range r := by
  have hnotIoo0 : x 0 ∉ Ioo (-1:ℝ) 1 := fun hIoo =>
    hxO ⟨hIoo, by rw [hx1, mem_Ioo]; constructor <;> norm_num⟩
  rw [mem_Ioo, not_and_or] at hnotIoo0
  rcases hnotIoo0 with h | h
  · have hx : x 0 = -1 := le_antisymm (not_lt.mp h) hxIcc.1
    rw [show x = !₂[(-1:ℝ), 0] from by ext i; fin_cases i <;> simp [hx, hx1]]; exact hm
  · have hx : x 0 = 1 := le_antisymm hxIcc.2 (not_lt.mp h)
    rw [show x = !₂[(1:ℝ), 0] from by ext i; fin_cases i <;> simp [hx, hx1]]; exact hp

/-- **Step A, low exit case.** If the escaping path first meets the frontier at a point
below the axis, the concatenation `s → w → z₀ → m → l → n` (lower boundary region,
escaping path reversed, axis, north arc, axis) misses `J_s`, contradicting
`vertical_meets_arc`. -/
private lemma step_A_case_low (hbr : BrouwerFPT)
    {r : sphere (0 : Plane) 1 → Plane}
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (hfar : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2)
    {J_n J_s : Set Plane} (hJnr : J_n ⊆ range r) (hJsr : J_s ⊆ range r)
    (hInter : J_n ∩ J_s = ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane))
    (hpcJn : IsPathConnected (J_n \ ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane)))
    (hJoinJs : JoinedIn J_s (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]))
    {l m p z₀ : Plane}
    (hlJn : l ∈ J_n) (hl0 : l 0 = 0) (hlmax : ∀ w ∈ range r, w 0 = 0 → w 1 ≤ l 1)
    (hmJn : m ∈ J_n) (hm0 : m 0 = 0)
    (hpJs : p ∈ J_s) (hpmax : ∀ w ∈ J_s, w 0 = 0 → w 1 ≤ m 1 → w 1 ≤ p 1)
    (hz₀0 : z₀ 0 = 0) (hpz₀_lt : p 1 < z₀ 1) (hz₀m_lt : z₀ 1 < m 1)
    {α : ℝ → Plane} {tw : ℝ}
    (hαcont : Continuous α) (hα0 : α 0 = z₀) (htw0 : 0 ≤ tw)
    (hαE : ∀ u ∈ Icc (0:ℝ) tw, α u 0 ∈ Icc (-1:ℝ) 1 ∧ α u 1 ∈ Icc (-2:ℝ) 2)
    (hαnr : ∀ u : ℝ, α u ∉ range r)
    (hwC0 : α tw 0 ∈ Icc (-1:ℝ) 1) (hwC1 : α tw 1 ∈ Icc (-2:ℝ) 2)
    (hwO : ¬(α tw 0 ∈ Ioo (-1:ℝ) 1 ∧ α tw 1 ∈ Ioo (-2:ℝ) 2))
    (hwneg : α tw 1 < 0) : False := by
  have hErect := normalized_subset_rectangle hm hp hfar
  have hmab := off_axis_endpoints hm0
  have hlab := off_axis_endpoints hl0
  have hlE1 : l 1 ∈ Icc (-2:ℝ) 2 := (hErect (hJnr hlJn)).2
  have hmE1 : m 1 ∈ Icc (-2:ℝ) 2 := (hErect (hJnr hmJn)).2
  have hpE1 : p 1 ∈ Icc (-2:ℝ) 2 := (hErect (hJsr hpJs)).2
  have hz₀1lb : (-2:ℝ) ≤ z₀ 1 := le_of_lt (lt_of_le_of_lt hpE1.1 hpz₀_lt)
  have hs1 : (!₂[(0:ℝ), -2] : Plane) 1 = -2 := by simp
  have hn1 : (!₂[(0:ℝ), 2] : Plane) 1 = 2 := by simp
  obtain ⟨Glo, hGloPC, hsGlo, hGloSub, hGloAvoid, hGloFrom⟩ :=
    exists_lower_boundary_path hm hp hfar
  have hwGlo : α tw ∈ Glo := hGloFrom (α tw) hwC0 hwC1 hwO hwneg
  -- piece 1 : `s → w` inside `Glo`
  obtain ⟨g1, hg1cont, hg1a, hg1b, hg1mem⟩ :=
    arc_path (hGloPC.joinedIn (!₂[(0:ℝ), -2]) hsGlo (α tw) hwGlo)
  -- piece 2 : `w → z₀` along the escaping path
  set g2 : ℝ → Plane := fun t => α (tw * (1 - t) / 2) with hg2def
  have hg2cont : ContinuousOn g2 (Icc (-1:ℝ) 1) :=
    (hαcont.comp (by fun_prop : Continuous fun t : ℝ => tw * (1 - t) / 2)).continuousOn
  have hg2a : g2 (-1) = α tw := by show α (tw * (1 - (-1)) / 2) = α tw; congr 1; ring
  have hg2b : g2 1 = z₀ := by
    show α (tw * (1 - 1) / 2) = z₀; rw [show tw * (1 - 1) / 2 = (0:ℝ) from by ring, hα0]
  have hg2arg : ∀ t ∈ Icc (-1:ℝ) 1, tw * (1 - t) / 2 ∈ Icc (0:ℝ) tw := by
    intro t ht; rw [mem_Icc] at ht
    rw [mul_div_assoc]
    exact mul_unit_mem_Icc htw0 (by linarith [ht.2]) (by linarith [ht.1])
  -- piece 3 : `z₀ → m` along the axis
  obtain ⟨g3, hg3cont, hg3a, hg3b, hg3x, hg3y⟩ := axis_segment hz₀0 hm0 hz₀m_lt.le
  have hg3missJs : ∀ t ∈ Icc (-1:ℝ) 1, g3 t ∉ J_s := by
    intro t ht hJs
    have hy := hg3y t ht; rw [mem_Icc] at hy
    have := hpmax (g3 t) hJs (hg3x t) hy.2
    linarith [hy.1, hpz₀_lt]
  -- piece 4 : `m → l` inside `J_n \ {a,b}`
  obtain ⟨g4, hg4cont, hg4a, hg4b, hg4mem⟩ :=
    arc_path (hpcJn.joinedIn m ⟨hmJn, hmab⟩ l ⟨hlJn, hlab⟩)
  have hg4missJs : ∀ t ∈ Icc (-1:ℝ) 1, g4 t ∉ J_s := by
    intro t ht hJs
    have hg4 := hg4mem t ht
    have hmem : g4 t ∈ J_n ∩ J_s := ⟨hg4.1, hJs⟩
    rw [hInter] at hmem; exact hg4.2 hmem
  -- piece 5 : `l → n` along the axis
  obtain ⟨g5, hg5cont, hg5a, hg5b, hg5x, hg5y⟩ :=
    axis_segment hl0 (show (!₂[(0:ℝ), 2] : Plane) 0 = 0 from by simp) (by rw [hn1]; exact hlE1.2)
  have hg5missJs : ∀ t ∈ Icc (-1:ℝ) 1, g5 t ∉ J_s := by
    intro t ht hJs
    have hy := hg5y t ht; rw [mem_Icc] at hy
    have hle := hlmax (g5 t) (hJsr hJs) (hg5x t)
    have heq : g5 t 1 = l 1 := le_antisymm hle hy.1
    have hgl : g5 t = l := by ext i; fin_cases i <;> simp [hg5x t, hl0, heq]
    rw [hgl] at hJs
    have hmem : l ∈ J_n ∩ J_s := ⟨hlJn, hJs⟩
    rw [hInter] at hmem; exact hlab hmem
  -- concatenate `s → w → z₀ → m → l → n`
  obtain ⟨V, hVcont, hVa, hVb, hVmem⟩ :=
    concatPath5 hg1cont hg2cont hg3cont hg4cont hg5cont
      (by rw [hg1b, hg2a]) (by rw [hg2b, hg3a]) (by rw [hg3b, hg4a]) (by rw [hg4b, hg5a])
  have hVm1 : V (-1) 1 = -2 := by rw [hVa, hg1a]; exact hs1
  have hVn1 : V 1 1 = 2 := by rw [hVb, hg5b]; exact hn1
  have hVE : ∀ t ∈ Icc (-1:ℝ) 1, V t 0 ∈ Icc (-1:ℝ) 1 ∧ V t 1 ∈ Icc (-2:ℝ) 2 := by
    intro t ht
    rcases hVmem t ht with ((((h | h) | h) | h) | h)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact hGloSub (hg1mem u hu)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact hαE _ (hg2arg u hu)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
      have hy := hg3y u hu; rw [mem_Icc] at hy
      exact ⟨by rw [hg3x u, mem_Icc]; constructor <;> norm_num,
        mem_Icc.2 ⟨le_trans hz₀1lb hy.1, le_trans hy.2 hmE1.2⟩⟩
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact hErect (hJnr (hg4mem u hu).1)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
      have hy := hg5y u hu; rw [mem_Icc] at hy
      exact ⟨by rw [hg5x u, mem_Icc]; constructor <;> norm_num,
        mem_Icc.2 ⟨le_trans hlE1.1 hy.1, hy.2⟩⟩
  have hVmiss : ∀ t ∈ Icc (-1:ℝ) 1, V t ∉ J_s := by
    intro t ht hJs
    rcases hVmem t ht with ((((h | h) | h) | h) | h)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJs
      exact hGloAvoid (g1 u) (hg1mem u hu) (hJsr hJs)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJs
      exact hαnr (tw * (1 - u) / 2) (hJsr hJs)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJs; exact hg3missJs u hu hJs
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJs; exact hg4missJs u hu hJs
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJs; exact hg5missJs u hu hJs
  have hJsrect : J_s ⊆ {w : Plane | w 0 ∈ Icc (-1:ℝ) 1 ∧ w 1 ∈ Icc (-2:ℝ) 2} :=
    fun w hw => hErect (hJsr hw)
  obtain ⟨t, ht, htJs⟩ := vertical_meets_arc hbr hJsrect hJoinJs hVcont hVE hVm1 hVn1
  exact hVmiss t ht htJs

/-- **Step A, high exit case.** Mirror of `step_A_case_low`: if the escaping path first
meets the frontier above the axis, the concatenation `s → q → p → z₀ → w → n` misses
`J_n`, contradicting `vertical_meets_arc`. -/
private lemma step_A_case_high (hbr : BrouwerFPT)
    {r : sphere (0 : Plane) 1 → Plane}
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (hfar : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2)
    {J_n J_s : Set Plane} (hJnr : J_n ⊆ range r) (hJsr : J_s ⊆ range r)
    (hInter : J_n ∩ J_s = ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane))
    (hpcJs : IsPathConnected (J_s \ ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane)))
    (hJoinJn : JoinedIn J_n (!₂[(-1:ℝ), 0]) (!₂[(1:ℝ), 0]))
    {m p q z₀ : Plane}
    (hmJn : m ∈ J_n) (_hm0 : m 0 = 0) (hmmin : ∀ w ∈ J_n, w 0 = 0 → m 1 ≤ w 1)
    (hpJs : p ∈ J_s) (hp0 : p 0 = 0)
    (hqJs : q ∈ J_s) (hq0 : q 0 = 0) (hqm : q 1 < m 1)
    (hz₀0 : z₀ 0 = 0) (hpz₀_lt : p 1 < z₀ 1) (hz₀m_lt : z₀ 1 < m 1)
    {α : ℝ → Plane} {tw : ℝ}
    (hαcont : Continuous α) (hα0 : α 0 = z₀) (htw0 : 0 ≤ tw)
    (hαE : ∀ u ∈ Icc (0:ℝ) tw, α u 0 ∈ Icc (-1:ℝ) 1 ∧ α u 1 ∈ Icc (-2:ℝ) 2)
    (hαnr : ∀ u : ℝ, α u ∉ range r)
    (hwC0 : α tw 0 ∈ Icc (-1:ℝ) 1) (hwC1 : α tw 1 ∈ Icc (-2:ℝ) 2)
    (hwO : ¬(α tw 0 ∈ Ioo (-1:ℝ) 1 ∧ α tw 1 ∈ Ioo (-2:ℝ) 2))
    (hwpos : 0 < α tw 1) : False := by
  have hErect := normalized_subset_rectangle hm hp hfar
  have hqab := off_axis_endpoints hq0
  have hpab := off_axis_endpoints hp0
  have hqE1 : q 1 ∈ Icc (-2:ℝ) 2 := (hErect (hJsr hqJs)).2
  have hpE1 : p 1 ∈ Icc (-2:ℝ) 2 := (hErect (hJsr hpJs)).2
  have hmE1 : m 1 ∈ Icc (-2:ℝ) 2 := (hErect (hJnr hmJn)).2
  have hz₀1ub : z₀ 1 ≤ 2 := le_of_lt (lt_of_lt_of_le hz₀m_lt hmE1.2)
  have hs1 : (!₂[(0:ℝ), -2] : Plane) 1 = -2 := by simp
  have hn1 : (!₂[(0:ℝ), 2] : Plane) 1 = 2 := by simp
  obtain ⟨Gup, hGupPC, hnGup, hGupSub, hGupAvoid, hGupFrom⟩ :=
    exists_upper_boundary_path hm hp hfar
  have hwGup : α tw ∈ Gup := hGupFrom (α tw) hwC0 hwC1 hwO hwpos
  -- piece 1 : `s → q` along the axis
  obtain ⟨g1, hg1cont, hg1a, hg1b, hg1x, hg1y⟩ :=
    axis_segment (show (!₂[(0:ℝ), -2] : Plane) 0 = 0 from by simp) hq0 (by rw [hs1]; exact hqE1.1)
  have hg1missJn : ∀ t ∈ Icc (-1:ℝ) 1, g1 t ∉ J_n := by
    intro t ht hJn
    have hy := hg1y t ht; rw [mem_Icc] at hy
    have := hmmin (g1 t) hJn (hg1x t)
    linarith [hy.2, hqm]
  -- piece 2 : `q → p` inside `J_s \ {a,b}`
  obtain ⟨g2, hg2cont, hg2a, hg2b, hg2mem⟩ :=
    arc_path (hpcJs.joinedIn q ⟨hqJs, hqab⟩ p ⟨hpJs, hpab⟩)
  have hg2missJn : ∀ t ∈ Icc (-1:ℝ) 1, g2 t ∉ J_n := by
    intro t ht hJn
    have hg2' := hg2mem t ht
    have hmem : g2 t ∈ J_n ∩ J_s := ⟨hJn, hg2'.1⟩
    rw [hInter] at hmem; exact hg2'.2 hmem
  -- piece 3 : `p → z₀` along the axis
  obtain ⟨g3, hg3cont, hg3a, hg3b, hg3x, hg3y⟩ := axis_segment hp0 hz₀0 hpz₀_lt.le
  have hg3missJn : ∀ t ∈ Icc (-1:ℝ) 1, g3 t ∉ J_n := by
    intro t ht hJn
    have hy := hg3y t ht; rw [mem_Icc] at hy
    have := hmmin (g3 t) hJn (hg3x t)
    linarith [hy.2, hz₀m_lt]
  -- piece 4 : `z₀ → w` along the escaping path
  set g4 : ℝ → Plane := fun t => α (tw * (t + 1) / 2) with hg4def
  have hg4cont : ContinuousOn g4 (Icc (-1:ℝ) 1) :=
    (hαcont.comp (by fun_prop : Continuous fun t : ℝ => tw * (t + 1) / 2)).continuousOn
  have hg4a : g4 (-1) = z₀ := by
    show α (tw * ((-1) + 1) / 2) = z₀; rw [show tw * ((-1) + 1) / 2 = (0:ℝ) from by ring, hα0]
  have hg4b : g4 1 = α tw := by show α (tw * (1 + 1) / 2) = α tw; congr 1; ring
  have hg4arg : ∀ t ∈ Icc (-1:ℝ) 1, tw * (t + 1) / 2 ∈ Icc (0:ℝ) tw := by
    intro t ht; rw [mem_Icc] at ht
    rw [mul_div_assoc]
    exact mul_unit_mem_Icc htw0 (by linarith [ht.1]) (by linarith [ht.2])
  -- piece 5 : `w → n` inside `Gup`
  obtain ⟨g5, hg5cont, hg5a, hg5b, hg5mem⟩ :=
    arc_path (hGupPC.joinedIn (α tw) hwGup (!₂[(0:ℝ), 2]) hnGup)
  have hg5missJn : ∀ t ∈ Icc (-1:ℝ) 1, g5 t ∉ J_n := by
    intro t ht hJn; exact hGupAvoid (g5 t) (hg5mem t ht) (hJnr hJn)
  -- concatenate `s → q → p → z₀ → w → n`
  obtain ⟨V, hVcont, hVa, hVb, hVmem⟩ :=
    concatPath5 hg1cont hg2cont hg3cont hg4cont hg5cont
      (by rw [hg1b, hg2a]) (by rw [hg2b, hg3a]) (by rw [hg3b, hg4a]) (by rw [hg4b, hg5a])
  have hVm1 : V (-1) 1 = -2 := by rw [hVa, hg1a]; exact hs1
  have hVn1 : V 1 1 = 2 := by rw [hVb, hg5b]; exact hn1
  have hVE : ∀ t ∈ Icc (-1:ℝ) 1, V t 0 ∈ Icc (-1:ℝ) 1 ∧ V t 1 ∈ Icc (-2:ℝ) 2 := by
    intro t ht
    rcases hVmem t ht with ((((h | h) | h) | h) | h)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
      have hy := hg1y u hu; rw [mem_Icc] at hy
      exact ⟨by rw [hg1x u, mem_Icc]; constructor <;> norm_num,
        mem_Icc.2 ⟨hy.1, le_trans hy.2 hqE1.2⟩⟩
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact hErect (hJsr (hg2mem u hu).1)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
      have hy := hg3y u hu; rw [mem_Icc] at hy
      exact ⟨by rw [hg3x u, mem_Icc]; constructor <;> norm_num,
        mem_Icc.2 ⟨le_trans hpE1.1 hy.1, le_trans hy.2 hz₀1ub⟩⟩
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact hαE _ (hg4arg u hu)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact hGupSub (hg5mem u hu)
  have hVmiss : ∀ t ∈ Icc (-1:ℝ) 1, V t ∉ J_n := by
    intro t ht hJn
    rcases hVmem t ht with ((((h | h) | h) | h) | h)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJn; exact hg1missJn u hu hJn
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJn; exact hg2missJn u hu hJn
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJn; exact hg3missJn u hu hJn
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJn
      exact hαnr (tw * (u + 1) / 2) (hJnr hJn)
    · obtain ⟨u, hu, hue⟩ := h; rw [← hue] at hJn; exact hg5missJn u hu hJn
  have hJnrect : J_n ⊆ {w : Plane | w 0 ∈ Icc (-1:ℝ) 1 ∧ w 1 ∈ Icc (-2:ℝ) 2} :=
    fun w hw => hErect (hJnr hw)
  obtain ⟨t, ht, htJn⟩ := vertical_meets_arc hbr hJnrect hJoinJn hVcont hVE hVm1 hVn1
  exact hVmiss t ht htJn

/-- **Maehara Step A (normalized).** The geometric core in normalized coordinates:
the farthest pair sits at `!₂[-1,0]`, `!₂[1,0]` (so the diameter is `2`). -/
theorem step_A_normalized (hbr : BrouwerFPT)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Continuous r) (hinj : Injective r)
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (hfar : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∃ x ∈ (range r)ᶜ, IsBounded (connectedComponentIn (range r)ᶜ x) := by
  classical
  obtain ⟨J_n, J_s, l, m, p, q, z₀, hUnion, hInter, hpcJn,
    ⟨hlJn, hl0, hlmax⟩, ⟨hmJn, hm0, hmmin⟩, ⟨hpJs, hp0, hpm, hpmax⟩,
    ⟨hqJs, hq0, hqmin⟩, hz₀def, hml, hqp, hpz₀, hz₀m,
    hpcJs, hJoinJn, hJoinJs⟩ := exists_construction_points hbr hcont hinj hm hp hfar
  -- basic containments, coordinates, and rectangle bounds
  have hJnr : J_n ⊆ range r := hUnion ▸ subset_union_left
  have hJsr : J_s ⊆ range r := hUnion ▸ subset_union_right
  have hErect := normalized_subset_rectangle hm hp hfar
  have hz₀0 : z₀ 0 = 0 := by rw [hz₀def]; simp
  have hz₀1e : z₀ 1 = (m 1 + p 1) / 2 := by rw [hz₀def]; simp
  have hmE1 : m 1 ∈ Icc (-2:ℝ) 2 := (hErect (hJnr hmJn)).2
  have hpE1 : p 1 ∈ Icc (-2:ℝ) 2 := (hErect (hJsr hpJs)).2
  -- `p 1 < m 1` (else `p = m` would lie in `J_n ∩ J_s = {a,b}` off the axis)
  have hpm_lt : p 1 < m 1 := by
    rcases lt_or_eq_of_le hpm with h | h
    · exact h
    · exfalso
      have hpm_eq : p = m := by ext i; fin_cases i <;> simp [hp0, hm0, h]
      have hmem : m ∈ J_n ∩ J_s := ⟨hmJn, hpm_eq ▸ hpJs⟩
      rw [hInter] at hmem
      rcases hmem with h' | h' <;>
        (have hc := congrArg (fun x : Plane => x 0) h'; simp only [hm0] at hc; norm_num at hc)
  have hqm : q 1 < m 1 := lt_of_le_of_lt hqp hpm_lt
  have hpz₀_lt : p 1 < z₀ 1 := by rw [hz₀1e]; linarith
  have hz₀m_lt : z₀ 1 < m 1 := by rw [hz₀1e]; linarith
  -- **A.0** : `z₀ ∉ range r`
  have hz₀c : z₀ ∈ (range r)ᶜ := by
    intro hz₀r
    rw [← hUnion] at hz₀r
    rcases hz₀r with hJn | hJs
    · exact absurd (hmmin z₀ hJn hz₀0) (not_le.2 hz₀m_lt)
    · exact absurd (hpmax z₀ hJs hz₀0 hz₀m_lt.le) (not_le.2 hpz₀_lt)
  refine ⟨z₀, hz₀c, ?_⟩
  -- the rectangle `E`, its open interior `O`
  set E : Set Plane := {p : Plane | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-2:ℝ) 2} with hEdef
  set O : Set Plane := {p : Plane | p 0 ∈ Ioo (-1:ℝ) 1 ∧ p 1 ∈ Ioo (-2:ℝ) 2} with hOdef
  have hEbdd : IsBounded E := by rw [hEdef]; exact isBounded_rectE
  have hOopen : IsOpen O := by rw [hOdef]; exact isOpen_rectO
  have hEclosed : IsClosed E := by rw [hEdef]; exact isClosed_rectE
  have hOE : O ⊆ E := fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
  have hz₀O : z₀ ∈ O := by
    refine ⟨?_, ?_⟩
    · rw [mem_Ioo, hz₀0]; constructor <;> norm_num
    · rw [mem_Ioo, hz₀1e]; exact ⟨by linarith [hpE1.1, hpm_lt], by linarith [hmE1.2, hpm_lt]⟩
  -- assume the component is unbounded and derive a contradiction
  by_contra hUunb
  set U : Set Plane := connectedComponentIn (range r)ᶜ z₀ with hUeq
  have hUsub : U ⊆ (range r)ᶜ := connectedComponentIn_subset _ _
  have hz₀U : z₀ ∈ U := mem_connectedComponentIn hz₀c
  have hUpc : IsPathConnected U := isPathConnected_component r hcont hz₀c
  have hUnotsub : ¬ U ⊆ E := fun h => hUunb (hEbdd.subset h)
  obtain ⟨y, hyU, hyE⟩ := Set.not_subset.mp hUnotsub
  -- reparametrized escaping path `α : ℝ → Plane`
  have hJoinU : JoinedIn U z₀ y := hUpc.joinedIn z₀ hz₀U y hyU
  set α : ℝ → Plane := fun t => hJoinU.somePath (Set.projIcc (0:ℝ) 1 (by norm_num) t) with hαdef
  have hαcont : Continuous α := hJoinU.somePath.continuous.comp continuous_projIcc
  have hα0 : α 0 = z₀ := by
    show hJoinU.somePath _ = z₀
    rw [show Set.projIcc (0:ℝ) 1 (by norm_num) 0 = 0 from Subtype.ext (by rw [Set.coe_projIcc]; norm_num)]
    exact hJoinU.somePath.source
  have hα1 : α 1 = y := by
    show hJoinU.somePath _ = y
    rw [show Set.projIcc (0:ℝ) 1 (by norm_num) 1 = 1 from Subtype.ext (by rw [Set.coe_projIcc]; norm_num)]
    exact hJoinU.somePath.target
  have hαU : ∀ t : ℝ, α t ∈ U := fun t => hJoinU.somePath_mem _
  -- first exit through the frontier `E \ O`
  obtain ⟨tw, htw, hwC, hwO, hbelow⟩ :=
    exists_first_exit hOopen hEclosed hOE hαcont.continuousOn (by rw [hα0]; exact hz₀O)
      (by rw [hα1]; exact hyE)
  have hαE : ∀ u ∈ Icc (0:ℝ) tw, α u ∈ E := by
    intro u hu
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]; exact hwC
    · exact hOE (hbelow u ⟨hu.1, h⟩)
  have hwnr : α tw ∉ range r := hUsub (hαU tw)
  -- `α tw` is off the axis
  have hw1ne : α tw 1 ≠ 0 := fun hzero =>
    hwnr (axis_zero_mem_range hm hp hwC.1 hwO hzero)
  rcases lt_or_gt_of_ne hw1ne with hwneg | hwpos
  · exact step_A_case_low hbr hm hp hfar hJnr hJsr hInter hpcJn hJoinJs
      hlJn hl0 hlmax hmJn hm0 hpJs hpmax hz₀0 hpz₀_lt hz₀m_lt
      hαcont hα0 htw.1.le (fun u hu => hαE u hu) (fun u => hUsub (hαU u))
      hwC.1 hwC.2 hwO hwneg
  · exact step_A_case_high hbr hm hp hfar hJnr hJsr hInter hpcJs hJoinJn
      hmJn hm0 hmmin hpJs hp0 hqJs hq0 hqm hz₀0 hpz₀_lt hz₀m_lt
      hαcont hα0 htw.1.le (fun u hu => hαE u hu) (fun u => hUsub (hαU u))
      hwC.1 hwC.2 hwO hwpos

/-- **Maehara Step A (geometric core).** The complement `ℝ²∖J` of a Jordan curve
has at least one *bounded* connected component.  Reduced to the normalized version
`step_A_normalized` via the farthest-pair similarity `T`. -/
theorem step_A_exists_bounded (hbr : BrouwerFPT)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Continuous r) (hinj : Injective r) :
    ∃ x ∈ (range r)ᶜ, IsBounded (connectedComponentIn (range r)ᶜ x) := by
  obtain ⟨a, ha, b, hb, hfar, hab⟩ := exists_farthest_pair hcont hinj
  obtain ⟨T, hscale, hTa, hTb⟩ := exists_similarity hab
  have hdpos : 0 < dist a b := dist_pos.mpr hab
  have hcpos : (0:ℝ) < 2 / dist a b := by positivity
  -- the transported curve `r' = T ∘ r`
  set r' : sphere (0 : Plane) 1 → Plane := fun p => T (r p) with hr'
  have hr'cont : Continuous r' := T.continuous.comp hcont
  have hr'inj : Injective r' := T.injective.comp hinj
  have hrange : range r' = T '' range r := by
    rw [hr', show (fun p => T (r p)) = (T : Plane → Plane) ∘ r from rfl, Set.range_comp]
  -- normalized hypotheses for `r'`
  have hm' : (!₂[(-1:ℝ), 0] : Plane) ∈ range r' := by
    rw [hrange, ← hTa]; exact mem_image_of_mem _ ha
  have hp' : (!₂[(1:ℝ), 0] : Plane) ∈ range r' := by
    rw [hrange, ← hTb]; exact mem_image_of_mem _ hb
  have hfar' : ∀ z ∈ range r', ∀ w ∈ range r', dist z w ≤ 2 := by
    rw [hrange]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [hscale]
    calc 2 / dist a b * dist z w
        ≤ 2 / dist a b * dist a b := by
          exact mul_le_mul_of_nonneg_left (hfar z hz w hw) hcpos.le
      _ = 2 := by field_simp
  obtain ⟨x, hx, hxb⟩ := step_A_normalized hbr hr'cont hr'inj hm' hp' hfar'
  -- transport the bounded component back by `T⁻¹`
  rw [hrange] at hx hxb
  -- `x ∈ (T '' range r)ᶜ = T '' (range r)ᶜ`
  have himg : (T '' range r)ᶜ = T '' (range r)ᶜ :=
    (Set.image_compl_eq (f := (T : Plane → Plane)) T.bijective).symm
  rw [himg] at hx hxb
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  refine ⟨x₀, hx₀, ?_⟩
  -- component of `x = T x₀` corresponds to component of `x₀` under `T`
  have hcc : connectedComponentIn ((T : Plane → Plane) '' (range r)ᶜ) (T x₀)
      = T '' connectedComponentIn (range r)ᶜ x₀ :=
    (T.image_connectedComponentIn hx₀).symm
  rw [hcc] at hxb
  exact (isBounded_image_scaling hcpos hscale _).mp hxb

/-- The Euclidean norm of an axis point `!₂[0,y]` equals `|y|`. -/
private lemma norm_axis_pt (y : ℝ) : ‖(!₂[(0:ℝ), y] : Plane)‖ = |y| := by
  have e0 : (!₂[(0:ℝ), y] : Plane) 0 = 0 := by simp
  have e1 : (!₂[(0:ℝ), y] : Plane) 1 = y := by simp
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, e0, e1]
  simp [Real.sqrt_sq_eq_abs]

/-- The upward axis ray `{p | p 0 = 0 ∧ c < p 1}` is unbounded. -/
private lemma axis_ray_up_unbounded (c : ℝ) :
    ¬ IsBounded {p : Plane | p 0 = 0 ∧ p 1 ∈ Ioi c} := by
  intro hb
  obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : Plane)
  have hy1 : (!₂[(0:ℝ), |c| + |M| + 1] : Plane) 1 = |c| + |M| + 1 := by simp
  have hmem : (!₂[(0:ℝ), |c| + |M| + 1] : Plane) ∈ {p : Plane | p 0 = 0 ∧ p 1 ∈ Ioi c} := by
    refine ⟨by simp, ?_⟩
    rw [mem_Ioi, hy1]; linarith [le_abs_self c, abs_nonneg M]
  have hin := hM hmem
  rw [mem_closedBall_zero_iff, norm_axis_pt, abs_of_nonneg (by positivity : (0:ℝ) ≤ |c| + |M| + 1)] at hin
  linarith [le_abs_self M, abs_nonneg c]

/-- The downward axis ray `{p | p 0 = 0 ∧ p 1 < c}` is unbounded. -/
private lemma axis_ray_down_unbounded (c : ℝ) :
    ¬ IsBounded {p : Plane | p 0 = 0 ∧ p 1 ∈ Iio c} := by
  intro hb
  obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : Plane)
  have hy1 : (!₂[(0:ℝ), -(|c| + |M| + 1)] : Plane) 1 = -(|c| + |M| + 1) := by simp
  have hmem : (!₂[(0:ℝ), -(|c| + |M| + 1)] : Plane) ∈ {p : Plane | p 0 = 0 ∧ p 1 ∈ Iio c} := by
    refine ⟨by simp, ?_⟩
    rw [mem_Iio, hy1]; linarith [neg_abs_le c, abs_nonneg M]
  have hin := hM hmem
  rw [mem_closedBall_zero_iff, norm_axis_pt, abs_neg,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ |c| + |M| + 1)] at hin
  linarith [le_abs_self M, abs_nonneg c]

/-- The complement of the normalized rectangle `[-1,1]×[-2,2]` is preconnected
(it is the union of four half-planes chained around the rectangle). -/
private lemma isPreconnected_rect_compl :
    IsPreconnected {v : Plane | ¬(v 0 ∈ Icc (-1:ℝ) 1 ∧ v 1 ∈ Icc (-2:ℝ) 2)} := by
  have cA : Convex ℝ {v : Plane | v 0 ∈ Iio (-1:ℝ)} :=
    (convex_Iio _).is_linear_preimage (EuclideanSpace.proj (0:Fin 2)).isLinear
  have cB : Convex ℝ {v : Plane | v 0 ∈ Ioi (1:ℝ)} :=
    (convex_Ioi _).is_linear_preimage (EuclideanSpace.proj (0:Fin 2)).isLinear
  have cC : Convex ℝ {v : Plane | v 1 ∈ Iio (-2:ℝ)} :=
    (convex_Iio _).is_linear_preimage (EuclideanSpace.proj (1:Fin 2)).isLinear
  have cD : Convex ℝ {v : Plane | v 1 ∈ Ioi (2:ℝ)} :=
    (convex_Ioi _).is_linear_preimage (EuclideanSpace.proj (1:Fin 2)).isLinear
  -- membership witnesses at the four "corners"
  have mAD_A : (!₂[(-2:ℝ), 3] : Plane) ∈ {v : Plane | v 0 ∈ Iio (-1:ℝ)} := by
    simp only [Set.mem_ofPred_eq, mem_Iio]; norm_num
  have mAD_D : (!₂[(-2:ℝ), 3] : Plane) ∈ {v : Plane | v 1 ∈ Ioi (2:ℝ)} := by
    simp only [Set.mem_ofPred_eq, mem_Ioi]; norm_num
  have mB_D : (!₂[(2:ℝ), 3] : Plane) ∈ {v : Plane | v 1 ∈ Ioi (2:ℝ)} := by
    simp only [Set.mem_ofPred_eq, mem_Ioi]; norm_num
  have mB_B : (!₂[(2:ℝ), 3] : Plane) ∈ {v : Plane | v 0 ∈ Ioi (1:ℝ)} := by
    simp only [Set.mem_ofPred_eq, mem_Ioi]; norm_num
  have mC_B : (!₂[(2:ℝ), -3] : Plane) ∈ {v : Plane | v 0 ∈ Ioi (1:ℝ)} := by
    simp only [Set.mem_ofPred_eq, mem_Ioi]; norm_num
  have mC_C : (!₂[(2:ℝ), -3] : Plane) ∈ {v : Plane | v 1 ∈ Iio (-2:ℝ)} := by
    simp only [Set.mem_ofPred_eq, mem_Iio]; norm_num
  have hAD : IsPreconnected ({v : Plane | v 0 ∈ Iio (-1:ℝ)} ∪ {v : Plane | v 1 ∈ Ioi (2:ℝ)}) :=
    cA.isPreconnected.union _ mAD_A mAD_D cD.isPreconnected
  have hADB : IsPreconnected (({v : Plane | v 0 ∈ Iio (-1:ℝ)} ∪ {v : Plane | v 1 ∈ Ioi (2:ℝ)})
      ∪ {v : Plane | v 0 ∈ Ioi (1:ℝ)}) :=
    hAD.union _ (Or.inr mB_D) mB_B cB.isPreconnected
  have hADBC : IsPreconnected ((({v : Plane | v 0 ∈ Iio (-1:ℝ)} ∪ {v : Plane | v 1 ∈ Ioi (2:ℝ)})
      ∪ {v : Plane | v 0 ∈ Ioi (1:ℝ)}) ∪ {v : Plane | v 1 ∈ Iio (-2:ℝ)}) :=
    hADB.union _ (Or.inr mC_B) mC_C cC.isPreconnected
  have hEq : {v : Plane | ¬(v 0 ∈ Icc (-1:ℝ) 1 ∧ v 1 ∈ Icc (-2:ℝ) 2)}
      = ((({v : Plane | v 0 ∈ Iio (-1:ℝ)} ∪ {v : Plane | v 1 ∈ Ioi (2:ℝ)})
      ∪ {v : Plane | v 0 ∈ Ioi (1:ℝ)}) ∪ {v : Plane | v 1 ∈ Iio (-2:ℝ)}) := by
    ext v
    simp only [mem_ofPred_eq, mem_union, mem_Icc, mem_Iio, mem_Ioi, not_and_or, not_le]
    tauto
  rw [hEq]; exact hADBC

/-- Straight segment from `P` to `Q`, reparametrized on `[-1,1]`. -/
private noncomputable def segP (P Q : Plane) : ℝ → Plane := fun t => P + ((t + 1) / 2) • (Q - P)

private lemma segP_cont (P Q : Plane) : Continuous (segP P Q) := by unfold segP; fun_prop

private lemma segP_neg1 (P Q : Plane) : segP P Q (-1) = P := by simp [segP]

private lemma segP_one (P Q : Plane) : segP P Q 1 = Q := by simp [segP]

private lemma segP_coord (P Q : Plane) (t : ℝ) (i : Fin 2) :
    segP P Q t i = P i + ((t + 1) / 2) * (Q i - P i) := by
  simp only [segP, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

private lemma segP_dist_le (P Q : Plane) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    dist (segP P Q t) P ≤ dist Q P := by
  have hs : |(t + 1) / 2| ≤ 1 := by
    rw [mem_Icc] at ht; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have heq : dist (segP P Q t) P = |(t + 1) / 2| * dist Q P := by
    rw [segP, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  rw [heq]
  calc |(t + 1) / 2| * dist Q P ≤ 1 * dist Q P :=
        mul_le_mul_of_nonneg_right hs dist_nonneg
    _ = dist Q P := one_mul _

private lemma segP_dist_le' (P Q : Plane) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    dist (segP P Q t) Q ≤ dist P Q := by
  have hs : |1 - (t + 1) / 2| ≤ 1 := by
    rw [mem_Icc] at ht; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have heq : dist (segP P Q t) Q = |1 - (t + 1) / 2| * dist P Q := by
    rw [segP, dist_eq_norm,
      show P + ((t + 1) / 2) • (Q - P) - Q = (1 - (t + 1) / 2) • (P - Q) from by module,
      norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  rw [heq]
  calc |1 - (t + 1) / 2| * dist P Q ≤ 1 * dist P Q :=
        mul_le_mul_of_nonneg_right hs dist_nonneg
    _ = dist P Q := one_mul _

/-- A coordinate of a segment point lies in any interval containing both endpoints'
corresponding coordinates. -/
private lemma segP_coord_mem_Icc {P Q : Plane} (i : Fin 2) {lo hi : ℝ}
    (hP : P i ∈ Icc lo hi) (hQ : Q i ∈ Icc lo hi) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    segP P Q t i ∈ Icc lo hi := by
  rw [mem_Icc] at hP hQ ht
  rw [segP_coord, mem_Icc]
  have hs0 : (0:ℝ) ≤ (t + 1) / 2 := by linarith [ht.1]
  have hs1 : (t + 1) / 2 ≤ 1 := by linarith [ht.2]
  constructor
  · nlinarith [mul_nonneg hs0 (by linarith [hQ.1] : (0:ℝ) ≤ Q i - lo),
      mul_nonneg (by linarith [hs1] : (0:ℝ) ≤ 1 - (t + 1) / 2) (by linarith [hP.1] : (0:ℝ) ≤ P i - lo)]
  · nlinarith [mul_nonneg hs0 (by linarith [hQ.2] : (0:ℝ) ≤ hi - Q i),
      mul_nonneg (by linarith [hs1] : (0:ℝ) ≤ 1 - (t + 1) / 2) (by linarith [hP.2] : (0:ℝ) ≤ hi - P i)]

/-- **Maehara Step B (normalized).** Uniqueness of the bounded component in
normalized coordinates (farthest pair at `!₂[-1,0]`, `!₂[1,0]`). Any bounded
component equals the `z₀`-component `U`, hence all bounded components coincide. -/
theorem step_B_normalized (hbr : BrouwerFPT)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Continuous r) (hinj : Injective r)
    (hm : (!₂[(-1:ℝ), 0] : Plane) ∈ range r) (hp : (!₂[(1:ℝ), 0] : Plane) ∈ range r)
    (hfar : ∀ z ∈ range r, ∀ w ∈ range r, dist z w ≤ 2) :
    ∀ x ∈ (range r)ᶜ, ∀ y ∈ (range r)ᶜ,
      IsBounded (connectedComponentIn (range r)ᶜ x) →
      IsBounded (connectedComponentIn (range r)ᶜ y) →
      connectedComponentIn (range r)ᶜ x = connectedComponentIn (range r)ᶜ y := by
  classical
  obtain ⟨J_n, J_s, l, m, p, q, z₀, hUnion, hInter, hpcJn,
    ⟨hlJn, hl0, hlmax⟩, ⟨hmJn, hm0, hmmin⟩, ⟨hpJs, hp0, hpm, hpmax⟩,
    ⟨hqJs, hq0, hqmin⟩, hz₀def, hml, hqp, hpz₀, hz₀m,
    hpcJs, hJoinJn, hJoinJs⟩ := exists_construction_points hbr hcont hinj hm hp hfar
  -- basic containments, coordinates, and rectangle bounds
  have hJnr : J_n ⊆ range r := hUnion ▸ subset_union_left
  have hJsr : J_s ⊆ range r := hUnion ▸ subset_union_right
  have hErect := normalized_subset_rectangle hm hp hfar
  have ha0 : (!₂[(-1:ℝ), 0] : Plane) 0 = -1 := by simp
  have ha1 : (!₂[(-1:ℝ), 0] : Plane) 1 = 0 := by simp
  have hb0 : (!₂[(1:ℝ), 0] : Plane) 0 = 1 := by simp
  have hb1 : (!₂[(1:ℝ), 0] : Plane) 1 = 0 := by simp
  have hs0 : (!₂[(0:ℝ), -2] : Plane) 0 = 0 := by simp
  have hs1 : (!₂[(0:ℝ), -2] : Plane) 1 = -2 := by simp
  have hn0 : (!₂[(0:ℝ), 2] : Plane) 0 = 0 := by simp
  have hn1 : (!₂[(0:ℝ), 2] : Plane) 1 = 2 := by simp
  have hz₀0 : z₀ 0 = 0 := by rw [hz₀def]; simp
  have hz₀1e : z₀ 1 = (m 1 + p 1) / 2 := by rw [hz₀def]; simp
  have hmr : m ∈ range r := hJnr hmJn
  have hlr : l ∈ range r := hJnr hlJn
  have hpr : p ∈ range r := hJsr hpJs
  have hqr : q ∈ range r := hJsr hqJs
  have hmE1 : m 1 ∈ Icc (-2:ℝ) 2 := (hErect hmr).2
  have hlE1 : l 1 ∈ Icc (-2:ℝ) 2 := (hErect hlr).2
  have hpE1 : p 1 ∈ Icc (-2:ℝ) 2 := (hErect hpr).2
  have hqE1 : q 1 ∈ Icc (-2:ℝ) 2 := (hErect hqr).2
  have hpm_lt : p 1 < m 1 := by
    rcases lt_or_eq_of_le hpm with h | h
    · exact h
    · exfalso
      have hpm_eq : p = m := by ext i; fin_cases i <;> simp [hp0, hm0, h]
      have hmem : m ∈ J_n ∩ J_s := ⟨hmJn, hpm_eq ▸ hpJs⟩
      rw [hInter] at hmem
      rcases hmem with h' | h' <;>
        (have hc := congrArg (fun x : Plane => x 0) h'; simp only [hm0] at hc; norm_num at hc)
  have hqm : q 1 < m 1 := lt_of_le_of_lt hqp hpm_lt
  have hpz₀_lt : p 1 < z₀ 1 := by rw [hz₀1e]; linarith
  have hz₀m_lt : z₀ 1 < m 1 := by rw [hz₀1e]; linarith
  have hz₀1lb : (-2:ℝ) ≤ z₀ 1 := le_of_lt (lt_of_le_of_lt hpE1.1 hpz₀_lt)
  have hz₀1ub : z₀ 1 ≤ 2 := le_of_lt (lt_of_lt_of_le hz₀m_lt hmE1.2)
  have hmab : m ∉ ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;>
      (have hc := congrArg (fun x : Plane => x 0) h; simp only [hm0] at hc; norm_num at hc)
  have hlab : l ∉ ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;>
      (have hc := congrArg (fun x : Plane => x 0) h; simp only [hl0] at hc; norm_num at hc)
  have hqab : q ∉ ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;>
      (have hc := congrArg (fun x : Plane => x 0) h; simp only [hq0] at hc; norm_num at hc)
  have hpab : p ∉ ({!₂[(-1:ℝ), 0], !₂[(1:ℝ), 0]} : Set Plane) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h) <;>
      (have hc := congrArg (fun x : Plane => x 0) h; simp only [hp0] at hc; norm_num at hc)
  have hz₀c : z₀ ∈ (range r)ᶜ := by
    intro hz₀r
    rw [← hUnion] at hz₀r
    rcases hz₀r with hJn | hJs
    · exact absurd (hmmin z₀ hJn hz₀0) (not_le.2 hz₀m_lt)
    · exact absurd (hpmax z₀ hJs hz₀0 hz₀m_lt.le) (not_le.2 hpz₀_lt)
  -- interval facts
  have hIcc0x : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by rw [mem_Icc]; norm_num
  have hIcc0y : (0:ℝ) ∈ Icc (-2:ℝ) 2 := by rw [mem_Icc]; norm_num
  have hIcc2y : (2:ℝ) ∈ Icc (-2:ℝ) 2 := by rw [mem_Icc]; norm_num
  have hIccm2y : (-2:ℝ) ∈ Icc (-2:ℝ) 2 := by rw [mem_Icc]; norm_num
  have hIccm1x : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by rw [mem_Icc]; norm_num
  have hIcc1x : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by rw [mem_Icc]; norm_num
  -- the `z₀`-component `U`, the rectangle `E`
  set U : Set Plane := connectedComponentIn (range r)ᶜ z₀ with hUdef
  have hUsub : U ⊆ (range r)ᶜ := connectedComponentIn_subset _ _
  have hz₀U : z₀ ∈ U := mem_connectedComponentIn hz₀c
  set E : Set Plane := {p : Plane | p 0 ∈ Icc (-1:ℝ) 1 ∧ p 1 ∈ Icc (-2:ℝ) 2} with hEdef
  -- the open middle axis segment `(p,m)` lies in `U`
  set Mid : Set Plane := {v : Plane | v 0 = 0 ∧ v 1 ∈ Ioo (p 1) (m 1)} with hMiddef
  have hMidPC : IsPathConnected Mid :=
    isPathConnected_vertSeg 0 ((convex_Ioo (p 1) (m 1)).isPathConnected (Set.nonempty_Ioo.mpr hpm_lt))
  have hMidc : Mid ⊆ (range r)ᶜ := by
    rintro v ⟨hv0, hv1⟩ hvr
    rw [← hUnion] at hvr
    rcases hvr with h | h
    · exact absurd (hmmin v h hv0) (not_le.2 hv1.2)
    · exact absurd (hpmax v h hv0 hv1.2.le) (not_le.2 hv1.1)
  have hz₀Mid : z₀ ∈ Mid :=
    ⟨hz₀0, by rw [hz₀1e]; exact ⟨by linarith [hpm_lt], by linarith [hpm_lt]⟩⟩
  have hMidU : Mid ⊆ U :=
    hMidPC.isConnected.isPreconnected.subset_connectedComponentIn hz₀Mid hMidc
  -- upward and downward axis rays lie in the complement
  set RayN : Set Plane := {v : Plane | v 0 = 0 ∧ v 1 ∈ Ioi (l 1)} with hRayNdef
  have hRayNPC : IsPathConnected RayN :=
    isPathConnected_vertSeg 0 ((convex_Ioi (l 1)).isPathConnected Set.nonempty_Ioi)
  have hRayNc : RayN ⊆ (range r)ᶜ := by
    rintro v ⟨hv0, hv1⟩ hvr; exact absurd (hlmax v hvr hv0) (not_le.2 hv1)
  set RayS : Set Plane := {v : Plane | v 0 = 0 ∧ v 1 ∈ Iio (q 1)} with hRaySdef
  have hRaySPC : IsPathConnected RayS :=
    isPathConnected_vertSeg 0 ((convex_Iio (q 1)).isPathConnected Set.nonempty_Iio)
  have hRaySc : RayS ⊆ (range r)ᶜ := by
    rintro v ⟨hv0, hv1⟩ hvr
    rw [← hUnion] at hvr
    rcases hvr with h | h
    · exact absurd (le_trans (le_trans hqp hpm) (hmmin v h hv0)) (not_le.2 hv1)
    · exact absurd (hqmin v h hv0) (not_le.2 hv1)
  -- **KEY**: every bounded component equals `U`.
  have KEY : ∀ w ∈ (range r)ᶜ, IsBounded (connectedComponentIn (range r)ᶜ w) →
      connectedComponentIn (range r)ᶜ w = U := by
    intro w hw hwb
    by_contra hWne
    set W : Set Plane := connectedComponentIn (range r)ᶜ w with hWdef
    have hWsub : W ⊆ (range r)ᶜ := connectedComponentIn_subset _ _
    have hwW : w ∈ W := mem_connectedComponentIn hw
    have hWpc : IsPathConnected W := isPathConnected_component r hcont hw
    -- `W` and `U` are disjoint
    have hWU_disj : Disjoint W U := by
      rw [Set.disjoint_left]
      intro v hvW hvU
      apply hWne
      rw [hWdef, connectedComponentIn_eq (hWdef ▸ hvW), hUdef]
      exact (connectedComponentIn_eq (hUdef ▸ hvU)).symm
    -- component-equation helper: any `v ∈ W` has component `= W`
    have compW : ∀ {v : Plane}, v ∈ W → connectedComponentIn (range r)ᶜ v = W := by
      intro v hvW; rw [hWdef]; exact (connectedComponentIn_eq (hWdef ▸ hvW)).symm
    -- avoid lemmas
    have avoid_up : ∀ v : Plane, v 0 = 0 → l 1 ≤ v 1 → v ∉ W := by
      intro v hv0 hvl hvW
      rcases eq_or_lt_of_le hvl with h | h
      · have hveq : v = l := by ext i; fin_cases i <;> simp [hv0, hl0, h]
        exact hWsub hvW (by rw [hveq]; exact hlr)
      · have h1 := hRayNPC.isConnected.isPreconnected.subset_connectedComponentIn
          (show v ∈ RayN from ⟨hv0, h⟩) hRayNc
        exact axis_ray_up_unbounded (l 1) (hwb.subset (compW hvW ▸ h1))
    have avoid_down : ∀ v : Plane, v 0 = 0 → v 1 ≤ q 1 → v ∉ W := by
      intro v hv0 hvq hvW
      rcases eq_or_lt_of_le hvq with h | h
      · have hveq : v = q := by ext i; fin_cases i <;> simp [hv0, hq0, h]
        exact hWsub hvW (by rw [hveq]; exact hqr)
      · have h1 := hRaySPC.isConnected.isPreconnected.subset_connectedComponentIn
          (show v ∈ RayS from ⟨hv0, h⟩) hRaySc
        exact axis_ray_down_unbounded (q 1) (hwb.subset (compW hvW ▸ h1))
    have avoid_mid : ∀ v : Plane, v 0 = 0 → p 1 ≤ v 1 → v 1 ≤ m 1 → v ∉ W := by
      intro v hv0 hvp hvm hvW
      rcases eq_or_lt_of_le hvp with h | h
      · have hveq : v = p := by ext i; fin_cases i <;> simp [hv0, hp0, h]
        exact hWsub hvW (by rw [hveq]; exact hpr)
      · rcases eq_or_lt_of_le hvm with h' | h'
        · have hveq : v = m := by ext i; fin_cases i <;> simp [hv0, hm0, h']
          exact hWsub hvW (by rw [hveq]; exact hmr)
        · exact (Set.disjoint_left.mp hWU_disj hvW) (hMidU ⟨hv0, ⟨h, h'⟩⟩)
    -- `W ⊆ E` (a bounded component lies in the rectangle)
    have hWE : W ⊆ E := by
      intro v hvW
      by_contra hvE
      rw [hEdef, Set.mem_ofPred_eq] at hvE
      have hvEc : v ∈ {u : Plane | ¬(u 0 ∈ Icc (-1:ℝ) 1 ∧ u 1 ∈ Icc (-2:ℝ) 2)} := hvE
      have hEcc : {u : Plane | ¬(u 0 ∈ Icc (-1:ℝ) 1 ∧ u 1 ∈ Icc (-2:ℝ) 2)} ⊆ (range r)ᶜ :=
        fun u hu hur => hu (hErect hur)
      have h1 := isPreconnected_rect_compl.subset_connectedComponentIn hvEc hEcc
      have hup : {p : Plane | p 0 = 0 ∧ p 1 ∈ Ioi (2:ℝ)}
          ⊆ {u : Plane | ¬(u 0 ∈ Icc (-1:ℝ) 1 ∧ u 1 ∈ Icc (-2:ℝ) 2)} := by
        rintro u ⟨_, hu1⟩ ⟨_, hu2⟩
        rw [mem_Icc] at hu2; rw [mem_Ioi] at hu1; linarith [hu2.2]
      exact axis_ray_up_unbounded 2 (hwb.subset (subset_trans hup (compW hvW ▸ h1)))
    -- **spine path** `β : n → s`, top to bottom, missing `W`, inside `E`
    have hnl_cont : ContinuousOn (segP (!₂[(0:ℝ), 2]) l) (Icc (-1:ℝ) 1) := (segP_cont _ _).continuousOn
    obtain ⟨lm, hlm_cont, hlm_a, hlm_b, hlm_mem⟩ :=
      arc_path (hpcJn.joinedIn l ⟨hlJn, hlab⟩ m ⟨hmJn, hmab⟩)
    have hmp_cont : ContinuousOn (segP m p) (Icc (-1:ℝ) 1) := (segP_cont _ _).continuousOn
    obtain ⟨pq, hpq_cont, hpq_a, hpq_b, hpq_mem⟩ :=
      arc_path (hpcJs.joinedIn p ⟨hpJs, hpab⟩ q ⟨hqJs, hqab⟩)
    have hqs_cont : ContinuousOn (segP q (!₂[(0:ℝ), -2])) (Icc (-1:ℝ) 1) := (segP_cont _ _).continuousOn
    obtain ⟨β, hβcont, hβa, hβb, hβmem⟩ :=
      concatPath5 hnl_cont hlm_cont hmp_cont hpq_cont hqs_cont
        (by rw [segP_one, hlm_a]) (by rw [hlm_b, segP_neg1]) (by rw [segP_one, hpq_a])
        (by rw [hpq_b, segP_neg1])
    have hβE : ∀ t ∈ Icc (-1:ℝ) 1, β t 0 ∈ Icc (-1:ℝ) 1 ∧ β t 1 ∈ Icc (-2:ℝ) 2 := by
      intro t ht
      rcases hβmem t ht with ((((h | h) | h) | h) | h)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        exact ⟨segP_coord_mem_Icc 0 (by rw [hn0]; exact hIcc0x) (by rw [hl0]; exact hIcc0x) hu,
          segP_coord_mem_Icc 1 (by rw [hn1]; exact hIcc2y) hlE1 hu⟩
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact hErect (hJnr (hlm_mem u hu).1)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        exact ⟨segP_coord_mem_Icc 0 (by rw [hm0]; exact hIcc0x) (by rw [hp0]; exact hIcc0x) hu,
          segP_coord_mem_Icc 1 hmE1 hpE1 hu⟩
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact hErect (hJsr (hpq_mem u hu).1)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        exact ⟨segP_coord_mem_Icc 0 (by rw [hq0]; exact hIcc0x) (by rw [hs0]; exact hIcc0x) hu,
          segP_coord_mem_Icc 1 hqE1 (by rw [hs1]; exact hIccm2y) hu⟩
    have hβmiss : ∀ t ∈ Icc (-1:ℝ) 1, β t ∉ W := by
      intro t ht
      rcases hβmem t ht with ((((h | h) | h) | h) | h)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        refine avoid_up _ ?_ ?_
        · rw [segP_coord, hn0, hl0]; ring
        · rw [segP_coord, hn1]; rw [mem_Icc] at hu; nlinarith [hu.1, hu.2, hlE1.2]
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        exact fun hW => hWsub hW (hJnr (hlm_mem u hu).1)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        refine avoid_mid _ ?_ ?_ ?_
        · rw [segP_coord, hm0, hp0]; ring
        · rw [segP_coord]; rw [mem_Icc] at hu; nlinarith [hu.1, hu.2, hpm_lt.le]
        · rw [segP_coord]; rw [mem_Icc] at hu; nlinarith [hu.1, hu.2, hpm_lt.le]
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        exact fun hW => hWsub hW (hJsr (hpq_mem u hu).1)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        refine avoid_down _ ?_ ?_
        · rw [segP_coord, hq0, hs0]; ring
        · rw [segP_coord, hs1]; rw [mem_Icc] at hu; nlinarith [hu.1, hu.2, hqE1.1]
    -- `a, b ∈ closure W` (frontier of a component is the whole curve)
    have hfrW : frontier W = range r := by
      have hexists : ∃ y ∈ (range r)ᶜ,
          connectedComponentIn (range r)ᶜ y ≠ connectedComponentIn (range r)ᶜ w := by
        refine ⟨z₀, hz₀c, ?_⟩
        rw [← hUdef, ← hWdef]; exact fun h => hWne h.symm
      have hcbe := component_boundary_eq hbr hcont hinj hw hexists
      rwa [← hWdef] at hcbe
    have hafrW : (!₂[(-1:ℝ), 0] : Plane) ∈ frontier W := by rw [hfrW]; exact hm
    have hbfrW : (!₂[(1:ℝ), 0] : Plane) ∈ frontier W := by rw [hfrW]; exact hp
    have haclW : (!₂[(-1:ℝ), 0] : Plane) ∈ closure W := frontier_subset_closure hafrW
    have hbclW : (!₂[(1:ℝ), 0] : Plane) ∈ closure W := frontier_subset_closure hbfrW
    -- compact image of `β`, and small balls at `a, b` avoiding it
    set βimg : Set Plane := β '' Icc (-1:ℝ) 1 with hβimgdef
    have hβimg_closed : IsClosed βimg := (isCompact_Icc.image_of_continuousOn hβcont).isClosed
    have ha_notβ : (!₂[(-1:ℝ), 0] : Plane) ∉ βimg := by
      rintro ⟨t, ht, hta⟩
      rcases hβmem t ht with ((((h | h) | h) | h) | h)
      · obtain ⟨u, hu, hue⟩ := h
        have hcz : (!₂[(-1:ℝ), 0] : Plane) 0 = 0 := by rw [← hta, ← hue, segP_coord, hn0, hl0]; ring
        rw [ha0] at hcz; norm_num at hcz
      · obtain ⟨u, hu, hue⟩ := h
        exact (hlm_mem u hu).2 (by rw [hue, hta]; exact Set.mem_insert _ _)
      · obtain ⟨u, hu, hue⟩ := h
        have hcz : (!₂[(-1:ℝ), 0] : Plane) 0 = 0 := by rw [← hta, ← hue, segP_coord, hm0, hp0]; ring
        rw [ha0] at hcz; norm_num at hcz
      · obtain ⟨u, hu, hue⟩ := h
        exact (hpq_mem u hu).2 (by rw [hue, hta]; exact Set.mem_insert _ _)
      · obtain ⟨u, hu, hue⟩ := h
        have hcz : (!₂[(-1:ℝ), 0] : Plane) 0 = 0 := by rw [← hta, ← hue, segP_coord, hq0, hs0]; ring
        rw [ha0] at hcz; norm_num at hcz
    have hb_notβ : (!₂[(1:ℝ), 0] : Plane) ∉ βimg := by
      rintro ⟨t, ht, htb⟩
      rcases hβmem t ht with ((((h | h) | h) | h) | h)
      · obtain ⟨u, hu, hue⟩ := h
        have hcz : (!₂[(1:ℝ), 0] : Plane) 0 = 0 := by rw [← htb, ← hue, segP_coord, hn0, hl0]; ring
        rw [hb0] at hcz; norm_num at hcz
      · obtain ⟨u, hu, hue⟩ := h
        exact (hlm_mem u hu).2 (by rw [hue, htb]; exact Set.mem_insert_of_mem _ rfl)
      · obtain ⟨u, hu, hue⟩ := h
        have hcz : (!₂[(1:ℝ), 0] : Plane) 0 = 0 := by rw [← htb, ← hue, segP_coord, hm0, hp0]; ring
        rw [hb0] at hcz; norm_num at hcz
      · obtain ⟨u, hu, hue⟩ := h
        exact (hpq_mem u hu).2 (by rw [hue, htb]; exact Set.mem_insert_of_mem _ rfl)
      · obtain ⟨u, hu, hue⟩ := h
        have hcz : (!₂[(1:ℝ), 0] : Plane) 0 = 0 := by rw [← htb, ← hue, segP_coord, hq0, hs0]; ring
        rw [hb0] at hcz; norm_num at hcz
    obtain ⟨εa, hεa, hballa⟩ := Metric.isOpen_iff.mp hβimg_closed.isOpen_compl _ ha_notβ
    obtain ⟨εb, hεb, hballb⟩ := Metric.isOpen_iff.mp hβimg_closed.isOpen_compl _ hb_notβ
    -- points of `W` near `a, b`
    rw [Metric.mem_closure_iff] at haclW hbclW
    obtain ⟨a₁, ha₁W, ha₁d⟩ := haclW εa hεa
    obtain ⟨b₁, hb₁W, hb₁d⟩ := hbclW εb hεb
    have ha₁E : a₁ 0 ∈ Icc (-1:ℝ) 1 ∧ a₁ 1 ∈ Icc (-2:ℝ) 2 := hWE ha₁W
    have hb₁E : b₁ 0 ∈ Icc (-1:ℝ) 1 ∧ b₁ 1 ∈ Icc (-2:ℝ) 2 := hWE hb₁W
    -- **path** `H : a → b`, left to right, inside `E`, missing `β`
    have hHp1_cont : ContinuousOn (segP (!₂[(-1:ℝ), 0]) a₁) (Icc (-1:ℝ) 1) := (segP_cont _ _).continuousOn
    obtain ⟨Harc, hHarc_cont, hHarc_a, hHarc_b, hHarc_mem⟩ :=
      arc_path (hWpc.joinedIn a₁ ha₁W b₁ hb₁W)
    have hHp3_cont : ContinuousOn (segP b₁ (!₂[(1:ℝ), 0])) (Icc (-1:ℝ) 1) := (segP_cont _ _).continuousOn
    obtain ⟨H, hHcont, hHa, hHb, hHmem⟩ :=
      concatPath3 hHp1_cont hHarc_cont hHp3_cont
        (by rw [segP_one, hHarc_a]) (by rw [hHarc_b, segP_neg1])
    have hHa0 : H (-1) 0 = -1 := by rw [hHa, segP_neg1, ha0]
    have hHb0 : H 1 0 = 1 := by rw [hHb, segP_one, hb0]
    have hHE : ∀ t ∈ Icc (-1:ℝ) 1, H t 0 ∈ Icc (-1:ℝ) 1 ∧ H t 1 ∈ Icc (-2:ℝ) 2 := by
      intro t ht
      rcases hHmem t ht with (h | h) | h
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        exact ⟨segP_coord_mem_Icc 0 (by rw [ha0]; exact hIccm1x) ha₁E.1 hu,
          segP_coord_mem_Icc 1 (by rw [ha1]; exact hIcc0y) ha₁E.2 hu⟩
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; exact hWE (hHarc_mem u hu)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]
        exact ⟨segP_coord_mem_Icc 0 hb₁E.1 (by rw [hb0]; exact hIcc1x) hu,
          segP_coord_mem_Icc 1 hb₁E.2 (by rw [hb1]; exact hIcc0y) hu⟩
    have hHmiss : ∀ t ∈ Icc (-1:ℝ) 1, H t ∉ βimg := by
      intro t ht
      rcases hHmem t ht with (h | h) | h
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; intro hmemβ
        have hin : segP (!₂[(-1:ℝ), 0]) a₁ u ∈ Metric.ball (!₂[(-1:ℝ), 0] : Plane) εa := by
          rw [Metric.mem_ball]
          calc dist (segP (!₂[(-1:ℝ), 0]) a₁ u) (!₂[(-1:ℝ), 0])
                ≤ dist a₁ (!₂[(-1:ℝ), 0]) := segP_dist_le _ _ hu
            _ < εa := by rw [dist_comm]; exact ha₁d
        exact hballa hin hmemβ
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; intro hmemβ
        obtain ⟨t', ht', ht'e⟩ := hmemβ
        exact hβmiss t' ht' (by rw [ht'e]; exact hHarc_mem u hu)
      · obtain ⟨u, hu, hue⟩ := h; rw [← hue]; intro hmemβ
        have hin : segP b₁ (!₂[(1:ℝ), 0]) u ∈ Metric.ball (!₂[(1:ℝ), 0] : Plane) εb := by
          rw [Metric.mem_ball]
          calc dist (segP b₁ (!₂[(1:ℝ), 0]) u) (!₂[(1:ℝ), 0])
                ≤ dist b₁ (!₂[(1:ℝ), 0]) := segP_dist_le' _ _ hu
            _ < εb := by rw [dist_comm]; exact hb₁d
        exact hballb hin hmemβ
    -- reorient `β` bottom-to-top and cross with `H`
    set v : ℝ → Plane := fun t => β (-t) with hvdef
    have hvcont : ContinuousOn v (Icc (-1:ℝ) 1) :=
      hβcont.comp continuous_neg.continuousOn (fun t ht => by
        rw [mem_Icc] at ht ⊢; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have hvE : ∀ t ∈ Icc (-1:ℝ) 1, v t 0 ∈ Icc (-1:ℝ) 1 ∧ v t 1 ∈ Icc (-2:ℝ) 2 := by
      intro t ht; rw [mem_Icc] at ht
      exact hβE (-t) (by rw [mem_Icc]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have hv1 : v (-1) 1 = -2 := by show β (-(-1)) 1 = -2; rw [neg_neg, hβb, segP_one, hs1]
    have hv2 : v 1 1 = 2 := by show β (-1) 1 = 2; rw [hβa, segP_neg1, hn1]
    obtain ⟨s, hs, t, ht, heq⟩ := crossing hbr (by norm_num : (-1:ℝ) ≤ 1) (by norm_num : (-2:ℝ) ≤ 2)
      H v hHcont hvcont hHE hvE hHa0 hHb0 hv1 hv2
    apply hHmiss s hs
    rw [heq]
    exact Set.mem_image_of_mem β (show (-t) ∈ Icc (-1:ℝ) 1 by
      rw [mem_Icc] at ht ⊢; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  -- assemble: bounded components of `x, y` both equal `U`
  intro x hx y hy hxb hyb
  rw [KEY x hx hxb, KEY y hy hyb]

/-- **Maehara Step B (geometric core).** Bounded components of `ℝ²∖J` are unique.
Reduced to the normalized version `step_B_normalized` via the farthest-pair
similarity `T`. -/
theorem step_B_bounded_unique (hbr : BrouwerFPT)
    {r : sphere (0 : Plane) 1 → Plane} (hcont : Continuous r) (hinj : Injective r) :
    ∀ x ∈ (range r)ᶜ, ∀ y ∈ (range r)ᶜ,
      IsBounded (connectedComponentIn (range r)ᶜ x) →
      IsBounded (connectedComponentIn (range r)ᶜ y) →
      connectedComponentIn (range r)ᶜ x = connectedComponentIn (range r)ᶜ y := by
  intro x hx y hy hxb hyb
  obtain ⟨a, ha, b, hb, hfar0, hab⟩ := exists_farthest_pair hcont hinj
  obtain ⟨T, hscale, hTa, hTb⟩ := exists_similarity hab
  have hdpos : 0 < dist a b := dist_pos.mpr hab
  have hcpos : (0:ℝ) < 2 / dist a b := by positivity
  set r' : sphere (0 : Plane) 1 → Plane := fun p => T (r p) with hr'
  have hr'cont : Continuous r' := T.continuous.comp hcont
  have hr'inj : Injective r' := T.injective.comp hinj
  have hrange : range r' = T '' range r := by
    rw [hr', show (fun p => T (r p)) = (T : Plane → Plane) ∘ r from rfl, Set.range_comp]
  have himg : (T '' range r)ᶜ = T '' (range r)ᶜ :=
    (Set.image_compl_eq (f := (T : Plane → Plane)) T.bijective).symm
  have hrc : (range r')ᶜ = (T : Plane → Plane) '' (range r)ᶜ := by rw [hrange, himg]
  have hm' : (!₂[(-1:ℝ), 0] : Plane) ∈ range r' := by
    rw [hrange, ← hTa]; exact mem_image_of_mem _ ha
  have hp' : (!₂[(1:ℝ), 0] : Plane) ∈ range r' := by
    rw [hrange, ← hTb]; exact mem_image_of_mem _ hb
  have hfar' : ∀ z ∈ range r', ∀ w ∈ range r', dist z w ≤ 2 := by
    rw [hrange]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [hscale]
    calc 2 / dist a b * dist z w
        ≤ 2 / dist a b * dist a b :=
          mul_le_mul_of_nonneg_left (hfar0 z hz w hw) hcpos.le
      _ = 2 := by field_simp
  -- transport the two components forward by `T`
  have hTx : T x ∈ (range r')ᶜ := by rw [hrc]; exact mem_image_of_mem _ hx
  have hTy : T y ∈ (range r')ᶜ := by rw [hrc]; exact mem_image_of_mem _ hy
  have hccx : connectedComponentIn (range r')ᶜ (T x)
      = T '' connectedComponentIn (range r)ᶜ x := by
    rw [hrc]; exact (T.image_connectedComponentIn hx).symm
  have hccy : connectedComponentIn (range r')ᶜ (T y)
      = T '' connectedComponentIn (range r)ᶜ y := by
    rw [hrc]; exact (T.image_connectedComponentIn hy).symm
  have hTxb : IsBounded (connectedComponentIn (range r')ᶜ (T x)) := by
    rw [hccx]; exact (isBounded_image_scaling hcpos hscale _).mpr hxb
  have hTyb : IsBounded (connectedComponentIn (range r')ᶜ (T y)) := by
    rw [hccy]; exact (isBounded_image_scaling hcpos hscale _).mpr hyb
  have hEq := step_B_normalized hbr hr'cont hr'inj hm' hp' hfar'
    (T x) hTx (T y) hTy hTxb hTyb
  rw [hccx, hccy] at hEq
  exact Set.image_injective.mpr T.injective hEq

/-- The Jordan curve theorem reduced to Brouwer (Maehara). The eval `jordan_curve`
follows by discharging `BrouwerFPT`. Given the two geometric core facts — existence
(`step_A_exists_bounded`) and uniqueness (`step_B_bounded_unique`) of a bounded
component — together with the unique unbounded component (`exists_unbounded_component`,
`unbounded_component_unique`), the complement has exactly two components. -/
theorem jordan_curve_of_brouwer (hbr : BrouwerFPT)
    (r : sphere (0 : Plane) 1 → Plane)
    (hcont : Continuous r) (hinj : Injective r) :
    Nat.card (ConnectedComponents ((range r)ᶜ : Set Plane)) = 2 := by
  -- The unbounded component `x₀` and a bounded component `x₁`.
  obtain ⟨x₀, hx₀S, hx₀u⟩ := exists_unbounded_component r hcont
  obtain ⟨x₁, hx₁S, hx₁b⟩ := step_A_exists_bounded hbr hcont hinj
  set a : ↥((range r)ᶜ) := ⟨x₀, hx₀S⟩ with ha
  set b : ↥((range r)ᶜ) := ⟨x₁, hx₁S⟩ with hb
  -- The two components are distinct: one unbounded, one bounded.
  have hne : connectedComponentIn (range r)ᶜ x₀ ≠ connectedComponentIn (range r)ᶜ x₁ := by
    intro heq
    exact hx₀u (heq ▸ hx₁b)
  have hab : ConnectedComponents.mk a ≠ ConnectedComponents.mk b :=
    (Counting.connectedComponents_subtype_eq_iff hx₀S hx₁S).not.mpr hne
  -- Every component is either the bounded one (`= b`) or the unbounded one (`= a`).
  have hcover : ∀ z : ↥((range r)ᶜ),
      ConnectedComponents.mk z = ConnectedComponents.mk a
        ∨ ConnectedComponents.mk z = ConnectedComponents.mk b := by
    intro z
    by_cases hzb : IsBounded (connectedComponentIn (range r)ᶜ z.val)
    · right
      exact (Counting.connectedComponents_subtype_eq_iff z.2 hx₁S).mpr
        (step_B_bounded_unique hbr hcont hinj z.val z.2 x₁ hx₁S hzb hx₁b)
    · left
      exact (Counting.connectedComponents_subtype_eq_iff z.2 hx₀S).mpr
        (unbounded_component_unique r hcont hzb hx₀u)
  exact Counting.nat_card_connectedComponents_eq_two a b hab hcover

/-- **Jordan curve theorem** (the eval statement). -/
theorem jordan_curve
    (r : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
    (_hcont : Continuous r) (_hinj : Injective r) :
    Nat.card (ConnectedComponents ((range r)ᶜ : Set (EuclideanSpace ℝ (Fin 2)))) = 2 := by
  -- Brouwer FPT for the plane, built from scratch in `JordanCurve.Brouwer`
  -- (circle non-nullhomotopy via Mathlib's covering-space lifting → no-retraction
  -- → disk Brouwer → convex-compact).
  have hbr : BrouwerFPT := Brouwer.brouwerFPT
  exact jordan_curve_of_brouwer hbr r _hcont _hinj

end JordanCurve
end -- module JordanPick.JordanCurve

section -- module Dulac.Geometry.Jordan



/-!
# Bounded and unbounded complementary components (§8.1)

We transport the two-component form of the Jordan curve theorem from
JordanPick's Euclidean plane to Cartesian product coordinates.
-/

namespace Dulac.Geometry

open Set Function Bornology

public abbrev Jordan (s : Set Plane) := Nonempty (Circle ≃ₜ s)

public def inside (s : Set Plane) :=
  {x ∈ sᶜ | IsBounded (connectedComponentIn sᶜ x)}

public def outside (s : Set Plane) :=
  {x ∈ sᶜ | ¬ IsBounded (connectedComponentIn sᶜ x)}

public noncomputable def toEuclid : Plane ≃L[ℝ] JordanCurve.Plane :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

variable {s : Set Plane}

theorem Jordan.components (hs : Jordan s) :
    ∃ a ∈ inside s, ∃ b ∈ outside s,
      inside s = connectedComponentIn sᶜ a ∧ outside s = connectedComponentIn sᶜ b := by
  obtain ⟨e⟩ := hs
  let f := toEuclid.toHomeomorph
  let g := JordanCurve.Arcs.circleHomeoSphere.symm.trans e
  let r := f ∘ Subtype.val ∘ g
  have hc : Continuous r := f.continuous.comp (continuous_subtype_val.comp g.continuous)
  have hi : Injective r := f.injective.comp (Subtype.val_injective.comp g.injective)
  have hs : range r = f '' s := by
    rw [show r = f ∘ Subtype.val ∘ g from rfl, range_comp, g.surjective.range_comp]
    simp
  have hf : f '' sᶜ = (range r)ᶜ := by rw [hs, f.image_compl]
  have hm {x : Plane} (hx : x ∈ sᶜ) : f x ∈ (range r)ᶜ := hf ▸ mem_image_of_mem _ hx
  have he {x : Plane} (hx : x ∈ sᶜ) :
      f '' connectedComponentIn sᶜ x = connectedComponentIn (range r)ᶜ (f x) := by
    rw [f.image_connectedComponentIn hx, hf]
  have hb {x : Plane} (hx : x ∈ sᶜ) :
      IsBounded (connectedComponentIn sᶜ x) ↔
        IsBounded (connectedComponentIn (range r)ᶜ (f x)) := by
    rw [← he hx]
    constructor
    · exact toEuclid.toContinuousLinearMap.lipschitz.isBounded_image
    · intro h
      have hu : IsBounded (f.symm '' (f '' connectedComponentIn sᶜ x)) :=
        toEuclid.symm.toContinuousLinearMap.lipschitz.isBounded_image h
      rwa [f.image_symm, f.preimage_image] at hu
  have br := JordanCurve.Brouwer.brouwerFPT
  obtain ⟨a', ha', haB⟩ := JordanCurve.step_A_exists_bounded br hc hi
  obtain ⟨b', hb', hbB⟩ := JordanCurve.exists_unbounded_component r hc
  rw [← hf] at ha' hb'
  obtain ⟨a, ha, rfl⟩ := ha'
  obtain ⟨b, hbo, rfl⟩ := hb'
  have ha₀ := (hb ha).mpr haB
  have hb₀ := mt (hb hbo).mp hbB
  refine ⟨a, ⟨ha, ha₀⟩, b, ⟨hbo, hb₀⟩, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, hxb⟩
      have eq := JordanCurve.step_B_bounded_unique br hc hi _ (hm hx) _ (hm ha)
        ((hb hx).mp hxb) haB
      rw [← he hx, ← he ha] at eq
      have eq' := f.injective.image_injective eq
      exact eq' ▸ mem_connectedComponentIn hx
    · intro hx
      exact ⟨connectedComponentIn_subset _ _ hx, connectedComponentIn_eq hx ▸ ha₀⟩
  · ext x
    constructor
    · rintro ⟨hx, hxb⟩
      have eq := JordanCurve.unbounded_component_unique r hc (mt (hb hx).mpr hxb) hbB
      rw [← he hx, ← he hbo] at eq
      have eq' := f.injective.image_injective eq
      exact eq' ▸ mem_connectedComponentIn hx
    · intro hx
      exact ⟨connectedComponentIn_subset _ _ hx, connectedComponentIn_eq hx ▸ hb₀⟩

theorem Jordan.compact (hs : Jordan s) : IsCompact s := by
  obtain ⟨e⟩ := hs
  exact isCompact_iff_compactSpace.mpr e.compactSpace

theorem Jordan.connected (hs : Jordan s) : IsConnected s := by
  obtain ⟨e⟩ := hs
  have h := isConnected_range (continuous_subtype_val.comp e.continuous)
  rw [e.surjective.range_comp] at h
  simpa using h

theorem Jordan.inside_props (hs : Jordan s) :
    IsOpen (inside s) ∧ IsConnected (inside s) ∧ IsBounded (inside s) := by
  obtain ⟨a, ha, b, _, hi, _⟩ := hs.components
  rw [hi]
  exact ⟨hs.compact.isClosed.isOpen_compl.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr ha.1, ha.2⟩

theorem Jordan.outside_props (hs : Jordan s) :
    IsOpen (outside s) ∧ IsConnected (outside s) ∧ ¬ IsBounded (outside s) := by
  obtain ⟨a, _, b, hb, _, ho⟩ := hs.components
  rw [ho]
  exact ⟨hs.compact.isClosed.isOpen_compl.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr hb.1, hb.2⟩

end Dulac.Geometry
end -- module Dulac.Geometry.Jordan

section -- module Dulac.Geometry.Nesting



/-!
# An enclosed zero and nested interiors (§8.1)

Instead of computing the index exactly, we use the fact that the tangent
cannot have a periodic angle lift. If every zero were in the unbounded
component, the avoidance map would give a nonvanishing extension of the
velocity from the orbit to the plane.
-/

namespace Dulac.Geometry

open Set Function Bornology

variable {s t A : Set Plane}

theorem inside_union_outside (s : Set Plane) : inside s ∪ outside s = sᶜ := by
  ext x
  simp only [inside, outside, mem_union, mem_ofPred_eq]
  tauto

theorem disjoint_sides (s : Set Plane) : Disjoint (inside s) (outside s) :=
  disjoint_left.mpr fun _ hx hy => hy.2 hx.2

theorem inside_union_curve (s : Set Plane) : inside s ∪ s = (outside s)ᶜ := by
  ext x
  simp only [inside, outside, mem_union, mem_ofPred_eq, mem_compl_iff]
  tauto

theorem outside_union_curve (s : Set Plane) : outside s ∪ s = (inside s)ᶜ := by
  ext x
  simp only [inside, outside, mem_union, mem_ofPred_eq, mem_compl_iff]
  tauto

theorem Jordan.which_side (hs : Jordan s) (hA : IsPreconnected A) (hd : Disjoint A s) :
    A ⊆ inside s ∨ A ⊆ outside s := by
  apply hA.subset_or_subset hs.inside_props.1 hs.outside_props.1 (disjoint_sides s)
  rw [inside_union_outside]
  exact fun _ hx => disjoint_left.mp hd hx

theorem Jordan.closure_inside (hs : Jordan s) : closure (inside s) ⊆ inside s ∪ s :=
  closure_minimal subset_union_left (by rw [inside_union_curve]; exact hs.outside_props.1.isClosed_compl)

theorem Jordan.closure_outside (hs : Jordan s) : closure (outside s) ⊆ outside s ∪ s :=
  closure_minimal subset_union_left (by rw [outside_union_curve]; exact hs.inside_props.1.isClosed_compl)

theorem Jordan.frontier_inside (hs : Jordan s) : frontier (inside s) ⊆ s := by
  intro x hx
  exact (hs.closure_inside hx.1).resolve_left (fun h => hx.2 (hs.inside_props.1.interior_eq.symm ▸ h))

theorem Jordan.frontier_outside (hs : Jordan s) : frontier (outside s) ⊆ s := by
  intro x hx
  exact (hs.closure_outside hx.1).resolve_left (fun h => hx.2 (hs.outside_props.1.interior_eq.symm ▸ h))

theorem Jordan.nonempty_frontier_inside (hs : Jordan s) : (frontier (inside s)).Nonempty := by
  obtain ⟨x, hx⟩ := hs.connected.nonempty
  exact nonempty_frontier_iff.mpr ⟨hs.inside_props.2.1.nonempty, fun he =>
    (show x ∈ inside s from he.symm ▸ mem_univ x).1 hx⟩

theorem Jordan.nonempty_frontier_outside (hs : Jordan s) : (frontier (outside s)).Nonempty := by
  obtain ⟨x, hx⟩ := hs.connected.nonempty
  exact nonempty_frontier_iff.mpr ⟨hs.outside_props.2.1.nonempty, fun he =>
    (show x ∈ outside s from he.symm ▸ mem_univ x).1 hx⟩

theorem Jordan.compact_region (hs : Jordan s) : IsCompact (inside s ∪ s) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · rw [inside_union_curve]
    exact hs.outside_props.1.isClosed_compl
  · exact hs.inside_props.2.2.union hs.compact.isBounded

/-- If t lies inside s, the entire outside of s, including s itself,
lies outside t. Consequently the closed interior of t lies inside s. -/
theorem Jordan.region_subset (hs : Jordan s) (ht : Jordan t) (h : t ⊆ inside s) :
    inside t ∪ t ⊆ inside s := by
  have hd : Disjoint (outside s) t := (disjoint_sides s).symm.mono_right h
  have hoo : outside s ⊆ outside t :=
    (ht.which_side hs.outside_props.2.1.isPreconnected hd).resolve_left
      fun hi => hs.outside_props.2.2 (ht.inside_props.2.2.subset hi)
  have hst : Disjoint s t := disjoint_left.mpr (fun _ hx hy => (h hy).1 hx)
  obtain ⟨b, hb⟩ := hs.nonempty_frontier_outside
  have hbs := hs.frontier_outside hb
  have hbo : b ∈ outside t :=
    (ht.closure_outside (closure_mono hoo hb.1)).resolve_right (disjoint_left.mp hst hbs)
  have hso : s ⊆ outside t := (ht.which_side hs.connected.isPreconnected hst).resolve_left
    (fun hi => disjoint_left.mp (disjoint_sides t) (hi hbs) hbo)
  rw [inside_union_curve]
  have he : (inside s)ᶜ ⊆ outside t := by
    rw [← outside_union_curve]
    exact union_subset hoo hso
  simpa using compl_subset_compl.mpr he

theorem Jordan.inside_strict (hs : Jordan s) (ht : Jordan t) (h : t ⊆ inside s) :
    inside t ⊂ inside s := by
  obtain ⟨b, hb⟩ := ht.connected.nonempty
  exact ssubset_of_subset_of_ne (subset_union_left.trans (hs.region_subset ht h))
    fun he => (show b ∈ inside t from he.symm ▸ h hb).1 hb

/-- Disjoint Jordan curves whose interiors overlap are strictly nested. -/
theorem Jordan.nested (hs : Jordan s) (ht : Jordan t) (hd : Disjoint s t)
    (h : (inside s ∩ inside t).Nonempty) : s ⊆ inside t ∨ t ⊆ inside s := by
  rcases ht.which_side hs.connected.isPreconnected hd with hi | ho
  · exact Or.inl hi
  rcases hs.which_side ht.connected.isPreconnected hd.symm with hi | ho'
  · exact Or.inr hi
  obtain ⟨x, hx, hx'⟩ := h
  have hh : inside s ⊆ inside t :=
    (ht.which_side hs.inside_props.2.1.isPreconnected ((disjoint_sides s).mono_right ho')).resolve_right
      (fun hi => disjoint_left.mp (disjoint_sides t) hx' (hi hx))
  obtain ⟨b, hb⟩ := hs.nonempty_frontier_inside
  have hbs := hs.frontier_inside hb
  have hbc := ht.closure_inside (closure_mono hh hb.1)
  rw [inside_union_curve] at hbc
  exact (hbc (ho hbs)).elim

/-- Index consequence needed in §8.1, for fields with finite zero sets. -/
theorem enclosed_zero {X : Plane → Plane} (hX : ContDiff ℝ 1 X)
    (hZ : {x | X x = 0}.Finite) (hs : IsPeriodicOrbit X s) :
    ∃ x ∈ inside s, X x = 0 := by
  by_contra! h
  have reach : ∀ x ∈ {x | X x = 0}, ReachableFromInfinity s x := by
    intro x hx
    have hxs : x ∈ sᶜ := fun he => hs.ne_zero hX he hx
    exact ⟨connectedComponentIn sᶜ x, hs.isCompact.isClosed.isOpen_compl.connectedComponentIn,
      isPreconnected_connectedComponentIn, connectedComponentIn_subset _ _,
      fun hb => h x ⟨hxs, hb⟩ hx, mem_connectedComponentIn hxs⟩
  obtain ⟨f, hf, he, hn⟩ := avoid_finite hs.isCompact.isBounded hZ reach
  exact hs.no_nonvanishing_extension hX (hX.continuous.comp hf) hn (fun _ hx => congrArg X (he hx))

end Dulac.Geometry
end -- module Dulac.Geometry.Nesting

section -- module Dulac.Dynamics.PlanarCrossing



/-!
# One crossing in the plane (Lemma 8.2(i))
-/

namespace Dulac

open Set

theorem Geometry.Jordan.separatedSides {s : Set Plane} (hs : Geometry.Jordan s) :
    SeparatedSides s (Geometry.inside s) (Geometry.outside s) := by
  obtain ⟨x, hx⟩ := hs.nonempty_frontier_inside
  obtain ⟨y, hy⟩ := hs.nonempty_frontier_outside
  exact ⟨hs.inside_props.1, hs.outside_props.1, Geometry.disjoint_sides _,
    Geometry.inside_union_outside _, ⟨x, hx.1, hs.frontier_inside hx⟩,
    ⟨y, hy.1, hs.frontier_outside hy⟩⟩

/-- A planar periodic orbit of a continuously differentiable field
meets a transverse arc at most once. -/
theorem IsPeriodicOrbit.one_crossing {X : Plane → Plane} {s : Set Plane}
    (hs : IsPeriodicOrbit X s) (hX : ContDiff ℝ 1 X) {σ v : ℝ → Plane}
    {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ t ∈ I, HasDerivAt σ (v t) t) (hv : ContinuousOn v I)
    (htr : ∀ t ∈ I, det (X (σ t)) (v t) ≠ 0) : (I ∩ σ ⁻¹' s).Subsingleton := by
  have hJ : Geometry.Jordan s := hs.homeomorphic_circle hX.locallyLipschitz
  exact hJ.separatedSides.one_crossing_of_transverse hX hs hI hd hv htr

theorem IsPeriodicOrbit.one_crossing_image {X : Plane → Plane} {s : Set Plane}
    (hs : IsPeriodicOrbit X s) (hX : ContDiff ℝ 1 X) {σ v : ℝ → Plane}
    {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ t ∈ I, HasDerivAt σ (v t) t) (hv : ContinuousOn v I)
    (htr : ∀ t ∈ I, det (X (σ t)) (v t) ≠ 0) : (s ∩ σ '' I).Subsingleton := by
  rintro _ ⟨hx, a, ha, rfl⟩ _ ⟨hy, b, hb, rfl⟩
  exact congrArg σ (hs.one_crossing hX hI hd hv htr ⟨ha, hx⟩ ⟨hb, hy⟩)

end Dulac
end -- module Dulac.Dynamics.PlanarCrossing

section -- module Dulac.Geometry.Lift



/-!
# Homogenization by restriction to the affine chart (§7.1)

We specify a homogeneous lift of degree n by its values off Z = 0.
This lets us choose a common minimal degree for the three coefficients
of the Euler form without a case distinction about the leading radial term.
All the polynomials have real coefficients, but we test identities over ℂ.
-/

namespace Dulac.Geometry

open MvPolynomial Set

public abbrev Poly3 := MvPolynomial (Fin 3) ℝ

noncomputable section

public def v2 (P : Poly) (x y : ℂ) : ℂ :=
  eval₂ (algebraMap ℝ ℂ) ![x, y] P

public def v3 (F : Poly3) (x y z : ℂ) : ℂ :=
  eval₂ (algebraMap ℝ ℂ) ![x, y, z] F

public def r3 (F : Poly3) (x y z : ℝ) : ℝ :=
  MvPolynomial.eval ![x, y, z] F

theorem v2_real (P : Poly) (x y : ℝ) : v2 P x y = Dulac.eval P (x, y) := by
  have h : Complex.ofReal ∘ ![x, y] = ![(x : ℂ), (y : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  simpa only [h, v2, v3, r3, Dulac.eval, Complex.coe_algebraMap] using (eval₂_comp (algebraMap ℝ ℂ) ![x, y] P).symm

theorem v3_real (F : Poly3) (x y z : ℝ) : v3 F x y z = r3 F x y z := by
  have h : Complex.ofReal ∘ ![x, y, z] = ![(x : ℂ), (y : ℂ), (z : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  simpa only [h, v2, v3, r3, Dulac.eval, Complex.coe_algebraMap] using (eval₂_comp (algebraMap ℝ ℂ) ![x, y, z] F).symm

theorem v2_ext_zero {P : Poly} (h : ∀ x y, v2 P x y = 0) : P = 0 := by
  apply MvPolynomial.funext
  intro w
  have hw : ![w 0, w 1] = w := by
    funext i
    fin_cases i <;> rfl
  have hz := h (w 0) (w 1)
  rw [v2_real] at hz
  simpa [Dulac.eval, hw] using hz

theorem continuous_v3 {A : Type*} [TopologicalSpace A] {f g h : A → ℂ}
    (F : Poly3) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a => v3 F (f a) (g a) (h a)) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp only [v3, eval₂_C]; exact continuous_const
  | add p q hp hq =>
    simp only [v3, eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [v3, eval₂_mul, eval₂_X]
    fin_cases i
    · exact hp.mul hf
    · exact hp.mul hg
    · exact hp.mul hh

theorem eq_of_off_zero {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z ≠ 0, f z = g z) (z : ℂ) : f z = g z := by
  have hd := dense_compl_singleton (0 : ℂ)
  exact closure_minimal (show {0}ᶜ ⊆ {z | f z = g z} from h)
    (isClosed_eq hf hg) (hd z)

/-- The affine values and the homogeneous rescaling law off the equator. -/
public def Lifts (P : Poly) (n : ℕ) (F : Poly3) : Prop :=
  ∀ x y t : ℂ, t ≠ 0 → v3 F (t*x) (t*y) t = t^n * v2 P x y

variable {F G : Poly3} {P Q : Poly} {m n : ℕ}

theorem Lifts.along (h : Lifts P n F) (x y t : ℂ) :
    v3 F (t*x) (t*y) t = t^n * v2 P x y :=
  eq_of_off_zero
    (continuous_v3 F (continuous_id.mul continuous_const)
      (continuous_id.mul continuous_const) continuous_id)
    ((continuous_id.pow n).mul continuous_const) (h x y) t

theorem Lifts.chart (h : Lifts P n F) (x y z : ℂ) (hz : z ≠ 0) :
    v3 F x y z = z^n * v2 P (x/z) (y/z) := by
  simpa only [mul_div_cancel₀ _ hz] using h (x/z) (y/z) z hz

theorem Lifts.scale (h : Lifts P n F) (t x y z : ℂ) :
    v3 F (t*x) (t*y) (t*z) = t^n * v3 F x y z := by
  refine eq_of_off_zero (f := fun u => v3 F (t*x) (t*y) (t*u))
    (g := fun u => t^n * v3 F x y u)
    (continuous_v3 F continuous_const continuous_const (continuous_const.mul continuous_id))
    (continuous_const.mul (continuous_v3 F continuous_const continuous_const continuous_id)) ?_ z
  intro u hu
  have he := h.along (x/u) (y/u) (t*u)
  simp only [mul_assoc, mul_div_cancel₀ _ hu, mul_pow] at he
  rw [he, h.chart x y u hu]

theorem Lifts.raise (h : Lifts P n F) (k : ℕ) :
    Lifts P (n+k) (F * X 2 ^ k) := by
  intro x y t ht
  simp only [v3, eval₂_mul, eval₂_pow, eval₂_X]
  change v3 F (t*x) (t*y) t * t^k = _
  rw [h x y t ht, pow_add, mul_right_comm]

theorem Lifts.extend (h : Lifts P n F) (hm : n ≤ m) : ∃ G, Lifts P m G :=
  ⟨F * X 2 ^ (m-n), by simpa [Nat.add_sub_of_le hm] using h.raise (m-n)⟩

theorem exists_lift (P : Poly) : ∃ n F, Lifts P n F := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0, C a, by simp [Lifts, v2, v3]⟩
  | add p q hp hq =>
    obtain ⟨m, F, hF⟩ := hp
    obtain ⟨n, G, hG⟩ := hq
    obtain ⟨F', hF'⟩ := hF.extend (le_max_left m n)
    obtain ⟨G', hG'⟩ := hG.extend (le_max_right m n)
    refine ⟨max m n, F' + G', ?_⟩
    intro x y t ht
    simp only [v3, v2, eval₂_add, mul_add]
    exact congrArg₂ (· + ·) (hF' x y t ht) (hG' x y t ht)
  | mul_X p i hp =>
    obtain ⟨n, F, hF⟩ := hp
    refine ⟨n+1, F * X i.castSucc, ?_⟩
    intro x y t ht
    simp only [v3, v2, eval₂_mul, eval₂_X, pow_succ]
    have he := hF x y t ht
    unfold v3 v2 at he
    rw [he]
    fin_cases i <;> simp <;> ring

end
end Dulac.Geometry
end -- module Dulac.Geometry.Lift

section -- module Dulac.Geometry.Form



/-!
# The projective one-form of §7.1

We lift Q, −P and yP−xQ to the least simultaneous degree. If every
coefficient vanished identically at infinity, we could divide *all* three by Z
and lower that degree. Thus this construction also covers radial leading parts.
-/

namespace Dulac.Geometry

open MvPolynomial

noncomputable section

theorem v3_difference (F : Poly3) : ∃ G : Poly3, ∀ x y z : ℂ,
    v3 F x y z = v3 F x y 0 + z * v3 G x y z := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [v3]⟩
  | add p q hp hq =>
    obtain ⟨F, hF⟩ := hp
    obtain ⟨G, hG⟩ := hq
    refine ⟨F + G, ?_⟩
    intro x y z
    simp only [v3, eval₂_add]
    unfold v3 at hF hG
    rw [hF x y z, hG x y z]
    ring
  | mul_X p i hp =>
    obtain ⟨F, hF⟩ := hp
    fin_cases i
    · refine ⟨F * X 0, ?_⟩
      intro x y z
      simp [v3]
      unfold v3 at hF
      rw [hF x y z]
      ring
    · refine ⟨F * X 1, ?_⟩
      intro x y z
      simp [v3]
      unfold v3 at hF
      rw [hF x y z]
      ring
    · exact ⟨p, by simp [v3, mul_comm]⟩

variable {P Q : Poly} {n : ℕ} {F : Poly3}

theorem Lifts.lower (h : Lifts P (n+1) F) (hF : ∀ x y, v3 F x y 0 = 0) :
    ∃ G, Lifts P n G := by
  obtain ⟨G, hG⟩ := v3_difference F
  refine ⟨G, ?_⟩
  intro x y t ht
  apply mul_left_cancel₀ ht
  have he := h x y t ht
  rw [hG, hF, zero_add, pow_succ', mul_assoc] at he
  exact he

theorem Lifts.zero_of_degree_zero (h : Lifts P 0 F) (hF : v3 F 0 0 0 = 0) : P = 0 := by
  apply v2_ext_zero
  intro x y
  simpa [hF] using (h.along x y 0).symm

public def angular (P Q : Poly) : Poly := X 1 * P - X 0 * Q

@[simp] theorem v2_angular (P Q : Poly) (x y : ℂ) :
    v2 (angular P Q) x y = y * v2 P x y - x * v2 Q x y := by
  simp [angular, v2, eval₂_sub]

@[simp] theorem v2_neg (P : Poly) (x y : ℂ) : v2 (-P) x y = -v2 P x y := by
  simp [v2, eval₂_neg]

/-- A homogeneous form without the equator as a component of its zero set. -/
public structure Form (P Q : Poly) where
  degree : ℕ
  a : Poly3
  b : Poly3
  c : Poly3
  ha : Lifts Q degree a
  hb : Lifts (-P) degree b
  hc : Lifts (angular P Q) degree c
  atInfinity : ∃ x y, v3 a x y 0 ≠ 0 ∨ v3 b x y 0 ≠ 0 ∨ v3 c x y 0 ≠ 0

theorem form_exists (hne : P ≠ 0 ∨ Q ≠ 0) : Nonempty (Form P Q) := by
  classical
  let S : ℕ → Prop := fun n => (∃ a, Lifts Q n a) ∧ (∃ b, Lifts (-P) n b) ∧
    (∃ c, Lifts (angular P Q) n c)
  have h : ∃ n, S n := by
    obtain ⟨i, a, ha⟩ := exists_lift Q
    obtain ⟨j, b, hb⟩ := exists_lift (-P)
    obtain ⟨k, c, hc⟩ := exists_lift (angular P Q)
    exact ⟨i+j+k, ha.extend (by omega), hb.extend (by omega), hc.extend (by omega)⟩
  have hm : ∀ k, S k → Nat.find h ≤ k := fun _ hk => Nat.find_min' h hk
  have hw := Nat.find_spec h
  generalize Nat.find h = n at hm hw
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hw
  refine ⟨⟨n, a, b, c, ha, hb, hc, ?_⟩⟩
  by_contra! he
  cases n with
  | zero =>
    have hq := ha.zero_of_degree_zero (he 0 0).1
    have hp := hb.zero_of_degree_zero (he 0 0).2.1
    exact hne.elim (fun hn => hn (neg_eq_zero.mp hp)) (fun hn => hn hq)
  | succ k =>
    have hk : S k := ⟨ha.lower (fun x y => (he x y).1),
      hb.lower (fun x y => (he x y).2.1), hc.lower (fun x y => (he x y).2.2)⟩
    exact Nat.not_succ_le_self k (hm k hk)

/-- The form annihilates the Euler field, including on the equator. -/
theorem Form.euler (w : Form P Q) (x y z : ℂ) :
    x * v3 w.a x y z + y * v3 w.b x y z + z * v3 w.c x y z = 0 := by
  have hc (F : Poly3) : Continuous (v3 F x y) :=
    continuous_v3 F continuous_const continuous_const continuous_id
  refine eq_of_off_zero (f := fun u => x * v3 w.a x y u + y * v3 w.b x y u +
    u * v3 w.c x y u) (g := fun _ => 0)
    (((continuous_const.mul (hc _)).add (continuous_const.mul (hc _))).add
      (continuous_id.mul (hc _))) continuous_const ?_ z
  intro u hu
  rw [w.ha.chart _ _ _ hu, w.hb.chart _ _ _ hu, w.hc.chart _ _ _ hu,
    v2_neg, v2_angular]
  field_simp
  ring

end
end Dulac.Geometry
end -- module Dulac.Geometry.Form

section -- module Dulac.Geometry.Projective



/-!
# Finitely many projective singularities (Lemma 7.2)

Every zero of the complexified Euler form is on one of finitely many lines
through the origin. This proves finiteness on each coordinate chart and on
the real sphere. We work with representatives to avoid choosing a topology
on complex projective space.
-/

namespace Dulac.Geometry

open Set

noncomputable section

public abbrev CSpace := ℂ × ℂ × ℂ

public def cscale (t : ℂ) (v : CSpace) : CSpace := (t*v.1, t*v.2.1, t*v.2.2)

variable {P Q : Poly} {F : Poly3} {n : ℕ}

public def Form.singular (w : Form P Q) (v : CSpace) : Prop :=
  v3 w.a v.1 v.2.1 v.2.2 = 0 ∧ v3 w.b v.1 v.2.1 v.2.2 = 0 ∧ v3 w.c v.1 v.2.1 v.2.2 = 0

theorem Form.singular_scale (w : Form P Q) {v : CSpace} (hv : w.singular v) (t : ℂ) :
    w.singular (cscale t v) := by
  simp [singular, cscale, w.ha.scale, w.hb.scale, w.hc.scale, hv.1, hv.2.1, hv.2.2]

/-- Restrict a ternary polynomial to the line (1, y, 0). -/
theorem univariate_restriction (F : Poly3) :
    ∃ G : Polynomial ℂ, ∀ y, G.eval y = v3 F 1 y 0 := by
  induction F using MvPolynomial.induction_on with
  | C r => exact ⟨Polynomial.C (r : ℂ), by simp [v3]⟩
  | add p q hp hq =>
    obtain ⟨A, hA⟩ := hp
    obtain ⟨B, hB⟩ := hq
    exact ⟨A+B, by simp [hA, hB, v3]⟩
  | mul_X p i hp =>
    obtain ⟨A, hA⟩ := hp
    fin_cases i
    · exact ⟨A, by simp [hA, v3]⟩
    · exact ⟨A * Polynomial.X, by simp [hA, v3]⟩
    · exact ⟨0, by simp [v3]⟩

theorem Lifts.finite_directions (h : Lifts P n F) {x y : ℂ} (hF : v3 F x y 0 ≠ 0) :
    {u : ℂ | v3 F 1 u 0 = 0}.Finite := by
  obtain ⟨G, hG⟩ := univariate_restriction F
  have hn : G ≠ 0 := by
    intro he
    apply hF
    refine eq_of_off_zero (f := fun a => v3 F a y 0) (g := fun _ => 0)
      (continuous_v3 F continuous_id continuous_const continuous_const) continuous_const ?_ x
    intro a ha
    have hh := h.scale a 1 (y/a) 0
    simpa [mul_div_cancel₀ _ ha, ← hG, he] using hh
  exact (Polynomial.finite_setOfPred_isRoot hn).subset (fun u hu => (hG u).trans hu)

theorem Form.finite_directions (w : Form P Q) :
    {u : ℂ | w.singular (1, u, 0)}.Finite := by
  obtain ⟨x, y, h | h | h⟩ := w.atInfinity
  · exact (w.ha.finite_directions h).subset fun _ hu => hu.1
  · exact (w.hb.finite_directions h).subset fun _ hu => hu.2.1
  · exact (w.hc.finite_directions h).subset fun _ hu => hu.2.2

theorem Form.finite_lines (w : Form P Q) (h : IsRelPrime P Q) :
    ∃ S : Set CSpace, S.Finite ∧ ∀ v, w.singular v → ∃ u ∈ S, ∃ t, v = cscale t u := by
  let A := {p : ℂ × ℂ | v2 P p.1 p.2 = 0 ∧ v2 Q p.1 p.2 = 0}
  let B := {u : ℂ | w.singular (1, u, 0)}
  let i : ℂ × ℂ → CSpace := fun p => (p.1, p.2, 1)
  let j : ℂ → CSpace := fun u => (1, u, 0)
  have hA : A.Finite := finite_affine_zeros_over (A := ℂ) h
  refine ⟨insert (0, 1, 0) (i '' A ∪ j '' B),
    ((hA.image i).union (w.finite_directions.image j)).insert _, ?_⟩
  rintro ⟨x, y, z⟩ hv
  by_cases hz : z = 0
  · subst z
    by_cases hx : x = 0
    · subst x
      exact ⟨(0, 1, 0), mem_insert _ _, y, by simp [cscale]⟩
    · have hb : y/x ∈ B := by
        change w.singular (1, y/x, 0)
        simpa [cscale, div_eq_inv_mul, hx] using w.singular_scale hv x⁻¹
      exact ⟨j (y/x), mem_insert_of_mem _ (Or.inr ⟨y/x, hb, rfl⟩), x,
        by simp [cscale, j, mul_div_cancel₀ _ hx]⟩
  · have ha : (x/z, y/z) ∈ A := by
      change v2 P (x/z) (y/z) = 0 ∧ v2 Q (x/z) (y/z) = 0
      have hq : v3 w.a x y z = 0 := hv.1
      have hp : v3 w.b x y z = 0 := hv.2.1
      rw [w.ha.chart _ _ _ hz] at hq
      rw [w.hb.chart _ _ _ hz, v2_neg] at hp
      exact ⟨neg_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hz)),
        (mul_eq_zero.mp hq).resolve_left (pow_ne_zero _ hz)⟩
    exact ⟨i (x/z, y/z), mem_insert_of_mem _ (Or.inl ⟨(x/z, y/z), ha, rfl⟩), z,
      by simp [cscale, i, mul_div_cancel₀ _ hz]⟩

theorem finite_normalizers {d : ℕ} (hd : d ≠ 0) (a : ℂ) :
    {t : ℂ | t^d * a = 1}.Finite := by
  let p := Polynomial.X ^ d * Polynomial.C a - 1
  have hp : p ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval 0) h
    simp [p, hd] at he
  refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
  intro t ht
  change p.eval t = 0
  simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, show t^d * a = 1 from ht,
    sub_self]

/-- Includes each of the three affine charts (d = 1) and the complex
quadric containing the real unit sphere (d = 2). -/
theorem Form.finite_normalized (w : Form P Q) (h : IsRelPrime P Q)
    (N : CSpace → ℂ) {d : ℕ} (hd : d ≠ 0)
    (hN : ∀ t u, N (cscale t u) = t^d * N u) :
    {v | w.singular v ∧ N v = 1}.Finite := by
  obtain ⟨S, hS, hs⟩ := w.finite_lines h
  let K := fun u => (fun t => cscale t u) '' {t | t^d * N u = 1}
  have hf : (⋃ u ∈ S, K u).Finite := hS.biUnion fun u _ =>
    (finite_normalizers hd (N u)).image _
  refine hf.subset ?_
  rintro v ⟨hv, he⟩
  obtain ⟨u, hu, t, rfl⟩ := hs v hv
  exact mem_iUnion₂.mpr ⟨u, hu, t, (hN t u).symm.trans he, rfl⟩

end
end Dulac.Geometry
end -- module Dulac.Geometry.Projective

section -- module Dulac.Geometry.Sphere



/-!
# The spherical field (Proposition 7.5(i))

The sphere is the locus x²+y²+z²=1 in a product of real lines.
The product norm is used only for topology and differentiability.
-/

namespace Dulac.Geometry

open Set

public abbrev Space := ℝ × ℝ × ℝ

public def dot (v u : Space) : ℝ := v.1*u.1 + v.2.1*u.2.1 + v.2.2*u.2.2

public def sphere : Set Space := {v | dot v v = 1}

public def cross (v u : Space) : Space :=
  (v.2.1*u.2.2 - v.2.2*u.2.1, v.2.2*u.1 - v.1*u.2.2, v.1*u.2.1 - v.2.1*u.1)

theorem dot_cross (v u : Space) : dot v (cross v u) = 0 := by
  unfold dot cross
  ring

/-- Equation (7.12), in vector form. -/
theorem cross_cross (v u : Space) (hs : v ∈ sphere) (hd : dot v u = 0) :
    cross (cross v u) v = u := by
  change dot v v = 1 at hs
  unfold dot at hs hd
  apply Prod.ext
  · simp only [cross]
    linear_combination u.1 * hs - v.1 * hd
  apply Prod.ext
  · simp only [cross]
    linear_combination u.2.1 * hs - v.2.1 * hd
  · simp only [cross]
    linear_combination u.2.2 * hs - v.2.2 * hd

noncomputable section

public def complexify (v : Space) : CSpace := (v.1, v.2.1, v.2.2)

public def quadric (v : CSpace) : ℂ := v.1*v.1 + v.2.1*v.2.1 + v.2.2*v.2.2

theorem complexify_injective : Function.Injective complexify := by
  have hl : Function.LeftInverse (fun v : CSpace => (v.1.re, v.2.1.re, v.2.2.re)) complexify :=
    fun _ => rfl
  exact hl.injective

theorem quadric_scale (t : ℂ) (u : CSpace) : quadric (cscale t u) = t^2 * quadric u := by
  unfold quadric cscale
  ring

theorem quadric_real (v : Space) : quadric (complexify v) = (dot v v : ℝ) := by
  simp [quadric, complexify, dot]

public def rvalue (F : Poly3) (v : Space) : ℝ := r3 F v.1 v.2.1 v.2.2

theorem analytic_rvalue (F : Poly3) (v : Space) : AnalyticAt ℝ (rvalue F) v := by
  apply AnalyticAt.aeval_mvPolynomial (f := fun w : Space => ![w.1, w.2.1, w.2.2]) _ F
  intro i
  fin_cases i
  · exact analyticAt_fst
  · exact analyticAt_fst.comp analyticAt_snd
  · exact analyticAt_snd.comp analyticAt_snd

variable {P Q : Poly} {F : Poly3} {n : ℕ}

theorem Lifts.real_scale (h : Lifts P n F) (t : ℝ) (v : Space) :
    rvalue F (t • v) = t^n * rvalue F v := by
  have he := h.scale t v.1 v.2.1 v.2.2
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_pow, v3_real] at he
  exact Complex.ofReal_injective he

theorem Lifts.real_affine (h : Lifts P n F) (x y : ℝ) :
    rvalue F (x,y,1) = eval P (x,y) := by
  have he := h.along x y (↑(1 : ℝ))
  rw [Complex.ofReal_one, one_mul, one_mul, one_pow, one_mul, ← Complex.ofReal_one,
    v3_real, v2_real] at he
  exact Complex.ofReal_injective he

public def Form.theta (w : Form P Q) (v : Space) : Space :=
  (rvalue w.a v, rvalue w.b v, rvalue w.c v)

/-- Equation (7.6). Restrict trajectories of this ambient polynomial field to the sphere. -/
public def Form.velocity (w : Form P Q) (v : Space) : Space := cross v (w.theta v)

theorem Form.theta_scale (w : Form P Q) (t : ℝ) (v : Space) :
    w.theta (t • v) = t^w.degree • w.theta v := by
  unfold theta
  rw [w.ha.real_scale, w.hb.real_scale, w.hc.real_scale]
  rfl

theorem Form.orthogonal (w : Form P Q) (v : Space) : dot v (w.theta v) = 0 := by
  have h := w.euler v.1 v.2.1 v.2.2
  simp only [v3_real, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_zero] at h
  exact Complex.ofReal_injective h

theorem Form.tangent (w : Form P Q) (v : Space) : dot v (w.velocity v) = 0 :=
  dot_cross v (w.theta v)

theorem Form.analytic_velocity (w : Form P Q) : AnalyticOnNhd ℝ w.velocity univ := by
  intro v _
  have hx : AnalyticAt ℝ (fun u : Space => u.1) v := analyticAt_fst
  have hy : AnalyticAt ℝ (fun u : Space => u.2.1) v := analyticAt_fst.comp analyticAt_snd
  have hz : AnalyticAt ℝ (fun u : Space => u.2.2) v := analyticAt_snd.comp analyticAt_snd
  have ha := analytic_rvalue w.a v
  have hb := analytic_rvalue w.b v
  have hc := analytic_rvalue w.c v
  exact ((hy.mul hc).sub (hz.mul hb)).prod
    (((hz.mul ha).sub (hx.mul hc)).prod ((hx.mul hb).sub (hy.mul ha)))

theorem Form.velocity_eq_zero_iff (w : Form P Q) {v : Space} (hs : v ∈ sphere) :
    w.velocity v = 0 ↔ w.theta v = 0 := by
  constructor
  · intro h
    rw [← cross_cross v (w.theta v) hs (w.orthogonal v), ← velocity, h]
    simp [cross, Prod.ext_iff]
  · intro h
    simp [velocity, h, cross, Prod.ext_iff]

theorem Form.finite_zeros (w : Form P Q) (h : IsRelPrime P Q) :
    {v ∈ sphere | w.velocity v = 0}.Finite := by
  have hf := w.finite_normalized h quadric (d := 2) (by decide) quadric_scale
  refine (hf.preimage complexify_injective.injOn).subset ?_
  rintro v ⟨hs, hv⟩
  have ht := (w.velocity_eq_zero_iff hs).mp hv
  refine ⟨?_, ?_⟩
  · simpa [singular, complexify, v3_real, theta, rvalue, Prod.ext_iff] using ht
  · rw [quadric_real, show dot v v = 1 from hs, Complex.ofReal_one]

end
end Dulac.Geometry
end -- module Dulac.Geometry.Sphere

section -- module Dulac.Geometry.Projection



/-!
# Central projection (Proposition 7.5(ii))

The quotient of powers in `rate` also works when the exponent of Z
in equation (7.8) is negative.
-/

namespace Dulac.Geometry

open Set Function

noncomputable section

public def proj (v : Space) : Plane := (v.1/v.2.2, v.2.1/v.2.2)

public def jac (v u : Space) : Plane :=
  ((u.1*v.2.2 - v.1*u.2.2)/v.2.2^2, (u.2.1*v.2.2 - v.2.1*u.2.2)/v.2.2^2)

public def rate (n : ℕ) (z : ℝ) : ℝ := z^n / z^2

theorem rate_ne_zero (n : ℕ) {z : ℝ} (hz : z ≠ 0) : rate n z ≠ 0 :=
  div_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ hz)

public def affine (p : Plane) : Space := (p.1, p.2, 1)

theorem scale_affine {v : Space} (hz : v.2.2 ≠ 0) : v.2.2 • affine (proj v) = v := by
  rcases v with ⟨x, y, z⟩
  change z ≠ 0 at hz
  simp [affine, proj, mul_div_cancel₀ _ hz]

/-- Central projection is injective on each tangent plane. -/
theorem jac_inj {v u w : Space} (hs : v ∈ sphere) (hz : v.2.2 ≠ 0)
    (hu : dot v u = 0) (hw : dot v w = 0) (he : jac v u = jac v w) : u = w := by
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [jac, div_left_inj' (pow_ne_zero _ hz)] at hx hy
  change dot v v = 1 at hs
  unfold dot at hs hu hw
  have h : u.2.2 = w.2.2 := by
    linear_combination v.2.2 * (hu - hw) - v.1 * hx - v.2.1 * hy - (u.2.2 - w.2.2) * hs
  rw [h] at hx hy
  exact Prod.ext (mul_right_cancel₀ hz (sub_left_inj.mp hx))
    (Prod.ext (mul_right_cancel₀ hz (sub_left_inj.mp hy)) h)

theorem jac_cross {v u : Space} (hs : v ∈ sphere) (hu : dot v u = 0) :
    jac v (cross v u) = (-u.2.1 / v.2.2^2, u.1 / v.2.2^2) := by
  have he := cross_cross v u hs hu
  have hx := congrArg (fun q : Space => q.2.1) he
  have hy := congrArg (fun q : Space => q.1) he
  simp only [cross] at hx hy
  apply Prod.ext
  · simp only [jac, cross]
    congr 1
    linear_combination -hx
  · simp only [jac, cross]
    congr 1
    linear_combination hy

variable {P Q : Poly}

theorem Form.jac_velocity (w : Form P Q) {v : Space} (hs : v ∈ sphere) (hz : v.2.2 ≠ 0) :
    jac v (w.velocity v) = rate w.degree v.2.2 • field P Q (proj v) := by
  have he := w.theta_scale v.2.2 (affine (proj v))
  rw [scale_affine hz] at he
  rw [velocity, jac_cross hs (w.orthogonal v), he]
  simp only [theta, affine, w.ha.real_affine, w.hb.real_affine, rate, field]
  simp [eval, div_mul_eq_mul_div]

variable {γ : ℝ → Space} {u : Space} {t : ℝ}

theorem deriv_components (h : HasDerivAt γ u t) :
    HasDerivAt (fun a => (γ a).1) u.1 t ∧ HasDerivAt (fun a => (γ a).2.1) u.2.1 t ∧
    HasDerivAt (fun a => (γ a).2.2) u.2.2 t := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using h.hasFDerivAt.fst.hasDerivAt
  · simpa using h.hasFDerivAt.snd.fst.hasDerivAt
  · simpa using h.hasFDerivAt.snd.snd.hasDerivAt

theorem proj_deriv (h : HasDerivAt γ u t) (hz : (γ t).2.2 ≠ 0) :
    HasDerivAt (proj ∘ γ) (jac (γ t) u) t := by
  obtain ⟨hx, hy, hz'⟩ := deriv_components h
  exact (hx.fun_div hz' hz).prodMk (hy.fun_div hz' hz)

theorem radial_deriv (h : HasDerivAt γ u t) :
    HasDerivAt (fun a => dot (γ a) (γ a)) (2 * dot (γ t) u) t := by
  obtain ⟨hx, hy, hz⟩ := deriv_components h
  have hh := HasDerivAt.add (HasDerivAt.add (hx.mul hx) (hy.mul hy)) (hz.mul hz)
  exact hh.congr_deriv (by unfold dot; ring)

theorem tangent_of_sphere (h : HasDerivAt γ u t) (hs : ∀ a, γ a ∈ sphere) :
    dot (γ t) u = 0 := by
  have he : (fun a => dot (γ a) (γ a)) = fun _ => 1 := funext hs
  have hd := radial_deriv h
  rw [he] at hd
  exact (mul_eq_zero.mp (hd.unique (hasDerivAt_const t 1))).resolve_left two_ne_zero

theorem Form.deriv_project (w : Form P Q) (h : HasDerivAt γ (w.velocity (γ t)) t)
    (hs : γ t ∈ sphere) (hz : (γ t).2.2 ≠ 0) :
    HasDerivAt (proj ∘ γ) (rate w.degree (γ t).2.2 • field P Q (proj (γ t))) t := by
  rw [← w.jac_velocity hs hz]
  exact proj_deriv h hz

end
end Dulac.Geometry
end -- module Dulac.Geometry.Projection

section -- module Dulac.Geometry.Hemisphere



/-!
# The upper hemisphere as an analytic chart on the sphere
-/

namespace Dulac.Geometry

open Set Function

noncomputable section

theorem isCompact_sphere : IsCompact sphere := by
  have hc : IsClosed sphere := isClosed_eq (by unfold dot; fun_prop) continuous_const
  let J := Icc (-1 : ℝ) 1
  have hJ : IsCompact J := isCompact_Icc
  apply (hJ.prod (hJ.prod hJ)).of_isClosed_subset hc
  rintro ⟨x,y,z⟩ hs
  change x*x+y*y+z*z = 1 at hs
  change (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) ∧ (-1 ≤ z ∧ z ≤ 1)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

public def upper : Set Space := {v ∈ sphere | 0 < v.2.2}

public def weight (p : Plane) := 1 + p.1^2 + p.2^2

theorem weight_pos (p : Plane) : 0 < weight p := by unfold weight; positivity

/-- Positive reciprocal square root, expressed using log for analyticity. -/
public def height (p : Plane) := Real.exp (-(Real.log (weight p)) / 2)

theorem height_pos (p : Plane) : 0 < height p := Real.exp_pos _

theorem height_square (p : Plane) : height p ^ 2 = (weight p)⁻¹ := by
  unfold height
  rw [pow_two, ← Real.exp_add, add_halves, Real.exp_neg, Real.exp_log (weight_pos p)]

theorem analytic_height (p : Plane) : AnalyticAt ℝ height p := by
  have h : AnalyticAt ℝ weight p :=
    (analyticAt_const.add (analyticAt_fst.pow 2)).add (analyticAt_snd.pow 2)
  have hlog : AnalyticAt ℝ (fun u => Real.log (weight u)) p := (analyticAt_log (weight_pos p)).comp h
  have hdiv : AnalyticAt ℝ (fun u => -Real.log (weight u) / 2) p := hlog.neg.div_const
  exact hdiv.rexp'

public def embed (p : Plane) : Space := (height p * p.1, height p * p.2, height p)

theorem analytic_embed (p : Plane) : AnalyticAt ℝ embed p :=
  ((analytic_height p).mul analyticAt_fst).prod
    (((analytic_height p).mul analyticAt_snd).prod (analytic_height p))

theorem analytic_proj {v : Space} (hz : v.2.2 ≠ 0) : AnalyticAt ℝ proj v := by
  have hx : AnalyticAt ℝ (fun u : Space => u.1) v := analyticAt_fst
  have hy : AnalyticAt ℝ (fun u : Space => u.2.1) v := analyticAt_fst.comp analyticAt_snd
  have hz' : AnalyticAt ℝ (fun u : Space => u.2.2) v := analyticAt_snd.comp analyticAt_snd
  exact (hx.div hz' hz).prod (hy.div hz' hz)

theorem embed_upper (p : Plane) : embed p ∈ upper := by
  refine ⟨?_, height_pos p⟩
  change dot (embed p) (embed p) = 1
  calc
    _ = height p ^ 2 * weight p := by unfold dot embed weight; ring
    _ = 1 := by rw [height_square, inv_mul_cancel₀ (weight_pos p).ne']

@[simp] theorem proj_embed (p : Plane) : proj (embed p) = p := by
  simp [proj, embed, (height_pos p).ne']

theorem embed_injective : Injective embed := LeftInverse.injective proj_embed

theorem height_proj {v : Space} (hv : v ∈ upper) : height (proj v) = v.2.2 := by
  have hs : dot v v = 1 := hv.1
  unfold dot at hs
  have hz : 0 < v.2.2 := hv.2
  have hw : weight (proj v) = (v.2.2 ^ 2)⁻¹ := by
    simp only [weight, proj]
    field_simp
    nlinarith only [hs]
  have he := height_square (proj v)
  rw [hw, inv_inv] at he
  nlinarith [height_pos (proj v)]

theorem embed_proj {v : Space} (hv : v ∈ upper) : embed (proj v) = v := by
  have hz : v.2.2 ≠ 0 := hv.2.ne'
  unfold embed
  rw [height_proj hv]
  simp [proj, mul_div_cancel₀ _ hz]

theorem proj_injOn : InjOn proj upper :=
  fun _ hx _ hy he => (embed_proj hx).symm.trans ((congrArg embed he).trans (embed_proj hy))

theorem rate_height_pos (n : ℕ) (p : Plane) : 0 < rate n (height p) :=
  div_pos (pow_pos (height_pos p) _) (pow_pos (height_pos p) _)

theorem rate_height_continuous (n : ℕ) : Continuous (fun p => rate n (height p)) := by
  have hc : Continuous height := continuous_iff_continuousAt.mpr fun p =>
    (analytic_height p).continuousAt
  exact (hc.pow n).div (hc.pow 2) (fun p => pow_ne_zero 2 (height_pos p).ne')

variable {P Q : Poly} {γ : ℝ → Plane} {t : ℝ}

theorem Form.deriv_embed (w : Form P Q)
    (hγ : HasDerivAt γ (rate w.degree (height (γ t)) • field P Q (γ t)) t) :
    HasDerivAt (embed ∘ γ) (w.velocity (embed (γ t))) t := by
  have hd := ((analytic_embed (γ t)).differentiableAt.comp t hγ.differentiableAt).hasDerivAt
  have hu := embed_upper (γ t)
  have ht := tangent_of_sphere hd (fun a => (embed_upper (γ a)).1)
  have hp := proj_deriv hd hu.2.ne'
  have he : proj ∘ (embed ∘ γ) = γ := funext fun a => proj_embed (γ a)
  rw [he] at hp
  have hj := w.jac_velocity hu.1 hu.2.ne'
  rw [proj_embed] at hj
  have h := jac_inj hu.1 hu.2.ne' ht (w.tangent _) ((hp.unique hγ).trans hj.symm)
  exact hd.congr_deriv h

end
end Dulac.Geometry
end -- module Dulac.Geometry.Hemisphere

section -- module Dulac.TimeChange.Clock



/-!
# Changing the time variable on a closed trajectory

A continuous nowhere-zero periodic function has a global primitive with a differentiable
inverse. The increment of the primitive over one period is constant and nonzero.
The negative case corresponds to reversing the direction of time.
-/

namespace Dulac

open Function

private theorem positive_clock {f : ℝ → ℝ} {T : ℝ} (hf : Continuous f)
    (hT : 0 < T) (hper : Periodic f T) (hpos : ∀ t, 0 < f t) :
    ∃ g : ℝ → ℝ, Surjective g ∧ (∀ t, HasDerivAt g (f (g t))⁻¹ t) ∧
      ∃ S : ℝ, 0 < S ∧ ∀ t, g (t + S) = g t + T := by
  let F := fun t : ℝ => ∫ u in 0..t, f u
  have hD (t : ℝ) : HasDerivAt F (f t) t := (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hmono : StrictMono F := strictMono_of_hasDerivAt_pos hD hpos
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  have hS : 0 < F T := by
    simpa only [F, intervalIntegral.integral_same] using hmono hT
  have hsurj : Surjective F := hc.surjective
    (hper.tendsto_atTop_intervalIntegral_of_pos hS hT)
    (hper.tendsto_atBot_intervalIntegral_of_pos hS hT)
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective F hsurj
  have he (t : ℝ) : F (e.symm t) = t := e.apply_symm_apply t
  refine ⟨e.symm, e.symm.surjective, ?_, F T, hS, ?_⟩
  · intro t
    exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hD (e.symm t))
      (hpos (e.symm t)).ne' (Filter.Eventually.of_forall he)
  · intro t
    apply hmono.injective
    rw [he]
    have h : F (e.symm t + T) = F (e.symm t) + F T := by
      simpa only [F, zero_add] using
        hper.intervalIntegral_add_eq_add 0 (e.symm t) hf.intervalIntegrable
    rw [h, he]

/-- Inverse change of time, allowing the increment `S` to be negative. -/
theorem periodic_clock {f : ℝ → ℝ} {T : ℝ} (hf : Continuous f)
    (hT : 0 < T) (hper : Periodic f T) (hnz : ∀ t, f t ≠ 0) :
    ∃ g : ℝ → ℝ, Surjective g ∧ (∀ t, HasDerivAt g (f (g t))⁻¹ t) ∧
      ∃ S : ℝ, S ≠ 0 ∧ ∀ t, g (t + S) = g t + T := by
  by_cases hp : ∀ t, 0 < f t
  · obtain ⟨g, hg, hd, S, hS, hgS⟩ := positive_clock hf hT hper hp
    exact ⟨g, hg, hd, S, hS.ne', hgS⟩
  · push Not at hp
    obtain ⟨t₀, ht₀⟩ := hp
    have hn (t : ℝ) : f t < 0 := by
      by_contra! ht
      obtain ⟨u, hu⟩ := intermediate_value_univ t₀ t hf ⟨ht₀, ht⟩
      exact hnz u hu
    have hper' : Periodic (fun t => -f t) T := fun t => congrArg Neg.neg (hper t)
    obtain ⟨g, hg, hd, S, hS, hgS⟩ :=
      positive_clock hf.neg hT hper' (fun t => neg_pos.mpr (hn t))
    refine ⟨fun t => g (-t), ?_, ?_, -S, neg_ne_zero.mpr hS.ne', ?_⟩
    · intro t
      obtain ⟨u, hu⟩ := hg t
      exact ⟨-u, by simpa only [neg_neg] using hu⟩
    · intro t
      simpa only [comp_def, Pi.neg_apply, id_eq, inv_neg, mul_neg, mul_one, neg_neg] using
        (hd (-t)).comp t (hasDerivAt_id t).neg
    · intro t
      simpa only [neg_add, neg_neg] using hgS (-t)

end Dulac
end -- module Dulac.TimeChange.Clock

section -- module Dulac.TimeChange.Orbit



/-!
# Orbit images and time changes

To change the speed of traversal of a periodic trajectory it suffices that the
factor be continuous and nonzero *on the trajectory*. For the transfer of
isolation we impose the same conditions on an open neighbourhood.
-/

namespace Dulac

open Function Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : E → E} {s U : Set E} {f : E → ℝ}

/-- Removing a continuous nonvanishing scalar factor preserves periodic orbit images. -/
theorem IsPeriodicOrbit.of_smul (hs : IsPeriodicOrbit X s)
    (hf : ContinuousOn f s) (hn : ∀ x ∈ s, f x ≠ 0)
    (hXY : ∀ x ∈ s, X x = f x • Y x) : IsPeriodicOrbit Y s := by
  obtain ⟨γ, hγ, ⟨T, hT, hp⟩, ⟨a, b, hab⟩, hs⟩ := hs
  have hm (t : ℝ) : γ t ∈ s := hs ▸ mem_range_self t
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨g, hg, hd, S, hS, hgS⟩ := periodic_clock (hf.comp_continuous hc hm) hT
    (fun t => congrArg f (hp t)) (fun t => hn _ (hm t))
  refine ⟨γ ∘ g, ?_, ?_, ?_, (hg.range_comp γ).trans hs⟩
  · intro t
    have h := (hγ (g t)).scomp t (hd t)
    rw [hXY _ (hm (g t))] at h
    simpa only [comp_apply, inv_smul_smul₀ (hn _ (hm (g t)))] using h
  · have hper : Periodic (γ ∘ g) S := by
      intro t
      rw [comp_apply, comp_apply, hgS, hp]
    rcases lt_or_gt_of_ne hS with hn | hp
    · exact ⟨-S, neg_pos.mpr hn, hper.neg⟩
    · exact ⟨S, hp, hper⟩
  · obtain ⟨u, hu⟩ := hg a
    obtain ⟨v, hv⟩ := hg b
    exact ⟨u, v, by simpa only [comp_apply, hu, hv] using hab⟩

/-- Multiplying by the factor preserves the same orbit images. -/
theorem IsPeriodicOrbit.smul (hs : IsPeriodicOrbit X s)
    (hf : ContinuousOn f s) (hn : ∀ x ∈ s, f x ≠ 0)
    (hYX : ∀ x ∈ s, Y x = f x • X x) : IsPeriodicOrbit Y s := by
  apply hs.of_smul (hf.inv₀ hn) (fun x hx => inv_ne_zero (hn x hx))
  intro x hx
  simp only [Pi.inv_apply, hYX x hx, inv_smul_smul₀ (hn x hx)]

/-- On an open set where the two fields differ by a continuous, nonvanishing
factor, every isolated periodic orbit of the first is isolated for the second. -/
theorem IsLimitCycle.of_smul_on (hs : IsLimitCycle X s)
    (ho : IsOpen U) (hsU : s ⊆ U) (hf : ContinuousOn f U) (hn : ∀ x ∈ U, f x ≠ 0)
    (hXY : ∀ x ∈ U, X x = f x • Y x) : IsLimitCycle Y s := by
  obtain ⟨hs, V, hV, hsV, huniq⟩ := hs
  refine ⟨hs.of_smul (hf.mono hsU) (fun x hx => hn x (hsU hx))
    (fun x hx => hXY x (hsU hx)), V ∩ U, hV.inter ho, subset_inter hsV hsU, ?_⟩
  intro s' hs' hs'VU
  have hs'U : s' ⊆ U := hs'VU.trans inter_subset_right
  exact huniq _ (hs'.smul (hf.mono hs'U) (fun x hx => hn x (hs'U hx))
    (fun x hx => hXY x (hs'U hx))) (hs'VU.trans inter_subset_left)

end Dulac
end -- module Dulac.TimeChange.Orbit

section -- module Dulac.TimeChange



/-!
# Affine saturation (Lemma 7.1)

The original periodic orbit avoids the zero locus of the common factor by ODE
uniqueness. Its complement is the open set where the local time change works
in both directions. This gives an inclusion between the sets of limit cycles.
-/

namespace Dulac

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : E → E} {s : Set E} {f : E → ℝ}

/-- For a continuously differentiable field, every limit cycle survives removal
of *any* continuous scalar factor, even one that vanishes elsewhere. -/
theorem IsLimitCycle.of_smul (hs : IsLimitCycle X s) (hX : ContDiff ℝ 1 X)
    (hf : Continuous f) (hXY : ∀ x, X x = f x • Y x) : IsLimitCycle Y s := by
  have hn : s ⊆ {x | f x ≠ 0} := by
    intro x hx hz
    exact hs.1.ne_zero hX hx (by rw [hXY, hz, zero_smul])
  exact hs.of_smul_on (isOpen_ne_fun hf continuous_const) hn hf.continuousOn
    (fun _ hx => hx) (fun x _ => hXY x)

theorem field_mul (g P Q : Poly) (z : Plane) :
    field (g * P) (g * Q) z = eval g z • field P Q z := by
  simp only [field, eval, map_mul]
  rfl

/-- Lemma 7.1 for an arbitrary common factor. -/
theorem limitCycles_mul_subset (g P Q : Poly) :
    limitCycles (field (g * P) (g * Q)) ⊆ limitCycles (field P Q) :=
  fun _ hs => IsLimitCycle.of_smul hs (contDiff_field _ _) (contDiff_eval g).continuous
    (field_mul g P Q)

/-- Factorization with relatively prime quotients. For the zero field one may
choose the two quotients to be one. -/
theorem exists_saturation (P Q : Poly) :
    ∃ g p q : Poly, P = g * p ∧ Q = g * q ∧ IsRelPrime p q := by
  let := UniqueFactorizationMonoid.toGCDMonoid Poly
  obtain ⟨p, q, hp, hq, hr⟩ := extract_gcd P Q
  exact ⟨gcd P Q, p, q, hp, hq, gcd_isUnit_iff_isRelPrime.mp hr⟩

/-- Reduction of Theorem 1.1 to relatively prime coefficients. -/
theorem dulacFiniteness_of_relPrime
    (h : ∀ P Q : Poly, IsRelPrime P Q → (limitCycles (field P Q)).Finite) :
    DulacFiniteness := by
  intro P Q
  obtain ⟨g, p, q, rfl, rfl, hpq⟩ := exists_saturation P Q
  exact (h p q hpq).subset (limitCycles_mul_subset g p q)

end Dulac
end -- module Dulac.TimeChange

section -- module Dulac.Geometry.Compactification



/-!
# Lifting limit cycles (Proposition 7.5(v))

The spherical cycles are isolated relative to the sphere. Requiring isolation
also among trajectories at other radii would be inappropriate for a homogeneous
ambient field.
-/

open Set Function

namespace Dulac

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The isolated periodic trajectories in a prescribed phase space. -/
public def limitCyclesIn (X : E → E) (M : Set E) : Set (Set E) :=
  {s | IsPeriodicOrbit X s ∧ s ⊆ M ∧ ∃ U : Set E, IsOpen U ∧ s ⊆ U ∧
    ∀ s', IsPeriodicOrbit X s' → s' ⊆ M → s' ⊆ U → s' = s}

theorem IsPeriodicOrbit.image_of_deriv {X : E → E} {Y : F → F} {s : Set E} {f : E → F}
    (hs : IsPeriodicOrbit X s) (hf : InjOn f s)
    (h : ∀ (γ : ℝ → E) (t : ℝ), γ t ∈ s → HasDerivAt γ (X (γ t)) t →
      HasDerivAt (f ∘ γ) (Y (f (γ t))) t) : IsPeriodicOrbit Y (f '' s) := by
  obtain ⟨γ, hγ, ⟨T, hT, hp⟩, ⟨a, b, hab⟩, rfl⟩ := hs
  refine ⟨f ∘ γ, fun t => h γ t (mem_range_self t) (hγ t),
    ⟨T, hT, fun t => congrArg f (hp t)⟩, ?_, range_comp f γ⟩
  exact ⟨a, b, fun he => hab (hf (mem_range_self a) (mem_range_self b) he)⟩

namespace Geometry

noncomputable section

variable {P Q : Poly}

public def Form.chartVelocity (w : Form P Q) (p : Plane) :=
  rate w.degree (height p) • field P Q p

theorem Form.orbit_embed (w : Form P Q) {s : Set Plane} (hs : IsPeriodicOrbit (field P Q) s) :
    IsPeriodicOrbit w.velocity (embed '' s) := by
  have h : IsPeriodicOrbit w.chartVelocity s :=
    hs.smul (rate_height_continuous w.degree).continuousOn
      (fun p _ => (rate_height_pos w.degree p).ne') (fun _ _ => rfl)
  exact h.image_of_deriv embed_injective.injOn (fun _ _ _ hγ => w.deriv_embed hγ)

theorem Form.orbit_proj (w : Form P Q) {s : Set Space} (hs : IsPeriodicOrbit w.velocity s)
    (hu : s ⊆ upper) : IsPeriodicOrbit (field P Q) (proj '' s) := by
  have h : IsPeriodicOrbit w.chartVelocity (proj '' s) := by
    refine hs.image_of_deriv (proj_injOn.mono hu) ?_
    intro γ t ht hγ
    have hv := hu ht
    unfold chartVelocity
    rw [height_proj hv]
    exact w.deriv_project hγ hv.1 hv.2.ne'
  exact h.of_smul (rate_height_continuous w.degree).continuousOn
    (fun p _ => (rate_height_pos w.degree p).ne') (fun _ _ => rfl)

theorem embed_image_proj {s : Set Space} (hs : s ⊆ upper) : embed '' (proj '' s) = s := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rwa [embed_proj (hs hv)]
  · intro v hv
    exact ⟨_, ⟨v, hv, rfl⟩, embed_proj (hs hv)⟩

public def Form.upperCycles (w : Form P Q) : Set (Set Space) :=
  {s ∈ limitCyclesIn w.velocity sphere | s ⊆ upper}

theorem Form.cycle_embed (w : Form P Q) {s : Set Plane} (hs : IsLimitCycle (field P Q) s) :
    embed '' s ∈ w.upperCycles := by
  obtain ⟨hs, U, hU, hsU, hi⟩ := hs
  let H := {v : Space | 0 < v.2.2}
  have ho : IsOpen H := isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have hc : ContinuousOn proj H := fun v hv =>
    (analytic_proj (show 0 < v.2.2 from hv).ne').continuousAt.continuousWithinAt
  have hu : embed '' s ⊆ upper := by rintro _ ⟨p, _, rfl⟩; exact embed_upper p
  refine ⟨⟨w.orbit_embed hs, fun _ hv => (hu hv).1, H ∩ proj ⁻¹' U,
    hc.isOpen_inter_preimage ho hU, ?_, ?_⟩, hu⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(embed_upper p).2, by simpa using hsU hp⟩
  · intro K hK hKs hKu
    have hup : K ⊆ upper := fun _ hv => ⟨hKs hv, (hKu hv).1⟩
    have he := hi _ (w.orbit_proj hK hup) (image_subset_iff.mpr fun _ hv => (hKu hv).2)
    rw [← embed_image_proj hup, he]

theorem Form.finite_of_upper (w : Form P Q) (h : w.upperCycles.Finite) :
    (limitCycles (field P Q)).Finite := by
  refine (h.image (fun s => proj '' s)).subset ?_
  intro s hs
  exact ⟨embed '' s, w.cycle_embed hs, by simp [← image_comp]⟩

/-- Reduction of Theorem 1.1 to the sphere fields with finite projective singular set. -/
theorem dulacFiniteness_of_upper
    (h : ∀ (P Q : Poly), IsRelPrime P Q → ∀ w : Form P Q, w.upperCycles.Finite) :
    DulacFiniteness := by
  apply dulacFiniteness_of_relPrime
  intro P Q hpq
  by_cases hn : P ≠ 0 ∨ Q ≠ 0
  · obtain ⟨w⟩ := form_exists hn
    exact w.finite_of_upper (h P Q hpq w)
  · push Not at hn
    obtain ⟨rfl, rfl⟩ := hn
    have hz : field 0 0 = fun _ => 0 := by funext p; simp [field, eval, Prod.ext_iff]
    rw [hz, limitCycles_zero]
    exact finite_empty

end
end Geometry
end Dulac
end -- module Dulac.Geometry.Compactification

section -- module Dulac.Dynamics.Transitions



/-!
# Composition of transitions in the physical phase space

A positive-time passage can be concatenated with a second one. Near
isolated cycles we only need an analytic extension of the endpoint
and control of the intervening trajectory in arbitrary open
neighbourhoods of the cycle.
-/

namespace Dulac.Surface

open Set Filter Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {D U : Set E} {x y z : E} {f g : E → E}

/-- A trajectory of positive duration, contained in the indicated set. -/
public def Runs (X : E → E) (D : Set E) (x y : E) : Prop :=
  ∃ (T : ℝ) (γ : ℝ → E), 0 < T ∧ γ 0 = x ∧ γ T = y ∧
    ∀ t ∈ Icc 0 T, HasDerivAt γ (X (γ t)) t ∧ γ t ∈ D

theorem Runs.start (h : Runs X D x y) : x ∈ D := by
  obtain ⟨T, γ, hT, rfl, _, h⟩ := h
  exact (h 0 (left_mem_Icc.mpr hT.le)).2

theorem Runs.stop (h : Runs X D x y) : y ∈ D := by
  obtain ⟨T, γ, hT, _, rfl, h⟩ := h
  exact (h T (right_mem_Icc.mpr hT.le)).2

theorem Runs.closed (h : Runs X D x x) (hn : X x ≠ 0) :
    ∃ s, IsPeriodicOrbit X s ∧ s ⊆ D ∧ x ∈ s := by
  obtain ⟨T, γ, hT, rfl, he, h⟩ := h
  exact ⟨γ '' Ico 0 T, periodicOrbit_of_closed hT he (fun t ht => (h t ht).1) hn,
    image_subset_iff.mpr fun t ht => (h t (Ico_subset_Icc_self ht)).2,
    mem_image_of_mem _ (left_mem_Ico.mpr hT)⟩

theorem Runs.trans (h : Runs X D x y) (k : Runs X D y z) : Runs X D x z := by
  obtain ⟨a, u, ha, h₀, h₁, hu⟩ := h
  obtain ⟨b, v, hb, h₂, h₃, hv⟩ := k
  let w (t : ℝ) := if t ≤ a then u t else v (t-a)
  have hl {t : ℝ} (ht : t ≤ a) : w t = u t := if_pos ht
  have hr {t : ℝ} (ht : a ≤ t) : w t = v (t-a) := by
    rcases ht.eq_or_lt with rfl | ht'
    · rw [hl le_rfl, sub_self, h₁, h₂]
    · exact if_neg ht'.not_ge
  have hshift (t : ℝ) (ht : t ∈ Icc a (a+b)) :
      HasDerivAt (fun s => v (s-a)) (X (w t)) t ∧ w t ∈ D := by
    rw [hr ht.1]
    have hd := hv (t-a) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    exact ⟨hd.1.comp_sub_const t a, hd.2⟩
  refine ⟨a+b,w,add_pos ha hb,(hl ha.le).trans h₀,?_,?_⟩
  · rw [hr (le_add_of_nonneg_right hb.le), add_sub_cancel_left, h₃]
  intro t ht
  rcases lt_trichotomy t a with hta | rfl | hat
  · rw [hl hta.le]
    obtain ⟨hd, hm⟩ := hu t ⟨ht.1,hta.le⟩
    exact ⟨hd.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hta) fun _ h => hl h.le), hm⟩
  · obtain ⟨hd, hm⟩ := hshift t ⟨le_rfl,ht.2⟩
    have hright : HasDerivWithinAt w (X (w t)) (Ici t) t :=
      hd.hasDerivWithinAt.congr_of_mem (fun _ h => hr h) (mem_Ici.mpr le_rfl)
    have hleft : HasDerivWithinAt w (X (w t)) (Iic t) t := by
      rw [hl le_rfl]
      exact (hu t ⟨ht.1,le_rfl⟩).1.hasDerivWithinAt.congr_of_mem (fun _ h => hl h) (mem_Iic.mpr le_rfl)
    exact ⟨(hleft.union hright).hasDerivAt (by simp),hm⟩
  · obtain ⟨hd, hm⟩ := hshift t ⟨hat.le,ht.2⟩
    exact ⟨hd.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hat) fun _ h => hr h.le), hm⟩

/-- Local analytic continuation of an orbital passage. At nearby
points on physical periodic trajectories the map preserves that
trajectory. Perturbed physical points follow an actual trajectory
arbitrarily close to the selected orbit. -/
public structure Transition (X : E → E) (D : Set E) (x y : E) (f : E → E) : Prop where
  base : f x = y
  analytic : AnalyticAt ℝ f x
  follows : ∀ᶠ w in 𝓝 x, ∀ s, IsPeriodicOrbit X s → s ⊆ D → w ∈ s →
    f w ∈ s ∧ ∀ U, IsOpen U → s ⊆ U → ∀ᶠ u in 𝓝 w, u ∈ D → Runs X (D ∩ U) u (f u)

theorem Transition.trans [CompleteSpace E] (h : Transition X D x y f)
    (k : Transition X D y z g) : Transition X D x z (g ∘ f) := by
  have ht : Tendsto f (𝓝 x) (𝓝 y) := h.base ▸ h.analytic.continuousAt.tendsto
  refine ⟨(congrArg g h.base).trans k.base, k.analytic.comp_of_eq h.analytic h.base, ?_⟩
  filter_upwards [h.follows, ht.eventually k.follows, h.analytic.eventually_analyticAt]
    with w hf hg han s hs hD hw
  obtain ⟨hm, h₁⟩ := hf s hs hD hw
  obtain ⟨hm', h₂⟩ := hg s hs hD hm
  refine ⟨hm', fun U ho hu => ?_⟩
  filter_upwards [h₁ U ho hu, han.continuousAt.tendsto.eventually (h₂ U ho hu)] with u h₁' h₂' hmem
  exact (h₁' hmem).trans (h₂' (h₁' hmem).stop.1)

end Dulac.Surface
end -- module Dulac.Dynamics.Transitions

section -- module Dulac.Periodic.Variation



/-!
# The variational equation for analytic families

The derivative of a family of solutions in its parameter
direction solves the linearized equation. Uniqueness follows
by adjoining the variational vector to the original state.
-/

namespace Dulac.Periodic

open Filter Set Function
open scoped Topology ContDiff

noncomputable section

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {u : A × ℝ → E} {p : A} {t : ℝ}

public def variation (u : A × ℝ → E) (p v : A) (t : ℝ) := fderiv ℝ u (p,t) (v,0)

theorem variation_eq (h : DifferentiableAt ℝ u (p,t)) (v : A) :
    variation u p v t = fderiv ℝ (fun q => u (q,t)) p v := by
  have he := (h.hasFDerivAt.comp p ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const t p))).fderiv
  exact (congrArg (fun l : A →L[ℝ] E => l v) he).symm

theorem time_derivative (h : DifferentiableAt ℝ u (p,t)) :
    HasDerivAt (fun s => u (p,s)) (fderiv ℝ u (p,t) (0,1)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t p).prodMk (hasDerivAt_id' t))

variable [CompleteSpace E] {X : E → E}

theorem variation_derivative (v : A) (hX : DifferentiableAt ℝ X (u (p,t)))
    (hu : ∀ᶠ q in 𝓝 p, AnalyticAt ℝ u (q,t) ∧ HasDerivAt (fun s => u (q,s)) (X (u (q,t))) t) :
    HasDerivAt (variation u p v) (fderiv ℝ X (u (p,t)) (variation u p v t)) t := by
  have h := hu.self_of_nhds.1
  let K (w x : A × ℝ) := fderiv ℝ u x w
  have hK (w : A × ℝ) : HasFDerivAt (K w)
      ((ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ (fderiv ℝ u) (p,t))) (p,t) :=
    (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp _ h.fderiv.differentiableAt.hasFDerivAt
  have he : (fun q => K (0,1) (q,t)) =ᶠ[𝓝 p] (fun q => X (u (q,t))) :=
    hu.mono fun _ h => (time_derivative h.1.differentiableAt).unique h.2
  have h₁ := (hK (0,1)).comp p ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const t p))
  have h₂ := (hX.hasFDerivAt.comp _ h.differentiableAt.hasFDerivAt).comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const t p))
  have hv := congrArg (fun l : A →L[ℝ] E => l v) (h₁.unique (h₂.congr_of_eventuallyEq he))
  have ht := (hK (v,0)).comp_hasDerivAt t ((hasDerivAt_const t p).prodMk (hasDerivAt_id' t))
  refine ht.congr_deriv ?_
  exact ((h.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega (0,1) (v,0)).trans hv

theorem variation_unique {T : ℝ} {γ f g : ℝ → E}
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (X (γ t)) t ∧ AnalyticAt ℝ X (γ t))
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (fderiv ℝ X (γ t) (f t)) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (fderiv ℝ X (γ t) (g t)) t)
    (h₀ : f 0 = g 0) : EqOn f g (Icc 0 T) := by
  let H (q : ℝ × (E × E)) := (X q.2.1,fderiv ℝ X q.2.1 q.2.2)
  have hsol {k : ℝ → E} (h : ∀ t ∈ Icc 0 T, HasDerivAt k (fderiv ℝ X (γ t) (k t)) t) :
      ∀ t ∈ Icc 0 T, GermFlow.Solution H 0 (fun s => (γ s,k s)) t := by
    intro t ht
    obtain ⟨hd,hX⟩ := hγ t ht
    have ha : AnalyticAt ℝ (fun q : ℝ × (E × E) => q.2.1) (0,(γ t,k t)) :=
      analyticAt_fst.comp analyticAt_snd
    have hb : AnalyticAt ℝ (fun q : ℝ × (E × E) => q.2.2) (0,(γ t,k t)) :=
      analyticAt_snd.comp analyticAt_snd
    exact ⟨hd.prodMk (h t ht),(hX.comp_of_eq ha rfl).prod
      (((hX.fderiv.comp_of_eq ha rfl).contDiffAt (n := ω)).clm_apply hb.contDiffAt).analyticAt⟩
  have he := GermFlow.Solution.unique (hsol hf) (hsol hg) (Prod.ext rfl h₀)
  exact fun _ ht => congrArg Prod.snd (he ht)

end
end Dulac.Periodic
end -- module Dulac.Periodic.Variation

section -- module Hilbert16.Rescale



/-!
# Moving a finite collection of limit cycles into a fixed square

Theorem 3.16, Step 2. We take the open unit ball in the product norm as
the square, so the coordinate change is a dilation about the origin.
-/

open Set Dulac

namespace Hilbert16

noncomputable section

lemma eval_plane_monomial (u : Fin 2 →₀ ℕ) (c : ℝ) (z : Plane) :
    eval (MvPolynomial.monomial u c) z = c * (z.1 ^ u 0 * z.2 ^ u 1) := by
  unfold eval
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  rfl

lemma eval_plane_sum (P : Poly) (z : Plane) :
    eval P z = ∑ u ∈ P.support, P.coeff u * (z.1 ^ u 0 * z.2 ^ u 1) := by
  conv_lhs => rw [P.as_sum]
  unfold eval
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => eval_plane_monomial _ _ _

/-- The component of the transformed field in coordinates `z = R • x`. -/
public def rescalePoly (R : ℝ) (P : Poly) : Poly :=
  ∑ u ∈ P.support, MvPolynomial.monomial u (R⁻¹ * P.coeff u * (R ^ u 0 * R ^ u 1))

theorem totalDegree_rescalePoly (R : ℝ) (P : Poly) :
    (rescalePoly R P).totalDegree ≤ P.totalDegree :=
  MvPolynomial.totalDegree_finsetSum_le fun u hu =>
    (MvPolynomial.totalDegree_monomial_le u _).trans (MvPolynomial.le_totalDegree hu)

theorem eval_rescalePoly (R : ℝ) (P : Poly) (z : Plane) :
    eval (rescalePoly R P) z = R⁻¹ * eval P (R • z) := by
  rw [eval_plane_sum P, Finset.mul_sum]
  unfold rescalePoly eval
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  change eval _ z = R⁻¹ * (P.coeff u * ((R * z.1) ^ u 0 * (R * z.2) ^ u 1))
  rw [eval_plane_monomial, mul_pow, mul_pow]
  ring

theorem field_rescalePoly (R : ℝ) (P Q : Poly) (z : Plane) :
    field (rescalePoly R P) (rescalePoly R Q) z = R⁻¹ • field P Q (R • z) :=
  Prod.ext (eval_rescalePoly R P z) (eval_rescalePoly R Q z)

private theorem rescale_orbit {X Y : Plane → Plane} {C : Set Plane} {r : ℝ}
    (hr : r ≠ 0) (h : ∀ z, Y (r • z) = r • X z) (hc : IsPeriodicOrbit X C) :
    IsPeriodicOrbit Y ((fun z => r • z) '' C) := by
  refine hc.image_of_deriv (smul_right_injective Plane hr).injOn fun γ t _ ht => ?_
  rw [h]
  exact ht.const_smul r

theorem rescale_cycle {P Q : Poly} {C : Set Plane} {R : ℝ} (hR : R ≠ 0)
    (hc : IsLimitCycle (field P Q) C) :
    IsLimitCycle (field (rescalePoly R P) (rescalePoly R Q)) ((fun z => R⁻¹ • z) '' C) := by
  let X := field P Q
  let Y := field (rescalePoly R P) (rescalePoly R Q)
  have h₁ (z : Plane) : Y (R⁻¹ • z) = R⁻¹ • X z := by
    simp [X, Y, field_rescalePoly, hR]
  have h₂ (z : Plane) : X (R • z) = R • Y z := by
    simp [X, Y, field_rescalePoly, hR]
  obtain ⟨hc, U, hU, hs, hi⟩ := hc
  refine ⟨rescale_orbit (inv_ne_zero hR) h₁ hc, (fun z => R • z) ⁻¹' U,
    hU.preimage (by fun_prop), ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    simpa [hR] using hs hz
  · intro D hD hDU
    have he : (fun z => R • z) '' D = C :=
      hi _ (rescale_orbit hR h₂ hD) (image_subset_iff.mpr hDU)
    rw [← he, image_image]
    simp [hR]

/-- The scaled field has at least the selected number of distinct limit
cycles in the open unit square, without increasing the degree. -/
theorem rescale {P Q : Poly} {d : ℕ} (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    (s : Finset (Set Plane)) (hs : ∀ C ∈ s, IsLimitCycle (field P Q) C) :
    ∃ P' Q' : Poly, P'.totalDegree ≤ d ∧ Q'.totalDegree ≤ d ∧
      ∃ t : Finset (Set Plane), s.card = t.card ∧
        ∀ C ∈ t, IsLimitCycle (field P' Q') C ∧ C ⊆ Metric.ball 0 1 := by
  classical
  have hc : IsCompact (⋃ C ∈ s, C) := s.isCompact_biUnion fun C hC => (hs C hC).1.isCompact
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball 0).mp hc.isBounded
  let R := max 1 r
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let g : Plane → Plane := fun z => R⁻¹ • z
  have hg : Function.Injective g := smul_right_injective Plane (inv_ne_zero hR.ne')
  refine ⟨rescalePoly R P, rescalePoly R Q, (totalDegree_rescalePoly R P).trans hp,
    (totalDegree_rescalePoly R Q).trans hq, s.image (image g),
    (s.card_image_of_injective hg.image_injective).symm, ?_⟩
  intro D hD
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
  refine ⟨rescale_cycle hR.ne' (hs C hC), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' : ‖z‖ < r := mem_ball_zero_iff.mp (hr (mem_iUnion₂.mpr ⟨C, hC, hz⟩))
  apply mem_ball_zero_iff.mpr
  change ‖R⁻¹ • z‖ < 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_lt_iff₀ hR, mul_one]
  exact hz'.trans_le (le_max_right _ _)

end

end Hilbert16
end -- module Hilbert16.Rescale

section -- module Hilbert16.Affine



/-!
# No limit cycles in degree at most one

Proposition 3.11. Averaging an affine periodic solution over a period
yields an equilibrium. Nontrivial dilations about this point give distinct
periodic orbits in every neighbourhood of the original orbit.
-/

open Dulac Set Filter Topology MeasureTheory

namespace Hilbert16

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem affine_periodic_average (A : E →L[ℝ] E) (b : E) {γ : ℝ → E} {T : ℝ}
    (hγ : ∀ t, HasDerivAt γ (A (γ t) + b) t) (hT : 0 < T) (hp : Function.Periodic γ T) :
    A (T⁻¹ • ∫ t in 0..T, γ t) + b = 0 := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hA : IntervalIntegrable (fun t => A (γ t)) volume 0 T :=
    (A.continuous.comp hc).intervalIntegrable _ _
  have h : (∫ t in 0..T, A (γ t) + b) = γ T - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hγ t)
      (hA.add intervalIntegrable_const)
  have hp' : γ T = γ 0 := by simpa only [zero_add] using hp 0
  rw [hp', sub_self, intervalIntegral.integral_add hA intervalIntegrable_const,
    A.intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero] at h
  simpa only [map_smul, smul_add, inv_smul_smul₀ hT.ne', smul_zero] using
    congrArg (fun x => T⁻¹ • x) h

/-- The averaging and dilation proof of Proposition 3.11 works in any
real Banach space. -/
theorem affineField_no_cycles (A : E →L[ℝ] E) (b : E) :
    limitCycles (fun x => A x + b) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro C ⟨horb, U, hU, hCU, hiso⟩
  have hC := horb.isCompact
  obtain ⟨γ, hγ, ⟨T, hT, hp⟩, ⟨s, t, hst⟩, heq⟩ := show IsPeriodicOrbit _ C from horb
  let a := T⁻¹ • ∫ t in 0..T, γ t
  have ha : A a + b = 0 := affine_periodic_average A b hγ hT hp
  have hne : ∃ z ∈ C, z ≠ a := by
    by_cases h : γ s = a
    · exact ⟨γ t, heq ▸ mem_range_self t, fun h' => hst (h.trans h'.symm)⟩
    · exact ⟨γ s, heq ▸ mem_range_self s, h⟩
  obtain ⟨w, hw, hw'⟩ := hne
  obtain ⟨z, hz, hmax⟩ := hC.exists_isMaxOn ⟨w, hw⟩
    (show ContinuousOn (fun x : E => ‖x - a‖) C by fun_prop)
  have hpos : 0 < ‖z - a‖ := (norm_pos_iff.mpr (sub_ne_zero.mpr hw')).trans_le (hmax hw)
  let g : ℝ → E → E := fun c x => a + c • (x - a)
  have hgU : ∀ᶠ c in 𝓝 (1 : ℝ), ∀ x ∈ C, g c x ∈ U := by
    apply hC.eventually_forall_of_forall_eventually
    intro x hx
    have hc : Continuous (fun p : ℝ × E => g p.1 p.2) := by unfold g; fun_prop
    exact hc.continuousAt.eventually (hU.mem_nhds (by simpa [g] using hCU hx))
  obtain ⟨c, hc, hsub⟩ := ((show ∀ᶠ c in 𝓝[>] (1 : ℝ), 1 < c from self_mem_nhdsWithin).and
    (hgU.filter_mono nhdsWithin_le_nhds)).exists
  have hc' : 0 < c := zero_lt_one.trans hc
  have hi : Function.Injective (g c) := fun _ _ he =>
    sub_left_injective ((smul_right_injective E hc'.ne') (add_left_cancel he))
  have ho : IsPeriodicOrbit (fun x => A x + b) (g c '' C) := by
    refine horb.image_of_deriv hi.injOn fun η t _ hη => ?_
    have hη' := ((hη.sub_const a).const_smul c).const_add a
    refine hη'.congr_deriv ?_
    change c • (A (η t) + b) = A (a + c • (η t - a)) + b
    rw [map_add, map_smul A c, map_sub, eq_neg_of_add_eq_zero_left ha, sub_neg_eq_add]
    abel
  have he := hiso _ ho (image_subset_iff.mpr hsub)
  have hz' : g c z ∈ C := he ▸ mem_image_of_mem _ hz
  have hle : ‖g c z - a‖ ≤ ‖z - a‖ := hmax hz'
  rw [show g c z - a = c • (z - a) by simp [g], norm_smul, Real.norm_of_nonneg hc'.le] at hle
  exact (lt_mul_of_one_lt_left hpos hc).not_ge hle

/-- A polynomial of total degree at most one evaluates to an affine function. -/
lemma eval_degree_one (P : Poly) (hP : P.totalDegree ≤ 1) :
    ∃ L : Plane →L[ℝ] ℝ, ∀ z, eval P z = L z + eval P 0 := by
  let L : Plane →L[ℝ] ℝ :=
    (eval P (1, 0) - eval P 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (eval P (0, 1) - eval P 0) • ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨L, fun z => ?_⟩
  change eval P z = (eval P (1, 0) - eval P 0) * z.1 +
    (eval P (0, 1) - eval P 0) * z.2 + eval P 0
  simp only [eval_plane_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := (MvPolynomial.le_totalDegree hu).trans hP
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  have h' : u 0 = 0 ∧ u 1 = 0 ∨ u 0 = 1 ∧ u 1 = 0 ∨ u 0 = 0 ∧ u 1 = 1 := by omega
  rcases h' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> simp [h₀, h₁]

/-- Proposition 3.11 in the polynomial model used for the main theorem. -/
theorem affine_no_cycles {P Q : Poly} (hp : P.totalDegree ≤ 1) (hq : Q.totalDegree ≤ 1) :
    limitCycles (field P Q) = ∅ := by
  obtain ⟨L, hL⟩ := eval_degree_one P hp
  obtain ⟨M, hM⟩ := eval_degree_one Q hq
  have he : field P Q = fun z => (L.prod M) z + (eval P 0, eval Q 0) :=
    funext fun z => Prod.ext (hL z) (hM z)
  rw [he]
  exact affineField_no_cycles _ _

end

end Hilbert16
end -- module Hilbert16.Affine

section -- module Hilbert16.Curve



/-!
# Freeing one real parameter in a regular square system

For Theorem 3.6, Step 2 we glue local sections over intervals.
Intersections of intervals are preconnected,
so two sections agreeing at one point agree throughout their overlap. Points
reachable on a single section form a clopen set.
-/

open Set Topology Filter

namespace Hilbert16

section Intervals

variable {E : Type*} [TopologicalSpace E] [T2Space E] {f : E → ℝ}

private def OnSameBranch (f : E → ℝ) (x y : E) : Prop :=
  ∃ I : Set ℝ, ∃ g : ℝ → E, IsOpen I ∧ IsPreconnected I ∧ ContinuousOn g I ∧
    (∀ t ∈ I, f (g t) = t) ∧ f x ∈ I ∧ g (f x) = x ∧ f y ∈ I ∧ g (f y) = y

omit [T2Space E] in
private lemma OnSameBranch.symm {x y : E} (h : OnSameBranch f x y) :
    OnSameBranch f y x := by
  obtain ⟨I, g, ho, hc, hg, hi, hx, hx', hy, hy'⟩ := h
  exact ⟨I, g, ho, hc, hg, hi, hy, hy', hx, hx'⟩

private lemma OnSameBranch.trans {x y z : E} (hf : IsLocalHomeomorph f)
    (hxy : OnSameBranch f x y) (hyz : OnSameBranch f y z) : OnSameBranch f x z := by
  classical
  obtain ⟨I, g, hIo, hIc, hg, hfg, hx, hx', hy, hy'⟩ := hxy
  obtain ⟨J, h, hJo, hJc, hh, hfh, hyJ, hyJ', hz, hz'⟩ := hyz
  have he : EqOn g h (I ∩ J) :=
    (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective
      (hIc.ordConnected.inter hJc.ordConnected).isPreconnected
      (hg.mono inter_subset_left) (hh.mono inter_subset_right)
      (fun t ht => (hfg t ht.1).trans (hfh t ht.2).symm)
      ⟨hy, hyJ⟩ (hy'.trans hyJ'.symm)
  let k : ℝ → E := fun t => if t ∈ I then g t else h t
  have hkI : EqOn k g I := fun t ht => if_pos ht
  have hkJ : EqOn k h J := by
    intro t ht
    by_cases ht' : t ∈ I
    · exact (hkI ht').trans (he ⟨ht', ht⟩)
    · exact if_neg ht'
  refine ⟨I ∪ J, k, hIo.union hJo, IsPreconnected.union (f y) hy hyJ hIc hJc,
    (hg.congr hkI).union_of_isOpen (hh.congr hkJ) hIo hJo,
    ?_, Or.inl hx, (hkI hx).trans hx', Or.inr hz, (hkJ hz).trans hz'⟩
  rintro t (ht | ht)
  · rw [hkI ht, hfg t ht]
  · rw [hkJ ht, hfh t ht]

omit [T2Space E] in
private lemma eventually_onSameBranch (hf : IsLocalHomeomorph f) (x : E) :
    ∀ᶠ y in 𝓝 x, OnSameBranch f x y := by
  let e := hf.localInverseAt x
  obtain ⟨a, b, hx, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (e.open_source.mem_nhds hf.apply_self_mem_localInverseAt_source)
  have hxe : e (f x) = x := hf.localInverseAt_apply_self
  have hopen := e.isOpen_image_of_subset_source isOpen_Ioo hab
  filter_upwards [hopen.mem_nhds ⟨f x, hx, hxe⟩] with y hy
  obtain ⟨t, ht, rfl⟩ := hy
  have ht' : f (e t) = t := hf.apply_localInverseAt_of_mem (hab ht)
  refine ⟨Ioo a b, e, isOpen_Ioo, isPreconnected_Ioo, e.continuousOn.mono hab,
    fun _ hu => hf.apply_localInverseAt_of_mem (hab hu), hx, hxe, ?_, ?_⟩
  · rwa [ht']
  · rw [ht']

/-- A local homeomorphism from a Hausdorff space to the line is injective on
each connected component. No countability or properness is required. -/
theorem injOn_connectedComponent_of_localHomeomorph (hf : IsLocalHomeomorph f) (x : E) :
    InjOn f (connectedComponent x) := by
  have hc : IsClopen {y | OnSameBranch f x y} := by
    constructor
    · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
      intro y hy
      exact (eventually_onSameBranch hf y).mono fun z hz hxz =>
        hy (OnSameBranch.trans hf hxz hz.symm)
    · refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
      exact (eventually_onSameBranch hf y).mono fun z hz => OnSameBranch.trans hf hy hz
  have hs := hc.connectedComponent_subset (eventually_onSameBranch hf x).self_of_nhds
  intro y hy z hz he
  obtain ⟨I, g, _, _, _, _, _, hy', _, hz'⟩ :=
    OnSameBranch.trans hf (OnSameBranch.symm (hs hy)) (hs hz)
  exact hy'.symm.trans ((congrArg g he).trans hz')

end Intervals

section Regular

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Projection of the regular zero set of a square system to parameter space
is a local homeomorphism. -/
theorem regular_isLocalHomeomorph_fst {U : Set (P × X)} {f : P × X → Y}
    (hU : IsOpen U) (hd : ∀ z ∈ U, ContDiffAt ℝ 1 f z)
    (hi : ∀ z ∈ {z | z ∈ U ∧ f z = 0},
      Function.Bijective (fderiv ℝ (fun x => f (z.1, x)) z.2)) :
    IsLocalHomeomorph (fun z : {z // z ∈ U ∧ f z = 0} => z.val.1) := by
  have := FiniteDimensional.complete ℝ P
  have := FiniteDimensional.complete ℝ X
  have := FiniteDimensional.complete ℝ Y
  let Z := {z | z ∈ U ∧ f z = 0}
  let p : Z → P := fun z => z.val.1
  have dc (z : Z) := (hd z.val z.property.1).hasStrictFDerivAt one_ne_zero
  have inv (z : Z) :
      ((fderiv ℝ f z.val).comp (ContinuousLinearMap.inr ℝ P X)).IsInvertible := by
    let A := fderiv ℝ (fun x => f (z.val.1, x)) z.val.2
    have ha : A = (fderiv ℝ f z.val).comp (ContinuousLinearMap.inr ℝ P X) :=
      ((dc z).hasFDerivAt.comp z.val.2 (hasFDerivAt_prodMk_right z.val.1 z.val.2)).fderiv
    rw [← ha]
    have h := hi z.val z.property
    exact ⟨ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2), rfl⟩
  let g (z : Z) := (dc z).implicitFunctionOfProdDomain (inv z)
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have ho : IsOpenMap p := by
    refine IsOpenMap.of_nhds_le fun z s hs => ?_
    rw [mem_map, IsInducing.subtypeVal.nhds_eq_comap, mem_comap] at hs
    obtain ⟨V, hV, hVs⟩ := hs
    have hg : Tendsto (fun t => (t, g z t)) (𝓝 (p z)) (𝓝 z.val) :=
      tendsto_id.prodMk_nhds ((dc z).tendsto_implicitFunctionOfProdDomain (inv z))
    filter_upwards [hg hV, hg (hU.mem_nhds z.property.1),
      (dc z).eventually_apply_implicitFunctionOfProdDomain (inv z)] with t ht htu htf
    exact hVs (show (⟨(t, g z t), htu, htf.trans z.property.2⟩ : Z) ∈
      Subtype.val ⁻¹' V from ht)
  have hl : IsLocallyInjective p := by
    refine isLocallyInjective_iff_nhds.mpr fun z => ?_
    have hg : ∀ᶠ w : Z in 𝓝 z, g z (p w) = w.val.2 := by
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        ((dc z).eventually_apply_eq_iff_implicitFunctionOfProdDomain (inv z))] with w hw
      exact hw.mp (w.property.2.trans z.property.2.symm)
    refine ⟨_, hg, fun w hw v hv he => ?_⟩
    exact Subtype.ext (Prod.ext he (hw.symm.trans ((congrArg (g z) he).trans hv)))
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun z => ?_
  obtain ⟨V, hV, hz, hj⟩ := hl z
  exact ⟨V, hV.mem_nhds hz, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hp.comp continuous_subtype_val) (injOn_iff_injective.mp hj) (ho.comp hV.isOpenMap_subtype_val)⟩

/-- The injection underlying inequality (3.4). Two points of a regular
solution curve with the same parameter and the same component coincide. -/
theorem regular_curve_injective {U : Set (ℝ × X)} {f : ℝ × X → Y}
    (hU : IsOpen U) (hd : ∀ z ∈ U, ContDiffAt ℝ 1 f z)
    (hi : ∀ z ∈ {z | z ∈ U ∧ f z = 0},
      Function.Bijective (fderiv ℝ (fun x => f (z.1, x)) z.2))
    (z w : {z // z ∈ U ∧ f z = 0}) (hc : ConnectedComponents.mk z = ConnectedComponents.mk w)
    (he : z.val.1 = w.val.1) : z = w :=
  injOn_connectedComponent_of_localHomeomorph (regular_isLocalHomeomorph_fst hU hd hi) w
    (ConnectedComponents.coe_eq_coe'.mp hc) mem_connectedComponent he

/-- In a regular system, every component of the zero set is open in that set.
Here we prove the local connectedness needed to apply
`isOpen_connectedComponent` also for rectangular systems. -/
theorem regular_locallyConnectedSpace {U : Set X} {f : X → Y}
    (hU : IsOpen U) (hd : ∀ z ∈ U, ContDiffAt ℝ 1 f z)
    (hi : ∀ z ∈ {z | z ∈ U ∧ f z = 0}, Function.Surjective (fderiv ℝ f z)) :
    LocallyConnectedSpace {z // z ∈ U ∧ f z = 0} := by
  have := FiniteDimensional.complete ℝ X
  let Z := {z | z ∈ U ∧ f z = 0}
  change LocallyConnectedSpace Z
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun z W hW => ?_
  rw [IsInducing.subtypeVal.nhds_eq_comap, mem_comap] at hW
  obtain ⟨V, hV, hVW⟩ := hW
  let A := fderiv ℝ f z.val
  let K := A.ker
  have hf := (hd z.val z.property.1).hasStrictFDerivAt one_ne_zero
  have ha : A.range = ⊤ := LinearMap.range_eq_top.mpr (hi z.val z.property)
  let e := hf.implicitToOpenPartialHomeomorph f A ha
  have hzs : z.val ∈ e.source := hf.mem_implicitToOpenPartialHomeomorph_source ha
  have hz : e z.val = (0, 0) := by
    exact (hf.implicitToOpenPartialHomeomorph_self ha).trans
      (congrArg (fun y : Y => (y, (0 : K))) z.property.2)
  have hfst (w : X) : (e w).1 = f w := hf.implicitToOpenPartialHomeomorph_fst ha w
  let i : K → Y × K := fun t => (0, t)
  have hc : Continuous i := continuous_const.prodMk continuous_id
  let g : K → X := e.symm ∘ i
  have ht : Tendsto i (𝓝 0) (𝓝 (e z.val)) := by rw [hz]; exact hc.continuousAt
  have hg : Tendsto g (𝓝 0) (𝓝 z.val) := (e.tendsto_symm hzs).comp ht
  have hn : ∀ᶠ t in 𝓝 (0 : K), i t ∈ e.target ∧ g t ∈ U ∧ g t ∈ V :=
    inter_mem (ht (e.open_target.mem_nhds (e.map_source hzs)))
      (inter_mem (hg (hU.mem_nhds z.property.1)) (hg hV))
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp hn
  let B := Metric.ball (0 : K) r
  have hgB : ContinuousOn g B := e.symm.continuousOn.comp hc.continuousOn
    (fun _ ht => (hB ht).1)
  have hBZ : g '' B ⊆ Z := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨(hB ht).2.1, ?_⟩
    rw [← hfst]
    exact congrArg Prod.fst (e.right_inv (hB ht).1)
  refine ⟨Subtype.val ⁻¹' (g '' B), ?_, ?_, ?_⟩
  · have hcoord : Tendsto (fun w : Z => (e w.val).2) (𝓝 z) (𝓝 (0 : K)) := by
      have := (e.continuousAt hzs).snd.comp (continuous_subtype_val.continuousAt (x := z))
      simpa only [ContinuousAt, Function.comp_def, hz] using this
    filter_upwards [continuous_subtype_val.continuousAt (e.open_source.mem_nhds hzs),
      hcoord (Metric.ball_mem_nhds _ hr)] with w hw hwb
    refine ⟨(e w.val).2, hwb, ?_⟩
    have heq : i (e w.val).2 = e w.val :=
      Prod.ext ((hfst w.val).trans w.property.2).symm rfl
    exact (congrArg e.symm heq).trans (e.left_inv hw)
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_val, inter_eq_right.mpr hBZ]
    exact (convex_ball _ _).isPreconnected.image _ hgB
  · rintro w ⟨t, ht, he⟩
    apply hVW
    change w.val ∈ V
    exact he ▸ (hB ht).2.2

end Regular

end Hilbert16
end -- module Hilbert16.Curve

section -- module Hilbert16.Margins



/-!
# Admissible domains and proper barriers (§3.1)

Positive-margin completeness is expressed by closedness in the *ambient*
space of every positive-margin superlevel set. On a finite-dimensional
space with continuous margins this is equivalent to the sequential
condition of Definition 3.1. Pullback covers both adjoining coordinates
and fixing coordinates. A new inequality is imposed on the previous
domain, so denominators can be inverted after their squares are recorded.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace Hilbert16

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

public structure Domain (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : Set E
  isOpen : IsOpen U
  size : ℕ
  g : Fin size → E → ℝ
  positive : ∀ i x, x ∈ U → 0 < g i x
  analytic : ∀ i, AnalyticOnNhd ℝ (g i) U
  complete : ∀ δ : ℝ, 0 < δ → IsClosed {x | x ∈ U ∧ ∀ i, δ ≤ g i x}

namespace Domain

variable (D : Domain E)

public def pull (f : F → E) (hf : ∀ x, AnalyticAt ℝ f x) : Domain F where
  U := f ⁻¹' D.U
  isOpen := D.isOpen.preimage (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt)
  size := D.size
  g i x := D.g i (f x)
  positive i x hx := D.positive i (f x) hx
  analytic i x hx := (D.analytic i _ hx).comp (hf x)
  complete δ hδ := (D.complete δ hδ).preimage
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt)

public def restrict (h : E → ℝ) (hh : AnalyticOnNhd ℝ h D.U) : Domain E where
  U := D.U ∩ h ⁻¹' Ioi 0
  isOpen := hh.continuousOn.isOpen_inter_preimage D.isOpen isOpen_Ioi
  size := D.size + 1
  g := Fin.cons h D.g
  positive i := Fin.cases (fun _ hx => hx.2) (fun j x hx => D.positive j x hx.1) i
  analytic i := Fin.cases (fun x hx => hh x hx.1) (fun j x hx => D.analytic j x hx.1) i
  complete δ hδ := by
    let K := {x | x ∈ D.U ∧ ∀ i, δ ≤ D.g i x}
    have hc := (hh.continuousOn.mono (show K ⊆ D.U from fun _ hx => hx.1)
      ).preimage_isClosed_of_isClosed (D.complete δ hδ) (isClosed_Ici (a := δ))
    convert hc using 1
    ext x
    simp only [K, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, mem_Ici,
      Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · exact fun ⟨⟨hu, _⟩, h₀, hg⟩ => ⟨⟨hu, hg⟩, h₀⟩
    · exact fun ⟨⟨hu, hg⟩, h₀⟩ => ⟨⟨hu, hδ.trans_le h₀⟩, h₀, hg⟩

variable [FiniteDimensional ℝ E]

/-- Use a positive definite quadratic form even on products with the max norm. -/
public def coords (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

public def quad (x : E) : ℝ := ‖coords E x‖ ^ 2

theorem analytic_quad (x : E) : AnalyticAt ℝ quad x := by
  let e := (coords E).toContinuousLinearMap
  let B := innerSL ℝ (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  have H := (B.analyticAt_bilinear (e x, e x)).comp₂ (e.analyticAt x) (e.analyticAt x)
  change AnalyticAt ℝ (fun y => inner ℝ (coords E y) (coords E y)) x at H
  simp only [real_inner_self_eq_norm_sq] at H
  exact H

public def barrier (x : E) : ℝ := 1 + quad x + ∑ i, (D.g i x)⁻¹ ^ 2

theorem analytic_barrier : AnalyticOnNhd ℝ D.barrier D.U := by
  intro x hx
  exact (analyticAt_const.add (analytic_quad x)).add
    (Finset.univ.analyticAt_fun_sum fun i _ =>
      ((D.analytic i x hx).inv (D.positive i x hx).ne').fun_pow 2)

public def tilted (ℓ : StrongDual ℝ E) (x : E) : ℝ := D.barrier x + ℓ x

theorem analytic_tilted (ℓ : StrongDual ℝ E) : AnalyticOnNhd ℝ (D.tilted ℓ) D.U :=
  fun x hx => (D.analytic_barrier x hx).add (ℓ.analyticAt x)

public def tiltNorm (ℓ : StrongDual ℝ E) : ℝ := ‖ℓ.comp (coords E).symm.toContinuousLinearMap‖

theorem tilt_estimate (ℓ : StrongDual ℝ E) (x : E) :
    quad x / 2 + ∑ i, (D.g i x)⁻¹ ^ 2 ≤ D.tilted ℓ x + tiltNorm ℓ ^ 2 / 2 := by
  have h : ‖ℓ x‖ ≤ tiltNorm ℓ * ‖coords E x‖ := by
    simpa [tiltNorm] using (ℓ.comp (coords E).symm.toContinuousLinearMap).le_opNorm (coords E x)
  rw [Real.norm_eq_abs] at h
  have hl := (abs_le.mp h).1
  unfold tilted barrier quad
  nlinarith only [hl, sq_nonneg (tiltNorm ℓ - ‖coords E x‖)]

theorem tilted_bddBelow (ℓ : StrongDual ℝ E) : BddBelow (range (D.tilted ℓ)) := by
  refine ⟨-(tiltNorm ℓ ^ 2 / 2), ?_⟩
  rintro _ ⟨x, rfl⟩
  have hs : 0 ≤ ∑ i, (D.g i x)⁻¹ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ quad x := sq_nonneg _
  linarith only [D.tilt_estimate ℓ x, hs, hq]

theorem compact_sublevel (ℓ : StrongDual ℝ E) (c : ℝ) :
    IsCompact {x | x ∈ D.U ∧ D.tilted ℓ x ≤ c} := by
  let R := |c| + tiltNorm ℓ ^ 2 + 2
  have hR : 0 < R := by unfold R; positivity
  have bound (x : E) (hx : x ∈ D.U) (hc : D.tilted ℓ x ≤ c) :
      ‖coords E x‖ ≤ R ∧ ∀ i, R⁻¹ ≤ D.g i x := by
    have ht := D.tilt_estimate ℓ x
    have hs : 0 ≤ ∑ i, (D.g i x)⁻¹ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold quad at ht
    constructor
    · unfold R
      nlinarith only [ht, hs, hc, le_abs_self c, sq_nonneg (‖coords E x‖ - 1),
        sq_nonneg (tiltNorm ℓ)]
    · intro i
      apply (inv_le_comm₀ hR (D.positive i x hx)).mpr
      have hi : (D.g i x)⁻¹ ^ 2 ≤ ∑ j, (D.g j x)⁻¹ ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (D.g j x)⁻¹) (Finset.mem_univ i)
      unfold R
      nlinarith only [ht, hi, hc, le_abs_self c, sq_nonneg ((D.g i x)⁻¹ - 1/2),
        sq_nonneg ‖coords E x‖, sq_nonneg (tiltNorm ℓ)]
  let K := {x | x ∈ D.U ∧ ∀ i, R⁻¹ ≤ D.g i x}
  have hK : IsClosed K := D.complete _ (inv_pos.mpr hR)
  have hc : IsClosed {x | x ∈ D.U ∧ D.tilted ℓ x ≤ c} := by
    have he : {x | x ∈ D.U ∧ D.tilted ℓ x ≤ c} = K ∩ D.tilted ℓ ⁻¹' Iic c := by
      ext x
      exact ⟨fun hx => ⟨⟨hx.1, (bound x hx.1 hx.2).2⟩, hx.2⟩,
        fun hx => ⟨hx.1.1, hx.2⟩⟩
    rw [he]
    exact ((D.analytic_tilted ℓ).continuousOn.mono (fun _ hx => hx.1)
      ).preimage_isClosed_of_isClosed hK isClosed_Iic
  refine ((coords E).toHomeomorph.isCompact_preimage.mpr
    (isCompact_closedBall 0 R)).of_isClosed_subset hc ?_
  intro x hx
  exact mem_closedBall_zero_iff.mpr (bound x hx.1 hx.2).1

end Domain
end Hilbert16
end
end -- module Hilbert16.Margins

section -- module Hilbert16.Datum



/-!
# Analytic systems with parameters (§3.1)

All coordinates of the open set are independent. The split between
parameters and unknowns appears in the definition of the fibre and its
Jacobian. Vector spaces of dimension zero are allowed throughout.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem analytic_bilin {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (B : P →L[ℝ] X →L[ℝ] Y) {f : A → P} {g : A → X} {a : A}
    (hf : AnalyticAt ℝ f a) (hg : AnalyticAt ℝ g a) :
    AnalyticAt ℝ (fun z => B (f z) (g z)) a :=
  (B.analyticAt_bilinear _).comp₂ hf hg

public def jac (f : P × X → Y) (z : P × X) : X →L[ℝ] Y :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ P X)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem jac_eq {f : P × X → Y} {p : P} {x : X} (h : AnalyticAt ℝ f (p,x)) :
    jac f (p,x) = fderiv ℝ (fun u => f (p,u)) x :=
  ((h.differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)).fderiv).symm

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] in
theorem analytic_jac {f : P × X → Y} {z : P × X} (h : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (jac f) z :=
  analytic_bilin (ContinuousLinearMap.compL ℝ X (P × X) Y) h.fderiv analyticAt_const

public def determinant (A : X →L[ℝ] X) : ℝ := LinearMap.det A.toLinearMap

theorem determinant_ne_zero (A : X →L[ℝ] X) : determinant A ≠ 0 ↔ Bijective A := by
  unfold determinant
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
  rfl

theorem analytic_determinant (A : X →L[ℝ] X) : AnalyticAt ℝ determinant A := by
  classical
  let b := Module.finBasis ℝ X
  have heq : determinant = fun B : X →L[ℝ] X =>
      (LinearMap.toMatrix b b B.toLinearMap).det := by
    funext B
    exact (LinearMap.det_toMatrix b _).symm
  rw [heq]
  simp_rw [Matrix.det_apply', LinearMap.toMatrix_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro i _
  let c := LinearMap.toContinuousLinearMap (b.coord (σ i))
  exact (c.analyticAt _).comp ((ContinuousLinearMap.apply ℝ X (b i)).analyticAt A)

public structure Datum (P X Y : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  dom : Domain (P × X)
  f : P × X → Y
  analytic : AnalyticOnNhd ℝ f dom.U

namespace Datum
variable (D : Datum P X Y)

public def slice (p : P) : Domain X :=
  D.dom.pull (fun x => (p,x)) (fun _ => analyticAt_const.prod analyticAt_id)

public def eqn (p : P) (x : X) : Y := D.f (p,x)

public def fibre (p : P) : Set X := {x | (p,x) ∈ D.dom.U ∧ D.f (p,x) = 0}

public def FullRank : Prop := ∀ p x, x ∈ D.fibre p → Surjective (jac D.f (p,x))

public def RegularSquare : Prop := ∀ p x, x ∈ D.fibre p → Bijective (jac D.f (p,x))

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem analytic_eqn (p : P) : AnalyticOnNhd ℝ (D.eqn p) (D.slice p).U :=
  fun x hx => (D.analytic (p,x) hx).comp (analyticAt_const.prod analyticAt_id)

public def rho (z : P × X) : ℝ := (D.slice z.1).barrier z.2

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Y] in
theorem analytic_rho : AnalyticOnNhd ℝ D.rho D.dom.U := by
  intro z hz
  exact (analyticAt_const.add ((Domain.analytic_quad z.2).comp analyticAt_snd)).add
    (Finset.univ.analyticAt_fun_sum fun i _ =>
      ((D.dom.analytic i z hz).inv (D.dom.positive i z hz).ne').fun_pow 2)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Y] in
theorem compact_fibre_sublevel (p : P) (ℓ : StrongDual ℝ X) (c : ℝ) :
    IsCompact {z : D.fibre p | (D.slice p).tilted ℓ z.val ≤ c} := by
  let K := {x | x ∈ (D.slice p).U ∧ (D.slice p).tilted ℓ x ≤ c}
  have hK : IsCompact K := (D.slice p).compact_sublevel ℓ c
  apply Subtype.isCompact_iff.mpr
  have he : Subtype.val '' {z : D.fibre p | (D.slice p).tilted ℓ z.val ≤ c} =
      K ∩ D.eqn p ⁻¹' {0} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z.property.1, hz⟩, z.property.2⟩
    · rintro ⟨⟨hu, hx⟩, h0⟩
      exact ⟨⟨x, hu, h0⟩, hx, rfl⟩
  rw [he]
  apply hK.of_isClosed_subset _ inter_subset_left
  exact ((D.analytic_eqn p).continuousOn.mono (fun _ hx => hx.1)
    ).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Y] in
/-- Lemma 3.4 on a fibre. The parameter-dependent additive constant is omitted. -/
theorem component_minimum (p : P) (ℓ : StrongDual ℝ X) (a : D.fibre p) :
    ∃ z ∈ connectedComponent a,
      IsMinOn (fun u : D.fibre p => (D.slice p).tilted ℓ u.val) (connectedComponent z) z := by
  let φ := fun u : D.fibre p => (D.slice p).tilted ℓ u.val
  let K := {z | φ z ≤ φ a} ∩ connectedComponent a
  have hK : IsCompact K := (D.compact_fibre_sublevel p ℓ _).inter_right isClosed_connectedComponent
  have ha : a ∈ K := ⟨show φ a ≤ φ a from le_rfl, mem_connectedComponent⟩
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun z =>
    ((D.slice p).analytic_tilted ℓ _ z.property.1).continuousAt.comp
      continuous_subtype_val.continuousAt
  obtain ⟨z, hz, hm⟩ := hK.exists_isMinOn ⟨a, ha⟩ hc.continuousOn
  refine ⟨z, hz.2, ?_⟩
  rw [← connectedComponent_eq hz.2]
  apply isMinOn_iff.mpr
  intro u hu
  by_cases hle : φ u ≤ φ a
  · exact isMinOn_iff.mp hm u ⟨hle, hu⟩
  · exact (show φ z ≤ φ a from hz.1).trans (le_of_not_ge hle)

end Datum
end Hilbert16
end
end -- module Hilbert16.Datum

section -- module Hilbert16.Sard



/-!
# Regular values for the multiplier equations

Theorem 3.6 uses Sard's theorem on a constrained locus. In a local chart
whose first coordinates are the constraints, the restriction to that locus
is a map between spaces of the same dimension. We apply the equal-dimensional
Sard lemma to this restriction. The tilted system can then be made regular
simultaneously on any countable list of parameter fibres.
-/

open Function Set Filter MeasureTheory
open scoped Topology

namespace Hilbert16

variable {Z G T : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

/-- Complete a surjection to a linear isomorphism by supplying coordinates on its kernel. -/
theorem exists_chart_extension (d : Z →L[ℝ] G) (hd : Surjective d)
    (hdim : Module.finrank ℝ Z = Module.finrank ℝ (G × T)) :
    ∃ (p : Z →L[ℝ] T) (e : Z ≃L[ℝ] G × T), ↑e = d.prod p := by
  have hk : Module.finrank ℝ d.toLinearMap.ker = Module.finrank ℝ T := by
    have h := d.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hd, finrank_top, hdim, Module.finrank_prod] at h
    exact Nat.add_left_cancel h
  let i := LinearEquiv.ofFinrankEq d.toLinearMap.ker T hk
  obtain ⟨q, hq⟩ := LinearMap.exists_extend i.toLinearMap
  let p := LinearMap.toContinuousLinearMap q
  have hinj : Injective (d.prod p) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    intro x hx
    have dx : d x = 0 := congrArg Prod.fst hx
    have px : p x = 0 := congrArg Prod.snd hx
    let v : d.toLinearMap.ker := ⟨x, dx⟩
    have hix : i v = 0 := (LinearMap.congr_fun hq v).symm.trans px
    exact congrArg Subtype.val (i.map_eq_zero_iff.mp hix)
  have hsurj : Surjective (d.prod p) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (d.prod p).toLinearMap)).mp hinj
  let e := (LinearEquiv.ofBijective (d.prod p).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  exact ⟨p, e, rfl⟩

/-- Locally the constraint together with a linear map has a differentiable inverse. -/
theorem exists_constraint_chart {F : Z → G} {a : Z} (hF : ContDiffAt ℝ 1 F a)
    (hr : Surjective (fderiv ℝ F a))
    (hdim : Module.finrank ℝ Z = Module.finrank ℝ (G × T)) :
    ∃ (p : Z →L[ℝ] T) (g : G × T → Z),
      (∀ᶠ z in 𝓝 a, g (F z, p z) = z) ∧
      (∀ᶠ u in 𝓝 (F a, p a), (F (g u), p (g u)) = u) ∧
      ContDiffAt ℝ 1 g (F a, p a) := by
  obtain ⟨p, e, he⟩ := exists_chart_extension (fderiv ℝ F a) hr hdim
  let f : Z → G × T := fun z => (F z, p z)
  have hf : ContDiffAt ℝ 1 f a := hF.prodMk p.contDiff.contDiffAt
  have hf' : HasFDerivAt f (e : Z →L[ℝ] G × T) a := by
    rw [he]
    exact (hF.differentiableAt one_ne_zero).hasFDerivAt.prodMk p.hasFDerivAt
  let hs := hf.hasStrictFDerivAt' hf' one_ne_zero
  exact ⟨p, hf.localInverse hf' one_ne_zero, hs.eventually_left_inverse,
    hs.eventually_right_inverse, hf.to_localInverse hf' one_ne_zero⟩

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ G] [FiniteDimensional ℝ T] in
/-- At a constrained point, a kernel vector of the full derivative gives a
kernel vector for the derivative of the restricted map in local coordinates. -/
private theorem constrained_singular {F : Z → G} {L : Z → T}
    {p : Z →L[ℝ] T} {g : G × T → Z} {z : Z}
    (hF : DifferentiableAt ℝ F z) (hL : DifferentiableAt ℝ L z)
    (hz : F z = 0) (hg : DifferentiableAt ℝ g (F z, p z))
    (hinv : ∀ᶠ y in 𝓝 z, g (F y, p y) = y)
    (hsing : ¬ Injective ((fderiv ℝ F z).prod (fderiv ℝ L z))) :
    let k := fun t => L (g (0, t))
    k (p z) = L z ∧ DifferentiableAt ℝ k (p z) ∧ ¬ Injective (fderiv ℝ k (p z)) := by
  let k := fun t => L (g (0, t))
  have hz' : g (0, p z) = z := by simpa [hz] using hinv.self_of_nhds
  have hinv' : (fderiv ℝ g (F z, p z)).comp ((fderiv ℝ F z).prod p) =
      ContinuousLinearMap.id ℝ Z :=
    ((hg.hasFDerivAt.comp z (hF.hasFDerivAt.prodMk p.hasFDerivAt)).congr_of_eventuallyEq
      (show id =ᶠ[𝓝 z] fun y => g (F y, p y) from hinv.mono fun _ h => h.symm)).unique
        (hasFDerivAt_id z)
  rw [hz] at hg hinv'
  let i := ContinuousLinearMap.inr ℝ G T
  have hk : HasFDerivAt k
      ((fderiv ℝ L z).comp ((fderiv ℝ g (0, p z)).comp i)) (p z) := by
    have hL' : HasFDerivAt L (fderiv ℝ L z) (g (0, p z)) := by
      rw [hz']
      exact hL.hasFDerivAt
    exact hL'.comp (p z) (hg.hasFDerivAt.comp (p z) i.hasFDerivAt)
  refine ⟨congrArg L hz', hk.differentiableAt, fun hi => hsing ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hFv : fderiv ℝ F z v = 0 := congrArg Prod.fst hv
  have hLv : fderiv ℝ L z v = 0 := congrArg Prod.snd hv
  have hv' : fderiv ℝ g (0, p z) (0, p v) = v := by
    simpa [hFv] using DFunLike.congr_fun hinv' v
  have hkv : fderiv ℝ k (p z) (p v) = 0 := by
    rw [hk.fderiv]
    change fderiv ℝ L z (fderiv ℝ g (0, p z) (0, p v)) = 0
    rw [hv', hLv]
  have hpv : p v = 0 := hi (hkv.trans (map_zero _).symm)
  simpa [hpv, ← Prod.zero_eq_mk] using hv'.symm

section Measure

variable [MeasurableSpace T] [BorelSpace T] (μ : Measure T) [μ.IsAddHaarMeasure]

/-- Critical values of a map restricted to the regular level set of another map
have measure zero when the combined map is square. -/
theorem constrained_sard (F : Z → G) (L : Z → T) (s : Set Z)
    (hdim : Module.finrank ℝ Z = Module.finrank ℝ (G × T))
    (hzero : ∀ z ∈ s, F z = 0) (hF : ∀ z ∈ s, ContDiffAt ℝ 1 F z)
    (hr : ∀ z ∈ s, Surjective (fderiv ℝ F z))
    (hL : ∀ z ∈ s, DifferentiableAt ℝ L z)
    (hsing : ∀ z ∈ s, ¬ Injective ((fderiv ℝ F z).prod (fderiv ℝ L z))) :
    μ (L '' s) = 0 := by
  classical
  have local_null : ∀ a, ∃ V ∈ 𝓝 a, a ∈ s → μ (L '' (s ∩ V)) = 0 := by
    intro a
    by_cases ha : a ∈ s
    swap
    · exact ⟨univ, univ_mem, fun h => (ha h).elim⟩
    obtain ⟨p, g, hg, _, hgd⟩ := exists_constraint_chart (hF a ha) (hr a ha) hdim
    let V := {z | (∀ᶠ y in 𝓝 z, g (F y, p y) = y) ∧ DifferentiableAt ℝ g (F z, p z)}
    have hV : V ∈ 𝓝 a := by
      have hp := (hF a ha).continuousAt.prodMk p.continuous.continuousAt
      filter_upwards [eventually_eventually_nhds.mpr hg,
        hp.eventually (hgd.eventually (by simp))] with z hi hd
      exact ⟨hi, hd.differentiableAt one_ne_zero⟩
    refine ⟨V, hV, fun _ => ?_⟩
    let k := fun t => L (g (0, t))
    let S := {t | DifferentiableAt ℝ k t ∧ ¬ Injective (fderiv ℝ k t)}
    have hS : μ (k '' S) = 0 := by
      refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
        (fun t ht => ht.1.hasFDerivAt.hasFDerivWithinAt) (fun t ht => ?_)
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (mt LinearMap.ker_eq_bot.mp ht.2)
    refine measure_mono_null ?_ hS
    rintro _ ⟨z, ⟨hz, hi, hd⟩, rfl⟩
    obtain ⟨heq, hk⟩ := constrained_singular ((hF z hz).differentiableAt one_ne_zero)
      (hL z hz) (hzero z hz) hd hi (hsing z hz)
    exact ⟨p z, hk, heq⟩
  choose V hV hnull using local_null
  obtain ⟨u, hus, huc, hu⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := s) (fun a _ => mem_nhdsWithin_of_mem_nhds (hV a))
  have := huc.to_subtype
  have hsub : L '' s ⊆ ⋃ a : u, L '' (s ∩ V a) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha, hva⟩ := mem_iUnion₂.mp (hu hz)
    exact mem_iUnion_of_mem (⟨a, ha⟩ : u) ⟨z, ⟨hz, hva⟩, rfl⟩
  exact measure_mono_null hsub (measure_iUnion_null fun a => hnull a (hus a.2))

/-- Almost every tilt makes the combined equations regular at all their solutions. -/
theorem ae_regular_tilt (F : Z → G) (L : Z → T) (U : Set Z)
    (hdim : Module.finrank ℝ Z = Module.finrank ℝ (G × T))
    (hF : ∀ z ∈ U, ContDiffAt ℝ 1 F z)
    (hr : ∀ z ∈ U, F z = 0 → Surjective (fderiv ℝ F z))
    (hL : ∀ z ∈ U, DifferentiableAt ℝ L z) :
    ∀ᵐ t ∂μ, ∀ z ∈ U, F z = 0 → L z = t →
      Bijective (fderiv ℝ (fun w => (F w, L w - t)) z) := by
  let s := {z ∈ U | F z = 0 ∧ ¬ Injective ((fderiv ℝ F z).prod (fderiv ℝ L z))}
  have hs : μ (L '' s) = 0 :=
    constrained_sard μ F L s hdim (fun _ h => h.2.1) (fun z h => hF z h.1)
      (fun z h => hr z h.1 h.2.1) (fun z h => hL z h.1) (fun _ h => h.2.2)
  have hgood : ∀ᵐ t ∂μ, t ∉ L '' s := ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hs)
  filter_upwards [hgood] with t ht z hz hFz hLz
  have hi : Injective ((fderiv ℝ F z).prod (fderiv ℝ L z)) := by
    by_contra! h
    exact ht ⟨z, ⟨hz, hFz, h⟩, hLz⟩
  rw [(((hF z hz).differentiableAt one_ne_zero).hasFDerivAt.prodMk
    ((hL z hz).hasFDerivAt.sub_const t)).fderiv]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := ((fderiv ℝ F z).prod (fderiv ℝ L z)).toLinearMap)).mp hi⟩

end Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem finrank_strongDual :
    Module.finrank ℝ (StrongDual ℝ E) = Module.finrank ℝ E :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm.trans
    Subspace.dual_finrank_eq

/-- Use a single tilt for countably many fibres in Theorem 3.6, Steps 3 and 6.
The multiplier space and the tilt space are the continuous duals. -/
theorem exists_regular_dual_tilt {ι : Type*} [Countable ι] (F : ι → E → G)
    (L : ι → E × StrongDual ℝ G → StrongDual ℝ E) (U : ι → Set E)
    (hF : ∀ i x, x ∈ U i → ContDiffAt ℝ 1 (F i) x)
    (hr : ∀ i x, x ∈ U i → F i x = 0 → Surjective (fderiv ℝ (F i) x))
    (hL : ∀ i z, z.1 ∈ U i → DifferentiableAt ℝ (L i) z) :
    ∃ t, ∀ i (z : E × StrongDual ℝ G), z.1 ∈ U i → F i z.1 = 0 → L i z = t →
      Bijective (fderiv ℝ (fun w : E × StrongDual ℝ G => (F i w.1, L i w - t)) z) := by
  borelize (StrongDual ℝ E)
  let μ : Measure (StrongDual ℝ E) := Measure.addHaar
  have hd : Module.finrank ℝ (E × StrongDual ℝ G) = Module.finrank ℝ (G × StrongDual ℝ E) := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_strongDual, finrank_strongDual, add_comm]
  have h : ∀ i, ∀ᵐ t ∂μ, ∀ z : E × StrongDual ℝ G, z.1 ∈ U i → F i z.1 = 0 → L i z = t →
      Bijective (fderiv ℝ (fun w : E × StrongDual ℝ G => (F i w.1, L i w - t)) z) := by
    intro i
    refine ae_regular_tilt μ (F i ∘ Prod.fst) (L i) (Prod.fst ⁻¹' U i) hd
      (fun z hz => (hF i z.1 hz).comp z contDiffAt_fst) ?_ (hL i)
    intro z hz hzero
    rw [(((hF i z.1 hz).differentiableAt one_ne_zero).hasFDerivAt.comp z
      hasFDerivAt_fst).fderiv]
    intro v
    obtain ⟨u, hu⟩ := hr i z.1 hz hzero v
    exact ⟨(u, 0), hu⟩
  exact (ae_all_iff.mpr h).exists

/-- A component minimum on a regular fibre gives a Lagrange multiplier. -/
theorem exists_multiplier_at_component_min {F : E → G} {φ : E → ℝ} {U : Set E}
    [LocallyConnectedSpace ↥{x : E | x ∈ U ∧ F x = 0}]
    (a : ↥{x : E | x ∈ U ∧ F x = 0}) (hU : IsOpen U)
    (hF : ContDiffAt ℝ 1 F a.val) (hr : Surjective (fderiv ℝ F a.val))
    (hφ : ContDiffAt ℝ 1 φ a.val)
    (hm : IsMinOn (fun z : ↥{x : E | x ∈ U ∧ F x = 0} => φ z.val) (connectedComponent a) a) :
    ∃ l : StrongDual ℝ G, l.comp (fderiv ℝ F a.val) = fderiv ℝ φ a.val := by
  have he : IsLocalExtrOn φ {x | F x = F a.val} a.val := by
    left
    obtain ⟨V, hV, heq⟩ := isOpen_induced_iff.mp (isOpen_connectedComponent (x := a))
    have ha : a.val ∈ V := by
      change a ∈ Subtype.val ⁻¹' V
      rw [heq]
      exact mem_connectedComponent
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds ha),
      mem_nhdsWithin_of_mem_nhds (hU.mem_nhds a.2.1), self_mem_nhdsWithin] with x hx hxu hfx
    let z : ↥{x : E | x ∈ U ∧ F x = 0} := ⟨x, hxu, hfx.trans a.2.2⟩
    have hz : z ∈ connectedComponent a := by rwa [← heq]
    exact hm hz
  obtain ⟨l, c, hne, hl⟩ := he.exists_linear_map_of_hasStrictFDerivAt
    (hF.hasStrictFDerivAt one_ne_zero) (hφ.hasStrictFDerivAt one_ne_zero)
  have hc : c ≠ 0 := by
    intro h
    have hz : l = 0 := by
      ext y
      obtain ⟨x, rfl⟩ := hr y
      simpa [h] using hl x
    exact hne (by simp [h, hz])
  refine ⟨-c⁻¹ • LinearMap.toContinuousLinearMap l, ?_⟩
  ext x
  change -c⁻¹ * l (fderiv ℝ F a.val x) = fderiv ℝ φ a.val x
  rw [eq_neg_of_add_eq_zero_left (hl x), smul_eq_mul, neg_mul_neg, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul]

end Hilbert16
end -- module Hilbert16.Sard

section -- module Hilbert16.Critical



/-!
# Regular charts and the critical system of Theorem 3.6

The multiplier is a covector. The tilt is computed as
`λ ∘ DₓF - Dₓρ`. We keep the original equations, append the
critical equations, and record the squared Jacobian determinant
as a new margin. A single tilt works for countably many fibres.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16.Datum

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

variable (D : Datum P X Y)

public def minor (j : Y →L[ℝ] X) (z : P × X) : ℝ :=
  determinant ((jac D.f z).comp j)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] in
theorem analytic_minor (j : Y →L[ℝ] X) : AnalyticOnNhd ℝ (D.minor j) D.dom.U :=
  fun z hz => (analytic_determinant _).comp
    (analytic_bilin (ContinuousLinearMap.compL ℝ Y X Y)
      (analytic_jac (D.analytic z hz)) analyticAt_const)

public def chart (j : Y →L[ℝ] X) : Datum P X Y where
  dom := D.dom.restrict (fun z => D.minor j z ^ 2)
    (fun z hz => (D.analytic_minor j z hz).fun_pow 2)
  f := D.f
  analytic z hz := D.analytic z hz.1

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] in
theorem mem_chart (j : Y →L[ℝ] X) (p : P) (x : X) :
    x ∈ (D.chart j).fibre p ↔ x ∈ D.fibre p ∧ Bijective ((jac D.f (p,x)).comp j) := by
  change (((p,x) ∈ D.dom.U ∧ 0 < D.minor j (p,x) ^ 2) ∧ D.f (p,x) = 0) ↔ _
  rw [sq_pos_iff, minor, determinant_ne_zero]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] in
theorem chart_fullRank (j : Y →L[ℝ] X) : (D.chart j).FullRank := by
  intro p x hx y
  obtain ⟨v, hv⟩ := ((D.mem_chart j p x).mp hx).2.2 y
  exact ⟨j v, hv⟩

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] in
theorem chart_regularSquare (j : Y ≃L[ℝ] X) : (D.chart j.toContinuousLinearMap).RegularSquare := by
  intro p x hx
  refine ⟨?_, D.chart_fullRank _ p x hx⟩
  intro u v huv
  obtain ⟨w, rfl⟩ := j.surjective u
  obtain ⟨z, rfl⟩ := j.surjective v
  exact congrArg j (((D.mem_chart _ _ _).mp hx).2.1 huv)

public def multiplierProjection (z : P × (X × StrongDual ℝ Y)) : P × X := (z.1, z.2.1)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem analytic_multiplierProjection (z : P × (X × StrongDual ℝ Y)) :
    AnalyticAt ℝ multiplierProjection z :=
  analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)

public def tiltMap (z : P × (X × StrongDual ℝ Y)) : StrongDual ℝ X :=
  z.2.2.comp (jac D.f (multiplierProjection z)) - jac D.rho (multiplierProjection z)

omit [FiniteDimensional ℝ P] in
theorem analytic_tiltMap (z : P × (X × StrongDual ℝ Y)) (hz : multiplierProjection z ∈ D.dom.U) :
    AnalyticAt ℝ D.tiltMap z := by
  have h := analytic_multiplierProjection z
  exact (analytic_bilin (ContinuousLinearMap.compL ℝ X Y ℝ)
    (analyticAt_snd.comp analyticAt_snd) ((analytic_jac (D.analytic _ hz)).comp h)).sub
    ((analytic_jac (D.analytic_rho _ hz)).comp h)

public def lagrange (t : StrongDual ℝ X) : Datum P (X × StrongDual ℝ Y) (Y × StrongDual ℝ X) where
  dom := D.dom.pull multiplierProjection analytic_multiplierProjection
  f z := (D.f (multiplierProjection z), D.tiltMap z - t)
  analytic z hz := ((D.analytic _ hz).comp (analytic_multiplierProjection z)).prod
    ((D.analytic_tiltMap z hz).sub analyticAt_const)

public def swapDual : (Y × StrongDual ℝ X) ≃L[ℝ] (X × StrongDual ℝ Y) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_strongDual, finrank_strongDual, add_comm])

public def critical (t : StrongDual ℝ X) : Datum P (X × StrongDual ℝ Y) (Y × StrongDual ℝ X) :=
  (D.lagrange t).chart swapDual.toContinuousLinearMap

omit [FiniteDimensional ℝ P] in
theorem critical_regularSquare (t : StrongDual ℝ X) : (D.critical t).RegularSquare :=
  (D.lagrange t).chart_regularSquare swapDual

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem rank_slice (hr : D.FullRank) (p : P) (x : X) (hx : x ∈ D.fibre p) :
    Surjective (fderiv ℝ (D.eqn p) x) := by
  unfold eqn
  rw [← jac_eq (D.analytic _ hx.1)]
  exact hr p x hx

omit [FiniteDimensional ℝ P] in
theorem exists_regular_tilt (hr : D.FullRank) (p : ℕ → P) :
    ∃ t : StrongDual ℝ X, ∀ n, (D.lagrange t).fibre (p n) ⊆ (D.critical t).fibre (p n) := by
  obtain ⟨t, ht⟩ := exists_regular_dual_tilt (fun n => D.eqn (p n))
    (fun n z => D.tiltMap (p n,z)) (fun n => (D.slice (p n)).U)
    (fun n x hx => (D.analytic_eqn (p n) x hx).contDiffAt)
    (fun n x hx h0 => D.rank_slice hr (p n) x ⟨hx, h0⟩)
    (fun n z hz => ((D.analytic_tiltMap (p n,z) hz).comp
      (analyticAt_const.prod analyticAt_id)).differentiableAt)
  refine ⟨t, fun n z hz => ((D.lagrange t).mem_chart _ _ _).mpr ⟨hz, ?_⟩⟩
  rw [jac_eq ((D.lagrange t).analytic _ hz.1)]
  have h₀ : D.f (p n,z.1) = 0 := congrArg Prod.fst hz.2
  have h₁ : D.tiltMap (p n,z) - t = 0 := congrArg Prod.snd hz.2
  exact (ht n z hz.1 h₀ (sub_eq_zero.mp h₁)).comp swapDual.bijective

omit [FiniteDimensional ℝ P] in
theorem component_has_multiplier (hr : D.FullRank) (t : StrongDual ℝ X) (p : P)
    (a : D.fibre p) : ∃ z ∈ connectedComponent a, ∃ l, (z.val,l) ∈ (D.lagrange t).fibre p := by
  have : LocallyConnectedSpace ↥{x : X | x ∈ (D.slice p).U ∧ D.eqn p x = 0} :=
    regular_locallyConnectedSpace (D.slice p).isOpen
      (fun x hx => (D.analytic_eqn p x hx).contDiffAt) (D.rank_slice hr p)
  obtain ⟨z, hz, hm⟩ := D.component_minimum p t a
  have hu := z.property.1
  obtain ⟨l, hl⟩ := exists_multiplier_at_component_min (U := (D.slice p).U)
    (F := D.eqn p) z (D.slice p).isOpen (D.analytic_eqn p _ hu).contDiffAt
    (D.rank_slice hr _ _ z.property) ((D.slice p).analytic_tilted t _ hu).contDiffAt hm
  refine ⟨z, hz, l, hu, Prod.ext z.property.2 ?_⟩
  change (l.comp (jac D.f (p,z.val)) - jac D.rho (p,z.val)) - t = 0
  rw [jac_eq (D.analytic _ hu), jac_eq (D.analytic_rho _ hu)]
  change (l.comp (fderiv ℝ (D.eqn p) z.val) - fderiv ℝ (D.slice p).barrier z.val) - t = 0
  have hd := (((D.slice p).analytic_barrier _ hu).differentiableAt.hasFDerivAt.add
    t.hasFDerivAt).fderiv
  change fderiv ℝ ((D.slice p).tilted t) z.val = _ at hd
  rw [hl, hd, add_sub_cancel_left, sub_self]

omit [FiniteDimensional ℝ P] in
/-- Equations (3.5)–(3.6) count components, with a common tilt. -/
theorem count_components_by_critical (hr : D.FullRank) (p : ℕ → P) :
    ∃ t, ∀ n, ENat.card (ConnectedComponents (D.fibre (p n))) ≤
      ((D.critical t).fibre (p n)).encard := by
  obtain ⟨t, ht⟩ := D.exists_regular_tilt hr p
  refine ⟨t, fun n => ?_⟩
  let π : (D.critical t).fibre (p n) → ConnectedComponents (D.fibre (p n)) :=
    fun w => ConnectedComponents.mk
      ⟨w.val.1, w.property.1.1, congrArg Prod.fst w.property.2⟩
  have hπ : Surjective π := by
    intro c
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨z, hz, l, hl⟩ := D.component_has_multiplier hr t (p n) a
    exact ⟨⟨(z.val,l), ht n hl⟩, ConnectedComponents.coe_eq_coe'.mpr hz⟩
  obtain ⟨σ, hσ⟩ := hπ.hasRightInverse
  exact ENat.card_le_card_of_injective hσ.injective

end Hilbert16.Datum
end
end -- module Hilbert16.Critical

section -- module Hilbert16.Expressions



/-!
# Finite differential expressions (§3.1, Definition 3.2)

Vector-valued operations abbreviate finitely many scalar operations.
In bases, linear and bilinear maps are finite sums of scalar multiples
and products. Differentiation takes the full ambient derivative,
including in the parameter directions. Inversion requires a margin.
To invert h one may first add h² as a margin and multiply h by
its reciprocal. The only change of independent variables is a
surjective linear projection from an enlarged coordinate space.
-/

noncomputable section
open Set Function
open scoped Topology

namespace Hilbert16.Datum

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

public inductive Expr (D : Datum P X Y) :
    {A B : Type} → [NormedAddCommGroup A] → [NormedSpace ℝ A] → [FiniteDimensional ℝ A] →
    [NormedAddCommGroup B] → [NormedSpace ℝ B] → [FiniteDimensional ℝ B] →
    (A →L[ℝ] P × X) → (A → B) → Prop where
  | eqn : Expr D (ContinuousLinearMap.id ℝ _) D.f
  | margin (i : Fin D.dom.size) : Expr D (ContinuousLinearMap.id ℝ _) (D.dom.g i)
  | invMargin (i : Fin D.dom.size) : Expr D (ContinuousLinearMap.id ℝ _) (fun z => (D.dom.g i z)⁻¹)
  | const {A B : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {π : A →L[ℝ] P × X} (b : B) : Expr D π (fun _ => b)
  | var {A : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      {π : A →L[ℝ] P × X} : Expr D π id
  | linear {A B C : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      {π : A →L[ℝ] P × X} {f : A → B} (u : B →L[ℝ] C) (hf : Expr D π f) :
      Expr D π (fun z => u (f z))
  | bilin {A B C T : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      {π : A →L[ℝ] P × X} {f : A → B} {g : A → C} (u : B →L[ℝ] C →L[ℝ] T)
      (hf : Expr D π f) (hg : Expr D π g) : Expr D π (fun z => u (f z) (g z))
  | add {A B : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {π : A →L[ℝ] P × X} {f g : A → B} (hf : Expr D π f) (hg : Expr D π g) :
      Expr D π (fun z => f z + g z)
  | sub {A B : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {π : A →L[ℝ] P × X} {f g : A → B} (hf : Expr D π f) (hg : Expr D π g) :
      Expr D π (fun z => f z - g z)
  | diff {A B : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {π : A →L[ℝ] P × X} {f : A → B} (hf : Expr D π f) : Expr D π (fderiv ℝ f)
  | lift {A B C : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      {π : A →L[ℝ] P × X} {f : A → B} (u : C →L[ℝ] A) (hu : Surjective u) (hf : Expr D π f) :
      Expr D (π.comp u) (f ∘ u)

namespace Expr

variable {A B C T : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

variable {D : Datum P X Y} {π : A →L[ℝ] P × X}

theorem analytic {f : A → B} (hf : Expr D π f) : AnalyticOnNhd ℝ f (π ⁻¹' D.dom.U) := by
  induction hf with
  | eqn => exact D.analytic
  | margin i => exact D.dom.analytic i
  | invMargin i => exact fun z hz => (D.dom.analytic i z hz).inv (D.dom.positive i z hz).ne'
  | const _ => exact fun _ _ => analyticAt_const
  | var => exact fun _ _ => analyticAt_id
  | linear u _ hf => exact fun z hz => (u.analyticAt _).comp (hf z hz)
  | bilin u _ _ hf hg => exact fun z hz => analytic_bilin u (hf z hz) (hg z hz)
  | add _ _ hf hg => exact fun z hz => (hf z hz).add (hg z hz)
  | sub _ _ hf hg => exact fun z hz => (hf z hz).sub (hg z hz)
  | diff _ hf => exact fun z hz => (hf z hz).fderiv
  | lift u _ _ hf => exact fun z hz => (hf (u z) hz).comp (u.analyticAt z)

theorem mul {f g : A → ℝ} (hf : Expr D π f) (hg : Expr D π g) :
    Expr D π (fun z => f z * g z) :=
  bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

theorem square {f : A → ℝ} (hf : Expr D π f) : Expr D π (fun z => f z ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem sum {ι : Type} (s : Finset ι) {f : ι → A → B} (hf : ∀ i, Expr D π (f i)) :
    Expr D π (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (D := D) (π := π) (0 : B))
  | insert i s h ih => simpa [Finset.sum_insert h] using (hf i).add ih

theorem prod {ι : Type} (s : Finset ι) {f : ι → A → ℝ} (hf : ∀ i, Expr D π (f i)) :
    Expr D π (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (D := D) (π := π) (1 : ℝ))
  | insert i s h ih => simpa [Finset.prod_insert h] using (hf i).mul ih

theorem det {f : A → (B →L[ℝ] B)} (hf : Expr D π f) :
    Expr D π (fun z => determinant (f z)) := by
  classical
  let b := Module.finBasis ℝ B
  have heq (z : A) : determinant (f z) = (LinearMap.toMatrix b b (f z).toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  simp_rw [heq, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply sum
  intro σ
  apply mul (const _)
  apply prod
  intro i
  exact linear (LinearMap.toContinuousLinearMap (b.coord (σ i)))
    (linear (ContinuousLinearMap.apply ℝ B (b i)) hf)

theorem quad {f : A → B} (hf : Expr D π f) : Expr D π (fun z => Domain.quad (f z)) := by
  let h := linear (Domain.coords B).toContinuousLinearMap hf
  have H := bilin (innerSL ℝ) h h
  change Expr D π (fun z => inner ℝ (Domain.coords B (f z)) (Domain.coords B (f z))) at H
  simp only [real_inner_self_eq_norm_sq] at H
  exact H

theorem jacobian {f : P × X → B} (hf : Expr D (ContinuousLinearMap.id ℝ _) f) : Expr D (ContinuousLinearMap.id ℝ _) (jac f) :=
  bilin (ContinuousLinearMap.compL ℝ X (P × X) B) hf.diff (const _)

theorem barrier : Expr D (ContinuousLinearMap.id ℝ _) D.rho :=
  ((const 1).add (linear (ContinuousLinearMap.snd ℝ P X) var).quad).add
    (sum Finset.univ fun i => (invMargin i).square)

end Expr
end Hilbert16.Datum
end
end -- module Hilbert16.Expressions

section -- module Hilbert16.Derived



/-!
# Derived systems and hereditary finiteness

Surjective linear projections allow new free coordinates and changes
of coordinates. Original equations are retained, also when adjoining
multiplier equations. Each domain restriction appends a positive margin.
The constructions preserve admissibility by `Domain.pull` and
`Domain.restrict`. No finiteness is built into `Datum`.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16.Datum

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

section
variable {A B C : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

public def restrictBy (D : Datum P X Y) {h : P × X → ℝ} (hh : Expr D (ContinuousLinearMap.id ℝ _) h) : Datum P X Y where
  dom := D.dom.restrict h hh.analytic
  f := D.f
  analytic z hz := D.analytic z hz.1

public def project (D : Datum P X Y) (u : A × B →L[ℝ] P × X) : Datum A B Y where
  dom := D.dom.pull u u.analyticAt
  f := D.f ∘ u
  analytic z hz := (D.analytic _ hz).comp (u.analyticAt z)

public def append (D : Datum P X Y) (u : A × B →L[ℝ] P × X)
    {g : A × B → C} (hg : Expr D u g) : Datum A B (Y × C) where
  dom := D.dom.pull u u.analyticAt
  f z := (D.f (u z), g z)
  analytic z hz := ((D.analytic _ hz).comp (u.analyticAt z)).prod (hg.analytic z hz)

end

/-- The finite constructions of Definition 3.2, in vector coordinates. -/
public inductive Derived (D : Datum P X Y) :
    {A B C : Type} → [NormedAddCommGroup A] → [NormedSpace ℝ A] → [FiniteDimensional ℝ A] →
    [NormedAddCommGroup B] → [NormedSpace ℝ B] → [FiniteDimensional ℝ B] →
    [NormedAddCommGroup C] → [NormedSpace ℝ C] → [FiniteDimensional ℝ C] →
    Datum A B C → Prop where
  | self : Derived D D
  | restrict {A B C : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      {E : Datum A B C} (hE : Derived D E) {h : A × B → ℝ} (hh : Expr E (ContinuousLinearMap.id ℝ _) h) :
      Derived D (E.restrictBy hh)
  | project {A B C M N : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
      [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
      {E : Datum A B C} (hE : Derived D E) (u : M × N →L[ℝ] A × B) (hu : Surjective u) :
      Derived D (E.project u)
  | append {A B C M N T : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
      [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
      [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      {E : Datum A B C} (hE : Derived D E) (u : M × N →L[ℝ] A × B) (hu : Surjective u)
      {g : M × N → T} (hg : Expr E u g) : Derived D (E.append u hg)

variable {A B C M N T : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

/-- Lemma 3.3(i). -/
theorem Derived.trans {D : Datum P X Y} {E : Datum A B C} {G : Datum M N T}
    (hE : D.Derived E) (hG : E.Derived G) : D.Derived G := by
  induction hG with
  | self => exact hE
  | restrict _ hh ih => exact ih.restrict hh
  | project _ u hu ih => exact ih.project u hu
  | append _ u hu hg ih => exact ih.append u hu hg

public def solutions (D : Datum P X Y) : Set (P × X) :=
  {z | z ∈ D.dom.U ∧ D.f z = 0}

/-- Isolation with all parameters, graph coordinates and multipliers free. -/
public def isolated (D : Datum P X Y) : Set (P × X) :=
  {z | z ∈ D.solutions ∧ ∀ᶠ w in 𝓝 z, w ∈ D.solutions → w = z}

/-- Equation (3.1). Each derived system is tested separately. -/
public def HF (D : Datum P X Y) : Prop :=
  ∀ {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    (E : Datum A B C), D.Derived E → E.isolated.Finite

theorem HF.derived {D : Datum P X Y} (h : D.HF) {E : Datum A B C} (he : D.Derived E) : E.HF :=
  fun G hg => h G (he.trans hg)

variable (D : Datum P X Y)

theorem derived_chart (j : Y →L[ℝ] X) : D.Derived (D.chart j) := by
  have hi : Expr D (ContinuousLinearMap.id ℝ _) (fun z => D.minor j z ^ 2) :=
    (Expr.bilin (ContinuousLinearMap.compL ℝ Y X Y) Expr.eqn.jacobian (Expr.const j)).det.square
  exact Derived.self.restrict hi

public def dropMultiplier : P × (X × StrongDual ℝ Y) →L[ℝ] P × X :=
  (ContinuousLinearMap.fst ℝ P _).prod
    ((ContinuousLinearMap.fst ℝ X _).comp (ContinuousLinearMap.snd ℝ P _))

theorem derived_lagrange (t : StrongDual ℝ X) : D.Derived (D.lagrange t) := by
  let π : P × (X × StrongDual ℝ Y) →L[ℝ] P × X := dropMultiplier
  have hπ : Surjective π := fun z => ⟨(z.1, z.2, 0), rfl⟩
  have hl : Expr D π (fun z : P × (X × StrongDual ℝ Y) => z.2.2) :=
    Expr.linear (ContinuousLinearMap.snd ℝ X (StrongDual ℝ Y))
      (Expr.linear (ContinuousLinearMap.snd ℝ P (X × StrongDual ℝ Y)) Expr.var)
  have hj : Expr D π (fun z => jac D.f (π z)) := Expr.lift π hπ Expr.eqn.jacobian
  have hb : Expr D π (fun z => jac D.rho (π z)) := Expr.lift π hπ Expr.barrier.jacobian
  have ht : Expr D π (fun z => D.tiltMap z - t) :=
    ((Expr.bilin (ContinuousLinearMap.compL ℝ X Y ℝ) hl hj).sub hb).sub (Expr.const t)
  exact Derived.self.append π hπ ht

theorem derived_critical (t : StrongDual ℝ X) : D.Derived (D.critical t) :=
  (D.derived_lagrange t).trans ((D.lagrange t).derived_chart _)

end Hilbert16.Datum
end
end -- module Hilbert16.Derived

section -- module Hilbert16.Jet



/-!
# Independent jets (§3.6)

A single vector h collects the basic functions on E. A jet is formed
*before* the argument projection π. A polynomial in jets is a finite
expression using the independent coordinates, constants, linear and
bilinear maps, and values of the jets. Differentiation and division
are absent from the polynomial operations.
-/

noncomputable section
open Set Function

namespace Hilbert16

variable {E Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

public inductive Jet (h : E → Z) : {B : Type} → [NormedAddCommGroup B] → [NormedSpace ℝ B] →
    [FiniteDimensional ℝ B] → (E → B) → Prop where
  | base : Jet h h
  | next {B : Type}
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {f : E → B} (hf : Jet h f) : Jet h (fderiv ℝ f)

variable {A : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

public inductive JetPoly (h : E → Z) (π : A →L[ℝ] E) :
    {B : Type} → [NormedAddCommGroup B] → [NormedSpace ℝ B] → [FiniteDimensional ℝ B] →
    (A → B) → Prop where
  | leaf {B : Type}
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {f : E → B} (hf : Jet h f) : JetPoly h π (fun z => f (π z))
  | const {B : Type}
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      (b : B) : JetPoly h π (fun _ => b)
  | var : JetPoly h π id
  | add {B : Type}
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {f g : A → B} (hf : JetPoly h π f) (hg : JetPoly h π g) :
      JetPoly h π (fun z => f z + g z)
  | linear {B C : Type}
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      (u : B →L[ℝ] C) {f : A → B} (hf : JetPoly h π f) : JetPoly h π (fun z => u (f z))
  | bilin {B C T : Type}
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      (u : B →L[ℝ] C →L[ℝ] T) {f : A → B} {g : A → C}
      (hf : JetPoly h π f) (hg : JetPoly h π g) : JetPoly h π (fun z => u (f z) (g z))

variable {B C T N : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

variable {h : E → Z} {π : A →L[ℝ] E} {U : Set E}

theorem Jet.analytic {f : E → B} (hf : Jet h f) (hh : AnalyticOnNhd ℝ h U) :
    AnalyticOnNhd ℝ f U := by
  induction hf with
  | base => exact hh
  | next _ ih => exact fun x hx => (ih x hx).fderiv

namespace JetPoly

theorem analytic {f : A → B} (hf : JetPoly h π f) (hh : AnalyticOnNhd ℝ h U) :
    AnalyticOnNhd ℝ f (π ⁻¹' U) := by
  induction hf with
  | leaf hj => exact fun x hx => (hj.analytic hh _ hx).comp (π.analyticAt x)
  | const _ => exact fun _ _ => analyticAt_const
  | var => exact fun _ _ => analyticAt_id
  | add _ _ hf hg => exact fun x hx => (hf x hx).add (hg x hx)
  | linear u _ hf => exact fun x hx => (u.analyticAt _).comp (hf x hx)
  | bilin u _ _ hf hg => exact fun x hx => analytic_bilin u (hf x hx) (hg x hx)

theorem pull {f : A → B} (hf : JetPoly h π f) (u : N →L[ℝ] A) :
    JetPoly h (π.comp u) (fun z => f (u z)) := by
  induction hf with
  | leaf hj => exact leaf hj
  | const b => exact const b
  | var => exact linear u var
  | add _ _ hf hg => exact hf.add hg
  | linear v _ hf => exact linear v hf
  | bilin v _ _ hf hg => exact bilin v hf hg

theorem smul {b : A → ℝ} {f : A → B} (hb : JetPoly h π b) (hf : JetPoly h π f) :
    JetPoly h π (fun z => b z • f z) :=
  bilin (ContinuousLinearMap.lsmul ℝ ℝ) hb hf

theorem mul {f g : A → ℝ} (hf : JetPoly h π f) (hg : JetPoly h π g) :
    JetPoly h π (fun z => f z * g z) := hf.smul hg

theorem neg {f : A → B} (hf : JetPoly h π f) : JetPoly h π (fun z => -f z) := by
  simpa only [neg_one_smul] using (const (-1 : ℝ)).smul hf

theorem sub {f g : A → B} (hf : JetPoly h π f) (hg : JetPoly h π g) :
    JetPoly h π (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pair {f : A → B} {g : A → C} (hf : JetPoly h π f) (hg : JetPoly h π g) :
    JetPoly h π (fun z => (f z, g z)) := by
  simpa using (linear (ContinuousLinearMap.inl ℝ B C) hf).add
    (linear (ContinuousLinearMap.inr ℝ B C) hg)

theorem clmComp {f : A → C →L[ℝ] T} {g : A → B →L[ℝ] C}
    (hf : JetPoly h π f) (hg : JetPoly h π g) :
    JetPoly h π (fun z => (f z).comp (g z)) :=
  bilin (ContinuousLinearMap.compL ℝ B C T) hf hg

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ C]
  [FiniteDimensional ℝ T] in
private theorem d_bilin (u : B →L[ℝ] C →L[ℝ] T) {f : A → B} {g : A → C}
    {df : A →L[ℝ] B} {dg : A →L[ℝ] C} {x : A}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun z => u (f z) (g z))
      ((u (f x)).comp dg + (u.flip (g x)).comp df) x :=
  ((u.hasFDerivAt.comp x hf).clm_apply hg)

/-- The chain and product rules move every derivative to the leaves.
The new expression uses only finitely many additional jets. -/
theorem derivative {f : A → B} (hf : JetPoly h π f) (hh : AnalyticOnNhd ℝ h U) :
    ∃ df : A → (A →L[ℝ] B), JetPoly h π df ∧
      ∀ z, π z ∈ U → HasFDerivAt f (df z) z := by
  induction hf with
  | leaf hj =>
    exact ⟨_, (leaf hj.next).clmComp (const π), fun z hz =>
      (hj.analytic hh _ hz).differentiableAt.hasFDerivAt.comp z π.hasFDerivAt⟩
  | const b => exact ⟨_, const 0, fun z _ => hasFDerivAt_const b z⟩
  | var => exact ⟨_, const (ContinuousLinearMap.id ℝ A), fun z _ => hasFDerivAt_id z⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨df, hf, hdf⟩ := ih1
    obtain ⟨dg, hg, hdg⟩ := ih2
    exact ⟨_, hf.add hg, fun z hz => (hdf z hz).add (hdg z hz)⟩
  | linear u _ ih =>
    obtain ⟨df, hf, hdf⟩ := ih
    exact ⟨_, (const u).clmComp hf, fun z hz => u.hasFDerivAt.comp z (hdf z hz)⟩
  | bilin u hf hg ih1 ih2 =>
    obtain ⟨df, hf', hdf⟩ := ih1
    obtain ⟨dg, hg', hdg⟩ := ih2
    exact ⟨_, ((linear u hf).clmComp hg').add ((linear u.flip hg).clmComp hf'),
      fun z hz => d_bilin u (hdf z hz) (hdg z hz)⟩

end JetPoly
end Hilbert16
end
end -- module Hilbert16.Jet

section -- module Hilbert16.RationalJet



/-!
# Clearing denominators (§3.6)

A vector of functions has one scalar denominator. Its numerator
and denominator are finite polynomials in independent jets. The
identity holds on the open domain and requires no extension of the
reciprocal to the boundary.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16

variable {E Z A B C T N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

public def RationalJet (h : E → Z) (π : A →L[ℝ] E) (S : Set A) (f : A → B) : Prop :=
  ∃ (a : A → B) (b : A → ℝ), JetPoly h π a ∧ JetPoly h π b ∧
    ∀ z ∈ S, b z ≠ 0 ∧ b z • f z = a z

variable {h : E → Z} {π : A →L[ℝ] E} {S : Set A} {f : A → B}

theorem JetPoly.rational (hf : JetPoly h π f) : RationalJet h π S f :=
  ⟨f, fun _ => 1, hf, .const _, fun _ _ => ⟨one_ne_zero, one_smul _ _⟩⟩

namespace RationalJet

theorem mono (hf : RationalJet h π S f) {S' : Set A} (hsub : S' ⊆ S) :
    RationalJet h π S' f := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  exact ⟨a,b,ha,hb,fun z hz => he z (hsub hz)⟩

theorem pull (hf : RationalJet h π S f) (u : N →L[ℝ] A) :
    RationalJet h (π.comp u) (u ⁻¹' S) (f ∘ u) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  exact ⟨a ∘ u, b ∘ u, ha.pull u, hb.pull u, fun z hz => he (u z) hz⟩

theorem linear (v : B →L[ℝ] C) (hf : RationalJet h π S f) :
    RationalJet h π S (fun z => v (f z)) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  refine ⟨_, b, JetPoly.linear v ha, hb, fun z hz => ⟨(he z hz).1, ?_⟩⟩
  rw [← map_smul, (he z hz).2]

theorem bilin (v : B →L[ℝ] C →L[ℝ] T) {g : A → C}
    (hf : RationalJet h π S f) (hg : RationalJet h π S g) :
    RationalJet h π S (fun z => v (f z) (g z)) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  obtain ⟨c,d,hc,hd,hg⟩ := hg
  refine ⟨_, _, JetPoly.bilin v ha hc, hb.mul hd, fun z hz =>
    ⟨mul_ne_zero (he z hz).1 (hg z hz).1, ?_⟩⟩
  change (b z * d z) • v (f z) (g z) = v (a z) (c z)
  rw [← (he z hz).2, ← (hg z hz).2, map_smul v, smul_apply, map_smul, smul_smul]

theorem add {g : A → B} (hf : RationalJet h π S f) (hg : RationalJet h π S g) :
    RationalJet h π S (fun z => f z + g z) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  obtain ⟨c,d,hc,hd,hg⟩ := hg
  refine ⟨_, _, (hd.smul ha).add (hb.smul hc), hb.mul hd, fun z hz =>
    ⟨mul_ne_zero (he z hz).1 (hg z hz).1, ?_⟩⟩
  change (b z * d z) • (f z + g z) = d z • a z + b z • c z
  rw [← (he z hz).2, ← (hg z hz).2, smul_add, smul_smul, smul_smul, mul_comm (d z)]

theorem neg (hf : RationalJet h π S f) : RationalJet h π S (fun z => -f z) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  exact ⟨_, b, ha.neg, hb, fun z hz => ⟨(he z hz).1, by simp [smul_neg, (he z hz).2]⟩⟩

theorem sub {g : A → B} (hf : RationalJet h π S f) (hg : RationalJet h π S g) :
    RationalJet h π S (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pair {g : A → C} (hf : RationalJet h π S f) (hg : RationalJet h π S g) :
    RationalJet h π S (fun z => (f z,g z)) := by
  simpa using (linear (ContinuousLinearMap.inl ℝ B C) hf).add
    (linear (ContinuousLinearMap.inr ℝ B C) hg)

theorem inv {g : A → ℝ} (hg : RationalJet h π S g) (hn : ∀ z ∈ S, g z ≠ 0) :
    RationalJet h π S (fun z => (g z)⁻¹) := by
  obtain ⟨a,b,ha,hb,he⟩ := hg
  refine ⟨b, a, hb, ha, fun z hz => ?_⟩
  rw [← (he z hz).2]
  exact ⟨mul_ne_zero (he z hz).1 (hn z hz), by simp [smul_eq_mul, hn z hz]⟩

theorem diff {U : Set E} (hh : AnalyticOnNhd ℝ h U) (ho : IsOpen S) (hs : MapsTo π S U)
    (hf : RationalJet h π S f) (hf' : ∀ z ∈ S, DifferentiableAt ℝ f z) :
    RationalJet h π S (fderiv ℝ f) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  obtain ⟨da,hda,dha⟩ := ha.derivative hh
  obtain ⟨db,hdb,dhb⟩ := hb.derivative hh
  refine ⟨_, _, (hb.smul hda).sub (JetPoly.bilin (ContinuousLinearMap.smulRightL ℝ A B) hdb ha),
    hb.mul hb, fun z hz => ⟨mul_ne_zero (he z hz).1 (he z hz).1, ?_⟩⟩
  have heq : a =ᶠ[𝓝 z] fun w => b w • f w :=
    (ho.eventually_mem hz).mono fun w hw => (he w hw).2.symm
  have hder := (dha z (hs hz)).unique
    (((dhb z (hs hz)).fun_smul (hf' z hz).hasFDerivAt).congr_of_eventuallyEq heq)
  change (b z * b z) • fderiv ℝ f z = b z • da z - (db z).smulRight (a z)
  rw [hder, smul_add, smul_smul, ← (he z hz).2]
  have hsr : (db z).smulRight (b z • f z) = b z • (db z).smulRight (f z) := by
    ext x
    exact smul_comm _ _ _
  rw [hsr, add_sub_cancel_right]

theorem clear (hf : RationalJet h π S f) :
    ∃ a : A → B, JetPoly h π a ∧ ∀ z ∈ S, f z = 0 ↔ a z = 0 := by
  obtain ⟨a,b,ha,_,he⟩ := hf
  exact ⟨a, ha, fun z hz => by rw [← (he z hz).2, smul_eq_zero, or_iff_right (he z hz).1]⟩

end RationalJet
end Hilbert16
end
end -- module Hilbert16.RationalJet

section -- module Hilbert16.Clearing



/-!
# Reduction to fixed polynomials in jets (Lemma 3.18)

A finite vector of analytic functions may include exponentials and
logarithms at independent arguments. Projection of a derived point
keeps all original arguments. The scalar denominator for each whole
vector equation stays nonzero throughout the derived domain.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16.Datum

variable {P X Y E Z A B C : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

variable {D : Datum P X Y} {h : E → Z} {π : P × X →L[ℝ] E} {U : Set E}

/-- Equations and *all* margins are rational expressions in the
independent coordinates and finitely many jets of h at π. -/
public structure Presentation (D : Datum P X Y) (h : E → Z) (π : P × X →L[ℝ] E) (U : Set E) :
    Prop where
  analytic : AnalyticOnNhd ℝ h U
  maps : MapsTo π D.dom.U U
  eqn : RationalJet h π D.dom.U D.f
  margins : ∀ i, RationalJet h π D.dom.U (D.dom.g i)

theorem Presentation.expr (r : D.Presentation h π U) {q : A →L[ℝ] P × X} {g : A → B}
    (hg : Expr D q g) : RationalJet h (π.comp q) (q ⁻¹' D.dom.U) g := by
  induction hg with
  | eqn => exact r.eqn
  | margin i => exact r.margins i
  | invMargin i => exact (r.margins i).inv (fun z hz => (D.dom.positive i z hz).ne')
  | const c => exact (JetPoly.const c).rational
  | var => exact JetPoly.var.rational
  | linear u _ ih => exact ih.linear u
  | bilin u _ _ ih jh => exact ih.bilin u jh
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh
  | @diff A B _ _ _ _ _ _ q f hf ih =>
    exact ih.diff r.analytic (D.dom.isOpen.preimage q.continuous)
      (fun _ hz => r.maps hz) (fun z hz => (hf.analytic z hz).differentiableAt)
  | lift u _ _ ih => exact ih.pull u

theorem Presentation.restrict (r : D.Presentation h π U) {g : P × X → ℝ}
    (hg : Expr D (ContinuousLinearMap.id ℝ _) g) : (D.restrictBy hg).Presentation h π U := by
  have hi : (D.restrictBy hg).dom.U ⊆ D.dom.U := inter_subset_left
  refine ⟨r.analytic, fun _ hx => r.maps (hi hx), r.eqn.mono hi, ?_⟩
  intro i
  exact Fin.cases ((r.expr hg).mono hi) (fun j => (r.margins j).mono hi) i

theorem Presentation.project (r : D.Presentation h π U) (q : A × B →L[ℝ] P × X) :
    (D.project q).Presentation h (π.comp q) U :=
  ⟨r.analytic, fun _ hz => r.maps hz, r.eqn.pull q, fun i => (r.margins i).pull q⟩

theorem Presentation.append (r : D.Presentation h π U) (q : A × B →L[ℝ] P × X)
    {g : A × B → C} (hg : Expr D q g) : (D.append q hg).Presentation h (π.comp q) U :=
  ⟨r.analytic, fun _ hz => r.maps hz, (r.eqn.pull q).pair (r.expr hg),
    fun i => (r.margins i).pull q⟩

/-- The original projection is surjective. It maps each derived solution
to an original solution, even when it forgets unbounded coordinates. -/
theorem Presentation.derived (r : D.Presentation h π U) {G : Datum A B C} (hG : D.Derived G) :
    ∃ q : A × B →L[ℝ] P × X, Surjective q ∧ MapsTo q G.solutions D.solutions ∧
      G.Presentation h (π.comp q) U := by
  induction hG with
  | self => exact ⟨ContinuousLinearMap.id ℝ _, surjective_id, fun _ hz => hz, r⟩
  | restrict _ hg ih =>
    obtain ⟨q,hq,hs,hp⟩ := ih
    exact ⟨q,hq,fun _ hz => hs ⟨hz.1.1, hz.2⟩,hp.restrict hg⟩
  | project _ u hu ih =>
    obtain ⟨q,hq,hs,hp⟩ := ih
    exact ⟨q.comp u, hq.comp hu, fun _ hz => hs hz, hp.project u⟩
  | append _ u hu hg ih =>
    obtain ⟨q,hq,hs,hp⟩ := ih
    exact ⟨q.comp u, hq.comp hu, fun _ hz => hs ⟨hz.1, congrArg Prod.fst hz.2⟩, hp.append u hg⟩

end Hilbert16.Datum

namespace Hilbert16

/-- Isolation in the ambient space. Strict domain restrictions may
be discarded in a neighbourhood of an interior solution. -/
public def isolatedZeros {A B : Type*} [TopologicalSpace A] [Zero B] (f : A → B) : Set A :=
  {z | f z = 0 ∧ ∀ᶠ w in 𝓝 z, f w = 0 → w = z}

theorem isolatedZeros_of_germ {A B C : Type*} [TopologicalSpace A] [Zero B] [Zero C]
    {f : A → B} {g : A → C} {z : A} (he : ∀ᶠ w in 𝓝 z, f w = 0 ↔ g w = 0) :
    z ∈ isolatedZeros f ↔ z ∈ isolatedZeros g := by
  constructor
  · rintro ⟨hf, hi⟩
    exact ⟨he.self_of_nhds.mp hf, (he.and hi).mono fun _ hw h => hw.2 (hw.1.mpr h)⟩
  · rintro ⟨hg, hi⟩
    exact ⟨he.self_of_nhds.mpr hg, (he.and hi).mono fun _ hw h => hw.2 (hw.1.mp h)⟩

namespace Datum

variable {P X Y E Z A B C : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

variable {D : Datum P X Y} {h : E → Z} {π : P × X →L[ℝ] E} {U : Set E}

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem isolated_eq (D : Datum P X Y) : D.isolated = D.dom.U ∩ isolatedZeros D.f := by
  ext z
  constructor
  · rintro ⟨⟨hu,hf⟩,hi⟩
    exact ⟨hu,hf,(hi.and (D.dom.isOpen.eventually_mem hu)).mono fun _ hw h => hw.1 ⟨hw.2,h⟩⟩
  · rintro ⟨hu,hf,hi⟩
    exact ⟨⟨hu,hf⟩,hi.mono fun _ hw h => hw h.2⟩

/-- Denominators can be cleared without changing a single isolated
solution anywhere in the declared open domain. -/
theorem Presentation.clear (r : D.Presentation h π U) :
    ∃ a : P × X → Y, JetPoly h π a ∧ D.isolated = D.dom.U ∩ isolatedZeros a := by
  obtain ⟨a,ha,he⟩ := r.eqn.clear
  refine ⟨a,ha,?_⟩
  rw [D.isolated_eq]
  ext z
  by_cases hz : z ∈ D.dom.U
  · have hg := isolatedZeros_of_germ ((D.dom.isOpen.eventually_mem hz).mono he)
    simpa only [mem_inter_iff, hz, true_and] using hg
  · simp only [mem_inter_iff, hz, false_and]

/-- The universal presentation using the original data themselves. -/
public def basic (D : Datum P X Y) (z : P × X) : Y × (Fin D.dom.size → ℝ) :=
  (D.f z, fun i => D.dom.g i z)

theorem presentation_basic (D : Datum P X Y) :
    D.Presentation D.basic (ContinuousLinearMap.id ℝ _) D.dom.U := by
  have he : JetPoly D.basic (ContinuousLinearMap.id ℝ _) D.basic := .leaf .base
  refine ⟨fun z hz => (D.analytic z hz).prod (analyticAt_pi_iff.mpr fun i => D.dom.analytic i z hz),
    fun _ hz => hz, (JetPoly.linear (ContinuousLinearMap.fst ℝ _ _) he).rational, ?_⟩
  intro i
  exact (JetPoly.linear (ContinuousLinearMap.proj i)
    (JetPoly.linear (ContinuousLinearMap.snd ℝ _ _) he)).rational

theorem derived_clear (D : Datum P X Y) {G : Datum A B C} (hG : D.Derived G) :
    ∃ (q : A × B →L[ℝ] P × X) (a : A × B → C), Surjective q ∧
      MapsTo q G.solutions D.solutions ∧ JetPoly D.basic q a ∧
      G.isolated = G.dom.U ∩ isolatedZeros a := by
  obtain ⟨q,hq,hs,hp⟩ := D.presentation_basic.derived hG
  obtain ⟨a,ha,he⟩ := hp.clear
  exact ⟨q,a,hq,hs,ha,he⟩

end Datum
end Hilbert16
end
end -- module Hilbert16.Clearing

section -- module Hilbert16.LocalZeros



/-!
# Local finiteness and Weierstrass coordinates

Finiteness here concerns *isolated* zeros. The ambient analytic zero
locus may contain positive-dimensional components. Local finiteness
at a point also rules out accumulation at singular nonisolated zeros.
-/

noncomputable section
open Set Function Filter
open scoped Topology

namespace Hilbert16

public def FiniteNear {E : Type*} [TopologicalSpace E] (S : Set E) (x : E) : Prop :=
  ∃ K : Set E, K.Finite ∧ ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ K

section
variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [Zero C]

theorem isolated_comp_homeo (e : A ≃ₜ B) (f : B → C) (a : A) :
    a ∈ isolatedZeros (f ∘ e) ↔ e a ∈ isolatedZeros f := by
  constructor
  · rintro ⟨h,hi⟩
    refine ⟨h, ?_⟩
    have he : Tendsto e.symm (𝓝 (e a)) (𝓝 a) := by simpa using (e.symm.continuous.continuousAt (x := e a)).tendsto
    filter_upwards [he.eventually hi] with b hb h0
    exact e.symm.injective (by simpa using hb (by simpa using h0))
  · rintro ⟨h,hi⟩
    exact ⟨h, (e.continuous.continuousAt.tendsto.eventually hi).mono fun _ hh hz => e.injective (hh hz)⟩

theorem finiteNear_of_homeo (e : A ≃ₜ B) (f : B → C) (a : A)
    (h : FiniteNear (isolatedZeros (f ∘ e)) a) : FiniteNear (isolatedZeros f) (e a) := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨e '' K, hK.image e, ?_⟩
  have he : Tendsto e.symm (𝓝 (e a)) (𝓝 a) := by simpa using (e.symm.continuous.continuousAt (x := e a)).tendsto
  filter_upwards [he.eventually hh] with b hb h0
  exact ⟨e.symm b, hb ((isolated_comp_homeo e f _).mpr (by simpa using h0)), e.apply_symm_apply b⟩

theorem finiteNear_of_germ {D : Type*} [Zero D] {f : A → C} {g : A → D} {a : A}
    (he : ∀ᶠ z in 𝓝 a, f z = 0 ↔ g z = 0) (hg : FiniteNear (isolatedZeros g) a) :
    FiniteNear (isolatedZeros f) a := by
  obtain ⟨K,hK,h⟩ := hg
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr he, h] with z hz h' h0
  exact h' ((isolatedZeros_of_germ hz).mp h0)

theorem finiteNear_zero {a : A} [PerfectSpace A] (f : A → C)
    (h : f =ᶠ[𝓝 a] 0) : FiniteNear (isolatedZeros f) a := by
  refine ⟨∅, finite_empty, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr h] with z hz hi
  have he : ∀ᶠ w in 𝓝[≠] z, w = z := ((hi.2.and hz).mono
    (fun _ hw => hw.1 hw.2)).filter_mono nhdsWithin_le_nhds
  obtain ⟨_, he, hn⟩ := (he.and self_mem_nhdsWithin).exists
  exact hn he

theorem finiteNear_compact {K S : Set A} (hk : IsCompact K) (h : ∀ x ∈ K, FiniteNear S x) :
    (K ∩ S).Finite := by
  classical
  have hh : ∀ x : A, ∃ V ∈ 𝓝 x, x ∈ K → (V ∩ S).Finite := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨T,hT,he⟩ := h x hx
      exact ⟨_,he,fun _ => hT.subset fun _ hy => hy.1 hy.2⟩
    · exact ⟨univ,univ_mem,fun h => (hx h).elim⟩
  choose V hv hs using hh
  obtain ⟨t,ht,hsub⟩ := hk.elim_nhds_subcover V fun x _ => hv x
  refine (t.finite_toSet.biUnion (fun x hx => hs x (ht x hx))).subset ?_
  rintro y ⟨hy,hS⟩
  obtain ⟨x,hx,hv'⟩ := mem_iUnion₂.mp (hsub hy)
  exact mem_iUnion₂.mpr ⟨x,hx,hv',hS⟩

end

namespace WeierstrassCoordinates
variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A shear and rescaling sending the vertical unit vector to v. -/
public def shear (v : E × ℝ) (hv : v.2 ≠ 0) : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z.1 + z.2 • v.1, z.2 * v.2)
      invFun := fun z => (z.1 - (z.2 / v.2) • v.1, z.2 / v.2)
      left_inv := fun z => by simp [hv]
      right_inv := fun z => by simp [hv]
      map_add' := fun z w => by
        ext <;> simp [add_smul, add_mul, add_add_add_comm]
      map_smul' := fun c z => by
        ext <;> simp [smul_add, smul_smul, mul_assoc] }

theorem shear_vertical (v : E × ℝ) (hv : v.2 ≠ 0) (t : ℝ) : shear v hv (0,t) = t • v := by
  change (0 + t • v.1,t * v.2) = t • v
  rw [zero_add]
  rfl

/-- A nonzero analytic germ is nonzero on some line transverse
to any given coordinate hyperplane. -/
theorem vertical_germ {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hn : ¬ f =ᶠ[𝓝 0] 0) :
    ∃ e : (E × ℝ) ≃L[ℝ] (E × ℝ), ¬ (fun t : ℝ => f (e (0,t))) =ᶠ[𝓝 0] 0 := by
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have hv : ∃ v ∈ Metric.ball (0 : E × ℝ) r, f v ≠ 0 ∧ v.2 ≠ 0 := by
    have hex : ∃ w ∈ Metric.ball (0 : E × ℝ) r, f w ≠ 0 := by
      by_contra! hh
      exact hn (mem_of_superset (Metric.ball_mem_nhds _ hr) hh)
    obtain ⟨⟨x,t⟩,hb,hw⟩ := hex
    by_cases h : t ≠ 0
    · exact ⟨(x,t),hb,hw,h⟩
    have he : t = 0 := not_ne_iff.mp h
    subst t
    have H : ∀ᶠ u in 𝓝 (0 : ℝ), (x,u) ∈ Metric.ball (0 : E × ℝ) r ∧ f (x,u) ≠ 0 :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually
        ((Metric.isOpen_ball.eventually_mem hb).and ((hB hb).continuousAt.eventually_ne hw))
    obtain ⟨u, hu, hu'⟩ := ((H.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ u in 𝓝[≠] (0:ℝ), u ≠ 0 from self_mem_nhdsWithin)).exists
    exact ⟨(x,u),hu.1,hu.2,hu'⟩
  obtain ⟨v,hv,hne,hv'⟩ := hv
  refine ⟨shear v hv', fun he => ?_⟩
  simp only [shear_vertical] at he
  have ha : AnalyticOnNhd ℝ (fun t : ℝ => f (t • v)) (Icc 0 1) := by
    intro t ht
    have hin : t • v ∈ Metric.ball (0 : E × ℝ) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.mp hv)
    exact (hB hin).comp (f := fun t : ℝ => t • v) (analyticAt_id.smul analyticAt_const)
  have hh := ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => (0 : ℝ)) (fun _ _ => analyticAt_const)
    isPreconnected_Icc (left_mem_Icc.mpr zero_le_one) he (right_mem_Icc.mpr zero_le_one)
  exact hne (by simpa using hh)

end WeierstrassCoordinates
end Hilbert16
end
end -- module Hilbert16.LocalZeros

section -- module Hilbert16.Weierstrass.Sequence



/-!
# Bounded coefficient sequences

We use a Banach space of bounded coefficients after rescaling the
last variable. Multiplication by a power of that variable is a linear
shift. Evaluation near zero is given by the resolvent of the opposite
shift, followed by taking the constant coefficient.
-/

open Filter BoundedContinuousFunction
open scoped Topology BoundedContinuousFunction

noncomputable section

namespace Hilbert16.Weierstrass

public abbrev B := ℕ →ᵇ ℝ

public def drop (n : ℕ) : B →L[ℝ] B :=
  compContinuousCLM ℝ ℝ ⟨fun k => k+n, continuous_of_discreteTopology⟩

public def shift (n : ℕ) : B →L[ℝ] B := by
  let s (x : B) : B := ofNormedAddCommGroupDiscrete
    (fun k => if n ≤ k then x (k-n) else 0) ‖x‖ (by
      intro k; split_ifs
      · exact x.norm_coe_le_norm _
      · simp)
  let d : B →ₗ[ℝ] B :=
    { toFun := s
      map_add' := by
        intro x y; ext k
        by_cases h : n ≤ k <;> simp [s, h]
      map_smul' := by
        intro c x; ext k
        by_cases h : n ≤ k <;> simp [s, h] }
  refine d.mkContinuous 1 fun x => ?_
  rw [one_mul, norm_le (norm_nonneg _)]
  intro k
  change ‖if n ≤ k then x (k-n) else 0‖ ≤ ‖x‖
  split_ifs
  · exact x.norm_coe_le_norm _
  · simp

@[simp] theorem drop_apply (n : ℕ) (x : B) (k : ℕ) : drop n x k = x (k+n) := rfl

@[simp] theorem shift_apply (n : ℕ) (x : B) (k : ℕ) :
    shift n x k = if n ≤ k then x (k-n) else 0 := rfl

@[simp] theorem shift_zero (x : B) : shift 0 x = x := by ext; simp

@[simp] theorem drop_shift (n : ℕ) (x : B) : drop n (shift n x) = x := by ext; simp

theorem shift_drop (n : ℕ) (x : B) (h : ∀ i < n, x i = 0) : shift n (drop n x) = x := by
  ext i
  by_cases hn : n ≤ i
  · simp [hn, Nat.sub_add_cancel hn]
  · simp [hn, h i (Nat.lt_of_not_ge hn)]

theorem drop_one_shift_succ (n : ℕ) (x : B) : drop 1 (shift (n+1) x) = shift n x := by
  ext k
  simp

public def basisVector (n : ℕ) : B :=
  ofNormedAddCommGroupDiscrete (fun k => if k = n then 1 else 0) 1 (by intro k; split_ifs <;> simp)

@[simp] theorem basisVector_apply (n k : ℕ) : basisVector n k = if k = n then 1 else 0 := rfl

theorem norm_basisVector (n : ℕ) : ‖basisVector n‖ ≤ 1 := by
  rw [norm_le zero_le_one]
  intro k
  simp only [basisVector_apply]; split_ifs <;> simp

theorem shift_basisVector_zero (n : ℕ) : shift n (basisVector 0) = basisVector n := by
  ext k
  simp only [shift_apply, basisVector_apply]
  split_ifs <;> first | rfl | omega

public def ev (t : ℝ) : B →L[ℝ] ℝ :=
  (evalCLM ℝ 0).comp (Ring.inverse (1 - t • drop 1))

private theorem one_sub_zero : 1 - (0 : ℝ) • drop 1 = 1 := by
  ext b k
  simp

@[simp] theorem ev_zero (b : B) : ev 0 b = b 0 := by
  rw [ev, one_sub_zero, Ring.inverse_one]
  rfl

private theorem analyticAt_resolvent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] X) (b : X) :
    AnalyticAt ℝ (fun p : ℝ × X => Ring.inverse (1 - p.1 • A) p.2) (0,b) := by
  let R := X →L[ℝ] X
  have hs : AnalyticAt ℝ (fun p : ℝ × X => p.1 • A) (0,b) := analyticAt_fst.smul analyticAt_const
  have hi : AnalyticAt ℝ (fun p : ℝ × X => Ring.inverse (1 - p.1 • A)) (0,b) :=
    (analyticAt_inverse_one_sub ℝ R).comp_of_eq hs (by simp)
  exact ((ContinuousLinearMap.id ℝ R).analyticAt_bilinear _).comp₂ hi analyticAt_snd

theorem analyticAt_ev (b : B) :
    AnalyticAt ℝ (fun p : ℝ × B => ev p.1 p.2) (0,b) :=
  ((evalCLM ℝ 0 : B →L[ℝ] ℝ).analyticAt _).comp (analyticAt_resolvent (drop 1) b)

private theorem eventually_isUnit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] X) : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (1 - t • A) := by
  have hc : ContinuousAt (fun t : ℝ => 1 - t • A) 0 := by fun_prop
  have hu : IsUnit (1 - (0 : ℝ) • A) := by simp
  exact hc.eventually (Units.isOpen.mem_nhds hu)

theorem eventually_ev :
    ∀ᶠ t in 𝓝 (0 : ℝ), (∀ n b, ev t (shift n b) = t ^ n * ev t b) ∧
      ∀ n, ev t (basisVector n) = t ^ n := by
  filter_upwards [eventually_isUnit (drop 1)] with t ht
  have h : ∀ b : B, ev t b - t * ev t (drop 1 b) = b 0 := by
    intro b
    have he := DFunLike.congr_fun (Ring.inverse_mul_cancel _ ht) b
    change Ring.inverse (1 - t • drop 1) (b - t • drop 1 b) = b at he
    have he' : ev t (b - t • drop 1 b) = b 0 := congrArg (fun x : B => x 0) he
    simpa using he'
  have hs : ∀ n b, ev t (shift n b) = t ^ n * ev t b := by
    intro n b
    induction n with
    | zero => simp
    | succ n ih =>
      have he := h (shift (n+1) b)
      rw [drop_one_shift_succ, ih, shift_apply, if_neg (by omega), sub_eq_zero] at he
      rw [he, pow_succ', mul_assoc]
  refine ⟨hs, fun n => ?_⟩
  have h0 : ev t (basisVector 0) = 1 := by
    have hd : drop 1 (basisVector 0) = 0 := by ext; simp
    simpa [hd] using h (basisVector 0)
  rw [← shift_basisVector_zero n, hs, h0, mul_one]

end Hilbert16.Weierstrass
end
end -- module Hilbert16.Weierstrass.Sequence

namespace H16_SM
open scoped Classical Topology
public def m1 : Prop := type_of% @Hilbert16.Weierstrass.eventually_ev
end H16_SM

section
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2
def H1 : Prop := H16_SM.m1
def H2 : Prop := H16_SM.m1 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → type_of% @OMA.S_wp_hilbert_s_sixteenth_problem.main :=
  fun h1 h2 => h2 h1
end OMA.R_wp_hilbert_s_sixteenth_problem_R2
end
