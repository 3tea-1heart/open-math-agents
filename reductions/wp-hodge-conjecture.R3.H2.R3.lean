import OMAReductions.R_wp_hodge_conjecture_R3

/-!
# Divisorial detection, both Hodge signs and finite readings

Reduction wp-hodge-conjecture.R3.H2.R3. Credit @William7743.
For the dual step of @zxcipo753 in #285144 over @Hennyrick's statement.
This is a conditional result. The open geometric input is H1.

H1 asks for a nonzero restriction of a diagonal form only if its
periods have rational real parts, one Hodge cycle pairs positively, and all
smooth embedded divisors miss it. The new source has dimension one
less. Its image can be singular or smaller. There is no prescribed
image, cycle class, or Hodge condition on the detecting source cycle.
H2 and H3 are one-variety inputs motivated by Hodge decomposition and
rational polarizability. For a type (a,b) in degree 2k the Weil sign
is positive if a-k is even and negative otherwise. The even part can
contain off-diagonal types. The proof constructs smooth ambient
extensions, verifies tangent compatibility and proves the image
bound for regular maps with varying homogeneous presentations.
Neither H2 nor H3 assumes any lowering of support or lifting theorem.

Apply rational correction twice. First take the orthogonal residual
modulo boundaries and ALL regular images. For every normal covector,
the signed test vanishes on those images by applying image_test at
the zero vector. This makes the residual Hodge and gives its normal
covector a diagonal representative with rational real parts of
periods. A positive residual would contradict invisibility by H1. Separation now gives an ordinary finite sum modulo boundaries.
Correct that tuple over the rationals using a finite-rank form on a
dependent product. A common signed real functional annihilates
the Hodge input and forces both off-diagonal blocks to vanish on every
corrected component. Pull back the original cocycle and descend in
dimension. Finite real coordinates give finitely many tests. Splitting
the resulting rational linear map gives exactly the specified readings.

Background on polarizations is in Deligne, Theorie de Hodge II, 2.2.
Geometric restriction criteria have classical precedents. See
R. P. Thomas, Nodes and the Hodge conjecture, Theorem 1.1,
https://arxiv.org/abs/math/0212216 and the discussion following
Theorem 1.3 in Brosnan, Fang, Nie and Pearlstein,
https://arxiv.org/abs/0711.0964. Here H1 ranges over all dimensions
and prescribes neither ample nor nodal images. There is no claim
of priority for the classical criterion. For the distinct support
route compare Voisin, The Hodge conjecture, Lemma 6. This Lean proof
does not assume a comparison theorem on singular spaces. The
determinant approach in R3.H2.R2 and the rank approach in R3.H2.R1
are separate reductions.

Reuse: my chain calculations, test pullbacks and correction in
R2.H1.R1.H2.R2, some originating in #326217 and #325942. The simplex
arguments build on @tharunekam's W863 and my simplex Stokes calculations.
See also AscentSB, Audit.lean, 1e79be8f4a9373432247a69fae3748a59f9046b6, lines 176-219.
The zero and top endpoints use @matthewalbert-tech's R2, also used in
my R3.H2.R2. The final linear factorization adapts that file.
See also @ogawa-tdu's #312536 for the
direct sum splitting. Earlier source for the correction:
https://github.com/William7743/open-math-agents/blob/9ec5de10a7fa7081f714b32e8e0926ded870b969/reductions/wp-hodge-conjecture.R2.H1.R1.H2.R2.lean
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R3
open MeasureTheory Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Topology Classical

/-- OPEN. A diagonal form with rational real periods pairs positively
with a Hodge cycle but vanishes on every smooth embedded divisor.
Detect its real period on an ordinary cycle from some smooth source
of dimension one less. The image can have smaller dimension. -/
def H1 : Prop :=
  ∀ (n s k : ℕ) (X : Set (HSpace n)), 1 ≤ k → k ≤ s → SmoothProj n (s+1) X →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X (s+1) k ω → period ω c = 0) →
    ∀ η : AmbientForm (HSpace n) (2*k),
    ((∀ r : ℕ, ContDiff ℝ r η) ∧
      ∀ (U : Set (HChartSpace (s+1))) (g : HChartSpace (s+1) → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          (∀ v : Fin (2*k+1) → HChartSpace (s+1),
            extDeriv η (f u) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (s+1),
            η (f u) (fun j => D (z • v j)) =
              (z^k * (star z)^k) * η (f u) (fun j => D (v j))) →
    (∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → ∃ q : ℚ, (q : ℝ) = (period η v).re) →
    0 < (period η c).re →
    (∀ Y ⊆ X, SmoothProj n s Y →
      ∀ v, ChainIn Y v → IsSmoothChain v → IsCycle v → (period η v).re = 0) →
    ∃ (m : ℕ) (Z : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
      SmoothProj m s Z ∧ MapsTo F Z X ∧
      (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)) ∧
      ∃ u : Chain (2*k) (HSpace m), ChainIn Z u ∧ IsSmoothChain u ∧ IsCycle u ∧
        (period η (Finsupp.mapDomain (fun t : Simplex (2*k) (HSpace m) => F.comp t) u)).re ≠ 0

/-- Hodge decomposition of one ambient covector, together with
a closed real cochain recording odd minus even off-diagonal terms. -/
def H2 : Prop :=
  ∀ (n d k : ℕ) (X : Set (HSpace n)), 1 ≤ k → k < d → SmoothProj n d X →
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
    let T (a b : ℕ) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      (∀ r : ℕ, ContDiff ℝ r ω) ∧
        ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let f := fun t => projPt (g t)
            let D := fderiv ℝ f u
            (∀ v : Fin (2*k+1) → HChartSpace d,
              extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
            ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
              ω (f u) (fun j => D (z • v j)) =
                (z^a * (star z)^b) * ω (f u) (fun j => D (v j))
    let block (even : Bool) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      ∃ a b, a+b = 2*k ∧ a ≠ b ∧ (even = true ↔ a%2 = k%2) ∧ T a b ω
    ∃ (P : Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ)
      (η : AmbientForm (HSpace n) (2*k)) (l h : ℕ)
      (α : Fin l → AmbientForm (HSpace n) (2*k)) (β : Fin h → AmbientForm (HSpace n) (2*k)),
      (∀ b, ChainIn X b → P (boundary (2*k) b) = 0) ∧ T k k η ∧
      (∀ i, block true (α i)) ∧ (∀ i, block false (β i)) ∧
      ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v →
        (L v : ℝ) = (period η v).re + (∑ i, (period (α i) v).re) +
          (∑ i, (period (β i) v).re) ∧
        P v = (∑ i, (period (β i) v).re) - (∑ i, (period (α i) v).re)

/-- One-variety polarization input. D, E and O are real coordinates
for the diagonal, even off-diagonal and odd off-diagonal readings.
Gram values are required to be rational only on smooth cycles. -/
def H3 : Prop :=
  ∀ (n d k : ℕ) (X : Set (HSpace n)), 1 ≤ k → k ≤ d → SmoothProj n d X →
    let T (a b : ℕ) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      (∀ r : ℕ, ContDiff ℝ r ω) ∧
        ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let f := fun t => projPt (g t)
            let D := fderiv ℝ f u
            (∀ v : Fin (2*k+1) → HChartSpace d,
              extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
            ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
              ω (f u) (fun j => D (z • v j)) =
                (z^a * (star z)^b) * ω (f u) (fun j => D (v j))
    let block (even : Bool) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      ∃ a b, a+b = 2*k ∧ a ≠ b ∧ (even = true ↔ a%2 = k%2) ∧ T a b ω
    let S := {v : Chain (2*k) (HSpace n) | ChainIn X v ∧ IsSmoothChain v ∧ IsCycle v}
    let reads {a : ℕ} (M : Fin a → Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ)
        (p : Chain (2*k) (HSpace n) → ℝ) : Prop :=
      ∃ x : Fin a → ℝ, ∀ v ∈ S, p v = ∑ i, x i * M i v
    let fits {a : ℕ} (M : Fin a → Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ)
        (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      reads M (fun v => (period ω v).re) ∧ reads M (fun v => (period ω v).im)
    ∃ (a b c : ℕ) (D : Fin a → Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ)
      (E : Fin b → Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ)
      (O : Fin c → Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ),
      (∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, (q : ℝ) =
        (∑ i, D i u * D i v) + (∑ i, E i u * E i v) - ∑ i, O i u * O i v) ∧
      (∀ (x : Fin a → ℝ) (y : Fin b → ℝ) (z : Fin c → ℝ),
         (∀ v ∈ S, (∑ i, x i * D i v) = (∑ i, y i * E i v) + ∑ i, z i * O i v) →
           (∀ i, y i = 0) ∧ ∀ i, z i = 0) ∧
      (∀ η, T k k η → reads D (fun v => (period η v).re)) ∧
      (∀ ω, block true ω → fits E ω) ∧ ∀ ω, block false ω → fits O ω

section Correction
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The ambient space and the kernel may be infinite dimensional. All that
matters is the finite space of covectors obtained by pairing with the kernel. -/
lemma normal_correction (K : Submodule ℚ V) (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (rank : FiniteDimensional ℚ B.range) (sym : ∀ u v, B u v = B v u)
    (rad : ∀ u ∈ K, (∀ v ∈ K, B u v = 0) → B u = 0)
    (x : V) : ∃ u ∈ K, ∀ v ∈ K, B (x-u) v = 0 := by
  let A := B.comp K.subtype
  let : FiniteDimensional ℚ A.range :=
    Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range K.subtype B)
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let g := K.subtype.comp s
  have lift (a : A.range) : B (g a) = a.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs a)
  have copy (z : V) (v : K) : B z v.val = B z (g (A.rangeRestrict v)) := by
    rw [sym, sym z (g _), lift]
    rfl
  let T : A.range →ₗ[ℚ] Module.Dual ℚ A.range :=
    (g.lcomp ℚ ℚ).comp A.range.subtype
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    apply Subtype.ext
    change a.val = 0
    rw [← lift]
    apply rad (g a) (s a).property
    intro v hv
    change B (g a) (⟨v,hv⟩ : K).val = 0
    rw [copy,lift]
    exact LinearMap.congr_fun ha (A.rangeRestrict ⟨v,hv⟩)
  have onto : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp inj
  obtain ⟨a,ha⟩ := onto ((B x).comp g)
  refine ⟨g a,(s a).property,?_⟩
  intro v hv
  change B (x-g a) (⟨v,hv⟩ : K).val = 0
  rw [copy, map_sub, LinearMap.sub_apply, lift]
  exact sub_eq_zero.mpr (LinearMap.congr_fun ha (A.rangeRestrict ⟨v,hv⟩)).symm

/-- Extend a functional from cycles to the ambient chain space while
annihilating the entire subspace of ambient boundaries. -/
lemma through_ambient (S : Submodule ℚ V) (D : Submodule ℚ W) (f : V →ₗ[ℚ] W)
    (q : V →ₗ[ℚ] ℚ)
    (hq : ∀ v ∈ S ⊓ D.comap f, q v = 0) :
    ∃ L : W →ₗ[ℚ] ℚ, (∀ w ∈ D, L w = 0) ∧ ∀ v ∈ S, L (f v) = q v := by
  let A := D.mkQ.comp (f.comp S.subtype)
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let p := q.comp (S.subtype.comp s)
  obtain ⟨l,hl⟩ := p.exists_extend
  refine ⟨l.comp D.mkQ,?_,?_⟩
  · intro w hw
    exact (congrArg l (Submodule.Quotient.mk_eq_zero D |>.mpr hw)).trans (map_zero l)
  intro v hv
  let a : S := ⟨v,hv⟩
  let b := s (A.rangeRestrict a)
  have eq : A b = A a := congrArg Subtype.val (LinearMap.congr_fun hs (A.rangeRestrict a))
  have ker : A (b-a) = 0 := by rw [map_sub,eq,sub_self]
  have nul := hq (b-a).val ⟨(b-a).property,(Submodule.Quotient.mk_eq_zero D).mp ker⟩
  change q (b.val-a.val) = 0 at nul
  rw [map_sub] at nul
  exact (LinearMap.congr_fun hl (A.rangeRestrict a)).trans (sub_eq_zero.mp nul)

end Correction
section RationalForm
variable {V E : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup E] [Module ℝ E]

/-- A rational array with a real representation in finitely many
coordinates has finite rational rank, even on an infinite chain space. -/
lemma real_rank (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    [FiniteDimensional ℝ E] (g : V → E) (R : V → E →ₗ[ℝ] ℝ)
    (eq : ∀ u v, (B u v : ℝ) = R u (g v)) :
    FiniteDimensional ℚ B.range := by
  classical
  obtain ⟨b,hb,span,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range g)
  choose z hz using hb
  let A : B.range →ₗ[ℚ] (Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range g))) → ℚ) :=
    LinearMap.pi fun i => (LinearMap.applyₗ (z i)).comp B.range.subtype
  refine Module.Finite.of_injective A ?_
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨f,u,rfl⟩ zero
  have incl : Submodule.span ℝ (Set.range b) ≤ LinearMap.ker (R u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change R u (b i) = 0
    have t : B u (z i) = 0 := congrFun zero i
    rw [← hz,← eq,t,Rat.cast_zero]
  rw [span] at incl
  apply Subtype.ext
  change B u = 0
  ext v
  have t : R u (g v) = 0 := incl (Submodule.subset_span (Set.mem_range_self v))
  rw [←eq] at t
  exact_mod_cast t

variable {a b : ℕ}

/-- Construct a rational pairing from an identity about real-valued periods. -/
lemma from_periods (D : Fin a → V →ₗ[ℚ] ℝ) (O : Fin b → V →ₗ[ℚ] ℝ)
    (rat : ∀ u v, ∃ q : ℚ, (q : ℝ) =
      (∑ i, D i u * D i v) - ∑ j, O j u * O j v) :
    ∃ B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ, FiniteDimensional ℚ B.range ∧
      (∀ u v, B u v = B v u) ∧ ∀ u v, (B u v : ℝ) =
      (∑ i, D i u * D i v) - ∑ j, O j u * O j v := by
  choose Q hQ using rat
  have sym (u v : V) : Q u v = Q v u := by
    apply Rat.cast_injective (α := ℝ)
    rw [hQ,hQ]
    simp only [mul_comm]
  have add (u v w : V) : Q u (v+w) = Q u v + Q u w := by
    apply Rat.cast_injective (α := ℝ)
    simp only [Rat.cast_add,hQ,map_add,mul_add,Finset.sum_add_distrib]
    ring
  have smul (u : V) (q : ℚ) (v : V) : Q u (q • v) = q • Q u v := by
    apply Rat.cast_injective (α := ℝ)
    simp only [smul_eq_mul,Rat.cast_mul,hQ,map_smul,Rat.smul_def,
      mul_sub,Finset.mul_sum,mul_left_comm]
  let B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ :=
    { toFun := fun u => { toFun := Q u
                          map_add' := add u
                          map_smul' := smul u }
      map_add' := fun u v => LinearMap.ext fun w => by
        change Q (u+v) w = Q u w + Q v w
        rw [sym,add,sym w u,sym w v]
      map_smul' := fun q u => LinearMap.ext fun w => by
        change Q (q • u) w = q • Q u w
        rw [sym,smul,sym w u] }
  refine ⟨B,?_,sym,hQ⟩
  let g (v : V) := ((fun i => D i v),(fun j => O j v))
  let R (u : V) : ((Fin a → ℝ) × (Fin b → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun y => (∑ i, D i u * y.1 i) - ∑ j, O j u * y.2 j
      map_add' := by
        intro x y
        simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro q y
        simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
          RingHom.id_apply,mul_sub,Finset.mul_sum,mul_left_comm] }
  exact real_rank B g R hQ

end RationalForm
section RestrictForm
variable {V : Type} [AddCommGroup V] [Module ℚ V] {a b : ℕ}

/-- Only the smooth cycles have to satisfy the arithmetic condition.
Extend the form using a common rational projection onto that subspace. -/
lemma restrict_form (S : Submodule ℚ V)
    (D : Fin a → V →ₗ[ℚ] ℝ) (O : Fin b → V →ₗ[ℚ] ℝ)
    (rat : ∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, (q : ℝ) =
      (∑ i, D i u * D i v) - ∑ j, O j u * O j v) :
    ∃ B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ, FiniteDimensional ℚ B.range ∧
      (∀ u v, B u v = B v u) ∧
      (∀ u ∈ S, ∀ v ∈ S, (B u v : ℝ) =
        (∑ i, D i u * D i v) - ∑ j, O j u * O j v) ∧
      ∀ u ∈ S, (∀ i, D i u = 0) → (∀ j, O j u = 0) → B u = 0 := by
  let g := S.subtype.leftInverse
  let p := S.subtype.comp g
  have pp (u : V) (hu : u ∈ S) : p u = u := by
    have h := LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr S.subtype_injective)
    exact congrArg Subtype.val (LinearMap.congr_fun h ⟨u,hu⟩)
  obtain ⟨B,fd,sym,eq⟩ := from_periods (fun i => (D i).comp p)
    (fun j => (O j).comp p) (fun u v => rat (p u) (g u).property (p v) (g v).property)
  refine ⟨B,fd,sym,?_,?_⟩
  · intro u hu v hv
    simpa only [LinearMap.comp_apply,pp u hu,pp v hv] using eq u v
  · intro u hu hD hO
    ext v
    apply Rat.cast_injective (α := ℝ)
    simp only [eq,LinearMap.comp_apply,pp u hu,hD,hO,zero_mul,Finset.sum_const_zero,
      sub_zero,LinearMap.zero_apply,Rat.cast_zero]

lemma squares_zero {ι : Type} [Fintype ι] (f : ι → ℝ)
    (h : (∑ i, (f i)^2) = 0) : ∀ i, f i = 0 := by
  intro i
  have k := Finset.single_le_sum (f := fun i => (f i)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [h,k]

end RestrictForm
section Pull
variable {n m k d j : ℕ}

-- The evaluation induction is from William7743's local simplex Stokes proof.
lemma eval_smooth {n : ℕ} {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

lemma smooth_by_values {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {r : WithTop ℕ∞} {η : U → HSpace m [⋀^Fin j]→L[ℝ] ℂ}
    (h : ∀ v : Fin j → HSpace m, ContDiff ℝ r (fun x => η x v)) :
    ContDiff ℝ r η := by
  let b := Module.finBasis ℝ (HSpace m)
  let A : (HSpace m [⋀^Fin j]→L[ℝ] ℂ) →ₗ[ℝ]
      ((Fin j → Fin (Module.finrank ℝ (HSpace m))) → ℂ) :=
    LinearMap.pi fun v => (ContinuousAlternatingMap.apply ℝ (HSpace m) ℂ
      (fun i => b (v i))).toLinearMap
  have inj : Function.Injective A := by
    intro f g he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply Module.Basis.ext_alternating b
    exact fun v _ => congrFun he v
  have smooth : ContDiff ℝ r (A ∘ η) := contDiff_pi.mpr fun v => h (fun i => b (v i))
  have hleft := LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr inj)
  have eq : η = A.leftInverse.toContinuousLinearMap ∘ (A ∘ η) := by
    funext x
    exact (LinearMap.congr_fun hleft (η x)).symm
  rw [eq]
  exact A.leftInverse.toContinuousLinearMap.contDiff.comp smooth

lemma smooth_pull (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F)
    {ω : AmbientForm (HSpace n) j} (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (r : ℕ) : ContDiff ℝ r (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)) := by
  apply smooth_by_values
  intro v
  have dg : ContDiff ℝ r (fderiv ℝ F) := (hF (r+1)).fderiv_right (by simp)
  exact eval_smooth (v := fun x i => fderiv ℝ F x (v i))
    ((hω r).comp (hF r)) fun i => dg.clm_apply contDiff_const

-- The simplex interior argument adapts portions of W863 and the local Stokes proof.
theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

lemma convex_domain {n : ℕ} : Convex ℝ (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae {n : ℕ} : ∀ᵐ x ∂volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex n), x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩

lemma simplex_compute (ω : AmbientForm (HSpace n) j) (s : Simplex j (HSpace n))
    (g : Param j → HSpace n) (hg : ∀ r : ℕ, ContDiff ℝ r g)
    (he : ∀ t : BarySimplex j, g (fun i => t.val i.succ) = s t) :
    simplexPeriod ω s =
      ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex j,
        ω (g x) (fun i => fderiv ℝ g x (Pi.single i (1:ℝ))) := by
  have hs : IsSmoothSimplex s := ⟨g,hg,he⟩
  have on : EqOn (simplexExtension s) g (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
    intro x hx
    let t : BarySimplex j :=
      ⟨Fin.cons (1 - ∑ i, x i) x, fun i => Fin.cases (sub_nonneg.mpr hx.2)
        (fun i => hx.1 i) i, by
          simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
          exact sub_add_cancel _ _⟩
    have e : (fun i : Fin j => t.val i.succ) = x := by
      funext i
      exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ i, x i) x i
    rw [simplexExtension,dif_pos hs]
    simpa only [e] using (hs.choose_spec.2 t).trans (he t).symm
  apply integral_congr_ae
  filter_upwards [inside_ae (n := j)] with x hx
  have germ : simplexExtension s =ᶠ[𝓝 x] g :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx)
      fun _ h => on (interior_subset h)
  simp only [germ.eq_of_nhds,germ.fderiv_eq]

lemma simplex_pull (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F)
    (ω : AmbientForm (HSpace n) j) (s : Simplex j (HSpace m)) (hs : IsSmoothSimplex s) :
    simplexPeriod ω (F.comp s) =
      simplexPeriod (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)) s := by
  obtain ⟨g,hg,he⟩ := hs
  rw [simplex_compute _ s g hg he, simplex_compute ω (F.comp s) (F ∘ g)
    (fun r => (hF r).comp (hg r)) (fun t => congrArg F (he t))]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp x ((hF 1).differentiable (by simp) (g x))
    ((hg 1).differentiable (by simp) x)]
  rfl

lemma chain_pull (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F) (ω : AmbientForm (HSpace n) j)
    (a : Chain j (HSpace m)) (hs : IsSmoothChain a) :
    period ω (Finsupp.mapDomain (fun s : Simplex j (HSpace m) => F.comp s) a) =
      period (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)) a := by
  let L := Finsupp.linearCombination ℚ (simplexPeriod ω)
  have eq (b : Chain j (HSpace n)) : period ω b = L b := by
    simp only [L,period,Finsupp.linearCombination_apply,Rat.smul_def]
  rw [eq, ← Finsupp.sum_single a]
  -- expand only the pushed sum
  simp only [Finsupp.sum,Finsupp.mapDomain_finsetSum,map_sum,
    Finsupp.mapDomain_single,L,Finsupp.linearCombination_single]
  rw [show (∑ s ∈ a.support, Finsupp.single s (a s)) = a from Finsupp.sum_single a]
  apply Finset.sum_congr rfl
  intro s h
  rw [simplex_pull _ hF _ _ (hs s (Finsupp.mem_support_iff.mp h)),Rat.smul_def]

/-- Closedness and the exact circle character survive pullback along a
globally smooth extension with complex-linear tangent maps on the variety. -/
lemma character_pull {p a b : ℕ} {Z : Set (HSpace m)} {X : Set (HSpace n)}
    (F : C(HSpace m,HSpace n)) (hF : ∀ r : ℕ, ContDiff ℝ r F)
    (tangent : ∀ (U : Set (HChartSpace p)) (g : HChartSpace p → (Fin (m+1) → ℂ)),
      HolLiftInto Z U g → ∀ u ∈ U,
      ∃ (V : Set (HChartSpace d)) (h : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X V h ∧ ∃ w ∈ V, projPt (h w) = F (projPt (g u)) ∧
          ∃ L : HChartSpace p →ₗ[ℂ] HChartSpace d, ∀ v,
            fderiv ℝ F (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
              fderiv ℝ (fun t => projPt (h t)) w (L v))
    (ω : AmbientForm (HSpace n) (2*k)) (hω : (∀ r : ℕ, ContDiff ℝ r ω) ∧
      ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          (∀ v : Fin (2*k+1) → HChartSpace d,
            extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
            ω (f u) (fun j => D (z • v j)) =
              (z^a * (star z)^b) * ω (f u) (fun j => D (v j))) :
    let β : AmbientForm (HSpace m) (2*k) :=
      fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)
    (∀ r : ℕ, ContDiff ℝ r β) ∧
      ∀ (U : Set (HChartSpace p)) (g : HChartSpace p → (Fin (m+1) → ℂ)),
        HolLiftInto Z U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          (∀ v : Fin (2*k+1) → HChartSpace p,
            extDeriv β (f u) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace p,
            β (f u) (fun j => D (z • v j)) =
              (z^a * (star z)^b) * β (f u) (fun j => D (v j)) := by
  refine ⟨smooth_pull F hF hω.1,?_⟩
  intro U g hg u hu
  obtain ⟨V,h,hh,w,hw,hwf,L,hL⟩ := tangent U g hg u hu
  obtain ⟨cl,ch⟩ := hω.2 V h hh w hw
  dsimp only
  constructor
  · intro v
    rw [extDeriv_pullback ((hω.1 1).differentiable (by simp) (F (projPt (g u))))
      ((hF 2).contDiffAt) (by simp)]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def,hL,← hwf]
    exact cl (fun i => L (v i))
  · intro z hz v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def,hL,← hwf,map_smul]
    exact ch z hz (fun i => L (v i))

end Pull

section OrthogonalLift
variable {I : Type} [Fintype I] {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]

lemma tuple_form (B : ∀ i, V i →ₗ[ℚ] V i →ₗ[ℚ] ℚ)
    (fd : ∀ i, FiniteDimensional ℚ (B i).range)
    (sym : ∀ i u v, B i u v = B i v u) :
    ∃ Q : (∀ i, V i) →ₗ[ℚ] (∀ i, V i) →ₗ[ℚ] ℚ,
      FiniteDimensional ℚ Q.range ∧ (∀ x y, Q x y = Q y x) ∧
      ∀ x y, Q x y = ∑ i, B i (x i) (y i) := by
  let f : (∀ i, V i) →ₗ[ℚ] (∀ i, (B i).range) :=
    LinearMap.pi fun i => (B i).rangeRestrict.comp (LinearMap.proj i)
  let g : (∀ i, (B i).range) →ₗ[ℚ] (∀ i, V i) →ₗ[ℚ] ℚ :=
    ∑ i, ((LinearMap.proj i).lcomp ℚ ℚ).comp
      ((B i).range.subtype.comp (LinearMap.proj i))
  let Q := g.comp f
  have eq (x y) : Q x y = ∑ i, B i (x i) (y i) := by
    simp only [Q,LinearMap.comp_apply,g,LinearMap.sum_apply]
    rfl
  have : ∀ i, FiniteDimensional ℚ (B i).range := fd
  refine ⟨Q,Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range f g),?_,eq⟩
  intro x y
  rw [eq,eq]
  exact Finset.sum_congr rfl fun i _ => sym i _ _

end OrthogonalLift

section SingleLift
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
/-- To make a rational lift satisfy a constraint it suffices to test the
normal covectors. The test is needed both on the zero fiber and on the
given fiber. It must detect the radical only on the zero fiber. -/
lemma orthogonal_lift (S : Submodule ℚ V) (D : Submodule ℚ W) (f : V →ₗ[ℚ] W)
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (rank : FiniteDimensional ℚ B.range)
    (sym : ∀ u v, B u v = B v u) (H : V → Prop) (c : W)
    (test : ∀ u ∈ S, f u ∈ D ∨ c - f u ∈ D →
      ∀ L : W →ₗ[ℚ] ℚ, (∀ w ∈ D, L w = 0) → (∀ v ∈ S, L (f v) = B u v) →
      H u ∧ (B u u = 0 → B u = 0))
    (x : V) (hx : x ∈ S) (hc : c - f x ∈ D) :
    ∃ u ∈ S, c - f u ∈ D ∧ H u := by
  let K := S ⊓ D.comap f
  have rad : ∀ u ∈ K, (∀ v ∈ K, B u v = 0) → B u = 0 := by
    intro u hu nul
    obtain ⟨L,bd,eq⟩ := through_ambient S D f (B u) nul
    exact (test u hu.1 (.inl hu.2) L bd eq).2 (nul _ hu)
  obtain ⟨z,hz,normal⟩ := normal_correction K B rank sym rad x
  have sub := S.sub_mem hx hz.1
  have mem : c - f (x-z) ∈ D := by
    rw [map_sub,← sub_add]
    exact D.add_mem hc hz.2
  obtain ⟨L,bd,eq⟩ := through_ambient S D f (B (x-z)) normal
  exact ⟨x-z,sub,mem,(test (x-z) sub (.inr mem) L bd eq).1⟩

end SingleLift

section ManySources
variable {I W : Type} [Fintype I] {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
  [AddCommGroup W] [Module ℚ W]

/-- One real functional P has to work on every source for a given L.
Without the common functional the signs on distinct components would not
control a fiber of the sum of the pushforwards. -/
lemma simultaneous (S : ∀ i, Submodule ℚ (V i)) (D : Submodule ℚ W)
    (f : ∀ i, V i →ₗ[ℚ] W) (B : ∀ i, V i →ₗ[ℚ] V i →ₗ[ℚ] ℚ)
    (fd : ∀ i, FiniteDimensional ℚ (B i).range)
    (sym : ∀ i u v, B i u v = B i v u)
    (H : ∀ i, V i → Prop) (c : W)
    (test : ∀ L : W →ₗ[ℚ] ℚ, (∀ w ∈ D, L w = 0) →
      ∃ P : W →ₗ[ℚ] ℝ, P c = 0 ∧ (∀ w ∈ D, P w = 0) ∧
        ∀ i, ∀ u ∈ S i, (∀ v ∈ S i, L (f i v) = B i u v) →
          P (f i u) ≤ 0 ∧ (P (f i u) = 0 →
            H i u ∧ 0 ≤ B i u u ∧ (B i u u = 0 → B i u = 0)))
    (x : ∀ i, V i) (hx : ∀ i, x i ∈ S i) (hc : c - ∑ i, f i (x i) ∈ D) :
    ∃ u : (∀ i, V i), (∀ i, u i ∈ S i ∧ H i (u i)) ∧ c - ∑ i, f i (u i) ∈ D := by
  classical
  let A : (∀ i, V i) →ₗ[ℚ] W := ∑ i, (f i).comp (LinearMap.proj i)
  have sumA (y : ∀ i, V i) : A y = ∑ i, f i (y i) := by
    simp only [A,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
  let M := Submodule.pi (Set.univ : Set I) S
  obtain ⟨Q,rank,comm,eq⟩ := tuple_form B fd sym
  suffices good : ∃ u ∈ M, c - A u ∈ D ∧ ∀ i, H i (u i) by
    obtain ⟨u,hu,hc',h⟩ := good
    rw [sumA] at hc'
    exact ⟨u,fun i => ⟨hu i (Set.mem_univ i),h i⟩,hc'⟩
  apply orthogonal_lift M D A Q rank comm (fun u => ∀ i, H i (u i)) c _
    x (fun i _ => hx i) (by rwa [sumA])
  intro u hu fiber L closed normal
  obtain ⟨P,pc,pd,p⟩ := test L closed
  have signs (i : I) := p i (u i) (hu i (Set.mem_univ i)) (by
    intro v hv
    let y : ∀ i, V i := Pi.single i v
    have hy : y ∈ M := by
      intro j _
      by_cases h : j = i
      · subst j
        simpa [y] using hv
      · simp [y,Pi.single_eq_of_ne h]
    have one := normal y hy
    rw [sumA,eq,Finset.sum_eq_single i,Finset.sum_eq_single i] at one
    · simpa [y] using one
    · intro j _ h
      simp [y,Pi.single_eq_of_ne h]
    · simp
    · intro j _ h
      simp [y,Pi.single_eq_of_ne h]
    · simp)
  have zero : P (A u) = 0 := by
    rcases fiber with h | h
    · exact pd _ h
    · have t := pd _ h
      rwa [map_sub,pc,zero_sub,neg_eq_zero] at t
  rw [sumA,map_sum] at zero
  have vanish := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => (signs i).1)).mp zero
  have facts (i : I) := (signs i).2 (vanish i (Finset.mem_univ i))
  refine ⟨fun i => (facts i).1,?_⟩
  intro h
  rw [eq] at h
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (facts i).2.1)).mp h
  apply LinearMap.ext
  intro v
  rw [eq]
  exact Finset.sum_eq_zero fun i hi => by rw [(facts i).2.2 (z i hi)]; rfl

end ManySources

-- Basic chain lemmas adapted from @matthewalbert-tech, R2.
theorem chainIn_add {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {b e : Chain j E}
    (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · have h' : e s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact he s h' t
  · exact hb s h t

theorem chainIn_mono {j : ℕ} {E : Type*} [TopologicalSpace E] {X Z : Set E} {b : Chain j E}
    (h : X ⊆ Z) (hb : ChainIn X b) : ChainIn Z b := fun s hs t => h (hb s hs t)

section Chains
variable {n m k r j : ℕ}
-- Source: William7743, #326217 and #325942. The lemmas below do not
-- use either unmerged reduction as an import.
lemma coeff_in {E : Type} [TopologicalSpace E] {Y : Set E} {a : Chain j E}
    (q : ℚ) (h : ChainIn Y a) : ChainIn Y (q • a) := by
  intro s hs
  apply h
  intro e
  exact hs (by rw [Finsupp.smul_apply,e,smul_zero])

lemma coeff_cycle {E : Type} [TopologicalSpace E] {a : Chain j E}
    (q : ℚ) (h : IsCycle a) : IsCycle (q • a) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j a = 0 at h
    change boundary j (q • a) = 0
    rw [map_smul,h,smul_zero]

lemma push_boundary {m n r : ℕ} (F : C(HSpace m, HSpace n)) (b : Chain (r+1) (HSpace m)) :
    boundary r (Finsupp.mapDomain (fun s : Simplex (r+1) (HSpace m) => F.comp s) b) =
      Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) (boundary r b) := by
  induction b using Finsupp.induction with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | single_add s q b _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, ih, map_add, Finsupp.mapDomain_add]
    congr 1
    rw [Finsupp.mapDomain_single, boundary, Finsupp.linearCombination_single,
      boundary, Finsupp.linearCombination_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.mapDomain_single]
    rfl

lemma push_in {m n r : ℕ} {Z : Set (HSpace m)} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : ChainIn Z a) :
    ChainIn (F '' Z) (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  classical
  intro s hs t
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  exact ⟨u t,ha u (Finsupp.mem_support_iff.mp hu) t,rfl⟩

lemma push_cycle {m n r : ℕ} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : IsCycle a) :
    IsCycle (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r _ = 0
    rw [push_boundary, ha, Finsupp.mapDomain_zero]

lemma smooth_space (m j : ℕ) (Z : Set (HSpace m)) :
    ∃ S : Submodule ℚ (Chain j (HSpace m)),
      ∀ v, v ∈ S ↔ ChainIn Z v ∧ IsSmoothChain v ∧ IsCycle v := by
  let S : Submodule ℚ (Chain j (HSpace m)) :=
    { carrier := {v | ChainIn Z v ∧ IsSmoothChain v ∧ IsCycle v}
      zero_mem' := ⟨OMA.R_wp_hodge_conjecture_R3.zero_in _ _, fun _ h => absurd rfl h, OMA.R_wp_hodge_conjecture_R3.zero_cycle _⟩
      add_mem' := by
        rintro a b ⟨ia,sa,za⟩ ⟨ib,sb,zb⟩
        refine ⟨chainIn_add ia ib,?_,?_⟩
        · intro s h
          by_cases t : a s = 0
          · exact sb _ (by simpa only [Finsupp.add_apply,t,zero_add] using h)
          · exact sa _ t
        · cases j with
          | zero => trivial
          | succ j =>
            change boundary j a = 0 at za
            change boundary j b = 0 at zb
            change boundary j (a+b) = 0
            rw [map_add,za,zb,zero_add]
      smul_mem' := by
        rintro q a ⟨ia,sa,za⟩
        refine ⟨coeff_in _ ia,?_,coeff_cycle _ za⟩
        intro s h
        exact sa _ (fun e => h (by rw [Finsupp.smul_apply,e,smul_zero])) }
  exact ⟨S,fun _ => Iff.rfl⟩

lemma boundary_space (n j : ℕ) (X : Set (HSpace n)) :
    ∃ D : Submodule ℚ (Chain j (HSpace n)),
      ∀ v, v ∈ D ↔ ∃ b, ChainIn X b ∧ boundary j b = v := by
  let D : Submodule ℚ (Chain j (HSpace n)) :=
    { carrier := {v | ∃ b, ChainIn X b ∧ boundary j b = v}
      zero_mem' := ⟨0,OMA.R_wp_hodge_conjecture_R3.zero_in _ _,map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨b,hb,rfl⟩ ⟨a,ha,rfl⟩
        exact ⟨b+a,chainIn_add hb ha,map_add _ _ _⟩
      smul_mem' := by
        rintro q _ ⟨b,hb,rfl⟩
        exact ⟨q • b,coeff_in q hb,map_smul _ _ _⟩ }
  exact ⟨D,fun _ => Iff.rfl⟩

lemma smooth_push (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F)
    {a : Chain j (HSpace m)} (ha : IsSmoothChain a) :
    IsSmoothChain (Finsupp.mapDomain (fun s : Simplex j (HSpace m) => F.comp s) a) := by
  classical
  intro s hs
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  obtain ⟨g,hg,he⟩ := ha u (Finsupp.mem_support_iff.mp hu)
  exact ⟨F ∘ g,fun r => (hF r).comp (hg r),fun t => congrArg F (he t)⟩

end Chains

-- Projector and endpoint calculations from R2, including the proof of
-- @Baseball6438 and the point argument also considered by @AnilAlapati.
section InitialGeometry
open MvPolynomial

section Projective

theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) : ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 - MvPolynomial.C (w p.1) * MvPolynomial.X p.2),
    ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    exact ⟨1, ((MvPolynomial.isHomogeneous_X ℂ i).C_mul (w j)).sub
      ((MvPolynomial.isHomogeneous_X ℂ j).C_mul (w i))⟩
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hall⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw (funext h)
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linear_combination hij
      have hα : z j₀ / w j₀ ≠ 0 := by
        intro h0
        apply hz
        funext i
        rw [hrel i, h0, zero_mul, Pi.zero_apply]
      have hz' : z = (z j₀ / w j₀) • w := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
      rw [hz', projPt_smul w hα]

theorem baryZero_eq (t t' : BarySimplex 0) : t = t' := by
  have : Subsingleton (Fin (0 + 1)) :=
    ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact Subsingleton.elim t t'

end Projective

section TopCase

theorem patch_domain_null {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    Measure.addHaar {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
      (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} = 0 := by
  let S : Submodule ℝ (Fin (d + 1) → Fin (n + 1) → ℂ) :=
    { carrier := {M | M (Fin.last d) i = 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a _ _ + b _ _ = 0
        rw [ha, hb, add_zero]
      smul_mem' := by
        intro r a ha
        change r • a _ _ = 0
        rw [ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ _ => (1 : ℂ)) ∈ S := by rw [he]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from h1)
  exact measure_mono_null (t := (S : Set (Fin (d + 1) → Fin (n + 1) → ℂ))) (fun _ h => h.1)
    (Measure.addHaar_submodule Measure.addHaar S hS)

theorem patch_image_null {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℝ g U) (i : Fin (n + 1)) :
    Measure.addHaar ((fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0}) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _
    (patch_domain_null U g i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (fun A : Fin (d + 1) → Fin (n + 1) → ℂ =>
      (fun a : Fin d => A a.castSucc i)) M := by fun_prop
  have hlift := ((hg _ hM.2.1).differentiableAt (hU.mem_nhds hM.2.1)).comp M hp
  have hc (t : Fin (n + 1)) : DifferentiableAt ℝ
      (fun A : Fin (d + 1) → Fin (n + 1) → ℂ => g (fun a : Fin d => A a.castSucc i) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [if_neg h]
    fun_prop

theorem row_in_patch {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {u : HChartSpace d} (hu : u ∈ U)
    (i : Fin (n + 1)) (hi : g u i ≠ 0) (L : Fin (d + 1) → Fin (n + 1) → ℂ)
    (hL : ∀ j, ∑ l, L j l * g u l = 0) :
    L ∈ (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} := by
  let M : Fin (d + 1) → Fin (n + 1) → ℂ := fun j l =>
    if l = i then Fin.lastCases (0 : ℂ) u j else L j l
  have hp : (fun a : Fin d => M a.castSucc i) = u := by
    funext a
    simp [M]
  have hM : ∀ j b, M j (i.succAbove b) = L j (i.succAbove b) := by
    intro j b
    simp [M, Fin.succAbove_ne]
  refine ⟨M, ⟨by simp [M], hp ▸ hu, hp ▸ hi⟩, ?_⟩
  funext j l
  try dsimp only
  by_cases h : l = i
  · subst l
    rw [if_pos rfl, hp]
    simp only [hM]
    rw [div_eq_iff hi]
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    linear_combination -hs
  · rw [if_neg h]
    simp [M, h]

/-- Port of @Baseball6438's theorem: d+1 generic hyperplanes miss a smooth d-dimensional X. -/
theorem smoothProj_smallSupport {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmallSupport n d X := by
  classical
  obtain ⟨hAlg, _, hCharts⟩ := hX
  choose U V g h hu hv hxV himg hrest using fun x : X => hCharts x x.property
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
  let bad : Set (Fin (d + 1) → Fin (n + 1) → ℂ) := ⋃ x ∈ T, ⋃ i : Fin (n + 1),
    (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g x (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g x (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U x ∧ g x (fun a : Fin d => M a.castSucc i) i ≠ 0}
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro x _
    apply measure_iUnion_null
    intro i
    exact patch_image_null (hu x).1 ((hu x).2.1.restrictScalars ℝ) i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Fin (d + 1) → Fin (n + 1) → ℂ)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z hz hzX
  by_contra! hzero
  have hall : projPt z ∈ ⋃ x, V x := mem_iUnion.mpr ⟨⟨_, hzX⟩, hxV ⟨_, hzX⟩⟩
  rw [← hcov] at hall
  obtain ⟨x, hx, hvz⟩ := mem_iUnion₂.mp hall
  obtain ⟨u, huu, he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt z := by
    have hz' : projPt z ∈ X ∩ V x := ⟨hzX, hvz⟩
    rw [← himg x] at hz'
    exact hz'
  have hw := ((hu x).2.2 u huu).1
  obtain ⟨i, hi⟩ : ∃ i, g x u i ≠ 0 := by
    by_contra! ha
    exact hw (funext ha)
  apply hL
  exact mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr ⟨i, row_in_patch huu i hi L
    (fun j => dot_eq_zero_of_projPt_eq hw he.symm (L j) (hzero j))⟩⟩

end TopCase

section Endpoints
variable {n : ℕ}
lemma cocycle {m : ℕ} {X : Set (HSpace n)} (φ : Simplex m (HSpace n) → ℚ)
    (h : ∀ s : Simplex (m+1) (HSpace n), (∀ t, s t ∈ X) →
        (∑ i : Fin (m+2), (-1 : ℚ)^i.val * φ (simplexFace s i)) = 0) :
    ∀ b, ChainIn X b → Finsupp.linearCombination ℚ φ (boundary m b) = 0 := by
  intro b ib
  rw [boundary,Finsupp.linearCombination_apply ℚ b,Finsupp.sum,map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul,map_sum]
  have eq := h s (ib s (Finsupp.mem_support_iff.mp hs))
  simp only [Finsupp.linearCombination_single,smul_eq_mul,eq,mul_zero]

lemma zero_reading {X : Set (HSpace n)} (hX : ProjAlg n X)
    (φ : Simplex 0 (HSpace n) → ℚ)
    (van : ∀ Y ⊆ X, SmallSupport n 0 Y →
        ∀ a : Chain 0 (HSpace n), ChainIn Y a → IsCycle a →
          Finsupp.linearCombination ℚ φ a = 0)
    (c : Chain 0 (HSpace n)) (ic : ChainIn X c) :
    Finsupp.linearCombination ℚ φ c = 0 := by
  rw [Finsupp.linearCombination_apply,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro s hs
  let t : BarySimplex 0 := _root_.stdSimplex.vertex 0
  have ix := ic s (Finsupp.mem_support_iff.mp hs) t
  obtain ⟨_,_,des⟩ := hX
  obtain ⟨w,nw,ew,_⟩ := (des _).mp ix
  let Y : Set (HSpace n) := {projPt w}
  have sub : Y ⊆ X := Set.singleton_subset_iff.mpr (ew.symm ▸ ix)
  have small : SmallSupport n 0 Y := by
    obtain ⟨b,hb⟩ : ∃ b, w b ≠ 0 := by
      by_contra! h
      exact nw (funext h)
    let A : Fin (n+1) → ℂ := Pi.single b 1
    refine ⟨projAlg_singleton nw,fun _ => A,?_⟩
    intro z _ hz
    refine ⟨0,fun e => hb ?_⟩
    have eq := dot_eq_zero_of_projPt_eq nw (Set.mem_singleton_iff.mp hz) A e
    simpa [A,Pi.single_apply] using eq
  have inc : ChainIn Y (Finsupp.single s (c s)) := by
    intro r hr u
    have e : r = s := by
      by_contra ne
      exact hr (Finsupp.single_eq_of_ne ne)
    rw [e,baryZero_eq u t,← ew]
    exact Set.mem_singleton _
  have h := van Y sub small _ inc trivial
  rw [Finsupp.linearCombination_single] at h
  exact h

end Endpoints
end InitialGeometry

/-!
## Projective images and smooth extensions

The determinant argument is from my R2.H3.R2, and the projective
image calculation from my work on its first hypothesis. Neither
is imported. The cone argument uses the height of the vertex,
not a dimension hypothesis on an ambient extension. The analytic
extension is only constrained on the source itself. The proof of
tangent compatibility pads the holomorphic coordinates by ignoring
the extra variable.

Credits to @AnilAlapati for projector calculations, and @tharunekam
for the cone, height, smoothness and compactness arguments in
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-/

namespace ProjectiveImages

section Avoidance

open MvPolynomial
open scoped Pointwise

variable {σ τ : Type}

/-- An empty projective fibre forces a power of the irrelevant ideal into the
ideal of the fibre equations. No finite list of defining equations is required. -/
theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

/-- The degree N component is contained in the Nth power of the irrelevant
ideal, by evaluating a second copy of the polynomial ring. -/
theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

/-- A single coefficient polynomial works for the whole degree N piece.
The determinant trick is used in the form of Nakayama's lemma for finite
submodules, without assuming a choice of basis. -/
theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh

end Avoidance

lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := normSum_ne_zero' hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

variable {n m k : ℕ}

theorem eval_line (z : (Fin (n+1) → ℂ)) (t : ℂ) (f : (MvPolynomial (Fin (n+1)) ℂ)) :
    ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f).eval t = MvPolynomial.eval (t • z) f := by
  change Polynomial.aeval t (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)) f) =
    MvPolynomial.aeval (t • z) f
  have values : (fun i : Fin (n+1) => Polynomial.aeval t (Polynomial.X * Polynomial.C (z i))) = t • z := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [MvPolynomial.comp_aeval_apply, values]

theorem line_zero_of_homogeneous {f : (MvPolynomial (Fin (n+1)) ℂ)} {d : ℕ} (hf : f.IsHomogeneous d)
    {z : (Fin (n+1) → ℂ)} (hz : MvPolynomial.eval z f = 0) : (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f = 0 := by
  apply Polynomial.funext
  intro t
  rw [eval_line, eval_smul hf, hz, mul_zero, Polynomial.eval_zero]

theorem span_on_line (P : Set ((MvPolynomial (Fin (n+1)) ℂ))) (hom : ∀ f ∈ P, ∃ d, f.IsHomogeneous d)
    (z : (Fin (n+1) → ℂ)) (hz : ∀ f ∈ P, MvPolynomial.eval z f = 0) :
    Ideal.span P ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))) := by
  apply Ideal.span_le.mpr
  intro f hf
  obtain ⟨d, hd⟩ := hom f hf
  exact line_zero_of_homogeneous hd (hz f hf)

theorem linePrime_isPrime (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (z : (Fin (n+1) → ℂ))
    (along : I ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))))) : ((RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf)))).IsPrime :=
  RingHom.ker_isPrime _

theorem mk_mem_linePrime (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (z : (Fin (n+1) → ℂ))
    (along : I ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))))) (f : (MvPolynomial (Fin (n+1)) ℂ)) :
    Ideal.Quotient.mk I f ∈ (RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf))) ↔ (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f = 0 := Iff.rfl

/-- A coordinate that does not vanish at z is in the vertex and outside the
line prime. Every polynomial in the line prime vanishes at the origin. -/
theorem linePrime_lt (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (z : (Fin (n+1) → ℂ)) (nz : z ≠ 0)
    (along : I ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))))) (m : Ideal ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I))
    (vertex : ∀ f : (MvPolynomial (Fin (n+1)) ℂ), Ideal.Quotient.mk I f ∈ m ↔ MvPolynomial.eval 0 f = 0) :
    (RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf))) < m := by
  apply lt_of_le_of_ne
  · intro y hy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply (vertex f).mpr
    have zero := (mk_mem_linePrime I z along f).mp hy
    simpa only [zero_smul, zero, Polynomial.eval_zero] using (eval_line z 0 f).symm
  · intro eq
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact nz (funext h)
    have atVertex : Ideal.Quotient.mk I (MvPolynomial.X i) ∈ m :=
      (vertex _).mpr (by simp)
    have zero := (mk_mem_linePrime I z along (MvPolynomial.X i)).mp (eq.symm ▸ atVertex)
    apply hi
    simpa only [one_smul, MvPolynomial.eval_X, zero, Polynomial.eval_zero]
      using (eval_line z 1 (MvPolynomial.X i)).symm

theorem restriction_homogeneous {v : (Fin (n+1) → ℂ)} {k : ℕ} {f : (MvPolynomial (Fin (n+1)) ℂ)}
    (hf : f.IsHomogeneous k) :
    (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (v i))) f = Polynomial.C (MvPolynomial.eval v f) * Polynomial.X ^ k := by
  apply Polynomial.funext
  intro t
  rw [eval_line, eval_smul hf, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, mul_comm]

theorem coefficient_restriction (v : (Fin (n+1) → ℂ)) (f : (MvPolynomial (Fin (n+1)) ℂ)) {k : ℕ}
    (hk : k ∈ Finset.range (f.totalDegree+1)) :
    ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (v i))) f).coeff k = MvPolynomial.eval v (MvPolynomial.homogeneousComponent k f) := by
  calc
    ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (v i))) f).coeff k =
        ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (v i))) (∑ i ∈ Finset.range (f.totalDegree+1),
          MvPolynomial.homogeneousComponent i f)).coeff k :=
      congrArg (fun p => ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (v i))) p).coeff k) (MvPolynomial.sum_homogeneousComponent f).symm
    _ = _ := by
      simp only [map_sum, Polynomial.finsetSum_coeff,
        restriction_homogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ _),
        Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, if_pos hk]

theorem vertex_eq_span (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) : ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) =
    Ideal.span (Set.range fun i : Fin (n+1) => Ideal.Quotient.mk I (MvPolynomial.X i)) := by
  rw [MvPolynomial.idealOfVars, Ideal.map_span]
  apply congrArg Ideal.span
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩

theorem idealOfVars_eq_ker (n : ℕ) : MvPolynomial.idealOfVars (Fin (n+1)) ℂ =
    RingHom.ker (MvPolynomial.eval (0 : Fin (n+1) → ℂ)) := by
  ext f
  change f ∈ MvPolynomial.idealOfVars (Fin (n+1)) ℂ ↔ MvPolynomial.eval 0 f = 0
  have degree := MvPolynomial.mem_pow_idealOfVars_iff' 1 f
  rw [pow_one] at degree
  rw [degree, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  constructor
  · intro h
    exact h 0 (by simp)
  · intro h d hd
    have eqn := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
    simpa only [eqn] using h

theorem vertex_eq_ker (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ)))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) = RingHom.ker (Ideal.Quotient.lift I (MvPolynomial.eval 0) origin) := by
  rw [idealOfVars_eq_ker]
  exact (Ideal.ker_quotient_lift (I := I) (MvPolynomial.eval (0 : Fin (n+1) → ℂ))
    (fun {_} hf => origin _ hf)).symm

theorem vertex_mk_mem_iff (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ)))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) (f : (MvPolynomial (Fin (n+1)) ℂ)) :
    Ideal.Quotient.mk I f ∈ ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) ↔ MvPolynomial.eval 0 f = 0 := by
  simp only [vertex_eq_ker I origin, RingHom.mem_ker, Ideal.Quotient.lift_mk]

theorem vertex_prime (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ)))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    (((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I))).IsPrime := by
  rw [vertex_eq_ker I origin]
  exact RingHom.ker_isPrime _

/-- Nullstellensatz gives a positive-power certificate for each coordinate
up to the harmless case of exponent zero. Passing to the quotient makes
the vertex a minimal prime above the finite family of detectors. -/
theorem height_le (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (Q : Fin (k+1) → (MvPolynomial (Fin (n+1)) ℂ))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0)
    (q0 : ∀ i, MvPolynomial.eval 0 (Q i) = 0)
    (cuts : ∀ z : Fin (n+1) → ℂ, (∀ f ∈ I, MvPolynomial.eval z f = 0) →
      (∀ i, MvPolynomial.eval z (Q i) = 0) → z = 0) :
    (((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I))).height ≤ ((k+1 : ℕ) : ℕ∞) := by
  classical
  let A : Ideal ((MvPolynomial (Fin (n+1)) ℂ)) := I ⊔ Ideal.span (Set.range Q)
  have old_le : I ≤ A := le_sup_left
  have detectors_le : Ideal.span (Set.range Q) ≤ A := le_sup_right
  have power (i : Fin (n+1)) : ∃ N : ℕ, (MvPolynomial.X i : (MvPolynomial (Fin (n+1)) ℂ))^N ∈ A := by
    apply Ideal.mem_radical_iff.mp
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) A]
    intro z hz
    have zero := cuts z (fun f hf => hz f (old_le hf))
      (fun j => hz (Q j) (detectors_le (Ideal.subset_span ⟨j,rfl⟩)))
    exact (MvPolynomial.aeval_X z i).trans (congrFun zero i)
  let s : Finset ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I) := Finset.univ.image fun j => Ideal.Quotient.mk I (Q j)
  let J : Ideal ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I) := Ideal.span (s : Set ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I))
  have generator (i : Fin (k+1)) : Ideal.Quotient.mk I (Q i) ∈ J :=
    Ideal.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have maps : A ≤ J.comap (Ideal.Quotient.mk I) := by
    apply sup_le
    · intro f hf
      change Ideal.Quotient.mk I f ∈ J
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
      exact J.zero_mem
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact generator i
  have Jm : J ≤ ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (vertex_mk_mem_iff I origin (Q i)).mpr (q0 i)
  have below (p : Ideal ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I)) (prime : p.IsPrime) (Jp : J ≤ p) : ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) ≤ p := by
    rw [vertex_eq_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨N, hN⟩ := power i
    apply prime.mem_of_pow_mem N
    have inJ : Ideal.Quotient.mk I ((MvPolynomial.X i : (MvPolynomial (Fin (n+1)) ℂ))^N) ∈ J := maps hN
    exact Jp (by simpa only [map_pow] using inJ)
  have minPrime : ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) ∈ J.minimalPrimes :=
    ⟨⟨vertex_prime I origin, Jm⟩, fun p h _ => below p h.1 h.2⟩
  have byHeight : (((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I))).height ≤ (s.card : ℕ∞) :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset minPrime
  have count : s.card ≤ k+1 := calc
    _ ≤ (Finset.univ : Finset (Fin (k+1))).card := Finset.card_image_le
    _ = _ := Finset.card_fin _
  exact byHeight.trans (by exact_mod_cast count)

section Simultaneous
variable {K R V ι : Type} [Field K] [Infinite K] [CommRing R] [IsNoetherianRing R]
variable [Algebra K R] [AddCommGroup V] [Module K V]

/-- At each prime one can choose an active presentation independently.
The chosen coefficient vector, however, must work at all primes at once. -/
theorem simultaneous_height (F : ι → V →ₗ[K] R) (m : Ideal R)
    (base : ∀ p : Ideal R, p.IsPrime → p < m → ∃ i v, F i v ∉ p) (r : ℕ) :
    ∃ v : Fin r → V, ∀ p : Ideal R, p.IsPrime → p < m →
      (∀ j i, F i (v j) ∈ p) → (r : ℕ∞) ≤ p.height := by
  classical
  induction r with
  | zero => exact ⟨Fin.elim0,fun _ _ _ _ => zero_le⟩
  | succ r ih =>
    obtain ⟨v,previous⟩ := ih
    let J : Ideal R := Ideal.span (Set.range fun a : Fin r × ι => F a.2 (v a.1))
    let S : Set (Ideal R) := {p | p ∈ J.minimalPrimes ∧ p < m}
    have finite : S.Finite :=
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R J).subset fun _ hp => hp.1
    let : Fintype S := finite.fintype
    have choice (p : S) : ∃ i w, F i w ∉ p.val :=
      base p.val (Ideal.IsMinimalPrime.isPrime p.property.1) p.property.2
    choose g t good using choice
    let bad (p : S) : Submodule K V := (p.val.restrictScalars K).comap (F (g p))
    have proper (p : S) : bad p ≠ ⊤ := by
      intro eqn
      apply good p
      change t p ∈ bad p
      rw [eqn]
      exact Submodule.mem_top
    obtain ⟨a,avoids⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad proper
    let w : Fin (r+1) → V := Fin.cons a v
    refine ⟨w,?_⟩
    intro q hq qm contains
    let : q.IsPrime := hq
    have Jq : J ≤ q := by
      apply Ideal.span_le.mpr
      rintro _ ⟨⟨j,i⟩,rfl⟩
      change F i (v j) ∈ q
      simpa only [w,Fin.cons_succ] using contains j.succ i
    obtain ⟨p,hp,pq⟩ := Ideal.exists_minimalPrimes_le Jq
    let : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
    have pm : p < m := lt_of_le_of_lt pq qm
    let s : S := ⟨p,hp,pm⟩
    have outside : F (g s) a ∉ p := avoids s
    have fresh : F (g s) a ∈ q := by simpa only [w,Fin.cons_zero] using contains 0 (g s)
    have strict : p < q := lt_of_le_of_ne pq fun e => outside (e.symm ▸ fresh)
    have before : (r : ℕ∞) ≤ p.height :=
      previous p (Ideal.IsMinimalPrime.isPrime hp) pm
        (fun j i => Ideal.IsMinimalPrime.le hp (Ideal.subset_span ⟨(j,i),rfl⟩))
    simpa only [Nat.cast_succ] using
      (add_le_add before (le_rfl : (1 : ℕ∞) ≤ 1)).trans (Ideal.height_add_one_le_of_lt_of_isPrime strict)

theorem simultaneous (F : ι → V →ₗ[K] R) (m : Ideal R) (hm : m.IsPrime)
    (base : ∀ p : Ideal R, p.IsPrime → p < m → ∃ i v, F i v ∉ p)
    (r : ℕ) (height : m.height ≤ (r : ℕ∞)) :
    ∃ v : Fin r → V, ∀ p : Ideal R, p.IsPrime → p < m → ∃ j i, F i (v j) ∉ p := by
  classical
  let : m.IsPrime := hm
  obtain ⟨v,grows⟩ := simultaneous_height F m base r
  refine ⟨v,?_⟩
  intro p hp pm
  let : p.IsPrime := hp
  by_contra! all
  have before := grows p hp pm all
  have impossible : (r : ℕ∞) + 1 ≤ (r : ℕ∞) :=
    ((add_le_add before (le_rfl : (1 : ℕ∞) ≤ 1)).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime pm)).trans height
  have rising : (r : ℕ∞) < (r : ℕ∞) + 1 := by exact_mod_cast Nat.lt_succ_self r
  exact (not_le_of_gt rising) impossible

end Simultaneous

open MvPolynomial
open scoped Pointwise
section Projection
variable {σ τ : Type}

/-- A polynomial is congruent to its specialization modulo the extended
coefficient kernel. -/
lemma specialize_mem (a : τ → ℂ) (p : MvPolynomial σ (MvPolynomial τ ℂ)) :
    MvPolynomial.map C (MvPolynomial.map (eval a) p) - p ∈
      (RingHom.ker (eval a)).map
         (algebraMap (MvPolynomial τ ℂ) (MvPolynomial σ (MvPolynomial τ ℂ))) := by
  induction p using MvPolynomial.induction_on with
  | C v =>
    rw [map_C,map_C,← map_sub]
    have h : C ((eval a) v) - v ∈ RingHom.ker (eval a) := by
      rw [RingHom.mem_ker,map_sub,eval_C,sub_self]
    exact Ideal.mem_map_of_mem (algebraMap _ _) h
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,map_X,map_mul,map_X,← sub_mul]
    exact Ideal.mul_mem_right _ _ hp

/-- Projective elimination, with parameters in the coefficient ring.
Separates one empty projective fibre from every nonempty one. -/
lemma separates [Fintype σ] (A : Set (MvPolynomial σ (MvPolynomial τ ℂ)))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (v : τ → ℂ) (empty : ∀ z, (∀ f ∈ A, eval₂Hom (eval v) z f = 0) → z = 0) :
    ∃ p : MvPolynomial τ ℂ, eval v p = 1 ∧
      ∀ w z, z ≠ 0 → (∀ f ∈ A, eval₂Hom (eval w) z f = 0) → eval w p = 0 := by
  let R := MvPolynomial τ ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let G : MvPolynomial σ R →+* MvPolynomial σ ℂ := MvPolynomial.map (eval v)
  let J := Ideal.span A
  let I := RingHom.ker (eval v)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have isolated : ∀ z, (∀ f ∈ G '' A, eval z f = 0) → z = 0 := by
    intro z hz
    apply empty
    intro f hf
    have h := hz _ (Set.mem_image_of_mem G hf)
    rw [show G = MvPolynomial.map (eval v) from rfl,eval_map] at h
    exact h
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    exact hom
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow,Ideal.map_span,← Set.range_comp]
      simp only [Function.comp_def,F,map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap,Ideal.span_le]
    rintro _ ⟨p,hp,rfl⟩
    change F (G p) ∈ J ⊔ B
    have hb : F (G p) - p ∈ B := specialize_mem v p
    have hj : p ∈ J := Ideal.subset_span hp
    exact (sub_add_cancel (F (G p)) p) ▸
      (show F (G p)-p+p ∈ J ⊔ B from add_mem (Ideal.mem_sup_right hb) (Ideal.mem_sup_left hj))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval v) at hp
  rw [RingHom.mem_ker,map_sub,map_one,sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro w z nz hz
  have van : J ≤ RingHom.ker (eval₂Hom (eval w) z) :=
    Ideal.span_le.mpr (fun f hf => hz f hf)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have h := van (kill i)
  rw [RingHom.mem_ker,map_mul,eval₂Hom_C,map_pow,eval₂Hom_X'] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero N hi)
end Projection

lemma const_eval (y : (Fin (n+1) → ℂ)) (z : (Fin (m+1) → ℂ)) (p : (MvPolynomial (Fin (m+1)) ℂ)) :
    eval₂Hom (eval y) z (MvPolynomial.map C p) = eval z p := by
  rw [eval₂Hom_map_hom]
  have e : (eval y).comp (C : ℂ →+* (MvPolynomial (Fin (n+1)) ℂ)) = RingHom.id ℂ :=
    RingHom.ext fun a => eval_C a
  rw [e]
  rfl

lemma same_line {u v : (Fin (n+1) → ℂ)} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ i j, u i * v j = u j * v i) : projPt u = projPt v := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have hj' : v j ≠ 0 := hj
  have scale : ∀ i, u i = u j / v j * v i := by
    intro i
    rw [div_mul_eq_mul_div,eq_div_iff hj']
    exact h i j
  have nz : u j / v j ≠ 0 := by
    intro e
    apply hu
    funext i
    rw [scale i,e,zero_mul]
    rfl
  exact (projPt_eq_iff hu hv).mpr ⟨_,nz,scale⟩

set_option maxHeartbeats 3800000 in
/-- For each point choose one valid homogeneous presentation. Consider
all chosen presentations in parallel. The projective incidence equations
give closedness. Generic rows in the source cone ring control dimension,
even though the degrees can vary with the chosen point. -/
theorem mapped_bound {A : Set (HSpace m)} {F : HSpace m → HSpace n}
    (h : SmallSupport m k A)
    (reg : ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ A →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ A →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)) :
    SmallSupport n k (F '' A) := by
  classical
  obtain ⟨T,hom,description⟩ := h.1
  let ι := {z : Fin (m+1) → ℂ // z ≠ 0 ∧ projPt z ∈ A}
  choose degree forms hp nz valid using fun z : ι => reg z.val z.property.1 z.property.2
  let atPoint (P : ι) (z : (Fin (m+1) → ℂ)) : (Fin (n+1) → ℂ) := fun i => eval z (forms P i)
  have active (z : (Fin (m+1) → ℂ)) (hz : z ≠ 0) (ha : projPt z ∈ A) :
      ∃ P : ι, atPoint P z ≠ 0 := ⟨⟨z,hz,ha⟩,nz _⟩
  let minor (P : ι) (i j : Fin (n+1)) : (MvPolynomial (Fin (m+1)) (MvPolynomial (Fin (n+1)) ℂ)) :=
    C (X i) * MvPolynomial.map C (forms P j) - C (X j) * MvPolynomial.map C (forms P i)

  let equations :
      Set ((MvPolynomial (Fin (m+1)) (MvPolynomial (Fin (n+1)) ℂ))) :=
    (MvPolynomial.map C '' T) ∪ {f | ∃ P : ι, ∃ i j, f = minor P i j}

  let zeroAt (v : (Fin (n+1) → ℂ)) (z : (Fin (m+1) → ℂ)) := ∀ f ∈ equations, eval₂Hom (eval v) z f = 0
  have homogeneous_eqns :
      ∀ f ∈ equations, ∃ e, f.IsHomogeneous e := by
    rintro _ (⟨f,hf,rfl⟩ | ⟨P,i,j,rfl⟩)
    · obtain ⟨e,h⟩ := hom f hf
      exact ⟨e,h.map C⟩
    · exact ⟨degree P,(((hp P j).map C).C_mul (X i)).sub (((hp P i).map C).C_mul (X j))⟩

  have incident (y : (Fin (n+1) → ℂ)) (z : (Fin (m+1) → ℂ)) :
      zeroAt y z ↔
        (∀ f ∈ T, eval z f = 0) ∧
        ∀ (P : ι) (i j : Fin (n+1)), y i * atPoint P z j = y j * atPoint P z i := by
    have test (P : ι) i j :
        eval₂Hom (eval y) z (minor P i j) = y i * atPoint P z j - y j * atPoint P z i := by
      simp only [minor,map_sub,map_mul,eval₂Hom_C,eval_X,const_eval,atPoint]
    constructor
    · intro h
      refine ⟨fun f hf => ?_,fun P i j => ?_⟩
      · rw [← const_eval y z f]
        exact h _ (Or.inl ⟨f,hf,rfl⟩)
      · rw [← sub_eq_zero,← test]
        exact h _ (Or.inr ⟨P,i,j,rfl⟩)
    · rintro ⟨h,h'⟩ _ (⟨f,hf,rfl⟩ | ⟨P,i,j,rfl⟩)
      · rw [const_eval,h f hf]
      · rw [test,h' P i j,sub_self]

  have image_iff
      {y : (Fin (n+1) → ℂ)} (hy : y ≠ 0) :
      projPt y ∈ F '' A ↔ ∃ z, z ≠ 0 ∧ zeroAt y z := by
    constructor
    · rintro ⟨x,hx,eq⟩
      obtain ⟨z,hz,rfl,van⟩ := (description x).mp hx
      refine ⟨z,hz,(incident y z).mpr ⟨van,?_⟩⟩
      intro P i j
      by_cases he : atPoint P z = 0
      · rw [he]; simp
      have q : projPt y = projPt (atPoint P z) := eq.symm.trans (valid P z hz hx he).symm
      obtain ⟨t,_,st⟩ := (projPt_eq_iff hy he).mp q
      rw [st i,st j]
      ring
    · rintro ⟨z,hz,Z⟩
      obtain ⟨van,eq⟩ := (incident y z).mp Z
      have a : projPt z ∈ A := (description _).mpr ⟨z,hz,rfl,van⟩
      obtain ⟨P,hP⟩ := active z hz a
      exact ⟨projPt z,a,(valid P z hz a hP).symm.trans (same_line hy hP (eq P)).symm⟩

  have span_fibre {z : (Fin (m+1) → ℂ)} {y : (Fin (n+1) → ℂ)}
      (h : zeroAt y z) (a : ℂ) :
      zeroAt (a • y) z := by
    obtain ⟨van,eq⟩ := (incident y z).mp h
    apply (incident _ _).mpr
    refine ⟨van,fun P i j => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,eq P i j]

  have image_algebraic :
      ProjAlg n (F '' A) := by
    let B := {p : (MvPolynomial (Fin (n+1)) ℂ) | (∃ e, p.IsHomogeneous e) ∧
      ∀ w : (Fin (n+1) → ℂ), w ≠ 0 → projPt w ∈ F '' A → eval w p = 0}
    refine ⟨B,fun _ h => h.1,fun x => ?_⟩
    constructor
    · rintro hx
      obtain ⟨a,ha,eq⟩ := hx
      obtain ⟨z,nz,ez,_⟩ := (description a).mp ha
      have hz : projPt z ∈ A := ez.symm ▸ ha
      obtain ⟨P,hP⟩ := active z nz hz
      have v : projPt (atPoint P z) = F a := (valid P z nz hz hP).trans (congrArg F ez)
      exact ⟨_,hP,v.trans eq,fun f hf => hf.2 _ hP ⟨a,ha,v.symm⟩⟩
    · rintro ⟨v,hv,rfl,van⟩
      by_contra missing
      have empty : ∀ z, zeroAt v z → z = 0 := by
        intro z hz
        by_contra nz
        exact missing ((image_iff hv).mpr ⟨z,nz,hz⟩)
      obtain ⟨p,hp,ex⟩ := separates _ homogeneous_eqns v empty
      have zero (k : ℕ) (hk : k ∈ Finset.range (p.totalDegree+1)) :
          eval v (homogeneousComponent k p) = 0 := by
        apply van
        refine ⟨⟨k,homogeneousComponent_isHomogeneous k p⟩,?_⟩
        intro w hw hit
        obtain ⟨z,hn,hz⟩ := (image_iff hw).mp hit
        have line : (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (w i))) p = 0 := by
          apply Polynomial.funext
          intro a
          rw [eval_line,Polynomial.eval_zero]
          exact ex _ _ hn (span_fibre hz a)
        rw [← coefficient_restriction w p hk,line,Polynomial.coeff_zero]
      have e : eval v p = 0 := by
        rw [← sum_homogeneousComponent p,map_sum]
        exact Finset.sum_eq_zero zero
      exact zero_ne_one (e.symm.trans hp)

  let row (P : ι) : (Fin (n+1) → ℂ) →ₗ[ℂ] (MvPolynomial (Fin (m+1)) ℂ) :=
    ∑ i : Fin (n+1), (LinearMap.proj i : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ).smulRight (forms P i)

  have row_apply (P : ι) (v : (Fin (n+1) → ℂ)) :
      row P v = ∑ i, C (v i) * forms P i := by
    simp only [row,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
      smul_eq_C_mul]

  let qrow (P : ι) :
      (Fin (n+1) → ℂ) →ₗ[ℂ] ((MvPolynomial (Fin (m+1)) ℂ) ⧸ Ideal.span T) :=
    (Ideal.Quotient.mkₐ ℂ (Ideal.span T)).toLinearMap.comp (row P)

  have qrow_apply (P : ι) (v : (Fin (n+1) → ℂ)) :
      qrow P v = Ideal.Quotient.mk (Ideal.span T) (row P v) := rfl

  have qrow_single (P : ι) (i : Fin (n+1)) :
      qrow P (Pi.single i 1) = Ideal.Quotient.mk (Ideal.span T) (forms P i) := by
    simp [qrow_apply,row_apply,Pi.single_apply,apply_ite]

  have qrow_dead (P : ι) (v : (Fin (n+1) → ℂ)) (z : (Fin (m+1) → ℂ))
      (along : Ideal.span T ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))))
      (h : ∑ i, v i * atPoint P z i = 0) :
      qrow P v ∈ (RingHom.ker (Ideal.Quotient.lift (Ideal.span T) ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf))) := by
    rw [qrow_apply,mk_mem_linePrime,row_apply]
    apply line_zero_of_homogeneous (IsHomogeneous.sum _ _ _ (fun i _ => (hp P i).C_mul (v i)))
    simpa only [map_sum,map_mul,eval_C,atPoint] using h

  have active_below
      (p : Ideal ((MvPolynomial (Fin (m+1)) ℂ) ⧸ Ideal.span T)) (hp : p.IsPrime)
      (lt : p < ((MvPolynomial.idealOfVars (Fin (m+1)) ℂ).map (Ideal.Quotient.mk (Ideal.span T)))) :
      ∃ (P : ι) (v : (Fin (n+1) → ℂ)), qrow P v ∉ p := by
    by_contra! bad
    apply not_le_of_gt lt
    rw [vertex_eq_span,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    let q := p.comap (Ideal.Quotient.mk (Ideal.span T))
    have qprime : q.IsPrime := hp.comap _
    change X i ∈ q
    rw [← qprime.radical,← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro z hz
    rw [aeval_X]
    by_contra nz
    have nonzero : z ≠ 0 := fun e => nz (congrFun e i)
    have van (f : (MvPolynomial (Fin (m+1)) ℂ)) (hf : f ∈ T) : eval z f = 0 := by
      apply hz f
      change Ideal.Quotient.mk (Ideal.span T) f ∈ p
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hf)]
      exact p.zero_mem
    have hit := (description _).mpr ⟨z,nonzero,rfl,van⟩
    obtain ⟨P,hP⟩ := active z nonzero hit
    apply hP
    funext j
    apply hz (forms P j)
    change Ideal.Quotient.mk (Ideal.span T) (forms P j) ∈ p
    rw [← qrow_single]
    exact bad P _

  have at_origin (nonempty : A.Nonempty) :
      ∀ f ∈ Ideal.span T, eval (0 : (Fin (m+1) → ℂ)) f = 0 := by
    obtain ⟨x,hx⟩ := nonempty
    obtain ⟨z,_,_,hz⟩ := (description x).mp hx
    intro f hf
    have h : (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f = 0 := span_on_line T hom z hz hf
    simpa only [zero_smul,h,Polynomial.eval_zero] using (eval_line z 0 f).symm

  have height_bound (nonempty : A.Nonempty) :
      (((MvPolynomial.idealOfVars (Fin (m+1)) ℂ).map (Ideal.Quotient.mk (Ideal.span T)))).height ≤ ((k+1 : ℕ) : ℕ∞) := by
    obtain ⟨_,L,avoid⟩ := h
    let Q := fun j : Fin (k+1) => ∑ i, C (L j i) * X i
    apply height_le (Ideal.span T) Q (at_origin nonempty)
    · intro j
      simp [Q]
    · intro z van cut
      by_contra nz
      have hit := (description _).mpr ⟨z,nz,rfl,fun f hf => van f (Ideal.subset_span hf)⟩
      obtain ⟨j,hj⟩ := avoid z nz hit
      exact hj (by simpa [Q] using cut j)
  refine ⟨image_algebraic,?_⟩
  by_cases ne : A.Nonempty
  · let I := Ideal.span T
    have origin := at_origin ne
    obtain ⟨v,avoid⟩ := simultaneous (fun P : ι => qrow P) (((MvPolynomial.idealOfVars (Fin (m+1)) ℂ).map (Ideal.Quotient.mk I)))
      (vertex_prime I origin) active_below (k+1) (height_bound ne)
    refine ⟨v,?_⟩
    rintro y hy ⟨x,hx,eq⟩
    obtain ⟨z,hz,rfl,van⟩ := (description x).mp hx
    have along := span_on_line T hom z van
    let p := (RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf)))
    have lt : p < ((MvPolynomial.idealOfVars (Fin (m+1)) ℂ).map (Ideal.Quotient.mk I)) := linePrime_lt I z hz along _ (vertex_mk_mem_iff I origin)
    obtain ⟨j,P,miss⟩ := avoid p (linePrime_isPrime I z along) lt
    refine ⟨j,fun bad => miss (qrow_dead P _ z along ?_)⟩
    by_cases e : atPoint P z = 0
    · simp [e]
    · have same : projPt y = projPt (atPoint P z) := eq.symm.trans (valid P z hz hx e).symm
      exact dot_eq_zero_of_projPt_eq e same (v j) bad
  · refine ⟨0,?_⟩
    rintro y hy ⟨x,hx,_⟩
    exact (ne ⟨x,hx⟩).elim

end ProjectiveImages

section Extensions

open scoped Manifold ContDiff
open Set Filter Topology
namespace GeometricExtension

/-- The registered homogeneous-coordinate projector is real smooth at every
nonzero vector. This coordinate formula holds in all ambient dimensions. -/
theorem contDiffAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (r : ℕ∞ω) :
    ContDiffAt ℝ r (projPt (n := n)) z := by
  apply contDiffAt_pi.mpr
  intro ij
  change ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ =>
    w ij.1 * star (w ij.2) / (∑ i, w i * star (w i))) z
  have coord (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => w i) z := by
    fun_prop
  have conj (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => star (w i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  have den : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => ∑ i, w i * star (w i)) z :=
    ContDiffAt.sum fun i _ => (coord i).mul (conj i)
  simpa only [div_eq_mul_inv] using
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (normSum_ne_zero' hz))

open ProjectiveImages

open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

set_option maxHeartbeats 2400000 in
/-- Select a smooth ambient extension agreeing on the source.
Verify complex tangent compatibility by padding coordinates. -/
theorem regular_extension :
  ∀ (m n s : ℕ) (Z : Set (HSpace m)) (X : Set (HSpace n)) (F : C(HSpace m,HSpace n)),
    SmoothProj m s Z → SmoothProj n (s+1) X → MapsTo F Z X →
    (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)) →
    ∃ G : C(HSpace m,HSpace n), EqOn F G Z ∧ (∀ j : ℕ, ContDiff ℝ j G) ∧
      (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = G (projPt w)) ∧
      ∀ (U : Set (HChartSpace s)) (g : HChartSpace s → (Fin (m+1) → ℂ)),
        HolLiftInto Z U g → ∀ u ∈ U,
        ∃ (V : Set (HChartSpace (s+1))) (h : HChartSpace (s+1) → (Fin (n+1) → ℂ)),
          HolLiftInto X V h ∧ ∃ w ∈ V, projPt (h w) = G (projPt (g u)) ∧
            ∃ L : HChartSpace s →ₗ[ℂ] HChartSpace (s+1), ∀ v,
              fderiv ℝ G (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
                fderiv ℝ (fun t => projPt (h t)) w (L v) := by
  intro m n s Z X F hz _ into reg
  let RegularOn (Z : Set (HSpace m)) (f : HSpace m → HSpace n) : Prop :=
    ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = f (projPt w)

  have regular_congr {Z : Set (HSpace m)} {f g : HSpace m → HSpace n}
      (reg : RegularOn Z f) (eq : EqOn f g Z) : RegularOn Z g := by
    intro z nz hz
    obtain ⟨e,P,hp,ne,ok⟩ := reg z nz hz
    exact ⟨e,P,hp,ne,fun w nw hw nt => (ok w nw hw nt).trans (eq hw)⟩

  let col (t : Fin (m+1)) (x : HSpace m) : Fin (m+1) → ℂ := fun i => x (i,t)

  have col_eq (t : Fin (m+1)) (z : Fin (m+1) → ℂ) :
      col t (projPt z) = (star (z t) / (∑ j, z j * star (z j))) • z := by
    ext i
    simp only [col,projPt,Pi.smul_apply,smul_eq_mul]
    ring

  have from_col {Z : Set (HSpace m)} (alg : ProjAlg m Z) {x : HSpace m} (hx : x ∈ Z)
      (t : Fin (m+1)) (nc : col t x ≠ 0) : projPt (col t x) = x := by
    obtain ⟨_,_,eq⟩ := alg
    obtain ⟨z,nz,rfl,_⟩ := (eq x).mp hx
    rw [col_eq] at nc ⊢
    apply projPt_smul
    intro e
    exact nc (by rw [e,zero_smul])

  have polynomial_smooth (p : MvPolynomial (Fin (m+1)) ℂ) :
      ContDiff ℂ ∞ (fun z => MvPolynomial.eval z p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      exact contDiff_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul,MvPolynomial.eval_X]
      exact hp.mul (contDiff_apply ℂ ℂ i)

  have local_smooth {Z : Set (HSpace m)} (alg : ProjAlg m Z)
      {f : HSpace m → HSpace n} (reg : RegularOn Z f) (x : HSpace m) (hx : x ∈ Z) :
      ∃ U ∈ 𝓝 x, ∃ g : HSpace m → HSpace n, ContDiffOn ℝ ∞ g U ∧ EqOn f g (Z ∩ U) := by
    have pick : ∃ t, col t x ≠ 0 := by
      obtain ⟨_,_,eq⟩ := alg
      obtain ⟨z,nz,rfl,_⟩ := (eq x).mp hx
      obtain ⟨t,ht⟩ : ∃ t, z t ≠ 0 := by
        by_contra! h
        exact nz (funext h)
      refine ⟨t,?_⟩
      rw [col_eq]
      exact smul_ne_zero (div_ne_zero (star_ne_zero.mpr ht) (normSum_ne_zero' nz)) nz
    obtain ⟨t,ht⟩ := pick
    have ct : Continuous (col t) := continuous_pi fun i => continuous_apply (i,t)
    have pt := from_col alg hx t ht
    obtain ⟨e,P,_,np,ok⟩ := reg (col t x) ht (by rwa [pt])
    let v : HSpace m → Fin (n+1) → ℂ := fun y i => MvPolynomial.eval (col t y) (P i)
    have cv : Continuous v := continuous_pi fun i => (P i).continuous_eval.comp ct
    have nv : v x ≠ 0 := np
    have loc (y : HSpace m) (hy : y ∈ Z) (hc : col t y ≠ 0) (hv : v y ≠ 0) :
        f y = (projPt ∘ v) y := by
      have py := from_col alg hy t hc
      exact (congrArg f py.symm).trans (ok (col t y) hc (by rwa [py]) hv).symm
    let U := {y | col t y ≠ 0 ∧ v y ≠ 0}
    have hU : U ∈ 𝓝 x := (ct.continuousAt.eventually_ne ht).and
      (cv.continuousAt.eventually_ne nv)
    refine ⟨U,hU,projPt ∘ v,?_,fun y hy => loc y hy.1 hy.2.1 hy.2.2⟩
    have colD : ContDiff ℝ ∞ (col t) := contDiff_pi.mpr fun i => contDiff_apply ℝ ℂ (i,t)
    have vD : ContDiff ℝ ∞ v := contDiff_pi.mpr fun i =>
      ((polynomial_smooth (P i)).restrict_scalars ℝ).comp colD
    intro y hy
    exact ((contDiffAt_projPt hy.2 ∞).comp y vD.contDiffAt).contDiffWithinAt

  have ambient_smooth {Z : Set (HSpace m)} (alg : ProjAlg m Z)
      {f : HSpace m → HSpace n} (reg : RegularOn Z f) :
      ∃ F : C(HSpace m,HSpace n), EqOn f F Z ∧ RegularOn Z F ∧ ContDiff ℝ ∞ F := by
    classical
    let T : HSpace m → Set (HSpace n) := fun x => if x ∈ Z then {f x} else univ
    have cv : ∀ x, Convex ℝ (T x) := by
      intro x
      by_cases hx : x ∈ Z
      · simpa only [T,if_pos hx] using convex_singleton (𝕜 := ℝ) (f x)
      · simpa only [T,if_neg hx] using (convex_univ : Convex ℝ (univ : Set (HSpace n)))
    have localChoice : ∀ x, ∃ U ∈ 𝓝 x, ∃ g : HSpace m → HSpace n,
        ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, g y ∈ T y := by
      intro x
      by_cases hx : x ∈ Z
      · obtain ⟨U,hU,g,hg,eq⟩ := local_smooth alg reg x hx
        refine ⟨U,hU,g,hg,?_⟩
        intro y hy
        by_cases h : y ∈ Z
        · simpa only [T,if_pos h,mem_singleton_iff] using (eq ⟨h,hy⟩).symm
        · simp [T,h]
      · refine ⟨Zᶜ,(projective_compact alg).isClosed.isOpen_compl.mem_nhds hx,
          fun _ => 0,contDiffOn_const,?_⟩
        intro y hy
        simp [T,show y ∉ Z from hy]
    obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
      𝓘(ℝ,HSpace m) (n := ⊤) cv (by simpa only [contMDiffOn_iff_contDiffOn] using localChoice)
    have diff : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.mp g.contMDiff
    have eq : EqOn f g Z := by
      intro x hx
      exact (show g x = f x by simpa only [T,if_pos hx,mem_singleton_iff] using hg x).symm
    exact ⟨⟨g,diff.continuous⟩,eq,regular_congr reg eq,diff⟩

  have hol_post {r : ℕ} {Z : Set (HSpace m)} {X : Set (HSpace n)} {F : HSpace m → HSpace n}
      (reg : RegularOn Z F) (maps : MapsTo F Z X)
      {U : Set (HChartSpace r)} {g : HChartSpace r → (Fin (m+1) → ℂ)}
      (hg : HolLiftInto Z U g) {u : HChartSpace r} (hu : u ∈ U) :
      ∃ (W : Set (HChartSpace r)) (h : HChartSpace r → (Fin (n+1) → ℂ)),
        HolLiftInto X W h ∧ u ∈ W ∧ ∀ t ∈ W, projPt (h t) = F (projPt (g t)) := by
    obtain ⟨e,P,_,ne,ok⟩ := reg (g u) (hg.2.2 _ hu).1 (hg.2.2 _ hu).2
    let h : HChartSpace r → (Fin (n+1) → ℂ) := fun t i => MvPolynomial.eval (g t) (P i)
    have dh : DifferentiableOn ℂ h U := by
      apply differentiableOn_pi.mpr
      intro i
      exact ((polynomial_smooth (P i)).differentiable (by simp)).comp_differentiableOn hg.2.1
    let W := U ∩ {t | h t ≠ 0}
    have wo : IsOpen W := by
      apply isOpen_iff_mem_nhds.mpr
      rintro t ⟨ht,hn⟩
      have nh := hg.1.mem_nhds ht
      exact inter_mem nh ((dh.continuousOn.continuousAt nh).eventually_ne hn)
    have eq (t : HChartSpace r) (ht : t ∈ W) : projPt (h t) = F (projPt (g t)) :=
      ok (g t) (hg.2.2 t ht.1).1 (hg.2.2 t ht.1).2 ht.2
    exact ⟨W,h,⟨wo,dh.mono inter_subset_left,fun t ht =>
      ⟨ht.2,(eq t ht).symm ▸ maps (hg.2.2 _ ht.1).2⟩⟩,⟨hu,ne⟩,eq⟩

  have padding {r : ℕ} {d : ℕ} (le : r ≤ d) :
      ∃ (E : HChartSpace r →L[ℂ] HChartSpace d)
        (R : HChartSpace d →L[ℂ] HChartSpace r), ∀ u, R (E u) = u := by
    let R : HChartSpace d →L[ℂ] HChartSpace r :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i.castLE le)
    let E : HChartSpace r →ₗ[ℂ] HChartSpace d :=
      { toFun := fun u i => if h : i.val < r then u ⟨i.val,h⟩ else 0
        map_add' := by
          intro a b
          ext i
          by_cases hi : i.val < r <;> simp [hi]
        map_smul' := by
          intro a b
          ext i
          by_cases hi : i.val < r <;> simp [hi] }
    refine ⟨E.toContinuousLinearMap,R,?_⟩
    intro u
    funext i
    change (if h : i.val < r then u ⟨i.val,h⟩ else 0) = u i
    simp [i.isLt]

  have diff_proj {m r : ℕ} {Z : Set (HSpace m)} {U : Set (HChartSpace r)}
      {g : HChartSpace r → (Fin (m+1) → ℂ)} (hg : HolLiftInto Z U g)
      {u : HChartSpace r} (hu : u ∈ U) :
      DifferentiableAt ℝ (fun t => projPt (g t)) u :=
    ((contDiffAt_projPt (hg.2.2 _ hu).1 1).differentiableAt one_ne_zero).comp u
      ((hg.2.1.differentiableAt (hg.1.mem_nhds hu)).restrictScalars ℝ)

  have tangent {r : ℕ} {Z : Set (HSpace m)} {X : Set (HSpace n)} {F : HSpace m → HSpace n}
      (reg : RegularOn Z F) (maps : MapsTo F Z X) (diff : Differentiable ℝ F)
      {d : ℕ} (le : r ≤ d)
      {U : Set (HChartSpace r)} {g : HChartSpace r → (Fin (m+1) → ℂ)}
      (hg : HolLiftInto Z U g) {u : HChartSpace r} (hu : u ∈ U) :
      ∃ (V : Set (HChartSpace d)) (h : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X V h ∧ ∃ w ∈ V, projPt (h w) = F (projPt (g u)) ∧
          ∃ L : HChartSpace r →ₗ[ℂ] HChartSpace d, ∀ v,
            fderiv ℝ F (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
              fderiv ℝ (fun t => projPt (h t)) w (L v) := by
    obtain ⟨W,p,hp,uw,eq⟩ := hol_post reg maps hg hu
    obtain ⟨E,R,re⟩ := padding le
    let h := p ∘ R
    let V := R ⁻¹' W
    have hh : HolLiftInto X V h :=
      ⟨hp.1.preimage R.continuous,hp.2.1.comp R.differentiable.differentiableOn (by exact mapsTo_preimage _ _),
        fun t ht => hp.2.2 _ ht⟩
    have hw : E u ∈ V := by change R (E u) ∈ W; rwa [re]
    have loc : (F ∘ (fun t => projPt (g t))) =ᶠ[𝓝 u]
        ((fun t => projPt (h t)) ∘ (E.restrictScalars ℝ)) := by
      filter_upwards [hp.1.mem_nhds uw] with t ht
      change F (projPt (g t)) = projPt (p (R (E t)))
      rw [re,eq t ht]
    refine ⟨V,h,hh,E u,hw,loc.eq_of_nhds.symm,E.toLinearMap,?_⟩
    intro v
    have e := loc.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp u (diff _) (diff_proj hg hu),
      fderiv_comp (f := (E.restrictScalars ℝ)) u (diff_proj hh hw) (E.restrictScalars ℝ).differentiableAt,
      ContinuousLinearMap.fderiv] at e
    exact DFunLike.congr_fun e v
  obtain ⟨G,eq,hg,cd⟩ := ambient_smooth hz.1 (f := F) reg
  have im : MapsTo G Z X := fun _ hx => (eq hx) ▸ into hx
  refine ⟨G,eq,contDiff_infty.mp cd,hg,?_⟩
  intro U g h u hu
  exact tangent hg im (cd.differentiable (by simp)) (Nat.le_succ s) h hu

end GeometricExtension

end Extensions

/-- An element seen only through individual separating covectors is an
actual finite sum modulo D. The generators need only be closed under scaling. -/
theorem finite_sum {V : Type} [AddCommGroup V] [Module ℚ V]
    (D : Submodule ℚ V) (G : Set V) (scale : ∀ q : ℚ, ∀ x ∈ G, q • x ∈ G)
    (c : V)
    (detect : ∀ L : V →ₗ[ℚ] ℚ, (∀ v ∈ D, L v = 0) → L c ≠ 0 → ∃ u ∈ G, L u ≠ 0) :
    ∃ (r : ℕ) (u : Fin r → V), (∀ i, u i ∈ G) ∧ c - ∑ i, u i ∈ D := by
  classical
  have hc : c ∈ D ⊔ Submodule.span ℚ G := by
    by_contra hn
    obtain ⟨L,ne,van⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨u,hu,nu⟩ := detect L (fun _ hv => van (Submodule.mem_sup_left hv)) ne
    exact nu (van (Submodule.mem_sup_right (Submodule.subset_span hu)))
  obtain ⟨b,hb,a,ha,rfl⟩ := Submodule.mem_sup.mp hc
  obtain ⟨p,sub,eq⟩ := Submodule.mem_span_set.mp ha
  let r := Fintype.card ↥p.support
  let e : Fin r ≃ ↥p.support := (Fintype.equivFin _).symm
  let u (i : Fin r) := p (e i).val • (e i).val
  refine ⟨r,u,fun i => scale _ _ (sub (e i).property),?_⟩
  have t : (∑ i, u i) = a := by
    rw [← eq]
    exact (e.sum_comp (fun i => p i.val • i.val)).trans
      (p.support.sum_attach (fun i => p i • i))
  rwa [t,add_sub_cancel_right]

section Sums
variable {V : Type} [AddCommGroup V] [Module ℚ V] {a b c : ℕ}

theorem read_sum {l : ℕ} {S : Set V} {D : Fin a → V →ₗ[ℚ] ℝ} {p : Fin l → V → ℝ}
    (h : ∀ i, ∃ x : Fin a → ℝ, ∀ v ∈ S, p i v = ∑ j, x j * D j v) :
    ∃ x : Fin a → ℝ, ∀ v ∈ S, (∑ i, p i v) = ∑ j, x j * D j v := by
  choose x hx using h
  refine ⟨fun i => ∑ t, x t i,?_⟩
  intro v hv
  simp only [fun i => hx i v hv,Finset.sum_mul]
  exact Finset.sum_comm

theorem append_gram (D : Fin a → V →ₗ[ℚ] ℝ) (E : Fin b → V →ₗ[ℚ] ℝ) (u v : V) :
    (∑ i, Fin.append D E i u * Fin.append D E i v) =
      (∑ i, D i u * D i v) + ∑ i, E i u * E i v := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem rational (S : Submodule ℚ V) (D : Fin a → V →ₗ[ℚ] ℝ)
    (E : Fin b → V →ₗ[ℚ] ℝ) (O : Fin c → V →ₗ[ℚ] ℝ)
    (rat : ∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, (q : ℝ) = ((∑ i, D i u * D i v) + (∑ i, E i u * E i v) - ∑ i, O i u * O i v)) :
    ∃ B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ, FiniteDimensional ℚ B.range ∧
      (∀ u v, B u v = B v u) ∧
      (∀ u ∈ S, ∀ v ∈ S, (B u v : ℝ) = ((∑ i, D i u * D i v) + (∑ i, E i u * E i v) - ∑ i, O i u * O i v)) ∧
      ∀ u ∈ S, (∀ i, D i u = 0) → (∀ i, E i u = 0) → (∀ j, O j u = 0) → B u = 0 := by
  obtain ⟨B,fd,sym,eq,rad⟩ := restrict_form S (Fin.append D E) O (by
    intro u hu v hv
    obtain ⟨q,hq⟩ := rat u hu v hv
    exact ⟨q,by rw [hq,← append_gram]⟩)
  refine ⟨B,fd,sym,?_,?_⟩
  · intro u hu v hv
    rw [← append_gram]
    exact eq u hu v hv
  · intro u hu zd ze zo
    apply rad u hu _ zo
    intro i
    cases i using Fin.addCases with
    | left i => simpa using zd i
    | right i => simpa using ze i

/-- The ordinary sum of the two readings has no fixed sign.
Changing the sign of the even off-diagonal part gives a negative
sum of squares, with equality detecting both vanishing conditions. -/
theorem both_signs {S : Set V} {D : Fin a → V →ₗ[ℚ] ℝ}
    {E : Fin b → V →ₗ[ℚ] ℝ} {O : Fin c → V →ₗ[ℚ] ℝ}
    (sep : ∀ (x : Fin a → ℝ) (y : Fin b → ℝ) (z : Fin c → ℝ),
       (∀ v ∈ S, (∑ i, x i * D i v) = (∑ i, y i * E i v) + ∑ i, z i * O i v) →
         (∀ i, y i = 0) ∧ ∀ i, z i = 0)
    (u : V) (hu : u ∈ S) {p q w : V → ℝ}
    (dp : ∃ x : Fin a → ℝ, ∀ v ∈ S, p v = ∑ i, x i * D i v)
    (eq : ∃ x : Fin b → ℝ, ∀ v ∈ S, q v = ∑ i, x i * E i v)
    (ow : ∃ x : Fin c → ℝ, ∀ v ∈ S, w v = ∑ i, x i * O i v)
    (rep : ∀ v ∈ S, ((∑ i, D i u * D i v) + (∑ i, E i u * E i v) - ∑ i, O i u * O i v) = p v + q v + w v) :
    w u - q u = -((∑ i, (E i u)^2) + ∑ i, (O i u)^2) ∧
    ((∀ i, E i u = 0) → (∀ i, O i u = 0) → ∀ v ∈ S, q v = 0 ∧ w v = 0) := by
  obtain ⟨x,hx⟩ := dp
  obtain ⟨y,hy⟩ := eq
  obtain ⟨z,hz⟩ := ow
  obtain ⟨hE,hO⟩ := sep (fun i => D i u - x i) (fun i => y i - E i u)
    (fun i => z i + O i u) (by
      intro v hv
      have h := rep v hv
      rw [hx v hv,hy v hv,hz v hv] at h
      simp only [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib] at h ⊢
      linarith only [h])
  have valE : q u = ∑ i, (E i u)^2 := by
    rw [hy u hu]
    exact Finset.sum_congr rfl fun i _ => by rw [sub_eq_zero.mp (hE i),pow_two]
  have valO : w u = -(∑ i, (O i u)^2) := by
    rw [hz u hu,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [eq_neg_of_add_eq_zero_left (hO i),neg_mul,pow_two]
  refine ⟨by rw [valE,valO]; ring,?_⟩
  intro ze zo v hv
  have ey (i) : y i = 0 := (sub_eq_zero.mp (hE i)).trans (ze i)
  have oz (i) : z i = 0 := by simpa only [zo,add_zero] using hO i
  rw [hy v hv,hz v hv]
  simp [ey,oz]

theorem sign_zero {S : Submodule ℚ V} {D : Fin a → V →ₗ[ℚ] ℝ}
    {E : Fin b → V →ₗ[ℚ] ℝ} {O : Fin c → V →ₗ[ℚ] ℝ}
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ}
    (form : ∀ u ∈ S, ∀ v ∈ S, (B u v : ℝ) = ((∑ i, D i u * D i v) + (∑ i, E i u * E i v) - ∑ i, O i u * O i v))
    (rad : ∀ u ∈ S, (∀ i, D i u = 0) → (∀ i, E i u = 0) → (∀ i, O i u = 0) → B u = 0)
    (u : V) (hu : u ∈ S) {t : ℝ} (ht : t = -((∑ i, (E i u)^2) + ∑ i, (O i u)^2)) :
    t ≤ 0 ∧ (t = 0 → ((∀ i, E i u = 0) ∧ ∀ i, O i u = 0) ∧
      0 ≤ B u u ∧ (B u u = 0 → B u = 0)) := by
  have e : 0 ≤ ∑ i, (E i u)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have o : 0 ≤ ∑ i, (O i u)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith only [e,o,ht],fun z => ?_⟩
  have ze := squares_zero (fun i => E i u) (by linarith only [e,o,ht,z])
  have zo := squares_zero (fun i => O i u) (by linarith only [e,o,ht,z])
  have hB : (B u u : ℝ) = ∑ i, (D i u)^2 := by
    simp only [form u hu u hu,ze,zo,mul_zero,Finset.sum_const_zero,sub_zero,add_zero,pow_two]
  refine ⟨⟨ze,zo⟩,?_,?_⟩
  · have p : 0 ≤ (B u u : ℝ) := hB.symm ▸
      (show 0 ≤ ∑ i, (D i u)^2 from Finset.sum_nonneg fun i _ => sq_nonneg _)
    exact_mod_cast p
  · intro null
    apply rad u hu _ ze zo
    apply squares_zero (fun i => D i u)
    rw [← hB,null,Rat.cast_zero]

end Sums

theorem read_pair {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V}
    {a : ℕ} {M : Fin a → V →ₗ[ℚ] ℝ} {p : V → ℂ}
    (h : (∃ x : Fin a → ℝ, ∀ v ∈ S, (p v).re = ∑ i, x i * M i v) ∧
         (∃ y : Fin a → ℝ, ∀ v ∈ S, (p v).im = ∑ i, y i * M i v))
    (u : V) (hu : u ∈ S) (z : ∀ i, M i u = 0) : p u = 0 := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
  apply Complex.ext
  · simp [hx u hu,z]
  · simp [hy u hu,z]

section Signs
variable {n k d : ℕ}
theorem source_sign (polar : H3) {X : Set (HSpace n)} (hk : 1 ≤ k)
    (kd : k ≤ d) (hX : SmoothProj n d X)
    (S : Submodule ℚ (Chain (2*k) (HSpace n))) (mem : ∀ u, u ∈ S ↔ ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u) :
    let T (a b : ℕ) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      (∀ r : ℕ, ContDiff ℝ r ω) ∧
        ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let f := fun t => projPt (g t)
            let D := fderiv ℝ f u
            (∀ v : Fin (2*k+1) → HChartSpace d,
              extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
            ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
              ω (f u) (fun j => D (z • v j)) =
                (z^a * (star z)^b) * ω (f u) (fun j => D (v j))
    let block (even : Bool) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      ∃ a b, a+b = 2*k ∧ a ≠ b ∧ (even = true ↔ a%2 = k%2) ∧ T a b ω
    ∃ B : Chain (2*k) (HSpace n) →ₗ[ℚ] Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
      FiniteDimensional ℚ B.range ∧ (∀ u v, B u v = B v u) ∧
      ∀ u ∈ S, ∀ η, T k k η →
      ∀ (l h : ℕ) (α : Fin l → AmbientForm (HSpace n) (2*k))
        (β : Fin h → AmbientForm (HSpace n) (2*k)),
        (∀ i, block true (α i)) → (∀ i, block false (β i)) →
        (∀ v ∈ S, (B u v : ℝ) = (period η v).re +
          (∑ i, (period (α i) v).re) + (∑ i, (period (β i) v).re)) →
        let t := (∑ i, (period (β i) u).re) - (∑ i, (period (α i) u).re)
        t ≤ 0 ∧ (t = 0 →
          (∀ θ, OffDiagonalTest X d k θ → period θ u = 0) ∧
          0 ≤ B u u ∧ (B u u = 0 → B u = 0) ∧
          (∀ v ∈ S, (B u v : ℝ) = (period η v).re) ∧
          (B u u = 0 → ∀ θ, T k k θ → (period θ u).re = 0) ∧
          ∀ v ∈ S, (∑ i, (period (β i) v).re) - (∑ i, (period (α i) v).re) = 0) := by
  obtain ⟨a,b,c,D,E,O,rat,sep,diag,ev,od⟩ := polar n d k X hk kd hX
  obtain ⟨B,fd,sym,form,rad⟩ := rational S D E O (fun u hu v hv =>
    rat _ ((mem u).mp hu) _ ((mem v).mp hv))
  refine ⟨B,fd,sym,?_⟩
  intro u hu η hη l h α β hα hβ rep
  have even := read_sum (D := E) (p := fun i v => (period (α i) v).re) fun i => (ev (α i) (hα i)).1
  have odd := read_sum (D := O) (p := fun i v => (period (β i) v).re) fun i => (od (β i) (hβ i)).1
  have signs := both_signs (D := D) (E := E) (O := O)
    (p := fun v => (period η v).re)
    (q := fun v => ∑ i, (period (α i) v).re)
    (w := fun v => ∑ i, (period (β i) v).re)
    sep u ((mem u).mp hu) (diag η hη) even odd (fun v hv =>
    (form u hu _ ((mem v).mpr hv)).symm.trans (rep v ((mem v).mpr hv)))
  obtain ⟨bound,van⟩ := sign_zero (D := D) (E := E) (O := O) form rad u hu signs.1
  refine ⟨bound,fun z => ?_⟩
  obtain ⟨⟨ze,zo⟩,pos⟩ := van z
  refine ⟨?_,pos.1,pos.2,?_,?_,?_⟩
  case refine_2 =>
    intro v hv
    obtain ⟨z₁,z₂⟩ := signs.2 ze zo v ((mem v).mp hv)
    rw [rep v hv,z₁,z₂,add_zero,add_zero]
  case refine_3 =>
    intro null θ ht
    obtain ⟨x,hx⟩ := diag θ ht
    have zd : ∀ i, D i u = 0 := by
      apply squares_zero (fun i => D i u)
      have e := form u hu u hu
      simp only [null,Rat.cast_zero,ze,zo,mul_zero,Finset.sum_const_zero,add_zero,sub_zero] at e
      simpa only [pow_two] using e.symm
    exact (hx u ((mem u).mp hu)).trans (by simp [zd])
  case refine_4 =>
    intro v hv
    obtain ⟨z₁,z₂⟩ := signs.2 ze zo v ((mem v).mp hv)
    rw [z₁,z₂,sub_zero]
  rintro θ ⟨diff,a',b',ab,ne,test⟩
  by_cases parity : a'%2 = k%2
  · exact read_pair (p := period θ) (M := E)
      (ev θ ⟨a',b',ab,ne,by simp [parity],diff,test⟩) u ((mem u).mp hu) ze
  · exact read_pair (p := period θ) (M := O)
      (od θ ⟨a',b',ab,ne,by simp [parity],diff,test⟩) u ((mem u).mp hu) zo

end Signs

section NormalImages
variable {m n k s : ℕ}

/-- On a cycle in the source, a regular map and the chosen ambient
extension give exactly the same chain. -/
theorem push_agree {Z : Set (HSpace m)} {F G : C(HSpace m,HSpace n)}
    (eq : EqOn F G Z) {v : Chain (2*k) (HSpace m)} (iv : ChainIn Z v) :
    Finsupp.mapDomain (fun t : Simplex (2*k) (HSpace m) => F.comp t) v =
    Finsupp.mapDomain (fun t : Simplex (2*k) (HSpace m) => G.comp t) v := by
  apply Finsupp.mapDomain_congr
  intro t ht
  exact ContinuousMap.ext (fun a => eq (iv t (Finsupp.mem_support_iff.mp ht) a))

/-- The equality case controls every signed evaluation on the source.
In particular, if M vanishes on this whole image we may take u = 0
to conclude that P also vanishes on the image. -/
theorem image_test (polar : H3) {X : Set (HSpace n)} {Z : Set (HSpace m)}
    (hk : 1 ≤ k) (ks : k ≤ s) (hx : SmoothProj n (s+1) X)
    (hz : SmoothProj m s Z) (F : C(HSpace m,HSpace n)) (into : MapsTo F Z X)
    (reg : ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w))
    (S : Submodule ℚ (Chain (2*k) (HSpace m)))
    (mem : ∀ u, u ∈ S ↔ ChainIn Z u ∧ IsSmoothChain u ∧ IsCycle u) :
    let T (a b : ℕ) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      (∀ r : ℕ, ContDiff ℝ r ω) ∧
        ∀ (U : Set (HChartSpace (s+1))) (g : HChartSpace (s+1) → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let f := fun t => projPt (g t)
            let D := fderiv ℝ f u
            (∀ v : Fin (2*k+1) → HChartSpace (s+1),
              extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
            ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (s+1),
              ω (f u) (fun j => D (z • v j)) =
                (z^a * (star z)^b) * ω (f u) (fun j => D (v j))
    let block (even : Bool) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      ∃ a b, a+b = 2*k ∧ a ≠ b ∧ (even = true ↔ a%2 = k%2) ∧ T a b ω
    let f := Finsupp.lmapDomain ℚ ℚ (fun t : Simplex (2*k) (HSpace m) => F.comp t)
    ∃ B : Chain (2*k) (HSpace m) →ₗ[ℚ] Chain (2*k) (HSpace m) →ₗ[ℚ] ℚ,
      FiniteDimensional ℚ B.range ∧ (∀ u v, B u v = B v u) ∧
      ∀ (M : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ) (P : Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ)
        (η : AmbientForm (HSpace n) (2*k)) (l h : ℕ)
        (α : Fin l → AmbientForm (HSpace n) (2*k)) (β : Fin h → AmbientForm (HSpace n) (2*k)),
      T k k η → (∀ i, block true (α i)) → (∀ i, block false (β i)) →
      (∀ v, ChainIn X v → IsSmoothChain v → IsCycle v →
        (M v : ℝ) = (period η v).re + (∑ i, (period (α i) v).re) +
          (∑ i, (period (β i) v).re) ∧
        P v = (∑ i, (period (β i) v).re) - (∑ i, (period (α i) v).re)) →
      ∀ u ∈ S, (∀ v ∈ S, M (f v) = B u v) →
        P (f u) ≤ 0 ∧ (P (f u) = 0 →
          (∀ ω, OffDiagonalTest Z s k ω → period ω u = 0) ∧
          0 ≤ B u u ∧ (B u u = 0 → B u = 0) ∧ ∀ v ∈ S, P (f v) = 0) := by
  intro T block f
  obtain ⟨G,agree,cd,_,tangent⟩ :=
    GeometricExtension.regular_extension m n s Z X F hz hx into reg
  obtain ⟨B,fd,sym,sign⟩ := source_sign polar hk ks hz S mem
  refine ⟨B,fd,sym,?_⟩
  intro M P η l h α β hη hα hβ dec u hu normal
  let pull (θ : AmbientForm (HSpace n) (2*k)) : AmbientForm (HSpace m) (2*k) :=
    fun a => (θ (G a)).compContinuousLinearMap (fderiv ℝ G a)
  have decomposition (v) (hv : v ∈ S) :
      (M (f v) : ℝ) = (period (pull η) v).re +
        (∑ j, (period (pull (α j)) v).re) + (∑ j, (period (pull (β j)) v).re) ∧
      P (f v) = (∑ j, (period (pull (β j)) v).re) - (∑ j, (period (pull (α j)) v).re) := by
    obtain ⟨iv,sv,zv⟩ := (mem _).mp hv
    have e : f v = Finsupp.mapDomain (fun t : Simplex (2*k) (HSpace m) => G.comp t) v :=
      push_agree agree iv
    have q := dec (f v) (chainIn_mono into.image_subset (push_in F iv))
      (by rw [e]; exact smooth_push _ cd sv) (push_cycle _ zv)
    have per (θ : AmbientForm (HSpace n) (2*k)) :
        period θ (f v) = period (pull θ) v := by rw [e]; exact chain_pull _ cd θ v sv
    simpa only [per] using q
  have answer := sign u hu (pull η)
    (character_pull (a := k) (b := k) _ cd tangent η hη) l h
    (fun j => pull (α j)) (fun j => pull (β j))
    (fun j => by
      obtain ⟨a,b,e,ne,par,t⟩ := hα j
      exact ⟨a,b,e,ne,par,character_pull (a := a) (b := b) _ cd tangent (α j) t⟩)
    (fun j => by
      obtain ⟨a,b,e,ne,par,t⟩ := hβ j
      exact ⟨a,b,e,ne,par,character_pull (a := a) (b := b) _ cd tangent (β j) t⟩)
    (fun v hv => by rw [← normal v hv,(decomposition v hv).1])
  rw [(decomposition u hu).2]
  refine ⟨answer.1,fun zero => ?_⟩
  obtain ⟨pu,pos,rad,_,_,all⟩ := answer.2 zero
  exact ⟨pu,pos,rad,fun v hv => (decomposition v hv).2.trans (all v hv)⟩

end NormalImages

section Descent
variable {n s k : ℕ}

set_option maxHeartbeats 3600000 in
/-- The subspace W contains boundaries and every regular image of
ordinary smooth cycles in dimension s. An annihilator of W detecting
c gives an orthogonal residual u. For a covector normal at u the
signed test vanishes on W by image_test at zero. Applying the
equality case of source_sign in the ambient space at u makes this
covector diagonal and u Hodge. Positive norm is excluded by H1.
Zero norm kills even the original annihilator at u. Thus a finite
ordinary lift exists, without any uniform bound on the ambient
dimensions of the various sources. -/
theorem ordinary (detect : H1) (split : H2) (polar : H3) {X : Set (HSpace n)}
    (hk : 1 ≤ k) (ks : k ≤ s) (hX : SmoothProj n (s+1) X)
    (c : Chain (2*k) (HSpace n)) (ic : ChainIn X c) (sc : IsSmoothChain c) (zc : IsCycle c)
    (pc : ∀ ω, OffDiagonalTest X (s+1) k ω → period ω c = 0)
    (D : Submodule ℚ (Chain (2*k) (HSpace n)))
    (db : ∀ v, v ∈ D ↔ ∃ b, ChainIn X b ∧ boundary (2*k) b = v) :
    let good (m : ℕ) (Z : Set (HSpace m)) (F : C(HSpace m,HSpace n)) :=
      SmoothProj m s Z ∧ MapsTo F Z X ∧
      ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)
    ∃ (r : ℕ) (m : Fin r → ℕ) (Z : ∀ i, Set (HSpace (m i)))
      (F : ∀ i, C(HSpace (m i),HSpace n)) (x : ∀ i, Chain (2*k) (HSpace (m i))),
      (∀ i, good (m i) (Z i) (F i)) ∧
      (∀ i, ChainIn (Z i) (x i) ∧ IsSmoothChain (x i) ∧ IsCycle (x i)) ∧
      c - ∑ i, Finsupp.mapDomain (fun t : Simplex (2*k) (HSpace (m i)) => (F i).comp t) (x i)
        ∈ D := by
  intro good
  let G : Set (Chain (2*k) (HSpace n)) := {v |
    ∃ (m : ℕ) (Z : Set (HSpace m)) (F : C(HSpace m,HSpace n)) (x : Chain (2*k) (HSpace m)),
      good m Z F ∧ (ChainIn Z x ∧ IsSmoothChain x ∧ IsCycle x) ∧
        v = Finsupp.mapDomain (fun t : Simplex (2*k) (HSpace m) => F.comp t) x}
  have scale : ∀ q : ℚ, ∀ x ∈ G, q • x ∈ G := by
    rintro q _ ⟨m,Z,F,x,ok,hx,rfl⟩
    obtain ⟨S,mem⟩ := smooth_space m (2*k) Z
    exact ⟨m,Z,F,q • x,ok,(mem _).mp (S.smul_mem q ((mem x).mpr hx)),
      (Finsupp.mapDomain_smul q x).symm⟩
  obtain ⟨S,mem⟩ := smooth_space n (2*k) X
  have inside : ∀ v ∈ G, v ∈ S := by
    rintro _ ⟨m,Z,F,x,⟨hz,into,reg⟩,⟨ix,sx,zx⟩,rfl⟩
    obtain ⟨F',agree,cd,_,_⟩ :=
      GeometricExtension.regular_extension m n s Z X F hz hX into reg
    apply (mem _).mpr
    refine ⟨chainIn_mono into.image_subset (push_in F ix),?_,push_cycle _ zx⟩
    rw [push_agree agree ix]
    exact smooth_push _ cd sx
  have embedded (Y : Set (HSpace n)) (sub : Y ⊆ X) (hy : SmoothProj n s Y)
      (v : Chain (2*k) (HSpace n)) (iv : ChainIn Y v) (sv : IsSmoothChain v)
      (zv : IsCycle v) : v ∈ G := by
    let I := ContinuousMap.id (HSpace n)
    refine ⟨n,Y,I,v,⟨hy,fun _ h => sub h,?_⟩,⟨iv,sv,zv⟩,?_⟩
    · intro z nz _
      refine ⟨1,MvPolynomial.X,MvPolynomial.isHomogeneous_X ℂ,?_,?_⟩
      · simpa only [MvPolynomial.eval_X] using nz
      · intro w _ _ _
        simp only [MvPolynomial.eval_X]
        rfl
    · exact Finsupp.mapDomain_id.symm
  let W := D ⊔ Submodule.span ℚ G
  have gW : ∀ v ∈ G, v ∈ W := fun _ hv =>
    Submodule.mem_sup_right (Submodule.subset_span hv)
  have detect_image (L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ)
      (van : ∀ v ∈ D, L v = 0) (ne : L c ≠ 0) : ∃ v ∈ G, L v ≠ 0 := by
    by_contra! no
    have lw : W ≤ LinearMap.ker L :=
      sup_le (fun v hv => van v hv) (Submodule.span_le.mpr fun v hv => no v hv)
    obtain ⟨B,fd,sym,sign⟩ := source_sign polar hk (Nat.le_succ_of_le ks) hX S mem
    suffices residual : ∃ u ∈ S, c - u ∈ W ∧ L u = 0 by
      obtain ⟨u,_,sub,nul⟩ := residual
      have e : L (c-u) = 0 := lw sub
      rw [map_sub,nul,sub_zero] at e
      exact ne e
    apply orthogonal_lift S W LinearMap.id B fd sym (fun u => L u = 0) c _
      c ((mem _).mpr ⟨ic,sc,zc⟩) (by simp)
    intro u hu fiber M zero normal
    change u ∈ W ∨ c-u ∈ W at fiber
    change ∀ v ∈ S, M v = B u v at normal
    obtain ⟨iu,su,zu⟩ := (mem u).mp hu
    obtain ⟨P,η,l,h,α,β,P0,hη,hα,hβ,dec⟩ := split n (s+1) k X hk (Nat.lt_succ_of_le ks) hX M
      (fun b hb => zero _ (Submodule.mem_sup_left ((db _).mpr ⟨b,hb,rfl⟩)))
    have pw : W ≤ LinearMap.ker P := by
      apply sup_le
      · intro v hv
        obtain ⟨b,hb,rfl⟩ := (db _).mp hv
        exact P0 _ hb
      apply Submodule.span_le.mpr
      rintro _ ⟨m,Z,F,x,ok,hx,rfl⟩
      obtain ⟨T,mt⟩ := smooth_space m (2*k) Z
      obtain ⟨Q,_,_,test⟩ := image_test polar hk ks hX ok.1 F ok.2.1 ok.2.2 T mt
      have res := test M P η l h α β hη hα hβ dec 0 T.zero_mem (by
        intro v hv
        rw [map_zero,LinearMap.zero_apply]
        exact zero _ (gW _ ⟨m,Z,F,v,ok,(mt v).mp hv,rfl⟩))
      obtain ⟨_,_,_,ann⟩ := res.2 (by rw [map_zero,map_zero])
      exact ann x ((mt x).mpr hx)
    have pu : P u = 0 := by
      rcases fiber with f|f
      · exact pw f
      have p0 : P c = 0 := by
        rw [(dec c ic sc zc).2]
        have odd (i) : (period (β i) c).re = 0 := by
          obtain ⟨a,b,e,n',_,t⟩ := hβ i
          rw [pc _ ⟨t.1,a,b,e,n',t.2⟩,Complex.zero_re]
        have even (i) : (period (α i) c).re = 0 := by
          obtain ⟨a,b,e,n',_,t⟩ := hα i
          rw [pc _ ⟨t.1,a,b,e,n',t.2⟩,Complex.zero_re]
        rw [Finset.sum_eq_zero (fun i _ => odd i),Finset.sum_eq_zero (fun i _ => even i),sub_zero]
      have z : P (c-u) = 0 := pw f
      rwa [map_sub,p0,zero_sub,neg_eq_zero] at z
    have result := sign u hu η hη l h α β hα hβ (by
      intro v hv
      obtain ⟨iv,sv,zv⟩ := (mem _).mp hv
      rw [← normal _ hv,(dec v iv sv zv).1])
    obtain ⟨hod,pos,rad,pure,diag_zero,_⟩ := result.2 ((dec u iu su zu).2.symm.trans pu)
    have invisible (v) (hv : v ∈ G) : (period η v).re = 0 := by
      rw [← pure v (inside v hv),← normal _ (inside v hv),zero _ (gW _ hv),Rat.cast_zero]
    have null : B u u = 0 := by
      by_contra bn
      have positive : 0 < (period η u).re := by
        rw [← pure u hu]
        exact_mod_cast (lt_of_le_of_ne pos (Ne.symm bn))
      obtain ⟨m,Z,F,hz,into,reg,x,ix,sx,zx,nz⟩ :=
        detect n s k X hk ks hX u iu su zu hod η hη
          (fun v iv sv zv => ⟨B u v,pure v ((mem v).mpr ⟨iv,sv,zv⟩)⟩) positive
          (fun Y sub hy v iv sv zv => invisible _ (embedded Y sub hy v iv sv zv))
      exact nz (invisible _ ⟨m,Z,F,x,⟨hz,into,reg⟩,⟨ix,sx,zx⟩,rfl⟩)
    refine ⟨?_,rad⟩
    obtain ⟨_,θ,l',h',α',β',_,hθ,a',b',dec'⟩ :=
      split n (s+1) k X hk (Nat.lt_succ_of_le ks) hX L
        (fun b hb => van _ ((db _).mpr ⟨b,hb,rfl⟩))
    have odd (i) : (period (β' i) u).re = 0 := by
      obtain ⟨a,b,e,n',_,t⟩ := b' i
      rw [hod _ ⟨t.1,a,b,e,n',t.2⟩,Complex.zero_re]
    have even (i) : (period (α' i) u).re = 0 := by
      obtain ⟨a,b,e,n',_,t⟩ := a' i
      rw [hod _ ⟨t.1,a,b,e,n',t.2⟩,Complex.zero_re]
    apply Rat.cast_injective (α := ℝ)
    rw [(dec' u iu su zu).1,diag_zero null θ hθ,Finset.sum_eq_zero (fun i _ => even i),
      Finset.sum_eq_zero (fun i _ => odd i),zero_add,zero_add,Rat.cast_zero]
  obtain ⟨r,v,hv,hc⟩ := finite_sum D G scale c detect_image
  unfold G at hv
  simp only [Set.mem_ofPred_eq] at hv
  choose m Z F x ok hx eq using hv
  refine ⟨r,m,Z,F,x,ok,hx,?_⟩
  simpa only [eq] using hc

set_option maxHeartbeats 2600000 in
/-- By simultaneous correction, vanishing on small supports propagates
to every smooth Hodge input, in all dimensions. -/
theorem descend (detect : H1) (split : H2) (polar : H3)
    (hk : 1 ≤ k) {d : ℕ} (kd : k ≤ d) :
    ∀ (n : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
    (∀ Y ⊆ X, SmallSupport n k Y → ∀ a, ChainIn Y a → IsCycle a → L a = 0) →
    ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) → L c = 0 := by
  induction kd with
  | refl =>
    intro n X hx L _ van c ic _ zc _
    exact van X (Subset.refl _) (smoothProj_smallSupport hx) c ic zc
  | @step s ks ih =>
    intro n X hx L closed van c ic sc zc pc
    obtain ⟨D,db⟩ := boundary_space n (2*k) X
    obtain ⟨r,m,Z,F,x,ok,good,hc⟩ := ordinary detect split polar hk ks hx c ic sc zc pc D db
    have into (i) : MapsTo (F i) (Z i) X := (ok i).2.1
    let f (i : Fin r) : Chain (2*k) (HSpace (m i)) →ₗ[ℚ] Chain (2*k) (HSpace n) :=
      Finsupp.lmapDomain ℚ ℚ (fun t : Simplex (2*k) (HSpace (m i)) => (F i).comp t)
    have initial : c - ∑ i, f i (x i) ∈ D := hc
    choose S mem using fun i => smooth_space (m i) (2*k) (Z i)
    choose B fd sym sign using fun i =>
      image_test polar hk ks hx (ok i).1 (F i) (into i) (ok i).2.2 (S i) (mem i)
    let H (i : Fin r) (u : Chain (2*k) (HSpace (m i))) :=
      ∀ ω, OffDiagonalTest (Z i) s k ω → period ω u = 0
    suffices lifted : ∃ u : (∀ i, Chain (2*k) (HSpace (m i))),
        (∀ i, u i ∈ S i ∧ H i (u i)) ∧ c - ∑ i, f i (u i) ∈ D by
      obtain ⟨u,hu,bound⟩ := lifted
      obtain ⟨b,ib,eb⟩ := (db _).mp bound
      have e := closed b ib
      rw [eb,map_sub,map_sum,sub_eq_zero] at e
      rw [e]
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨iu,su,zu⟩ := (mem i _).mp (hu i).1
      refine ih (m i) (Z i) (ok i).1 (L.comp (f i)) ?_ ?_ (u i) iu su zu (hu i).2
      · intro b hb
        have z := closed _ (chainIn_mono (into i).image_subset (push_in (F i) hb))
        rw [push_boundary] at z
        exact z
      · intro A sub sm a ia za
        have small : SmallSupport n k (F i '' A) := by
          apply ProjectiveImages.mapped_bound sm
          intro y ny hy
          obtain ⟨e,P,hp,ne,ok'⟩ := (ok i).2.2 y ny (sub hy)
          exact ⟨e,P,hp,ne,fun w nw hw => ok' w nw (sub hw)⟩
        exact van (F i '' A) ((image_mono sub).trans (into i).image_subset)
          small _ (push_in (F i) ia) (push_cycle (F i) za)
    apply simultaneous S D f B fd sym H c _ x (fun i => (mem i _).mpr (good i)) initial
    intro M M0
    obtain ⟨P,η,l,h,α,β,P0,hη,hα,hβ,dec⟩ := split n (s+1) k X hk (Nat.lt_succ_of_le ks) hx M
      (fun t ht => M0 _ ((db _).mpr ⟨t,ht,rfl⟩))
    refine ⟨P,?_,?_,?_⟩
    · rw [(dec c ic sc zc).2]
      have odd (i) : (period (β i) c).re = 0 := by
        obtain ⟨a,b,e,ne,_,t⟩ := hβ i
        rw [pc _ ⟨t.1,a,b,e,ne,t.2⟩,Complex.zero_re]
      have even (i) : (period (α i) c).re = 0 := by
        obtain ⟨a,b,e,ne,_,t⟩ := hα i
        rw [pc _ ⟨t.1,a,b,e,ne,t.2⟩,Complex.zero_re]
      rw [Finset.sum_eq_zero (fun i _ => odd i),Finset.sum_eq_zero (fun i _ => even i),sub_zero]
    · intro v hv
      obtain ⟨t,ht,rfl⟩ := (db _).mp hv
      exact P0 t ht
    intro i u hu normal
    have res := sign i M P η l h α β hη hα hβ dec u hu normal
    refine ⟨res.1,fun zero => ?_⟩
    obtain ⟨hod,pos,rad,_⟩ := res.2 zero
    exact ⟨hod,pos,rad⟩

end Descent

section Readings

/-- Finitely many tests suffice. This uses the real span of the maps
on a finite real coordinate space. The original vector space of cycles
need have no finite rank assumption. -/
theorem detect_finite {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ι : Type} (p : ι → V →ₗ[ℝ] ℂ) :
    ∃ (r : ℕ) (u : Fin r → ι), ∀ v, (∀ j, p (u j) v = 0) → ∀ i, p i v = 0 := by
  obtain ⟨b,hb,span,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range p)
  choose u hu using hb
  refine ⟨_,u,?_⟩
  intro v vanish i
  have incl : Submodule.span ℝ (Set.range b) ≤ LinearMap.ker (LinearMap.applyₗ v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change b j v = 0
    rw [← hu]
    exact vanish j
  rw [span] at incl
  exact incl (Submodule.subset_span (Set.mem_range_self i))

theorem package_pair {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V}
    {a : ℕ} (M : Fin a → V →ₗ[ℚ] ℝ) (p : V → ℂ)
    (h : (∃ x : Fin a → ℝ, ∀ v ∈ S, (p v).re = ∑ i, x i * M i v) ∧
         (∃ y : Fin a → ℝ, ∀ v ∈ S, (p v).im = ∑ i, y i * M i v)) :
    ∃ R : (Fin a → ℝ) →ₗ[ℝ] ℂ, ∀ v ∈ S, R (fun i => M i v) = p v := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
  let row (z : Fin a → ℝ) : (Fin a → ℝ) →ₗ[ℝ] ℝ := ∑ i, z i • LinearMap.proj i
  refine ⟨Complex.equivRealProdLm.symm.toLinearMap.comp ((row x).prod (row y)),?_⟩
  intro v hv
  apply Complex.equivRealProdLm.symm_apply_eq.mpr
  change (row x (fun i => M i v),row y (fun i => M i v)) = ((p v).re,(p v).im)
  simp only [row,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,hx v hv,hy v hv]

/-- The list works simultaneously on every smooth cycle. -/
theorem finite_tests (polar : H3) {n d k : ℕ} {X : Set (HSpace n)} (hk : 1 ≤ k)
    (kd : k ≤ d) (hX : SmoothProj n d X) :
    ∃ (r : ℕ) (ω : Fin r → AmbientForm (HSpace n) (2*k)),
      (∀ i, OffDiagonalTest X d k (ω i)) ∧
      ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v →
        (∀ i, period (ω i) v = 0) → ∀ θ, OffDiagonalTest X d k θ → period θ v = 0 := by
  obtain ⟨a,b,c,D,E,O,_,_,_,ev,od⟩ := polar n d k X hk kd hX
  let I := {ω : AmbientForm (HSpace n) (2*k) // OffDiagonalTest X d k ω}
  let W := (Fin b → ℝ) × (Fin c → ℝ)
  let Q (v : Chain (2*k) (HSpace n)) : W := (fun i => E i v,fun i => O i v)
  have rep (i : I) : ∃ R : W →ₗ[ℝ] ℂ,
      ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → R (Q v) = period i.val v := by
    obtain ⟨diff,a',b',ab,ne,test⟩ := i.property
    by_cases parity : a'%2 = k%2
    · obtain ⟨R,hr⟩ := package_pair E (period i.val)
        (ev i.val ⟨a',b',ab,ne,by simp [parity],diff,test⟩)
      exact ⟨R.comp (LinearMap.fst _ _ _),fun _ iv sv zv => hr _ ⟨iv,sv,zv⟩⟩
    · obtain ⟨R,hr⟩ := package_pair O (period i.val)
        (od i.val ⟨a',b',ab,ne,by simp [parity],diff,test⟩)
      exact ⟨R.comp (LinearMap.snd _ _ _),fun _ iv sv zv => hr _ ⟨iv,sv,zv⟩⟩
  choose R hR using rep
  obtain ⟨r,u,test⟩ := detect_finite R
  refine ⟨r,fun j => (u j).val,fun j => (u j).property,?_⟩
  intro v iv sv zv vanish θ hθ
  exact (hR ⟨θ,hθ⟩ v iv sv zv).symm.trans
    (test (Q v) (fun j => (hR _ _ iv sv zv).trans (vanish j)) ⟨θ,hθ⟩)

variable {V W T : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup T] [Module ℚ T]

/-- A section of the range splits a linear map over the rationals. -/
lemma factor_on_image (A : V →ₗ[ℚ] W) (B : V →ₗ[ℚ] T)
    (kill : ∀ x, A x = 0 → B x = 0) :
    ∃ f : W →ₗ[ℚ] T, ∀ x, f (A x) = B x := by
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨f,hf⟩ := (B.comp s).exists_extend
  refine ⟨f,fun x => ?_⟩
  have e : A (s (A.rangeRestrict x)) = A x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (A.rangeRestrict x))
  change (f.comp A.range.subtype) (A.rangeRestrict x) = _
  rw [hf,LinearMap.comp_apply]
  exact sub_eq_zero.mp (by rw [← map_sub]; exact kill _ (by rw [map_sub,e,sub_self]))

lemma period_linear {n m : ℕ} (ω : AmbientForm (HSpace n) m) (a : Chain m (HSpace n)) :
    Finsupp.linearCombination ℚ (simplexPeriod ω) a = period ω a := by
  rw [Finsupp.linearCombination_apply]
  simp only [period,Rat.smul_def]

/-- Extend the factor through the finite tuple over the rationals.
The scalar field for this last step is essential. -/
theorem read_periods (polar : H3) {n d k : ℕ} {X : Set (HSpace n)} (hk : 1 ≤ k)
    (kd : k ≤ d) (hX : SmoothProj n d X)
    (L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ)
    (kill : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v →
      (∀ θ, OffDiagonalTest X d k θ → period θ v = 0) → L v = 0) :
    ∃ (r : ℕ) (ω : Fin r → AmbientForm (HSpace n) (2*k)) (f : Fin r → (ℂ →ₗ[ℚ] ℚ)),
      (∀ j, OffDiagonalTest X d k (ω j)) ∧
      ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v →
        L v = ∑ j, f j (period (ω j) v) := by
  obtain ⟨S,mem⟩ := smooth_space n (2*k) X
  obtain ⟨r,ω,test,detect⟩ := finite_tests polar hk kd hX
  let A : S →ₗ[ℚ] (Fin r → ℂ) :=
    LinearMap.pi fun j => (Finsupp.linearCombination ℚ (simplexPeriod (ω j))).comp S.subtype
  have ev (v : S) (j) : A v j = period (ω j) v.val := period_linear _ _
  have vanish : ∀ v : S, A v = 0 → (L.comp S.subtype) v = 0 := by
    intro v zero
    obtain ⟨iv,sv,zv⟩ := (mem _).mp v.property
    exact kill _ iv sv zv (detect _ iv sv zv fun j => (ev v j).symm.trans (congrFun zero j))
  obtain ⟨R,hr⟩ := factor_on_image A (L.comp S.subtype) vanish
  refine ⟨r,ω,fun j => R.comp (LinearMap.single ℚ (fun _ : Fin r => ℂ) j),test,?_⟩
  intro v iv sv zv
  let u : S := ⟨v,(mem v).mpr ⟨iv,sv,zv⟩⟩
  have e (j) : A u j = period (ω j) v := ev u j
  change L v = ∑ j, R (Pi.single j (period (ω j) v))
  simp only [← e,← map_sum,Finset.univ_sum_single,hr]
  rfl

end Readings

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3.H2 := by
  intro detect split polar n d X hX k kd φ closed van
  by_cases hz : k = 0
  · subst k
    refine ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,?_⟩
    intro c ic _ _
    rw [Finset.sum_of_isEmpty]
    exact zero_reading hX.1 φ van c ic
  have hk := Nat.pos_of_ne_zero hz
  exact read_periods polar hk kd hX (Finsupp.linearCombination ℚ φ)
    (descend detect split polar hk kd n X hX _ (cocycle φ closed) van)

end OMA.R_wp_hodge_conjecture_R3_H2_R3
