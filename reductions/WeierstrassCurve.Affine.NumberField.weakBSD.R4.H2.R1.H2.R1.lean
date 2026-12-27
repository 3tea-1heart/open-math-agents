import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1

/-
Quadratic descent for odd central order.

For an involution u on a finitely generated abelian group A, write B and C
for its fixed and anti-invariant subgroups. Put N = 1 + u and D = 1 − u.
The two identities used below are

  [A : B+C] [B : NA] = 2 ^ rank(B) |B[2]|
  [A : B+C] [C : DA] = 2 ^ rank(C) |C[2]|.

This proves the needed parity comparison from a square condition on
the two norm indices. It avoids having to split A integrally or throw
away its two-primary torsion. We then descend the fixed subgroup and
compute the anti-invariant rank from the point in the second hypothesis.

The coordinate descent and Laurent expansion adapt my even-order
argument in PR 385631. Here the reflection limit is negative and the
relative L-function has a simple zero. All four inputs remain explicit.
-/

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine
open IsDedekindDomain NumberField
open scoped nonZeroDivisors

/-- Relative simple zero with prescribed local splitting. The order jump
expresses simple vanishing of the quadratic twist via Artin formalism.
The sign assumption uses only punctured values. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    Tendsto (fun z : ℂ => L (2 - z) / L z) (𝓝[≠] 1) (𝓝 (-1)) →
    ∀ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F),
      Algebra.IsQuadraticExtension K F ∧
      (∀ v : K →+* ℝ, ∃ w : F →+* ℝ, w.comp (algebraMap K F) = v) ∧
      (∀ p ∈ S, Nonempty (F →ₐ[K] p.adicCompletion K)) ∧
      ∃ M : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E⁄F) M ∧
        meromorphicOrderAt M 1 = meromorphicOrderAt L 1 + 1

/-- Relative rank one. The anti-invariant point has infinite order and
every anti-invariant point is a rational multiple of it modulo torsion.
This is a rank-one input for the twist, with no restriction on the base rank. -/
def H2 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Algebra.IsQuadraticExtension K F] [DecidableEq F]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (D : ℂ → ℂ),
    Meromorphic D → meromorphicOrderAt D 1 = 1 →
    (∀ z : ℂ, 3 / 2 < z.re →
      D z = (E⁄F).LSeries z / E.LSeries z) →
    ∀ σ : F ≃ₐ[K] F, σ ≠ 1 →
      let u := Point.map (W' := E) σ.toAlgHom
      ∃ P : (E⁄F).Point, u P = -P ∧ (∀ n : ℤ, n • P = 0 → n = 0) ∧
        ∀ Q : (E⁄F).Point, u Q = -Q → ∃ a b : ℤ, a ≠ 0 ∧ a • Q = b • P

/-- Arithmetic square-class condition. For quadratic extensions splitting
at all real places and a fixed finite set of primes, the product of the
orders of Tate cohomology in degrees zero and one is a square. One
expects to include bad primes and primes above two in the set. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      [Algebra.IsQuadraticExtension K F] [DecidableEq F],
      (∀ v : K →+* ℝ, ∃ w : F →+* ℝ, w.comp (algebraMap K F) = v) →
      (∀ p ∈ S, Nonempty (F →ₐ[K] p.adicCompletion K)) →
      ∀ σ : F ≃ₐ[K] F, σ ≠ 1 →
        let u := Point.map (W' := E) σ.toAlgHom
        let N := AddMonoidHom.id (E⁄F).Point + u
        let D := AddMonoidHom.id (E⁄F).Point - u
        IsSquare (N.range.relIndex D.ker * D.range.relIndex N.ker)

/-- Mordell-Weil finite generation over number fields. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.Finite ℤ E.Point


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.lean#L55-L148 (via LTS Wiki)
-- Adapted from @KimChi-1226. If m • a is torsion with m positive, a itself is torsion.
lemma index_range_nsmul_eq {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (m : ℕ) :
    (nsmulAddMonoidHom (α := A) m).range.index =
      (nsmulAddMonoidHom (α := A) m).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup *
        m ^ Module.finrank ℤ A := by
  set T := Submodule.torsion ℤ A
  have hr : Module.finrank ℤ (A ⧸ T) = Module.finrank ℤ A :=
    finrank_quotient_eq_of_le_torsion (le_refl T)
  have hsurj : Function.Surjective T.mkQ := T.mkQ_surjective
  set H := (nsmulAddMonoidHom (α := A) m).range
  set f : A →+ A ⧸ T := T.mkQ.toAddMonoidHom
  have hmap : H.map f = (nsmulAddMonoidHom (α := A ⧸ T) m).range := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨f z, (map_nsmul f m z).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hsurj y
      exact ⟨m • z, ⟨z, rfl⟩, map_nsmul f m z⟩
  have hfree : (H.map f).index = m ^ Module.finrank ℤ A := by
    rw [hmap, AddSubgroup.index_range_nsmul (A ⧸ T) m, hr]
  have hker : f.ker = T.toAddSubgroup := by
    ext x
    simp [f, AddMonoidHom.mem_ker]
  have hrange : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr hsurj
  have h1 : (H.map f).index = (H ⊔ f.ker).index := by
    rw [AddSubgroup.index_map, hrange, AddSubgroup.index_top, mul_one]
  have h2 : H.relIndex (H ⊔ f.ker) * (H ⊔ f.ker).index = H.index :=
    AddSubgroup.relIndex_mul_index le_sup_left
  have h3 : H.relIndex (H ⊔ f.ker) = H.relIndex f.ker := by
    rw [sup_comm]
    exact AddSubgroup.relIndex_sup_right (K := H) (H := f.ker)
  rw [← h2, h3, ← h1, hfree, hker]

lemma relIndex_torsion_eq_card_torsion {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    {m : ℕ} (hm : 0 < m) :
    (nsmulAddMonoidHom (α := A) m).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup =
      Nat.card {a : A // m • a = 0} := by
  set T := Submodule.torsion ℤ A
  have hfinT : Finite T := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  set ψ : T →+ T := nsmulAddMonoidHom m
  have hsub : (nsmulAddMonoidHom (α := A) m).range.addSubgroupOf T.toAddSubgroup = ψ.range := by
    ext t
    constructor
    · rintro ⟨a, ha⟩
      have hma : m • a = (t : A) := ha
      have haT : a ∈ T := by
        obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).mp t.property
        refine (Submodule.mem_torsion_iff _).mpr ⟨n * ⟨(m : ℤ),
          mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hm.ne')⟩, ?_⟩
        rw [mul_smul]
        change n • ((m : ℤ) • a) = 0
        rw [natCast_zsmul, hma]
        exact hn
      exact ⟨⟨a, haT⟩, Subtype.ext hma⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(u : A), rfl⟩
  have hrel : (nsmulAddMonoidHom (α := A) m).range.relIndex T.toAddSubgroup = ψ.range.index := by
    change ((nsmulAddMonoidHom (α := A) m).range.addSubgroupOf T.toAddSubgroup).index = ψ.range.index
    rw [hsub]
  rw [hrel]
  have h1 : ψ.range.index * Nat.card ψ.range = Nat.card T := AddSubgroup.index_mul_card ψ.range
  have h2 : ψ.ker.index * Nat.card ψ.ker = Nat.card T := AddSubgroup.index_mul_card ψ.ker
  have hiso : ψ.ker.index = Nat.card ψ.range := by
    change Nat.card (T ⧸ ψ.ker) = Nat.card ψ.range
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv
  have hpos : 0 < Nat.card ψ.range := by
    have : Finite ψ.range := Subtype.finite
    have : Nonempty ψ.range := ⟨⟨0, ψ.range.zero_mem⟩⟩
    exact Nat.card_pos
  have hind : ψ.range.index = Nat.card ψ.ker := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [h1, ← h2, hiso, mul_comm]
  rw [hind]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, by
        have hx : m • x.1 = 0 := x.2
        exact congrArg Subtype.val hx⟩
      invFun := fun y ↦ ⟨⟨y.1, by
        rw [Submodule.mem_torsion_iff]
        refine ⟨⟨(m : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hm.ne')⟩, ?_⟩
        change (m : ℤ) • y.1 = 0
        rw [natCast_zsmul]
        exact y.2⟩, Subtype.ext y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.lean#L149-L154 (via LTS Wiki)
lemma card_quotient_nsmul_eq {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    {m : ℕ} (hm : 0 < m) :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) m).range) =
      m ^ Module.finrank ℤ A * Nat.card {a : A // m • a = 0} := by
  change (nsmulAddMonoidHom (α := A) m).range.index = _
  rw [index_range_nsmul_eq m, relIndex_torsion_eq_card_torsion hm, mul_comm]

section Lattice
variable {A : Type} [AddCommGroup A] [Module.Finite ℤ A]

/-- Factor the index of the doubles in B through the image of u. -/
lemma index_identity (B : AddSubgroup A) (u : A →+ A)
    (hB : u.range ≤ B) (hd : ∀ x ∈ B, u x = 2 • x) :
    (B ⊔ u.ker).index * u.range.relIndex B =
      2 ^ Module.finrank ℤ B * Nat.card {x : B // (2 : ℕ) • x = 0} := by
  have : Module.Finite ℤ B := inferInstanceAs (Module.Finite ℤ (B.toIntSubmodule))
  have ha : (B.map u).relIndex u.range = (B ⊔ u.ker).index := by
    have h : (⊤ : AddSubgroup A).map u = u.range := by
      ext
      simp [AddSubgroup.mem_map, AddMonoidHom.mem_range]
    simpa [h] using AddSubgroup.relIndex_map_map u B ⊤
  rw [← ha, AddSubgroup.relIndex_mul_relIndex _ _ _ (B.map_le_range u) hB,
    ← card_quotient_nsmul_eq (A := B) (by decide : 0 < 2)]
  have hx : (B.map u).addSubgroupOf B = (nsmulAddMonoidHom (α := B) 2).range := by
    ext x
    constructor
    · rintro ⟨a, ha, e⟩
      exact ⟨⟨a, ha⟩, Subtype.ext ((hd a ha).symm.trans e)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, hd a a.2⟩
  exact congrArg AddSubgroup.index hx

end Lattice


/-- The common factors on the two sides enter with even valuation. -/
lemma same_parity {d a b r s t : ℕ} (ht : 0 < t)
    (h : d * a = 2 ^ r * t) (k : d * b = 2 ^ s * t)
    (hs : IsSquare (a * b)) : r % 2 = s % 2 := by
  obtain ⟨w, hw⟩ := hs
  have he : (d * w)^2 = 2^(r+s) * t^2 := by
    rw [mul_pow, pow_two w, ← hw, pow_add, pow_two d, pow_two t]
    calc
      _ = (d * a) * (d * b) := by ring
      _ = _ := by rw [h, k]; ring
  have hf := congrArg (fun n : ℕ => n.factorization 2) he
  simp only [Nat.factorization_mul (show (2 : ℕ)^(r+s) ≠ 0 by positivity)
    (show t^2 ≠ 0 by positivity), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two] at hf
  omega

lemma torsion_count_pos (B : Type) [AddCommGroup B] [Module.Finite ℤ B] :
    0 < Nat.card {x : B // (2 : ℕ) • x = 0} := by
  have hfin : Finite (Submodule.torsion ℤ B) :=
    Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  let f : {x : B // (2 : ℕ) • x = 0} → Submodule.torsion ℤ B :=
    fun x => ⟨x.1, (Submodule.mem_torsion_iff _).mpr ⟨⟨2,
      mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩, by
        change (2 : ℤ) • x.1 = 0
        simpa [two_smul] using x.2⟩⟩
  have : Finite {x : B // (2 : ℕ) • x = 0} :=
    Finite.of_injective f fun _ _ h => Subtype.ext (congrArg (fun z : Submodule.torsion ℤ B => (z : B)) h)
  have : Nonempty {x : B // (2 : ℕ) • x = 0} := ⟨⟨0, smul_zero _⟩⟩
  exact Nat.card_pos

/-- Apply the index formula to the two operators 1 + u and 1 − u.
The extra index is the same for both. Their kernels have exactly
the same points of order dividing two. -/
lemma compare_indices {A : Type} [AddCommGroup A] [Module.Finite ℤ A]
    (u : A →+ A) (hu : ∀ x, u (u x) = x)
    (hs : let N := AddMonoidHom.id A + u
          let D := AddMonoidHom.id A - u
          IsSquare (N.range.relIndex D.ker * D.range.relIndex N.ker)) :
    Module.finrank ℤ (AddMonoidHom.id A - u).ker % 2 =
      Module.finrank ℤ (AddMonoidHom.id A + u).ker % 2 := by
  let N := AddMonoidHom.id A + u
  let D := AddMonoidHom.id A - u
  have hN : N.range ≤ D.ker := by
    rintro _ ⟨x, rfl⟩
    change (x + u x) - u (x + u x) = 0
    rw [map_add, hu, add_comm x, sub_self]
  have hD : D.range ≤ N.ker := by
    rintro _ ⟨x, rfl⟩
    change (x - u x) + u (x - u x) = 0
    rw [map_sub, hu]; abel
  have h2N (x : A) (hx : x ∈ D.ker) : N x = 2 • x := by
    change x - u x = 0 at hx
    change x + u x = 2 • x
    rw [← sub_eq_zero.mp hx, two_smul]
  have h2D (x : A) (hx : x ∈ N.ker) : D x = 2 • x := by
    change x + u x = 0 at hx
    change x - u x = 2 • x
    rw [show u x = -x by exact eq_neg_of_add_eq_zero_right hx, sub_neg_eq_add, two_smul]
  have ht : Nat.card {x : D.ker // (2 : ℕ) • x = 0} =
      Nat.card {x : N.ker // (2 : ℕ) • x = 0} := by
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨⟨x.1, (h2N x.1 x.1.property).trans (congrArg Subtype.val x.2)⟩,
          Subtype.ext (congrArg (fun z : D.ker => (z : A)) x.2)⟩
        invFun := fun x => ⟨⟨x.1, (h2D x.1 x.1.property).trans (congrArg Subtype.val x.2)⟩,
          Subtype.ext (congrArg (fun z : N.ker => (z : A)) x.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h := index_identity D.ker N hN h2N
  have k := index_identity N.ker D hD h2D
  rw [ht, sup_comm] at h
  have : Module.Finite ℤ N.ker := inferInstanceAs (Module.Finite ℤ N.ker.toIntSubmodule)
  exact same_parity (torsion_count_pos N.ker) h k hs


/-- A single point of infinite order spanning up to division gives rank one. -/
lemma rank_one {A : Type} [AddCommGroup A] (P : A)
    (hp : ∀ n : ℤ, n • P = 0 → n = 0)
    (h : ∀ Q : A, ∃ a b : ℤ, a ≠ 0 ∧ a • Q = b • P) :
    Module.finrank ℤ A = 1 := by
  let f := LinearMap.toSpanSingleton ℤ A P
  have hi : Function.Injective f := (injective_iff_map_eq_zero f).mpr hp
  have ht : Module.IsTorsion ℤ (A ⧸ LinearMap.range f) := by
    intro q
    obtain ⟨Q, rfl⟩ := (LinearMap.range f).mkQ_surjective q
    obtain ⟨a, b, hn, he⟩ := h Q
    refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
    change a • (LinearMap.range f).mkQ Q = 0
    rw [← map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨b, he.symm⟩
  have hr := (LinearMap.range f).rank_quotient_add_rank
  rw [ht.rank_eq_zero, zero_add, rank_range_of_injective f hi, Module.rank_self] at hr
  simpa [Module.finrank] using congrArg Cardinal.toNat hr.symm

section Descent
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra K F] [Algebra.IsQuadraticExtension K F]

lemma quadratic_generator :
    ∃ σ : F ≃ₐ[K] F, σ ≠ 1 ∧ ∀ τ : F ≃ₐ[K] F, τ ≠ 1 → τ = σ := by
  apply (Nat.card_eq_two_iff' (1 : F ≃ₐ[K] F)).mp
  rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]

variable [DecidableEq K] [DecidableEq F] (E : WeierstrassCurve.Affine K)

/-- Fixed points descend by descending both affine coordinates. -/
lemma descent (σ : F ≃ₐ[K] F) (gen : ∀ τ : F ≃ₐ[K] F, τ ≠ 1 → τ = σ)
    (P : (E⁄F).Point) (h : Point.map (W' := E) σ.toAlgHom P = P) :
    ∃ Q : E.Point, Point.baseChange (W' := E) K F Q = P := by
  have descend (x : F) (hx : σ x = x) : ∃ t : K, algebraMap K F t = x := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
    intro τ
    by_cases hτ : τ = 1
    · rw [hτ]; rfl
    · rw [gen τ hτ]; exact hx
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y hp =>
    obtain ⟨hx, hy⟩ := Point.some.inj h
    obtain ⟨a, rfl⟩ := descend x hx
    obtain ⟨b, rfl⟩ := descend y hy
    exact ⟨.some a b ((E.map_nonsingular (algebraMap K F).injective a b).mp hp), rfl⟩

/-- Identify the fixed subgroup with the points over the ground field. -/
lemma fixed_rank (σ : F ≃ₐ[K] F) (gen : ∀ τ : F ≃ₐ[K] F, τ ≠ 1 → τ = σ) :
    Module.finrank ℤ (AddMonoidHom.id (E⁄F).Point - Point.map (W' := E) σ.toAlgHom).ker =
      Module.finrank ℤ E.Point := by
  let u := Point.map (W' := E) σ.toAlgHom
  let D := AddMonoidHom.id (E⁄F).Point - u
  let i := (Point.baseChange (W' := E) K F).toIntLinearMap
  have hk : D.ker.toIntSubmodule = LinearMap.range i := by
    ext P
    change P - u P = 0 ↔ ∃ Q : E.Point, Point.baseChange (W' := E) K F Q = P
    rw [sub_eq_zero, eq_comm]
    refine ⟨descent E σ gen P, ?_⟩
    rintro ⟨Q, rfl⟩
    exact Point.map_baseChange (W' := E) σ.toAlgHom Q
  have hi : Function.Injective i := Point.map_injective (W' := E) (Algebra.ofId K F)
  change Module.finrank ℤ D.ker.toIntSubmodule = _
  rw [hk]
  exact (LinearEquiv.ofInjective i hi).finrank_eq.symm

end Descent

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R2.lean#L38-L80 (via LTS Wiki)
-- Use the local factorization directly, without a functional equation or a completion factor.
lemma reflection_limit {L : ℂ → ℂ} {m : ℤ} (hL : MeromorphicAt L 1)
    (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ)) (he : m % 2 = 1) :
    Tendsto (fun z : ℂ => L (2 - z) / L z) (𝓝[≠] 1) (𝓝 (-1)) := by
  obtain ⟨g, hg, hg0, hfac⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  have hr : Tendsto (fun z : ℂ => 2 - z) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [show (2 : ℂ) - 1 = 1 by norm_num] using (tendsto_const_nhds (x := (2 : ℂ))).sub
        (show Tendsto id (𝓝[≠] (1 : ℂ)) (𝓝 1) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change 2 - z ≠ 1
      intro h
      apply hz
      change z = 1
      linear_combination -h
  have ht := hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
  have hdiv : Tendsto (fun z : ℂ => g (2 - z) / g z) (𝓝[≠] 1) (𝓝 1) := by
    simpa only [div_self hg0] using! (ht.comp hr).div ht hg0
  have hn := hdiv.neg
  apply hn.congr'
  filter_upwards [hfac, hr.eventually hfac, self_mem_nhdsWithin] with z hz hrz hne
  have hp : (2 - z - 1 : ℂ) ^ m = -((z - 1) ^ m) := by
    rw [show 2 - z - 1 = (-1 : ℂ) * (z - 1) by ring, mul_zpow,
      (Int.odd_iff.mpr he).neg_one_zpow, neg_one_mul]
  rw [hrz, hz, hp, smul_eq_mul, smul_eq_mul, neg_mul, neg_div, mul_div_mul_left _ _ (zpow_ne_zero m
    (sub_ne_zero.mpr (show z ≠ 1 from hne)))]

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1.H2 := by
  intro h1 h2 h3 h4 K _ _ _ E _ L hL m hm he
  obtain ⟨S, hS, hsq⟩ := h3 K E
  obtain ⟨F, fF, nF, aF, qF, hreal, hfin, M, hM, hjump⟩ :=
    h1 K E L hL (reflection_limit (hL.1 1) hm he) S hS
  classical
  have h0 : meromorphicOrderAt (M / L) 1 = 1 := by
    rw [meromorphicOrderAt_div (hM.1 1) (hL.1 1), hjump, hm]
    exact_mod_cast add_sub_cancel_left m 1
  have ht := h2 K F E (M / L) (hM.1.div hL.1) h0 fun z hz => by
    rw [Pi.div_apply, hM.2 z hz, hL.2 z hz]
  obtain ⟨σ, hn, gen⟩ := quadratic_generator (K := K) (F := F)
  have hs : σ * σ = 1 := by
    by_contra h
    exact hn (mul_left_cancel (show σ * σ = σ * 1 by rw [gen (σ * σ) h, mul_one]))
  let u := Point.map (W' := E) σ.toAlgHom
  have hu (P : (E⁄F).Point) : u (u P) = P := by
    unfold u
    rw [Point.map_map]
    change Point.map (W' := E) (σ * σ).toAlgHom P = P
    rw [hs]
    cases P <;> rfl
  let N := AddMonoidHom.id (E⁄F).Point + u
  obtain ⟨P, hP, hnt, hspan⟩ := ht σ hn
  have hp : P ∈ N.ker := by
    change P + u P = 0
    rw [show u P = -P from hP, add_neg_cancel]
  have hm1 : Module.finrank ℤ N.ker = 1 := by
    apply rank_one (⟨P, hp⟩ : N.ker)
    · intro n h
      exact hnt n (congrArg (fun z : N.ker => (z : (E⁄F).Point)) h)
    · intro Q
      obtain ⟨a, b, ha, hab⟩ := hspan Q (eq_neg_of_add_eq_zero_right Q.2)
      exact ⟨a, b, ha, Subtype.ext hab⟩
  have : (E⁄F).IsElliptic := by
    change (E.map (algebraMap K F)).IsElliptic
    infer_instance
  have : Module.Finite ℤ (E⁄F).Point := h4 F (E⁄F)
  have h := compare_indices u hu (hsq F hreal hfin σ hn)
  rw [fixed_rank E σ gen, hm1] at h
  omega

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1_H2_R1
