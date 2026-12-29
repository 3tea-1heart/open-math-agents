import OMAReductions.R_wp_zariski_lipman_conjecture_R1

/-!
A reduction via invariant primes and the evaluation of differentials.

Let S be the span of the exact forms in the dual of the derivation module.
The annihilator of the quotient by S is invariant under all vector fields,
by the Lie derivative calculation below. Fraction-free elimination shows
that this ideal escapes any prime at which the values of vector fields
detect their coefficients. In particular it is nonzero.

If the ideal is proper, enlarge it to a maximal proper invariant ideal.
Differentiating powers and then taking colons proves that this ideal is
prime. The resulting obstruction is a nonzero vector field modulo that
prime which acts trivially on the quotient ring. Otherwise the evaluation
map splits globally, leaving the smoothness criterion in H2.
-/

namespace OMA.R_wp_zariski_lipman_conjecture_R1_H2_R1

open Module
variable {R : Type} [CommRing R] [Algebra ℂ R]

section Evaluation

variable (dx : R → Dual R (Derivation ℂ R R))

lemma mem_defect (a : R) :
    a ∈ (Submodule.span R (Set.range dx)).colon Set.univ ↔
      ∀ f : Dual R (Derivation ℂ R R), a • f ∈ Submodule.span R (Set.range dx) := by
  simp [Submodule.mem_colon]

lemma dx_mem (x : R) : dx x ∈ Submodule.span R (Set.range dx) :=
  Submodule.subset_span ⟨x, rfl⟩

variable (hdx : ∀ (x : R) (D : Derivation ℂ R R), dx x D = D x)

include hdx in
/-- Eliminate a subset of a basis without division. The pullback by T
acts by the scalar c modulo exact forms and their linear combinations.
Unused coordinates still see the diagonal c, so each new pivot can be
chosen outside P. -/
lemma eliminate {P : Ideal R} (hp : P.IsPrime)
    (hd : ∀ D : Derivation ℂ R R, (∀ x, D x ∈ P) → ∀ f : Dual R (Derivation ℂ R R), f D ∈ P)
    {ι : Type} [DecidableEq ι] (b : Basis ι R (Derivation ℂ R R)) (s : Finset ι) :
    ∃ (c : R) (T : Module.End R (Derivation ℂ R R)), c ∉ P ∧
      (∀ i ∈ s, T (b i) = 0) ∧
      (∀ j ∉ s, ∀ i, b.coord j (T (b i)) = c * b.coord j (b i)) ∧
      ∀ f : Dual R (Derivation ℂ R R), c • f - f.comp T ∈ Submodule.span R (Set.range dx) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, LinearMap.id, hp.one_notMem, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨c, T, hc, hs, hdiag, ht⟩ := ih
    obtain ⟨x, hx⟩ : ∃ x : R, dx x (T (b i)) ∉ P := by
      by_contra! h
      have hmem := hd (T (b i)) (fun x => hdx x _ ▸ h x) (b.coord i)
      rw [hdiag i hi] at hmem
      exact hc (by simpa [Basis.coord_apply] using hmem)
    let v := T (b i)
    let a := dx x v
    let U := a • T - ((dx x).comp T).smulRight v
    refine ⟨a*c, U, fun h => (hp.mem_or_mem h).elim hx hc, ?_, ?_, fun f => ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · change a • v - (dx x v) • v = 0
        exact sub_self _
      · simp [U, hs j hj]
    · intro j hj k
      have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self _ _)
      have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
      have hz : b.coord j v = 0 := by
        unfold v
        rw [hdiag j hjs]
        simp [Basis.coord_apply, hji]
      change b.coord j (a • T (b k) - dx x (T (b k)) • v) = _
      rw [map_sub, map_smul, map_smul, hz, smul_zero, sub_zero, hdiag j hjs,
        smul_eq_mul, mul_assoc]
    · let S := Submodule.span R (Set.range dx)
      have he : (dx x).comp T ∈ S := by
        simpa using S.sub_mem (S.smul_mem c (dx_mem dx x)) (ht (dx x))
      have hid : (a*c) • f - f.comp U =
          a • (c • f - f.comp T) + f v • ((dx x).comp T) := by
        ext D
        simp [U, smul_eq_mul]
        ring
      rw [hid]
      exact S.add_mem (S.smul_mem _ (ht f)) (S.smul_mem _ he)

include hdx in
lemma escape [IsDomain R] [Module.Finite R (Derivation ℂ R R)]
    [Module.Free R (Derivation ℂ R R)] {P : Ideal R} (hp : P.IsPrime)
    (hd : ∀ D : Derivation ℂ R R, (∀ x, D x ∈ P) → ∀ f : Dual R (Derivation ℂ R R), f D ∈ P) :
    ¬ (Submodule.span R (Set.range dx)).colon Set.univ ≤ P := by
  let b := Module.finBasis R (Derivation ℂ R R)
  obtain ⟨c, T, hc, hs, _, ht⟩ := eliminate dx hdx hp hd b Finset.univ
  have hT : T = 0 := b.ext fun i => hs i (Finset.mem_univ _)
  have hm : c ∈ (Submodule.span R (Set.range dx)).colon Set.univ :=
    (mem_defect dx c).mpr fun f => by simpa [hT] using ht f
  exact fun h => hc (h hm)

lemma detects_zero : ∀ D : Derivation ℂ R R, (∀ x, D x ∈ (⊥ : Ideal R)) →
    ∀ f : Dual R (Derivation ℂ R R), f D ∈ (⊥ : Ideal R) := by
  intro D hD f
  have h : D = 0 := by
    ext x
    exact hD x
  rw [h, map_zero]
  exact Submodule.zero_mem _

include hdx in
/-- The Lie derivative preserves the span of the exact forms. -/
lemma defect_stable (D : Derivation ℂ R R) (a : R)
    (ha : a ∈ (Submodule.span R (Set.range dx)).colon Set.univ) :
    D a ∈ (Submodule.span R (Set.range dx)).colon Set.univ := by
  let act (f : Dual R (Derivation ℂ R R)) : Dual R (Derivation ℂ R R) :=
    { toFun := fun E => D (f E) - f ⁅D, E⁆
      map_add' := by intro E F; simp [lie_add]; abel
      map_smul' := by
        intro r E
        have he : ⁅D, r • E⁆ = r • ⁅D, E⁆ + D r • E := by
          ext x
          simp [Derivation.commutator_apply, smul_eq_mul]
        simp [he, smul_eq_mul, Derivation.leibniz]
        ring }
  have act_smul (r : R) (f : Dual R (Derivation ℂ R R)) :
      act (r • f) = D r • f + r • act f := by
    ext E
    simp [act, smul_eq_mul, Derivation.leibniz]
    ring
  let S := Submodule.span R (Set.range dx)
  have act_mem {f : Dual R (Derivation ℂ R R)} (hf : f ∈ S) : act f ∈ S := by
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨x, rfl⟩ := h
      have he : act (dx x) = dx (D x) := by
        ext E
        simp [act, hdx, Derivation.commutator_apply]
      rw [he]
      exact dx_mem dx _
    | zero =>
      have he : act 0 = 0 := by ext; simp [act]
      rw [he]
      exact S.zero_mem
    | add f g _ _ hf hg =>
      have he : act (f+g) = act f + act g := by ext; simp [act]; abel
      rw [he]
      exact S.add_mem hf hg
    | smul r f hf ih =>
      rw [act_smul]
      exact S.add_mem (S.smul_mem _ hf) (S.smul_mem _ ih)
  rw [mem_defect] at ha ⊢
  intro f
  have h := act_mem (ha f)
  rw [act_smul] at h
  simpa using S.sub_mem h (ha (act f))

end Evaluation

/-- Differentiating a multiple of a power lowers the exponent by one.
The second copy of y absorbs the term from differentiating y. -/
lemma lower_power {I : Ideal R}
    (h : ∀ (D : Derivation ℂ R R) (a : R), a ∈ I → D a ∈ I) (D : Derivation ℂ R R)
    (x y : R) (n : ℕ) (hm : x^(n+1) * y ∈ I) :
    x^n * (y^2 * D x) ∈ I := by
  have hu : IsUnit ((n+1 : ℕ) : R) := by
    have hc : IsUnit ((n+1 : ℕ) : ℂ) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    simpa using hc.map (algebraMap ℂ R)
  have he : y * D (x^(n+1) * y) - D y * (x^(n+1) * y) =
      ((n+1 : ℕ) : R) * (x^n * (y^2 * D x)) := by
    rw [D.leibniz, D.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul]
    simp only [smul_eq_mul]
    ring
  have hk := I.sub_mem (I.mul_mem_left y (h D _ hm)) (I.mul_mem_left (D y) hm)
  rw [he] at hk
  obtain ⟨u, hu⟩ := hu
  rw [← hu] at hk
  simpa using I.mul_mem_left (↑u⁻¹) hk

lemma radical_stable {I : Ideal R}
    (h : ∀ (D : Derivation ℂ R R) (a : R), a ∈ I → D a ∈ I) :
    (∀ (D : Derivation ℂ R R) (a : R), a ∈ I.radical → D a ∈ I.radical) := by
  intro D x hx
  obtain ⟨n, hn⟩ := hx
  suffices ∀ (k : ℕ) (y : R), x^k * y ∈ I → y * D x ∈ I.radical by
    simpa using this n 1 (by simpa using hn)
  intro k
  induction k with
  | zero =>
    intro y hy
    rw [pow_zero, one_mul] at hy
    exact Ideal.le_radical (I.mul_mem_right _ hy)
  | succ k ih =>
    intro y hy
    have hz := ih _ (lower_power h D x y k hy)
    rw [show y^2 * D x * D x = (y * D x)^2 by ring] at hz
    exact I.radical_isRadical (show y * D x ∈ I.radical.radical from ⟨2, hz⟩)

lemma colon_stable {I : Ideal R}
    (h : ∀ (D : Derivation ℂ R R) (a : R), a ∈ I → D a ∈ I) (hr : I.IsRadical) (x : R) :
    (∀ (D : Derivation ℂ R R) (a : R),
      a ∈ (Submodule.colon I (Ideal.span {x} : Ideal R)) →
      D a ∈ (Submodule.colon I (Ideal.span {x} : Ideal R))) := by
  intro D y hy
  rw [Ideal.mem_colon_span_singleton] at hy ⊢
  have he : (D y * x)^2 = (D y * x) * D (y*x) - (D x * D y) * (y*x) := by
    rw [D.leibniz]
    simp only [smul_eq_mul]
    ring
  apply hr
  refine ⟨2, ?_⟩
  rw [he]
  exact I.sub_mem (I.mul_mem_left _ (h D _ hy)) (I.mul_mem_left _ hy)

/-- A maximal proper differential ideal is prime. -/
lemma prime_over [IsNoetherianRing R] {I : Ideal R}
    (h : ∀ (D : Derivation ℂ R R) (a : R), a ∈ I → D a ∈ I) (hne : I ≠ ⊤) :
    ∃ P : Ideal R, I ≤ P ∧ P.IsPrime ∧ (∀ (D : Derivation ℂ R R) (a : R), a ∈ P → D a ∈ P) ∧
      ∀ J : Ideal R, P < J → (∀ (D : Derivation ℂ R R) (a : R), a ∈ J → D a ∈ J) → J = ⊤ := by
  let S : Set (Ideal R) := {J | I ≤ J ∧ J ≠ ⊤ ∧ (∀ (D : Derivation ℂ R R) (a : R), a ∈ J → D a ∈ J)}
  obtain ⟨P, ⟨hle, hp, hs⟩, hmax⟩ :=
    (IsNoetherian.wf (inferInstance : IsNoetherian R R)).has_min S
      ⟨I, le_rfl, hne, h⟩
  have hm : ∀ J : Ideal R, P < J → (∀ (D : Derivation ℂ R R) (a : R), a ∈ J → D a ∈ J) → J = ⊤ := by
    intro J hJ hj
    by_contra hnt
    exact hmax J ⟨hle.trans hJ.le, hnt, hj⟩ hJ
  have hr : Ideal.IsRadical P := by
    by_contra hn
    exact hp (Ideal.radical_eq_top.mp
      (hm _ (lt_of_le_not_ge Ideal.le_radical hn) (radical_stable hs)))
  refine ⟨P, hle, Ideal.isPrime_iff.mpr ⟨hp, ?_⟩, hs, hm⟩
  intro x y hxy
  by_cases hx : x ∈ P
  · exact Or.inl hx
  right
  have hl : P < Submodule.colon P (Ideal.span {y} : Ideal R) := by
    refine lt_of_le_not_ge (fun a ha => Ideal.mem_colon_span_singleton.mpr
      (Ideal.mul_mem_right _ P ha)) ?_
    exact fun he => hx (he (Ideal.mem_colon_span_singleton.mpr hxy))
  have hy := (Ideal.eq_top_iff_one _).mp (hm _ hl (colon_stable hs hr y))
  simpa using Ideal.mem_colon_span_singleton.mp hy

/-- If the annihilator is the unit ideal, the universal evaluation
map is onto and the free dual gives a global section. -/
lemma split_of_top [Module.Finite R (Derivation ℂ R R)]
    [Module.Free R (Derivation ℂ R R)]
    (dx : R → Dual R (Derivation ℂ R R))
    (hdx : ∀ (x : R) (D : Derivation ℂ R R), dx x D = D x)
    (h : (Submodule.span R (Set.range dx)).colon Set.univ = ⊤) :
    ∃ (π : KaehlerDifferential ℂ R →ₗ[R] Dual R (Derivation ℂ R R))
      (σ : Dual R (Derivation ℂ R R) →ₗ[R] KaehlerDifferential ℂ R),
      (∀ x D, π (KaehlerDifferential.D ℂ R x) D = D x) ∧ π.comp σ = LinearMap.id := by
  let d : Derivation ℂ R (Dual R (Derivation ℂ R R)) :=
    Derivation.mk' { toFun := dx
                     map_add' := by intros; ext; simp [hdx]
                     map_smul' := by intros; ext; simp [hdx] }
      (by intro x y; ext D; simp [hdx, Derivation.leibniz])
  let π := d.liftKaehlerDifferential
  have hd (x : R) : π (KaehlerDifferential.D ℂ R x) = dx x :=
    d.liftKaehlerDifferential_comp_D x
  have hle : Submodule.span R (Set.range dx) ≤ LinearMap.range π := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hd x⟩
  have hr : LinearMap.range π = ⊤ := by
    apply top_unique
    intro f _
    exact hle (by simpa using (mem_defect dx 1).mp ((Ideal.eq_top_iff_one _).mp h) f)
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective π hr
  exact ⟨π, σ, fun x D => by rw [hd, hdx], hσ⟩

/-- At a nonzero invariant prime maximal among proper invariant ideals,
a vector field inducing zero on the quotient has all its coefficients in
the prime. Only these primes need be tested. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R],
    Algebra.FiniteType ℂ R → Module.Finite R (Derivation ℂ R R) →
    Module.Free R (Derivation ℂ R R) → 2 ≤ Module.finrank R (Derivation ℂ R R) →
    ∀ P : Ideal R, P ≠ ⊥ → P.IsPrime → (∀ (D : Derivation ℂ R R) (a : R), a ∈ P → D a ∈ P) →
      (∀ J : Ideal R, P < J → (∀ (D : Derivation ℂ R R) (a : R), a ∈ J → D a ∈ J) → J = ⊤) →
      ∀ D : Derivation ℂ R R, (∀ x, D x ∈ P) → ∀ f : Dual R (Derivation ℂ R R), f D ∈ P

/-- Smoothness in the presence of a global linear section of the
evaluation map from differentials to the dual tangent module. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R],
    Algebra.FiniteType ℂ R → Module.Finite R (Derivation ℂ R R) →
    Module.Free R (Derivation ℂ R R) → 2 ≤ Module.finrank R (Derivation ℂ R R) →
    ∀ (π : KaehlerDifferential ℂ R →ₗ[R] Dual R (Derivation ℂ R R))
      (σ : Dual R (Derivation ℂ R R) →ₗ[R] KaehlerDifferential ℂ R),
      (∀ x D, π (KaehlerDifferential.D ℂ R x) D = D x) →
      π.comp σ = LinearMap.id → Algebra.Smooth ℂ R

theorem main : H1 → H2 → OMA.R_wp_zariski_lipman_conjecture_R1.H2 := by
  intro h1 h2 R _ _ _ hft _ hnoeth _ _ hfin hfree hrank
  let dx : R → Dual R (Derivation ℂ R R) := fun x =>
    { toFun := fun D => D x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdx : ∀ (x : R) (D : Derivation ℂ R R), dx x D = D x := fun _ _ => rfl
  have ht : (Submodule.span R (Set.range dx)).colon Set.univ = ⊤ := by
    by_contra hn
    obtain ⟨P, hle, hp, hs, hm⟩ := prime_over (defect_stable dx hdx) hn
    have hne : P ≠ ⊥ := by
      intro he
      subst P
      exact escape dx hdx hp detects_zero hle
    exact escape dx hdx hp (h1 R hft hfin hfree hrank P hne hp hs hm) hle
  obtain ⟨π, σ, hd, hσ⟩ := split_of_top dx hdx ht
  exact h2 R hft hfin hfree hrank π σ hd hσ

end OMA.R_wp_zariski_lipman_conjecture_R1_H2_R1

