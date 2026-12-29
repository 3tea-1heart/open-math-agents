import OMAReductions.R_chen_biharmonic_submanifold_conjecture_R1

-- Reduction chen-biharmonic-submanifold-conjecture.R1.H2.R1
-- Credit: @HenryHe520

/- Two rank bounds for harmonic coordinates in countable differential fields.

   Start with a chart whose mixed form is nonpositive. At a suitable
   interior point, evaluation on a countable family of smooth germs
   gives a subfield K of the reals. The commuting derivations D i are
   algebraic derivations over the rationals, without any continuity
   assumption. Countable Baire avoidance makes this possible for
   smooth charts. Inversion at a zero is handled on an entire
   neighborhood of that point.

   Split the components of the harmonic tension as (t,Z), selecting
   a basis of the columns of its derivative for t. The corresponding
   position is (p,Y). Write S for the scalar product of position and
   tension. The operators E b are combinations of the D i, dual to
   the selected gradients. No commutation of the E b on the entire
   field is required. The gradients of Z and S are reconstructed
   from those of t. Normality determines all of p from S and Y.
   The sign condition becomes a second derivative inequality on S.

   H1 is the homogeneous case. H2 eliminates one additional position
   component using the Euler defect of Z. In both cases the requested
   bound concerns k = card I when the total number of components is
   at most a times k. The bound can depend arbitrarily on a. These
   are open estimates on numbers and derivations. No chart, infinite
   jet, or eigenvalue multiplicity occurs in either estimate.

   To recover the parent step, its r independent normal variations
   give an invertible r by r pairing with the tension derivative on
   an open patch. This matrix factors through k columns. A violation
   would give m < a*r and n ≤ a*m, hence n ≤ a*a*k. The two bounds
   for parameter a*a now give a threshold independent of the chart.
-/

namespace OMA.R_chen_biharmonic_submanifold_conjecture_R1_H2_R1

open OMA.S_chen_biharmonic_submanifold_conjecture
open OMA.R_chen_biharmonic_submanifold_conjecture_R1
open Set Filter Topology Matrix

/- The radial direction is in the span of the harmonic derivatives.
Both the remaining harmonic coordinates and the potential are
homogeneous of degree one for the distinguished Euler operator. -/
def H1 : Prop :=
  ∀ a : ℕ, ∃ d : ℕ,
    ∀ (m : ℕ) (I J : Type) [Fintype I] [Fintype J] [DecidableEq I],
    3 ≤ Fintype.card I → m + 2 ≤ Fintype.card I + Fintype.card J →
    Fintype.card I + Fintype.card J ≤ a * Fintype.card I →
    ∀ K : Subfield ℝ, Countable K →
    ∀ (D : Fin m → Derivation ℚ K K) (B : I → Fin m → K)
      (E : I → Derivation ℚ K K) (t : I → K) (Z Y : J → K)
      (S ρ : K) (h : Matrix (Fin m) (Fin m) K),
    let R := Z - ∑ b, t b • (fun j => E b (Z j))
    let A := S - ∑ b, t b * E b S
    R = 0 → A = 0 →
    let p := fun b => E b S - Y ⬝ᵥ (fun j => E b (Z j))
    let g := Matrix.of fun i j =>
      (fun b => D i (p b)) ⬝ᵥ (fun b => D j (p b)) +
      (fun l => D i (Y l)) ⬝ᵥ (fun l => D j (Y l))
    let L := fun u : K => (1 / ρ) * ∑ i, D i (ρ * ∑ j, h i j * D j u)
    (∀ i j u, D i (D j u) = D j (D i u)) →
    (∀ b, E b = ∑ i, B b i • D i) →
    (∀ b c, E b (t c) = if b = c then 1 else 0) →
    (∀ l i, D i (Z l) = ∑ b, E b (Z l) * D i (t b)) →
    (∀ i, D i S = ∑ b, E b S * D i (t b)) →
    (∀ w : I → K, (∑ b, ∑ c, w b * w c *
      (E b (E c S) - Y ⬝ᵥ (fun j => E b (E c (Z j))))) ≤ 0) →
    ρ ≠ 0 → ρ^2 = g.det → g * h = 1 →
    (∀ b, L (t b) = 0) → (∀ j, L (Z j) = 0) →
    (∀ b, L (p b) = t b) → (∀ j, L (Y j) = Z j) →
    Fintype.card I ≤ d

/- The radial direction is transverse. The component of the remaining
position in the direction R is fixed by the Euler defect A, leaving
only the orthogonal part V as a free variable. -/
def H2 : Prop :=
  ∀ a : ℕ, ∃ d : ℕ,
    ∀ (m : ℕ) (I J : Type) [Fintype I] [Fintype J] [DecidableEq I],
    3 ≤ Fintype.card I → m + 2 ≤ Fintype.card I + Fintype.card J →
    Fintype.card I + Fintype.card J ≤ a * Fintype.card I →
    ∀ K : Subfield ℝ, Countable K →
    ∀ (D : Fin m → Derivation ℚ K K) (B : I → Fin m → K)
      (E : I → Derivation ℚ K K) (t : I → K) (Z V : J → K)
      (S ρ : K) (h : Matrix (Fin m) (Fin m) K),
    let R := Z - ∑ b, t b • (fun j => E b (Z j))
    let A := S - ∑ b, t b * E b S
    R ⬝ᵥ R ≠ 0 → V ⬝ᵥ R = 0 →
    let Y := V + (A / (R ⬝ᵥ R)) • R
    let p := fun b => E b S - Y ⬝ᵥ (fun j => E b (Z j))
    let g := Matrix.of fun i j =>
      (fun b => D i (p b)) ⬝ᵥ (fun b => D j (p b)) +
      (fun l => D i (Y l)) ⬝ᵥ (fun l => D j (Y l))
    let L := fun u : K => (1 / ρ) * ∑ i, D i (ρ * ∑ j, h i j * D j u)
    (∀ i j u, D i (D j u) = D j (D i u)) →
    (∀ b, E b = ∑ i, B b i • D i) →
    (∀ b c, E b (t c) = if b = c then 1 else 0) →
    (∀ l i, D i (Z l) = ∑ b, E b (Z l) * D i (t b)) →
    (∀ i, D i S = ∑ b, E b S * D i (t b)) →
    (∀ w : I → K, (∑ b, ∑ c, w b * w c *
      (E b (E c S) - Y ⬝ᵥ (fun j => E b (E c (Z j))))) ≤ 0) →
    ρ ≠ 0 → ρ^2 = g.det → g * h = 1 →
    (∀ b, L (t b) = 0) → (∀ j, L (Z j) = 0) →
    (∀ b, L (p b) = t b) → (∀ j, L (Y j) = Z j) →
    Fintype.card I ≤ d

section NdCount
variable {m : ℕ} {U : Set (Fin m → ℝ)}

/-- Simultaneous avoidance of the boundaries of the closed zero loci. -/
lemma generic_point (s : Set ((Fin m → ℝ) → ℝ)) (hs : s.Countable) :
    Dense {x | ∀ f ∈ s, x ∉ frontier (closure {y | f y = 0})} := by
  let _ : Countable s := hs.to_subtype
  let A (f : s) := (frontier (closure {y | f.val y = 0}))ᶜ
  have hd : Dense (⋂ f, A f) := dense_iInter_of_isOpen
    (fun _ => isClosed_frontier.isOpen_compl)
    (fun _ => interior_eq_empty_iff_dense_compl.mp (interior_frontier isClosed_closure))
  exact hd.mono fun _ hx f hf => (mem_iInter.mp hx ⟨f,hf⟩)

/-- A countable family closed under field operations and all partials.
Pointwise reciprocals use the ambient convention at zeros. -/
lemma countable_family (s : Set ((Fin m → ℝ) → ℝ)) (hs : s.Countable) :
    ∃ t : Set ((Fin m → ℝ) → ℝ), t.Countable ∧ s ⊆ t ∧ 0 ∈ t ∧ 1 ∈ t ∧
      (∀ f ∈ t, ∀ g ∈ t, f + g ∈ t ∧ f * g ∈ t) ∧
      (∀ f ∈ t, -f ∈ t ∧ f⁻¹ ∈ t ∧
        ∀ i : Fin m, (fun x => fderiv ℝ f x (Pi.single i 1)) ∈ t) := by
  let p (i : Fin m) (f : ((Fin m → ℝ) → ℝ)) := fun x => fderiv ℝ f x (Pi.single i 1)
  let step (t : Set ((Fin m → ℝ) → ℝ)) :=
    t ∪ (image2 (· + ·) t t ∪ image2 (· * ·) t t ∪
      ((fun a => -a) '' t ∪ (fun a => a⁻¹) '' t ∪ ⋃ i, p i '' t))
  have hc {t} (ht : Set.Countable t) : (step t).Countable :=
    ht.union (((ht.image2 ht _).union (ht.image2 ht _)).union
      (((ht.image _).union (ht.image _)).union (countable_iUnion fun _ => ht.image _)))
  let u (k : ℕ) := step^[k] (insert 0 (insert 1 s))
  have he (k : ℕ) : u (k+1) = step (u k) := Function.iterate_succ_apply' _ _ _
  have hu (k : ℕ) : (u k).Countable := by
    induction k with
    | zero => exact (hs.insert _).insert _
    | succ k ih => rw [he]; exact hc ih
  have hm : Monotone u := monotone_nat_of_le_succ fun k => by
    rw [he]
    exact subset_union_left
  refine ⟨⋃ k, u k, countable_iUnion hu, fun f hf =>
    mem_iUnion.mpr ⟨0, Or.inr (Or.inr hf)⟩, mem_iUnion.mpr ⟨0, Or.inl rfl⟩,
    mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩, ?_, ?_⟩
  · intro f hf g hg
    obtain ⟨i,hi⟩ := mem_iUnion.mp hf
    obtain ⟨j,hj⟩ := mem_iUnion.mp hg
    have a := hm (le_max_left i j) hi
    have b := hm (le_max_right i j) hj
    constructor
    · refine mem_iUnion.mpr ⟨max i j + 1, ?_⟩
      rw [he]
      exact Or.inr (Or.inl (Or.inl (mem_image2_of_mem a b)))
    · refine mem_iUnion.mpr ⟨max i j + 1, ?_⟩
      rw [he]
      exact Or.inr (Or.inl (Or.inr (mem_image2_of_mem a b)))
  · intro f hf
    obtain ⟨k,hk⟩ := mem_iUnion.mp hf
    have sub : step (u k) ⊆ ⋃ j, u j := (he k) ▸ subset_iUnion u (k+1)
    refine ⟨sub (Or.inr (Or.inr (Or.inl (Or.inl (mem_image_of_mem _ hk))))),
      sub (Or.inr (Or.inr (Or.inl (Or.inr (mem_image_of_mem _ hk))))), fun i =>
      sub (Or.inr (Or.inr (Or.inr (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hk⟩))))⟩
end NdCount

section NdGerm
variable {m : ℕ} {U : Set (Fin m → ℝ)}

lemma zero_near {x : (Fin m → ℝ)} {f : ((Fin m → ℝ) → ℝ)}
    (h : x ∉ frontier (closure {y | f y = 0}))
    (hs : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (hz : f x = 0) :
    f =ᶠ[𝓝 x] 0 := by
  have hc : closure {y | f y = 0} ∈ 𝓝 x := by
    apply mem_interior_iff_mem_nhds.mp
    exact by_contra fun hn => h ⟨subset_closure (subset_closure hz),hn⟩
  filter_upwards [hs,hc] with y hy hcy
  change f y = 0
  by_contra hn
  exact (mem_closure_iff_frequently.mp hcy) (hy.eventually_ne hn)

lemma regular_family (hU : IsOpen U) (hne : U.Nonempty) (s : Set ((Fin m → ℝ) → ℝ)) (hs : s.Countable)
    (hr : ∀ f ∈ s, ∀ x ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) f x) :
    ∃ (x : (Fin m → ℝ)) (t : Set ((Fin m → ℝ) → ℝ)), x ∈ U ∧ t.Countable ∧ s ⊆ t ∧ 0 ∈ t ∧ 1 ∈ t ∧
      (∀ f ∈ t, ContDiffAt ℝ (⊤ : ℕ∞) f x) ∧
      (∀ f ∈ t, f x = 0 → f =ᶠ[𝓝 x] 0) ∧
      (∀ f ∈ t, ∀ g ∈ t, f + g ∈ t ∧ f * g ∈ t) ∧
      (∀ f ∈ t, -f ∈ t ∧ f⁻¹ ∈ t ∧
        ∀ i : Fin m, (fun y => fderiv ℝ f y (Pi.single i 1)) ∈ t) := by
  obtain ⟨v,hv,sub,hz,ho,hb,hu⟩ := countable_family s hs
  obtain ⟨x,hx,hg⟩ := (generic_point v hv).inter_open_nonempty U hU hne
  let t := {f ∈ v | ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) f y}
  have local_zero (f : ((Fin m → ℝ) → ℝ)) (hf : f ∈ t) : f x = 0 → f =ᶠ[𝓝 x] 0 :=
    zero_near (hg f hf.1) (hf.2.mono fun _ h => h.continuousAt)
  refine ⟨x,t,hx,hv.mono (fun _ h => h.1),
    fun f hf => ⟨sub hf,(hU.eventually_mem hx).mono (hr f hf)⟩,
    ⟨hz,Eventually.of_forall fun _ => contDiffAt_const⟩,
    ⟨ho,Eventually.of_forall fun _ => contDiffAt_const⟩,
    fun _ hf => hf.2.self_of_nhds, local_zero, ?_, ?_⟩
  · intro f hf g hg
    obtain ⟨ha,hm⟩ := hb f hf.1 g hg.1
    exact ⟨⟨ha,(hf.2.and hg.2).mono fun _ h => h.1.add h.2⟩,
      ⟨hm,(hf.2.and hg.2).mono fun _ h => h.1.mul h.2⟩⟩
  · intro f hf
    obtain ⟨hn,hi,hd⟩ := hu f hf.1
    refine ⟨⟨hn,hf.2.mono fun _ h => h.neg⟩, ⟨hi,?_⟩,
      fun i => ⟨hd i,hf.2.mono fun _ h => smooth_partial h i⟩⟩
    by_cases h : f x = 0
    · have he : f⁻¹ =ᶠ[𝓝 x] 0 := by
        filter_upwards [local_zero f hf h] with y hy
        simp [hy]
      exact he.eventuallyEq_nhds.mono fun _ ht =>
        (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ht
    · exact (hf.2.and (hf.2.self_of_nhds.continuousAt.eventually_ne h)).mono
        fun _ a => a.1.inv a.2
end NdGerm

section NdField
variable {m : ℕ} {U : Set (Fin m → ℝ)}

variable {x : (Fin m → ℝ)} {t : Set ((Fin m → ℝ) → ℝ)}

/-- Mixed partial commutation, using the calculation in the other
branch of the parent reduction. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/86c84c3002e2fd1ed1b5fa879b931d5a26df5fb4/reductions/chen-biharmonic-submanifold-conjecture.R1.H1.R1.lean#L193-L213
lemma mixed_at {f : ((Fin m → ℝ) → ℝ)} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (i j : Fin m) :
    fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1) =
    fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single j 1) := by
  have hd := (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  have he := (hf.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).eq (Pi.single i 1) (Pi.single j 1)
  simp [fderiv_clm_apply hd (differentiableAt_const _), he]

lemma field_of_values (x : (Fin m → ℝ)) (ht : t.Countable) (hz : 0 ∈ t) (ho : 1 ∈ t)
    (hb : ∀ f ∈ t, ∀ g ∈ t, f + g ∈ t ∧ f * g ∈ t)
    (hu : ∀ f ∈ t, -f ∈ t ∧ f⁻¹ ∈ t ∧
        ∀ i : Fin m, (fun y => fderiv ℝ f y (Pi.single i 1)) ∈ t) :
    ∃ K : Subfield ℝ, Countable K ∧ ∀ a : ℝ, a ∈ K ↔ ∃ f ∈ t, f x = a := by
  let K : Subfield ℝ :=
    { carrier := (fun f : ((Fin m → ℝ) → ℝ) => f x) '' t
      zero_mem' := ⟨0,hz,rfl⟩
      one_mem' := ⟨1,ho,rfl⟩
      add_mem' := by
        rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
        exact ⟨f+g,(hb f hf g hg).1,rfl⟩
      mul_mem' := by
        rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
        exact ⟨f*g,(hb f hf g hg).2,rfl⟩
      neg_mem' := by
        rintro _ ⟨f,hf,rfl⟩
        exact ⟨-f,(hu f hf).1,rfl⟩
      inv_mem' := by
        rintro _ ⟨f,hf,rfl⟩
        exact ⟨f⁻¹,(hu f hf).2.1,rfl⟩ }
  exact ⟨K,(ht.image (fun f => f x)).to_subtype, fun _ => Iff.rfl⟩

/-- A field derivation is determined by its action on representatives.
At a generic point the chosen numerical value fixes the germ. -/
lemma partial_on_values (K : Subfield ℝ) (hk : ∀ a : ℝ, a ∈ K ↔ ∃ f ∈ t, f x = a)
    (hc : ∀ f ∈ t, ContDiffAt ℝ (⊤ : ℕ∞) f x)
    (hz : ∀ f ∈ t, f x = 0 → f =ᶠ[𝓝 x] 0)
    (hb : ∀ f ∈ t, ∀ g ∈ t, f + g ∈ t ∧ f * g ∈ t)
    (hu : ∀ f ∈ t, -f ∈ t ∧ f⁻¹ ∈ t ∧
        ∀ i : Fin m, (fun y => fderiv ℝ f y (Pi.single i 1)) ∈ t)
    (i : Fin m) :
    ∃ d : Derivation ℚ K K, ∀ f ∈ t, ∀ a : K, f x = a →
       (d a : ℝ) = fderiv ℝ f x (Pi.single i 1) := by
  have rep (a : K) := (hk a).mp a.property
  choose F hF he using rep
  let d (a : K) : K := ⟨fderiv ℝ (F a) x (Pi.single i 1),
    (hk _).mpr ⟨_,(hu _ (hF a)).2.2 i,rfl⟩⟩
  have hd (f : ((Fin m → ℝ) → ℝ)) (hf : f ∈ t) (a : K) (ha : f x = a) :
      (d a : ℝ) = fderiv ℝ f x (Pi.single i 1) := by
    have hg := hz _ (hb _ (hF a) _ (hu f hf).1).1
      (by simp only [Pi.add_apply,Pi.neg_apply,he,ha,add_neg_cancel])
    have hl : F a =ᶠ[𝓝 x] f := by
      filter_upwards [hg] with y hy
      exact sub_eq_zero.mp (by simpa only [Pi.add_apply,Pi.neg_apply,Pi.zero_apply,
        sub_eq_add_neg] using hy)
    exact congrArg (fun l : (Fin m → ℝ) →L[ℝ] ℝ => l (Pi.single i 1)) (hl.fderiv_eq (𝕜 := ℝ))
  have diff (a : K) := (hc _ (hF a)).differentiableAt (by simp)
  have ha (a b : K) : d (a+b) = d a + d b := by
    apply Subtype.ext
    have h := hd _ (hb _ (hF a) _ (hF b)).1 (a+b)
      (by simp only [Pi.add_apply,he,Subfield.coe_add])
    rw [fderiv_add (diff a) (diff b)] at h
    exact h
  have hm (a b : K) : d (a*b) = a * d b + b * d a := by
    apply Subtype.ext
    have h := hd _ (hb _ (hF a) _ (hF b)).2 (a*b)
      (by simp only [Pi.mul_apply,he,Subfield.coe_mul])
    rw [fderiv_mul (diff a) (diff b),he,he] at h
    exact h
  exact ⟨Derivation.mk' (AddMonoidHom.mk' d ha).toRatLinearMap hm, hd⟩
end NdField

section NdGeneric
variable {m : ℕ} {U : Set (Fin m → ℝ)}

/-- Generic evaluation of any countable smooth family in a countable
ordered differential field. No analyticity or continuation is needed. -/
lemma numerical_field (hU : IsOpen U) (hne : U.Nonempty) (s : Set ((Fin m → ℝ) → ℝ)) (hs : s.Countable)
    (hr : ∀ f ∈ s, ∀ x ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) f x) :
    ∃ (x : (Fin m → ℝ)) (K : Subfield ℝ) (D : Fin m → Derivation ℚ K K) (t : Set ((Fin m → ℝ) → ℝ))
      (v : ((Fin m → ℝ) → ℝ) → K), x ∈ U ∧ Countable K ∧ (∀ i j a, D i (D j a) = D j (D i a)) ∧
      s ⊆ t ∧ 0 ∈ t ∧ (∀ f ∈ t, ∀ g ∈ t, f + g ∈ t ∧ f * g ∈ t) ∧
      (∀ f ∈ t, ∀ i : Fin m, (fun y => fderiv ℝ f y (Pi.single i 1)) ∈ t) ∧
      (∀ f ∈ t, (v f : ℝ) = f x) ∧
      (∀ f ∈ t, ∀ i, (D i (v f) : ℝ) = fderiv ℝ f x (Pi.single i 1)) := by
  classical
  obtain ⟨x,t,hx,ht,sub,hz,ho,hc,h0,hb,hu⟩ := regular_family hU hne s hs hr
  obtain ⟨K,hK,hk⟩ := field_of_values x ht hz ho hb hu
  choose D hd using partial_on_values K hk hc h0 hb hu
  let v (f : ((Fin m → ℝ) → ℝ)) : K := if hf : f ∈ t then ⟨f x,(hk _).mpr ⟨f,hf,rfl⟩⟩ else 0
  have hv (f) (hf : f ∈ t) : (v f : ℝ) = f x := by simp [v,hf]
  refine ⟨x,K,D,t,v,hx,hK,?_,sub,hz,hb,fun f hf => (hu f hf).2.2,hv,
    fun f hf i => hd i f hf _ (hv _ hf).symm⟩
  intro i j a
  obtain ⟨f,hf,ha⟩ := (hk a).mp a.property
  apply Subtype.ext
  rw [hd i _ ((hu f hf).2.2 j) _ (hd j f hf a ha).symm,
      hd j _ ((hu f hf).2.2 i) _ (hd i f hf a ha).symm]
  exact mixed_at (hc f hf) i j
end NdGeneric

section NdFlux
variable {m : ℕ} {U : Set (Fin m → ℝ)}

variable {n : ℕ} {F : (Fin m → ℝ) → Fin n → ℝ}
    {x : (Fin m → ℝ)} {t : Set ((Fin m → ℝ) → ℝ)} {K : Subfield ℝ}
    {D : Fin m → Derivation ℚ K K} {v : ((Fin m → ℝ) → ℝ) → K}

lemma values_sum {ι : Type} [Fintype ι] (a : ι → K) :
    ((∑ i, a i : K) : ℝ) = ∑ i, (a i : ℝ) :=
  map_sum K.subtype a _

lemma values_dot {ι : Type} [Fintype ι] (a b : ι → K) :
    ((a ⬝ᵥ b : K) : ℝ) = (fun i => (a i : ℝ)) ⬝ᵥ (fun i => (b i : ℝ)) :=
  K.subtype.map_dotProduct a b

lemma family_sum (hz : 0 ∈ t)
    (hb : ∀ f ∈ t, ∀ g ∈ t, f + g ∈ t ∧ f * g ∈ t)
    (a : Fin m → ((Fin m → ℝ) → ℝ)) (ha : ∀ i, a i ∈ t) : (fun y => ∑ i, a i y) ∈ t := by
  have h (s : Finset (Fin m)) : (fun y => ∑ i ∈ s, a i y) ∈ t := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact hz
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hb _ (ha i) _ ih).1
  exact h _

/-- Divergence formula evaluated inside the field. Only one derivative
of the flux is transferred. -/
lemma values_laplace {f : ((Fin m → ℝ) → ℝ)} (hz : 0 ∈ t)
    (hb : ∀ f ∈ t, ∀ g ∈ t, f + g ∈ t ∧ f * g ∈ t)
    (hu : ∀ f ∈ t, ∀ i : Fin m, (fun y => fderiv ℝ f y (Pi.single i 1)) ∈ t)
    (hv : ∀ f ∈ t, (v f : ℝ) = f x)
    (hd : ∀ f ∈ t, ∀ i, (D i (v f) : ℝ) = fderiv ℝ f x (Pi.single i 1))
    (hf : f ∈ t) (hr : (fun y => Real.sqrt (inducedMetric F y).det) ∈ t)
    (hi : ∀ i j, (fun y => (inducedMetric F y)⁻¹ i j) ∈ t) :
    let r := v (fun y => Real.sqrt (inducedMetric F y).det)
    let h := fun i j => v (fun y => (inducedMetric F y)⁻¹ i j)
    (((1 / r) * ∑ i, D i (r * ∑ j, h i j * D j (v f)) : K) : ℝ) =
      laplaceBeltrami F f x := by
  let g (i : Fin m) (y : (Fin m → ℝ)) := Real.sqrt (inducedMetric F y).det *
    ∑ j, (inducedMetric F y)⁻¹ i j * fderiv ℝ f y (Pi.single j 1)
  have hg (i : Fin m) : g i ∈ t := (hb _ hr _
    (family_sum hz hb _ (fun j => (hb _ (hi i j) _ (hu f hf j)).2))).2
  intro r h
  have he (i : Fin m) : r * (∑ j, h i j * D j (v f)) = v (g i) := by
    apply Subtype.ext
    simp only [Subfield.coe_mul,values_sum,r,h,hv _ hr,hv _ (hi _ _),hd _ hf,hv _ (hg i),g]
  simp only [Subfield.coe_mul,Subfield.coe_div,Subfield.coe_one,values_sum,he,hd _ (hg _)]
  rw [show (r : ℝ) = Real.sqrt (inducedMetric F x).det from hv _ hr]
  rfl
end NdFlux

section NdChart
variable {m : ℕ} {U : Set (Fin m → ℝ)}

variable {n : ℕ} {F : (Fin m → ℝ) → Fin n → ℝ}

lemma chart_values (hU : IsOpen U) (hne : U.Nonempty)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hB : ∀ y ∈ U, laplaceBeltramiVec F (laplaceBeltramiVec F F) y = 0) :
    ∃ (x : (Fin m → ℝ)) (K : Subfield ℝ) (D : Fin m → Derivation ℚ K K)
      (P T : Fin n → K) (r : K) (h : Matrix (Fin m) (Fin m) K),
    let L := fun a : K => (1 / r) * ∑ i, D i (r * ∑ j, h i j * D j a)
    x ∈ U ∧ Countable K ∧ (∀ i j a, D i (D j a) = D j (D i a)) ∧
    (∀ i k, (D i (P k) : ℝ) = fderiv ℝ F x (Pi.single i 1) k) ∧
    (∀ i k, (D i (T k) : ℝ) = fderiv ℝ (laplaceBeltramiVec F F) x (Pi.single i 1) k) ∧
    (∀ k, (T k : ℝ) = laplaceBeltramiVec F F x k) ∧
    (r : ℝ) = Real.sqrt (inducedMetric F x).det ∧
    (∀ i j, (h i j : ℝ) = (inducedMetric F x)⁻¹ i j) ∧
    (∀ k, L (P k) = T k) ∧ (∀ k, L (T k) = 0) := by
  let A (k : Fin n) := fun y => F y k
  let B (k : Fin n) := fun y => laplaceBeltramiVec F F y k
  let R := fun y => Real.sqrt (inducedMetric F y).det
  let H (p : Fin m × Fin m) := fun y => (inducedMetric F y)⁻¹ p.1 p.2
  let s := insert R (range A ∪ range B ∪ range H)
  have hs : s.Countable :=
    (((countable_range A).union (countable_range B)).union (countable_range H)).insert _
  have hh (y) (hy : y ∈ U) := hF.contDiffAt (hU.mem_nhds hy)
  have ht (y) (hy : y ∈ U) := smooth_tension (hh y hy) (hD y hy)
  have hr (f) (hf : f ∈ s) (y) (hy : y ∈ U) : ContDiffAt ℝ (⊤ : ℕ∞) f y := by
    rcases hf with rfl | ((⟨k,rfl⟩ | ⟨k,rfl⟩) | ⟨p,rfl⟩)
    · exact smooth_volume (hh y hy) (hD y hy)
    · exact contDiffAt_pi.mp (hh y hy) k
    · exact contDiffAt_pi.mp (ht y hy) k
    · exact smooth_inverse (hh y hy) (hD y hy) _ _
  obtain ⟨x,K,D,t,v,hx,hK,comm,sub,hz,hb,hu,hv,hd⟩ := numerical_field hU hne s hs hr
  have hA (k) : A k ∈ t := sub (Or.inr (Or.inl (Or.inl ⟨k,rfl⟩)))
  have hB' (k) : B k ∈ t := sub (Or.inr (Or.inl (Or.inr ⟨k,rfl⟩)))
  have hR : R ∈ t := sub (Or.inl rfl)
  have hH (i j) : H (i,j) ∈ t := sub (Or.inr (Or.inr ⟨(i,j),rfl⟩))
  refine ⟨x,K,D,fun k => v (A k),fun k => v (B k),v R,Matrix.of fun i j => v (H (i,j)),
    hx,hK,comm,?_,?_,fun k => hv _ (hB' k),hv _ hR,fun i j => hv _ (hH i j),?_,?_⟩
  · intro i k
    exact (hd _ (hA k) i).trans (derivative_component
      ((hh x hx).differentiableAt (by simp)) _ _)
  · intro i k
    exact (hd _ (hB' k) i).trans (derivative_component
      ((ht x hx).differentiableAt (by simp)) _ _)
  · intro k
    exact Subtype.ext ((values_laplace hz hb hu hv hd (hA k) hR hH).trans
      (hv _ (hB' k)).symm)
  · intro k
    exact Subtype.ext ((values_laplace hz hb hu hv hd (hB' k) hR hH).trans
      (congrFun (hB x hx) k))
end NdChart

section NdOpen
variable {m : ℕ} {U : Set (Fin m → ℝ)}

variable {n r : ℕ} {x : (Fin m → ℝ)} {F : (Fin m → ℝ) → Fin n → ℝ}

/-- Paired against fixed vectors, the tension derivative has an
invertible minor throughout a neighborhood. This does not require
any eigenvectors to vary smoothly. -/
lemma open_test (hF : ContDiffAt ℝ (⊤ : ℕ∞) F x)
    (hD : (inducedMetric F x).det ≠ 0) (c q : ℝ) (hq : q ≠ 0)
    (X : Fin r → (Fin m → ℝ))
    (he : ∀ i w, fderiv ℝ F x w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) x (X i) =
      c * (fderiv ℝ F x w ⬝ᵥ fderiv ℝ F x (X i)))
    (hw : ∀ i j, (fderiv ℝ (laplaceBeltramiVec F F) x (X i) - c • fderiv ℝ F x (X i)) ⬝ᵥ
      (fderiv ℝ (laplaceBeltramiVec F F) x (X j) - c • fderiv ℝ F x (X j)) =
        if i = j then q else 0) :
    ∃ W : Fin r → Fin n → ℝ, ∀ᶠ y in 𝓝 x,
      (Matrix.of fun i j => fderiv ℝ (laplaceBeltramiVec F F) y (X i) ⬝ᵥ W j).det ≠ 0 := by
  let T := laplaceBeltramiVec F F
  let W := fun i => fderiv ℝ T x (X i) - c • fderiv ℝ F x (X i)
  let M (y : (Fin m → ℝ)) := Matrix.of fun i j => fderiv ℝ T y (X i) ⬝ᵥ W j
  have a (i j : Fin r) : fderiv ℝ F x (X i) ⬝ᵥ W j = 0 := by
    dsimp only [W,T]
    rw [dotProduct_sub, he j (X i), dotProduct_smul,
      smul_eq_mul, sub_self]
  have b : M x = q • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    change fderiv ℝ T x (X i) ⬝ᵥ W j = _
    have h : W i ⬝ᵥ W j = if i = j then q else 0 := hw i j
    change (fderiv ℝ T x (X i) - c • fderiv ℝ F x (X i)) ⬝ᵥ W j = _ at h
    rw [sub_dotProduct,smul_dotProduct,a,smul_zero,sub_zero] at h
    rw [h]
    simp [Matrix.one_apply, mul_ite]
  have hn : (M x).det ≠ 0 := by rw [b,Matrix.det_smul,Matrix.det_one,mul_one]; exact pow_ne_zero _ hq
  have ht : ContDiffAt ℝ (⊤ : ℕ∞) T x := smooth_tension hF hD
  have hc (i j) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => M y i j) x := by
    have hv : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ T y (X i)) x :=
      (ht.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
    dsimp only [M,Matrix.of_apply,dotProduct]
    exact ContDiffAt.sum fun k _ => (contDiffAt_pi.mp hv k).mul (contDiffAt_const (c := W j k))
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (M y).det) x := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hc (σ i) i)
  exact ⟨W,hd.continuousAt.eventually_ne hn⟩
end NdOpen

section NdBasis
variable {K : Subfield ℝ} {m n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

lemma dual_rows {u : I → Fin m → K} (hu : LinearIndependent K u) :
    ∃ C : (Fin m → K) →ₗ[K] (I → K), ∀ a, C (u a) = Pi.single a 1 := by
  let V := Submodule.span K (range u)
  let f := (Finsupp.linearEquivFunOnFinite K K I).toLinearMap.comp hu.repr
  obtain ⟨C,hC⟩ := f.exists_extend
  refine ⟨C,fun a => ?_⟩
  let b : V := ⟨u a,Submodule.subset_span (mem_range_self a)⟩
  have he : C (u a) = f b := LinearMap.congr_fun hC b
  rw [he]
  funext i
  change hu.repr b i = _
  rw [hu.repr_eq_single a b rfl, Finsupp.single_apply, Pi.single_apply]
  simp [eq_comm]

lemma reconstruct {u : I → Fin m → K} {C : (Fin m → K) →ₗ[K] (I → K)}
    (hC : ∀ a, C (u a) = Pi.single a 1)
    {w : Fin m → K} (hw : w ∈ Submodule.span K (range u)) :
    ∀ i, w i = ∑ a, C w a * u a i := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a,rfl⟩ := hw
    intro i
    simp [hC, Pi.single_apply, ite_mul]
  | zero => simp
  | add x y _ _ hx hy =>
    intro i
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hx i,hy i]
  | smul a x _ hx =>
    intro i
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [hx i]

lemma harmonic_columns (v : Fin n → Fin m → K) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (e : J → Fin n) (C : (Fin m → K) →ₗ[K] (J → K)),
      Function.Injective e ∧ (∀ a, C (v (e a)) = Pi.single a 1) ∧
      ∀ j i, v j i = ∑ a, C (v j) a * v (e a) i := by
  classical
  obtain ⟨J,e,he,hs,hi⟩ := exists_linearIndependent' K v
  let _ : Fintype J := Fintype.ofInjective e he
  obtain ⟨C,hC⟩ := dual_rows hi
  refine ⟨J, inferInstance, inferInstance, e,C,he,hC,fun j => reconstruct hC ?_⟩
  rw [hs]
  exact Submodule.subset_span (mem_range_self _)
end NdBasis

section NdRank
variable {m : ℕ} {U : Set (Fin m → ℝ)}

variable {n r : ℕ} {x : (Fin m → ℝ)} {F : (Fin m → ℝ) → Fin n → ℝ}
    {K : Subfield ℝ} {D : Fin m → Derivation ℚ K K}

lemma values_direction (A : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) {a : Fin n → K}
    (ha : ∀ i j, (D i (a j) : ℝ) = A (Pi.single i 1) j)
    (w : Fin m → K) :
    (fun j => ((∑ i, w i * D i (a j) : K) : ℝ)) = A (fun i => (w i : ℝ)) := by
  rw [linear_expansion A]
  funext j
  simp only [values_sum,Subfield.coe_mul,ha,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

/-- An invertible real test panel factors through the selected harmonic
coordinates, even when its rows are not defined over the subfield. -/
lemma test_rank {I : Type} [Fintype I] (v : Fin n → Fin m → K)
    (e : I → Fin n) (C : (Fin m → K) →ₗ[K] (I → K))
    (hr : ∀ j i, v j i = ∑ a, C (v j) a * v (e a) i)
    (A : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ))
    (ha : ∀ i j, (v j i : ℝ) = A (Pi.single i 1) j)
    (X : Fin r → (Fin m → ℝ)) (W : Fin r → Fin n → ℝ)
    (ht : (Matrix.of fun i j => A (X i) ⬝ᵥ W j).det ≠ 0) : r ≤ Fintype.card I := by
  let B := Matrix.of fun i a => (v (e a) i : ℝ)
  let J := Matrix.of fun a j => (C (v j) a : ℝ)
  let V := Matrix.of fun i j => A (Pi.single i 1) j
  have hv : V = B * J := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [V,B,J,Matrix.of_apply,← ha]
    exact (congrArg (fun z : K => (z : ℝ)) (hr j i)).trans (by
      rw [values_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  let M := Matrix.of fun i j => A (X i) ⬝ᵥ W j
  have hm : M = Matrix.of X * V * (Matrix.of W)ᵀ := by
    ext i j
    change A (X i) ⬝ᵥ W j = _
    rw [linear_expansion A]
    simp only [dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,V]
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)
  calc
    r = M.rank := by rw [Matrix.rank_of_isUnit _ hu,Fintype.card_fin]
    _ ≤ V.rank := by rw [hm]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    _ ≤ Fintype.card I := by rw [hv]; exact (Matrix.rank_mul_le_left _ _).trans B.rank_le_card_width
end NdRank

section NdActual
variable {m : ℕ} {U : Set (Fin m → ℝ)}

variable {n : ℕ} {x : (Fin m → ℝ)} {F : (Fin m → ℝ) → Fin n → ℝ}
    {K : Subfield ℝ} {D : Fin m → Derivation ℚ K K}
    {P T : Fin n → K} {r : K} {h : Matrix (Fin m) (Fin m) K}

lemma ordinary_metric
    (hd : (inducedMetric F x).det ≠ 0)
    (hp : ∀ i k, (D i (P k) : ℝ) = fderiv ℝ F x (Pi.single i 1) k)
    (hr : (r : ℝ) = Real.sqrt (inducedMetric F x).det)
    (hh : ∀ i j, (h i j : ℝ) = (inducedMetric F x)⁻¹ i j) :
    let g := Matrix.of fun i j => (fun k => D i (P k)) ⬝ᵥ (fun k => D j (P k))
    r ≠ 0 ∧ r^2 = g.det ∧ g * h = 1 := by
  intro g
  have hg : K.subtype.mapMatrix g = inducedMetric F x := by
    ext i j
    change ((g i j : K) : ℝ) = _
    simp only [g,Matrix.of_apply,values_dot,hp]
    rfl
  have hi : K.subtype.mapMatrix h = (inducedMetric F x)⁻¹ := by
    ext i j
    exact hh i j
  refine ⟨fun hz => volume_ne hd (hr.symm.trans (by rw [hz]; rfl)),?_,?_⟩
  · apply K.subtype.injective
    rw [map_pow, RingHom.map_det, hg,Subfield.subtype_apply,hr,
      Real.sq_sqrt (metric_det_nonneg F x)]
  · have e : K.subtype.mapMatrix (g * h) = K.subtype.mapMatrix 1 := by
      rw [map_mul,hg,hi,map_one,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
    apply Matrix.ext
    exact fun i j => K.subtype.injective (congrArg (fun M => M i j) e)

lemma ordinary_normal
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0) (hx : x ∈ U)
    (hp : ∀ i k, (D i (P k) : ℝ) = fderiv ℝ F x (Pi.single i 1) k)
    (ht : ∀ k, (T k : ℝ) = laplaceBeltramiVec F F x k)
    (i : Fin m) : (fun k => D i (P k)) ⬝ᵥ T = 0 := by
  apply Subtype.ext
  simp only [values_dot,hp,ht, Subfield.coe_zero]
  exact tension_normal_basis hU hF hD hx i

lemma ordinary_sign
    (hp : ∀ i k, (D i (P k) : ℝ) = fderiv ℝ F x (Pi.single i 1) k)
    (ht : ∀ i k, (D i (T k) : ℝ) = fderiv ℝ (laplaceBeltramiVec F F) x (Pi.single i 1) k)
    (hs : ∀ w, fderiv ℝ F x w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) x w ≤ 0)
    (w : Fin m → K) :
    (fun k => ∑ i, w i * D i (P k)) ⬝ᵥ (fun k => ∑ i, w i * D i (T k)) ≤ 0 := by
  change (((fun k => ∑ i, w i * D i (P k)) ⬝ᵥ (fun k => ∑ i, w i * D i (T k)) : K) : ℝ) ≤ 0
  rw [values_dot, values_direction _ hp, values_direction _ ht]
  exact hs _
end NdActual

section NdDual
variable {m n : ℕ} {K : Subfield ℝ}
    {I J : Type} [Fintype I] [Fintype J]
    {D : Fin m → Derivation ℚ K K} {B : I → Fin m → K}
    {E : I → Derivation ℚ K K}

lemma values_deriv_sum (d : Fin m → Derivation ℚ K K) (x : K) :
    (∑ i, d i : Derivation ℚ K K) x = ∑ i, d i x := by
  change Derivation.coeFnAddMonoidHom (∑ i, d i) x = _
  rw [map_sum,Finset.sum_apply]
  rfl

omit [Fintype I] in
lemma make_rows (D : Fin m → Derivation ℚ K K)
    (C : (Fin m → K) →ₗ[K] (I → K)) :
    ∃ B : I → Fin m → K, ∀ a z,
      (∑ i, B a i • D i : Derivation ℚ K K) z = C (fun i => D i z) a := by
  refine ⟨fun a i => C (Pi.single i 1) a,fun a z => ?_⟩
  have h (v : Fin m → K) : v = ∑ i, v i • Pi.single i (1 : K) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; rw [h (fun i => D i z)]
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,
    values_deriv_sum,Derivation.smul_apply,mul_comm]

lemma combine_rows (hE : ∀ a, E a = ∑ i, B a i • D i)
    (w : I → K) (z : K) :
    ∑ a, w a * E a z = ∑ i, (∑ a, w a * B a i) * D i z := by
  simp only [hE,values_deriv_sum,Derivation.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

lemma derive_dot (d : Derivation ℚ K K) (u v : I → K) :
    d (u ⬝ᵥ v) = (fun k => d (u k)) ⬝ᵥ v + u ⬝ᵥ (fun k => d (v k)) := by
  simp only [dotProduct, map_sum, Derivation.leibniz,smul_eq_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma polar_slope (D : Fin m → Derivation ℚ K K) (T P : Fin n → K)
    (hn : ∀ i, (fun a => D i (P a)) ⬝ᵥ T = 0) (i : Fin m) :
    D i (P ⬝ᵥ T) = P ⬝ᵥ (fun a => D i (T a)) := by
  rw [derive_dot, hn,zero_add]

lemma split_dot (e : I ⊕ J ≃ Fin n) (u v : Fin n → K) :
    u ⬝ᵥ v =
    (fun a => u (e (.inl a))) ⬝ᵥ (fun a => v (e (.inl a))) +
    (fun b => u (e (.inr b))) ⬝ᵥ (fun b => v (e (.inr b))) := by
  unfold dotProduct
  rw [← e.sum_comp (fun i => u i * v i),Fintype.sum_sum_type]
end NdDual

section NdPolar
variable {m n : ℕ} {K : Subfield ℝ}
    {I J : Type} [Fintype I] [Fintype J]
    {D : Fin m → Derivation ℚ K K} {B : I → Fin m → K}
    {E : I → Derivation ℚ K K}
variable {P T : Fin n → K}

omit [Fintype I] in
lemma slope_rows (hE : ∀ a, E a = ∑ i, B a i • D i)
    (hn : ∀ i, (fun k => D i (P k)) ⬝ᵥ T = 0) (a : I) :
    E a (P ⬝ᵥ T) = P ⬝ᵥ (fun k => E a (T k)) := by
  simp only [hE,values_deriv_sum,Derivation.smul_apply,smul_eq_mul,
    polar_slope D T P hn]
  simp only [dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

lemma recover_support (e : I ⊕ J ≃ Fin n) (hE : ∀ a, E a = ∑ i, B a i • D i)
    (hn : ∀ i, (fun k => D i (P k)) ⬝ᵥ T = 0) [DecidableEq I]
    (ht : ∀ a b, E a (T (e (.inl b))) = if a = b then 1 else 0) (a : I) :
    E a (P ⬝ᵥ T) - (fun j => P (e (.inr j))) ⬝ᵥ
      (fun j => E a (T (e (.inr j)))) = P (e (.inl a)) := by
  rw [slope_rows hE hn,split_dot e,add_sub_cancel_right]
  simp [dotProduct,ht]

lemma support_descends (b : I → Fin n) (hE : ∀ a, E a = ∑ i, B a i • D i)
    (hn : ∀ i, (fun k => D i (P k)) ⬝ᵥ T = 0)
    (hr : ∀ j i, D i (T j) = ∑ a, E a (T j) * D i (T (b a))) (i : Fin m) :
    D i (P ⬝ᵥ T) = ∑ a, E a (P ⬝ᵥ T) * D i (T (b a)) := by
  rw [polar_slope D T P hn]
  simp only [slope_rows hE hn]
  simp only [dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
  apply Finset.sum_congr rfl
  intro j _
  rw [hr j i,Finset.mul_sum]
  simp only [mul_assoc]

lemma euler_difference (t p : I → K) (Y Z : J → K) (S : K)
    (hs : S = p ⬝ᵥ t + Y ⬝ᵥ Z)
    (hp : ∀ a, E a S - Y ⬝ᵥ (fun j => E a (Z j)) = p a) :
    S - ∑ a, t a * E a S =
      Y ⬝ᵥ (Z - ∑ a, t a • (fun j => E a (Z j))) := by
  have he (a) : E a S = p a + Y ⬝ᵥ (fun j => E a (Z j)) := (sub_eq_iff_eq_add.mp (hp a))
  simp only [he,dotProduct_sub,dotProduct_sum,dotProduct_smul,smul_eq_mul,
    mul_add,Finset.sum_add_distrib]
  rw [show (∑ a, t a * p a) = p ⬝ᵥ t from dotProduct_comm t p]
  linear_combination hs

lemma separate_vector (Y R : J → K) (r : K) (hr : R ⬝ᵥ R ≠ 0)
    (he : r = Y ⬝ᵥ R) :
    ∃ V : J → K, V ⬝ᵥ R = 0 ∧ V + (r / (R ⬝ᵥ R)) • R = Y := by
  refine ⟨Y - (r / (R ⬝ᵥ R)) • R, ?_, sub_add_cancel _ _⟩
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hr,he,sub_self]
end NdPolar

section NdHess
variable {m n : ℕ} {K : Subfield ℝ}
    {I J : Type} [Fintype I] [Fintype J]
    {D : Fin m → Derivation ℚ K K} {B : I → Fin m → K}
    {E : I → Derivation ℚ K K}
variable {P T : Fin n → K}

-- Generalization of the dot-product identity from the other branch.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/86c84c3002e2fd1ed1b5fa879b931d5a26df5fb4/reductions/chen-biharmonic-submanifold-conjecture.R1.H1.R1.lean#L685-L690
lemma square_pair (w : I → K) (u v : I → Fin n → K) :
    (∑ a, ∑ b, w a * w b * (u a ⬝ᵥ v b)) =
    (fun k => ∑ a, w a * u a k) ⬝ᵥ (fun k => ∑ b, w b * v b k) := by
  have h (p : I → Fin n → K) : (fun k => ∑ a, w a * p a k) = ∑ a, w a • p a := by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [h u,h v,sum_dotProduct]
  simp only [dotProduct_sum,smul_dotProduct,dotProduct_smul,smul_eq_mul,mul_assoc,mul_left_comm]

lemma support_hessian (e : I ⊕ J ≃ Fin n) (hE : ∀ a, E a = ∑ i, B a i • D i)
    (hn : ∀ i, (fun k => D i (P k)) ⬝ᵥ T = 0) [DecidableEq I]
    (ht : ∀ a b, E a (T (e (.inl b))) = if a = b then 1 else 0)
    (hs : ∀ w : Fin m → K,
      (fun k => ∑ i, w i * D i (P k)) ⬝ᵥ (fun k => ∑ i, w i * D i (T k)) ≤ 0)
    (w : I → K) :
    (∑ a, ∑ b, w a * w b * (E a (E b (P ⬝ᵥ T)) -
      (fun j => P (e (.inr j))) ⬝ᵥ (fun j => E a (E b (T (e (.inr j))))))) ≤ 0 := by
  have h (a b : I) :
      E a (E b (P ⬝ᵥ T)) - (fun j => P (e (.inr j))) ⬝ᵥ
        (fun j => E a (E b (T (e (.inr j))))) =
      (fun k => E a (P k)) ⬝ᵥ (fun k => E b (T k)) := by
    rw [slope_rows hE hn b,derive_dot,
      split_dot e P (fun k => E a (E b (T k)))]
    have hz : (fun j => E a (E b (T (e (.inl j))))) = (0 : I → K) := by
      funext j
      rw [ht]
      split <;> simp
    rw [hz,dotProduct_zero,zero_add,add_sub_cancel_right]
  simp only [h]
  rw [square_pair w (fun a k => E a (P k)) (fun b k => E b (T k))]
  simp only [combine_rows hE]
  exact hs _
end NdHess

section NdUnify
lemma combine_bounds (u : H1) (v : H2) :
  ∀ a : ℕ, ∃ d : ℕ,
    ∀ (m : ℕ) (I J : Type) [Fintype I] [Fintype J] [DecidableEq I],
    3 ≤ Fintype.card I → m + 2 ≤ Fintype.card I + Fintype.card J →
    Fintype.card I + Fintype.card J ≤ a * Fintype.card I →
    ∀ K : Subfield ℝ, Countable K →
    ∀ (D : Fin m → Derivation ℚ K K) (B : I → Fin m → K)
      (E : I → Derivation ℚ K K) (t : I → K) (Z Y : J → K)
      (S ρ : K) (h : Matrix (Fin m) (Fin m) K),
    let R := Z - ∑ b, t b • (fun j => E b (Z j))
    let A := S - ∑ b, t b * E b S
    A = Y ⬝ᵥ R →
    let p := fun b => E b S - Y ⬝ᵥ (fun j => E b (Z j))
    let g := Matrix.of fun i j =>
      (fun b => D i (p b)) ⬝ᵥ (fun b => D j (p b)) +
      (fun l => D i (Y l)) ⬝ᵥ (fun l => D j (Y l))
    let L := fun u : K => (1 / ρ) * ∑ i, D i (ρ * ∑ j, h i j * D j u)
    (∀ i j u, D i (D j u) = D j (D i u)) →
    (∀ b, E b = ∑ i, B b i • D i) →
    (∀ b c, E b (t c) = if b = c then 1 else 0) →
    (∀ l i, D i (Z l) = ∑ b, E b (Z l) * D i (t b)) →
    (∀ i, D i S = ∑ b, E b S * D i (t b)) →
    (∀ w : I → K, (∑ b, ∑ c, w b * w c *
      (E b (E c S) - Y ⬝ᵥ (fun j => E b (E c (Z j))))) ≤ 0) →
    ρ ≠ 0 → ρ^2 = g.det → g * h = 1 →
    (∀ b, L (t b) = 0) → (∀ j, L (Z j) = 0) →
    (∀ b, L (p b) = t b) → (∀ j, L (Y j) = Z j) →
    Fintype.card I ≤ d := by
  intro a
  obtain ⟨d₁,h₁⟩ := u a
  obtain ⟨d₂,h₂⟩ := v a
  refine ⟨max d₁ d₂, ?_⟩
  intro m I J iI iJ dI hi hj ha K hK D B E t Z Y S ρ h R A he
  by_cases hR : R ⬝ᵥ R = 0
  · have hr := dotProduct_self_eq_zero.mp hR
    have hz : A = 0 := by rw [he,hr,dotProduct_zero]
    intro p g L hc hb ht hd hs hn hρ hdet hh hl hZ hp hY
    exact (h₁ m I J hi hj ha K hK D B E t Z Y S ρ h hr hz
      hc hb ht hd hs hn hρ hdet hh hl hZ hp hY).trans (le_max_left _ _)
  · obtain ⟨V,hV,hY⟩ := separate_vector Y R A hR he
    have h₂' := h₂ m I J hi hj ha K hK D B E t Z V S ρ h hR hV
    rw [show V + (A / (R ⬝ᵥ R)) • R = Y from hY] at h₂'
    intro p g L hc hb ht hd hs hn hρ hdet hh hl hZ hp hy
    exact (h₂' hc hb ht hd hs hn hρ hdet hh hl hZ hp hy).trans (le_max_right _ _)
end NdUnify

section NdSelect
/- Apply the support estimates after selecting independent components
of the harmonic vector. The first position block is recovered from S. -/
set_option maxHeartbeats 800000 in
lemma selected_bound (u : H1) (v : H2) (a : ℕ) :
  ∃ d : ℕ, ∀ (m n : ℕ), m + 2 ≤ n →
    ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] (e : I ⊕ J ≃ Fin n),
    3 ≤ Fintype.card I → n ≤ a * Fintype.card I →
    ∀ K : Subfield ℝ, Countable K →
    ∀ (D : Fin m → Derivation ℚ K K) (P T : Fin n → K)
      (ρ : K) (h : Matrix (Fin m) (Fin m) K),
    let g := Matrix.of fun i j => (fun k => D i (P k)) ⬝ᵥ (fun k => D j (P k))
    let L := fun z : K => (1 / ρ) * ∑ i, D i (ρ * ∑ j, h i j * D j z)
    (∀ i j z, D i (D j z) = D j (D i z)) →
    (∀ i, (fun k => D i (P k)) ⬝ᵥ T = 0) →
    (∀ w : Fin m → K,
      (fun k => ∑ i, w i * D i (P k)) ⬝ᵥ (fun k => ∑ i, w i * D i (T k)) ≤ 0) →
    ρ ≠ 0 → ρ^2 = g.det → g * h = 1 →
    (∀ k, L (P k) = T k) → (∀ k, L (T k) = 0) →
    ∀ (B : I → Fin m → K) (E : I → Derivation ℚ K K),
    (∀ b, E b = ∑ i, B b i • D i) →
    (∀ b c, E b (T (e (.inl c))) = if b = c then 1 else 0) →
    (∀ j i, D i (T j) = ∑ b, E b (T j) * D i (T (e (.inl b)))) →
    Fintype.card I ≤ d := by
  obtain ⟨d,hd⟩ := combine_bounds u v a
  refine ⟨d,?_⟩
  intro m n hmn I J iI iJ dI e hi ha K hK D P T ρ h g L hc hn hs hρ hdet hh hl ht B E hE he hr
  let t := fun b => T (e (.inl b))
  let Z := fun j => T (e (.inr j))
  let Y := fun j => P (e (.inr j))
  let p := fun b => P (e (.inl b))
  let S := P ⬝ᵥ T
  have hcard : Fintype.card I + Fintype.card J = n := by
    rw [← Fintype.card_sum,Fintype.card_congr e,Fintype.card_fin]
  have hp : (fun b => E b S - Y ⬝ᵥ (fun j => E b (Z j))) = p :=
    funext (recover_support e hE hn he)
  have hx := euler_difference (E := E) t p Y Z S (split_dot e P T) (congrFun hp)
  have hbound := hd m I J hi (hmn.trans_eq hcard.symm) (hcard.trans_le ha)
    K hK D B E t Z Y S ρ h hx
  dsimp only at hbound
  have hp' (b) : E b S - Y ⬝ᵥ (fun j => E b (Z j)) = p b := congrFun hp b
  simp only [hp'] at hbound
  have hg : (Matrix.of fun i j =>
      (fun b => D i (p b)) ⬝ᵥ (fun b => D j (p b)) +
      (fun l => D i (Y l)) ⬝ᵥ (fun l => D j (Y l))) = g := by
    apply Matrix.ext
    intro i j
    exact (split_dot e (fun k => D i (P k)) (fun k => D j (P k))).symm
  rw [hg] at hbound
  exact hbound hc hE he (fun j => hr (e (.inr j)))
    (support_descends (fun b => e (.inl b)) hE hn hr)
    (support_hessian e hE hn he hs) hρ hdet hh
    (fun b => ht (e (.inl b))) (fun j => ht (e (.inr j)))
    (fun b => hl (e (.inl b))) (fun j => hl (e (.inr j)))
end NdSelect

section NdBound
lemma field_test_bound (u : H1) (v : H2) (a : ℕ) :
  ∃ d : ℕ, ∀ (m n : ℕ), m + 2 ≤ n →
    ∀ K : Subfield ℝ, Countable K →
    ∀ (D : Fin m → Derivation ℚ K K) (P T : Fin n → K)
      (ρ : K) (h : Matrix (Fin m) (Fin m) K),
    let g := Matrix.of fun i j => (fun k => D i (P k)) ⬝ᵥ (fun k => D j (P k))
    let L := fun z : K => (1 / ρ) * ∑ i, D i (ρ * ∑ j, h i j * D j z)
    (∀ i j z, D i (D j z) = D j (D i z)) →
    (∀ i, (fun k => D i (P k)) ⬝ᵥ T = 0) →
    (∀ w : Fin m → K,
      (fun k => ∑ i, w i * D i (P k)) ⬝ᵥ (fun k => ∑ i, w i * D i (T k)) ≤ 0) →
    ρ ≠ 0 → ρ^2 = g.det → g * h = 1 →
    (∀ k, L (P k) = T k) → (∀ k, L (T k) = 0) →
    ∀ (r : ℕ), n ≤ a * r → ∀ A : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ),
      (∀ i k, (D i (T k) : ℝ) = A (Pi.single i 1) k) →
    ∀ (X : Fin r → Fin m → ℝ) (W : Fin r → Fin n → ℝ),
      (Matrix.of fun i j => A (X i) ⬝ᵥ W j).det ≠ 0 → r ≤ d := by
  classical
  obtain ⟨d,hd⟩ := selected_bound u v a
  refine ⟨max 2 d,?_⟩
  intro m n hmn K hK D P T ρ h g L hc hn hs hρ hdet hh hl ht r ha A hA X W hm
  by_cases hr : r ≤ 2
  · exact hr.trans (le_max_left _ _)
  let z := fun j i => D i (T j)
  obtain ⟨I,iI,dI,f,C,hf,hhC,hrec⟩ := harmonic_columns z
  have hk := test_rank z f C hrec A hA X W hm
  have hi : 3 ≤ Fintype.card I := le_trans (by omega : 3 ≤ r) hk
  have ha' := ha.trans (Nat.mul_le_mul_left a hk)
  let J := {k : Fin n // k ∉ range f}
  let e : I ⊕ J ≃ Fin n := (Equiv.sumCongr (Equiv.ofInjective f hf)
    (Equiv.refl J)).trans (Equiv.sumCompl (fun k => k ∈ range f))
  obtain ⟨B,hB⟩ := make_rows D C
  let E := fun b => ∑ i, B b i • D i
  have he (b c : I) : E b (T (f c)) = if b = c then 1 else 0 := by
    change (∑ i, B b i • D i : Derivation ℚ K K) _ = _
    rw [hB]
    change C (z (f c)) b = _
    rw [hhC,Pi.single_apply]
  have hre (j i) : D i (T j) = ∑ b, E b (T j) * D i (T (f b)) := by
    simp only [E,hB]
    exact hrec j i
  have hb := hd m n hmn I J e hi ha' K hK D P T ρ h hc hn hs hρ hdet hh hl ht
    B E (fun _ => rfl) he hre
  exact (hk.trans hb).trans (le_max_right _ _)
end NdBound

theorem main : H1 → H2 → OMA.R_chen_biharmonic_submanifold_conjecture_R1.H2 := by
  intro u v a _ha
  obtain ⟨d,hd⟩ := field_test_bound u v (a * a)
  refine ⟨a * d,?_⟩
  intro m n _hm hL hmn hn x F U T A R hF hD hB _hb hs _hr c q _hc hq r X he _hu _ht hw
  by_contra! hfail
  have hsize : n ≤ a * a * r := hn.trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left a hfail.le)
  have hU : IsOpen U := Metric.isOpen_ball
  have hapos : 0 < (a : ℝ) := by exact_mod_cast Nat.lt_of_succ_le _ha
  have hx : x ∈ U := Metric.mem_ball_self (inv_pos.mpr hapos)
  have hq' : q ≠ 0 := by
    rintro rfl
    norm_num at hq
  obtain ⟨W,hW⟩ := open_test (hF.contDiffAt (hU.mem_nhds hx)) (hD x hx) c q hq' X he hw
  obtain ⟨V,hsub,hV,hxV⟩ := mem_nhds_iff.mp (hW.and (hU.eventually_mem hx))
  have hv : V ⊆ U := fun _ hy => (hsub hy).2
  have hF' := hF.mono hv
  have hD' := fun y (hy : y ∈ V) => hD y (hv hy)
  obtain ⟨y,K,D,p,t,ρ,h,hy,hK,comm,hp,ht,htv,hρ,hh,hl,hz⟩ :=
    chart_values hV ⟨x,hxV⟩ hF' hD' (fun y hy => hB y (hv hy))
  obtain ⟨hr,hdet,hi⟩ := ordinary_metric (hD' y hy) hp hρ hh
  have hnormal := ordinary_normal hV hF' hD' hy hp htv
  have hsign := ordinary_sign hp ht (hs y (hv hy))
  have hsmall := hd m n hmn K hK D p t ρ h comm hnormal hsign hr hdet hi hl hz
    r hsize (R y) ht X W (hsub hy).1
  exact hfail.not_ge ((Nat.mul_le_mul_left a hsmall).trans hL)

end OMA.R_chen_biharmonic_submanifold_conjecture_R1_H2_R1
