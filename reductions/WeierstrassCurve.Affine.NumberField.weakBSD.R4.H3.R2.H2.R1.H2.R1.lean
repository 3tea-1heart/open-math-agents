import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R2.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R2.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H2_R1_H2_R1

/-
A test on pairs of order-two classes.

Finite descent supplies the first input. For the second it suffices
to detect one member of each independent pair by a biadditive form
with values in ℚ/ℤ. A nondegenerate Cassels–Tate pairing would suffice.
We require neither a single common pairing nor detection of every
individual nonzero class. The detection input remains to be proved.

The cohomology argument below proves that the second argument of
every such test has finite order. Only the two-part of this order
matters. Taking a common threshold over the finite set of pairs
shows that eventually at most one nonzero class can still lift.
The growth factor is then at most two. If the first such threshold
is N and the layer there has size s, a sufficient further depth is
max(0, floor(log₂ s) + 1 − 2N).

For background on the pairing see the section on Brauer classes in
OpenAI, Finiteness of Tate–Shafarevich groups of abelian varieties
over number fields (December 19, 2026). No external theorem is assumed
beyond the two hypotheses below.
-/

open Filter

/-- Finite descent. An accepted proof of precisely this input is in
proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R2.H2.lean. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- Pairwise separation in the split case, with no bound on the
auxiliary class and no reference to higher layers. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (∃ i : K, i ^ 2 = -1) →
    (∃ e₁ e₂ e₃ u v w : K,
      u ^ 2 = e₁ - e₂ ∧ v ^ 2 = e₁ - e₃ ∧ w ^ 2 = e₂ - e₃ ∧ ∀ x : K,
      4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 4 * (x - e₁) * (x - e₂) * (x - e₃)) →
    ∀ x y : E.tateShafarevich, (2 : ℕ) • x = 0 → (2 : ℕ) • y = 0 →
      x ≠ 0 → y ≠ 0 → x ≠ y →
      ∃ (b : E.tateShafarevich →+ E.tateShafarevich →+ AddCircle (1 : ℚ))
        (z : E.tateShafarevich), b x z ≠ 0 ∨ b y z ≠ 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/68f6104065361d7faed892f2ecf90839efd7c02f/proofs/WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R2.H2.lean#L3311-L3516
-- Cocycles and coboundaries adapted from the accepted proof by @tugayabdulla
-- crediting @carterleffen. Apache-2.0. Inlined the cochain evaluation and cokernel.
namespace Averaging

open CategoryTheory Limits
universe u v w

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

theorem d_iCycles (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

theorem iCycles_toCycles (b : K.X i) :
    K.iCycles (i + 1) (K.toCycles i (i + 1) b) = K.d i (i + 1) b :=
  ConcreteCategory.congr_hom (K.toCycles_i i (i + 1)) b

theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i + 1)) b

theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) := by
  let e' := IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))
  have he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
      (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]
end Complex

section Rep

open TopRep ContRepresentation ContinuousCohomology

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (X : TopRep k G)

theorem inv₁ (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

theorem d₀_apply (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

theorem d₁_apply (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

variable {X}

theorem continuous_inhom (z : cocycles X 1) : Continuous ((((homogeneousCochains X).iCycles 1 z).1 1)) :=
  (((homogeneousCochains X).iCycles 1 z).1 1).continuous

theorem cochain_eq (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y = (((homogeneousCochains X).iCycles 1 z).1 1) y - (((homogeneousCochains X).iCycles 1 z).1 1) x := by
  have h := d_iCycles (homogeneousCochains X) 1 z
  have h2 := d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  show _ = ((homogeneousCochains X).iCycles 1 z).1 1 y - ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact (sub_eq_zero.mp h2.symm)

/-- `inhom z` is a crossed homomorphism. -/
theorem inhom_mul (z : cocycles X 1) (σ τ : G) :
    (((homogeneousCochains X).iCycles 1 z).1 1) (σ * τ) = (((homogeneousCochains X).iCycles 1 z).1 1) σ + X.ρ σ ((((homogeneousCochains X).iCycles 1 z).1 1) τ) := by
  have h1 := cochain_eq z σ (σ * τ)
  have h2 := inv₁ X ((homogeneousCochains X).iCycles 1 z) σ σ (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  rw [h1] at h2
  show _ = _ + X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ)
  rw [h2]
  abel
theorem inhom_nsmul (n : ℕ) (z : cocycles X 1) (σ : G) :
    (((homogeneousCochains X).iCycles 1 (n • z)).1 1) σ = n • (((homogeneousCochains X).iCycles 1 z).1 1) σ := by
  show ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ = _
  rw [map_nsmul]
  rfl

/-- A cycle with principal inhomogeneous cocycle has vanishing class. The degree-zero cochain
`σ ↦ σ a` is continuous because it equals `inhom z + a`. -/
theorem π_eq_zero_of_inhom (z : cocycles X 1) (a : X) (h : ∀ σ, (((homogeneousCochains X).iCycles 1 z).1 1) σ = X.ρ σ a - a) :
    π X 1 z = 0 := by
  let f : C(G, X) := ((homogeneousCochains X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by
    show (((homogeneousCochains X).iCycles 1 z).1 1) σ + a = _
    rw [h σ]
    abel
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    show X.ρ g (f (g⁻¹ * x)) = f x
    have hm : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by
      rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [hf, hf, hm, mul_inv_cancel_left]
  let b : (homogeneousCochains X).X 0 := ⟨f, hmem⟩
  have hb : (homogeneousCochains X).toCycles 0 1 b = z := by
    apply iCycles_injective
    rw [iCycles_toCycles (homogeneousCochains X) 0 b]
    apply Subtype.ext
    ext x y
    rw [cochain_eq z x y, h, h]
    refine (d₀_apply X b x y).trans ?_
    show f y - f x = _
    rw [hf, hf]
    abel
  rw [← hb]
  exact homologyπ_toCycles _ 0 b

theorem π_one_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  homologyπ_surjective (homogeneousCochains X) 0 x

/-- The affine action on the finite image permutes it. Summing gives a coboundary. -/
lemma finite_sum_principal (X : TopRep k G) (c : G → X)
    (hc : ∀ g h, c (g * h) = c g + X.ρ g (c h))
    (hf : (Set.range c).Finite) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ a : X, ∀ g : G, n • c g = X.ρ g a - a := by
  classical
  let S := hf.toFinset
  have mem (x : X) : x ∈ S ↔ ∃ g, c g = x := hf.mem_toFinset
  have hpos : S.Nonempty := ⟨c 1, (mem _).mpr ⟨1,rfl⟩⟩
  refine ⟨S.card, (Finset.card_pos.mpr hpos).ne', -(∑ x ∈ S, x), ?_⟩
  intro g
  have hs : ∑ x ∈ S, (c g + X.ρ g x) = ∑ x ∈ S, x := by
    apply Finset.sum_bij (fun x _ => c g + X.ρ g x)
    · intro x hx
      obtain ⟨h, rfl⟩ := (mem x).mp hx
      exact (mem _).mpr ⟨g*h, hc g h⟩
    · intro x hx y hy he
      have h := congrArg (X.ρ g⁻¹) (add_left_cancel he)
      have key (t : X) : X.ρ g⁻¹ (X.ρ g t) = t := by
        change (X.ρ g⁻¹ * X.ρ g) t = t
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      exact (key x).symm.trans (h.trans (key y))
    · intro y hy
      obtain ⟨h, rfl⟩ := (mem y).mp hy
      refine ⟨c (g⁻¹ * h), (mem _).mpr ⟨_, rfl⟩, ?_⟩
      rw [← hc, mul_inv_cancel_left]
    · intro _ _
      rfl
  rw [Finset.sum_add_distrib, Finset.sum_const, ← map_sum] at hs
  rw [map_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  exact eq_sub_of_add_eq hs

/-- First continuous cohomology of a compact group with discrete coefficients is torsion. -/
lemma torsion_H_one (X : TopRep k G) [CompactSpace G] [DiscreteTopology X]
    (x : continuousCohomology 1 X) : ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  obtain ⟨z, rfl⟩ := π_one_surjective X x
  obtain ⟨n, hn, a, ha⟩ := finite_sum_principal X _ (inhom_mul z)
    (isCompact_range (continuous_inhom z)).finite_of_discrete
  refine ⟨n, hn, ?_⟩
  rw [← map_nsmul (ConcreteCategory.hom (π X 1)) n z]
  apply π_eq_zero_of_inhom (n • z) a
  intro σ
  rw [inhom_nsmul]
  exact ha σ

end Rep
end Averaging

/-- Compactness and the discrete topology suffice for every class, including
those in the intersection of the local restriction kernels. -/
lemma sha_torsion {K : Type} [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K) (x : E.tateShafarevich) :
    ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  have : CompactSpace (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have : DiscreteTopology (WeierstrassCurve.Affine.galoisRepresentation E).V :=
    ⟨(WeierstrassCurve.Affine.galoisRepresentation E).hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
  obtain ⟨n, hn, he⟩ := Averaging.torsion_H_one.{0, 0, 0}
    (WeierstrassCurve.Affine.galoisRepresentation E) x.val
  exact ⟨n, hn, Subtype.ext he⟩

section

variable {A : Type*} [AddCommGroup A]

/-- Strip the odd part from the order of the test class. -/
lemma character_kills_deep {G : Type*} [AddCommGroup G] (b : A →+ A →+ G) (z : A)
    (d : ℕ) (hd : d ≠ 0) (hz : d • z = 0) :
    ∀ᶠ n : ℕ in atTop, ∀ x : A, (2 : ℕ) • x = 0 →
      (∃ t : A, (2 ^ n : ℕ) • t = x) → b x z = 0 := by
  obtain ⟨k, r, hr, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd
  filter_upwards [eventually_ge_atTop k] with n hn
  intro x hx h
  obtain ⟨t, rfl⟩ := h
  have hodd : r • (2 ^ n • t) = 2 ^ n • t := by
    obtain ⟨j, rfl⟩ := hr
    rw [add_smul, mul_comm 2 j, mul_smul, hx, smul_zero, one_smul, zero_add]
  have hb : (2 ^ n * r) • z = 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm k i, pow_add, mul_assoc, mul_smul, hz, smul_zero]
  rw [← hodd, ← mul_smul, mul_comm r, map_nsmul, AddMonoidHom.smul_apply, ← map_nsmul, hb,
    map_zero]

lemma uniform_lifts
    (hfin : Finite {x : A // (2 : ℕ) • x = 0})
    (hsep : ∀ x y : A, (2 : ℕ) • x = 0 → (2 : ℕ) • y = 0 →
      x ≠ 0 → y ≠ 0 → x ≠ y →
      ∃ (b : A →+ A →+ AddCircle (1 : ℚ)) (z : A) (d : ℕ),
        d ≠ 0 ∧ d • z = 0 ∧ (b x z ≠ 0 ∨ b y z ≠ 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : A, (2 : ℕ) • x = 0 → (2 : ℕ) • y = 0 →
      (∃ t : A, 2 ^ n • t = x) → (∃ t : A, 2 ^ n • t = y) →
      x ≠ 0 → y ≠ 0 → x = y := by
  let T := {x : A // (2 : ℕ) • x = 0}
  have h : ∀ᶠ n : ℕ in atTop, ∀ x y : T, (∃ t : A, 2 ^ n • t = x.val) →
      (∃ t : A, 2 ^ n • t = y.val) → x.val ≠ 0 → y.val ≠ 0 → x.val = y.val := by
    apply eventually_all.mpr
    intro x
    apply eventually_all.mpr
    intro y
    by_cases hx : x.val = 0
    · exact Eventually.of_forall fun _ _ _ hn => (hn hx).elim
    by_cases hy : y.val = 0
    · exact Eventually.of_forall fun _ _ _ _ hn => (hn hy).elim
    by_cases he : x.val = y.val
    · exact Eventually.of_forall fun _ _ _ _ _ => he
    obtain ⟨b, z, d, hd, hz, hit⟩ := hsep x y x.property y.property hx hy he
    filter_upwards [character_kills_deep b z d hd hz] with n hkill
    intro u v _ _
    exact (hit.elim (fun h => h (hkill x x.property u))
      (fun h => h (hkill y y.property v))).elim
  filter_upwards [h] with n hn
  intro x y hx hy
  exact hn ⟨x,hx⟩ ⟨y,hy⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/pull/264619
-- The doubling map and kernel computation follow @Eloitor's layer_profile in the parent.
/-- Record just the zero or nonzero bit of the image under multiplication by two to the n. -/
lemma twofold {n : ℕ} (h : ∀ x y : A, (2 : ℕ) • x = 0 → (2 : ℕ) • y = 0 →
      (∃ t : A, 2 ^ n • t = x) → (∃ t : A, 2 ^ n • t = y) →
      x ≠ 0 → y ≠ 0 → x = y) :
    Nat.card {x : A // (2 ^ (n+1) : ℕ) • x = 0} ≤
      2 * Nat.card {x : A // (2 ^ n : ℕ) • x = 0} := by
  classical
  let K (i : ℕ) := (nsmulAddMonoidHom (α := A) (2 ^ i)).ker
  let f := (nsmulAddMonoidHom (α := A) (2 ^ n)).comp (K (n+1)).subtype
  have hstep : K n ≤ K (n+1) := by
    intro x hx
    change 2 ^ n • x = 0 at hx
    change 2 ^ (n+1) • x = 0
    rw [pow_succ', mul_smul, hx, smul_zero]
  have spec (x : f.range) : (2 : ℕ) • x.val = 0 ∧ ∃ t : A, 2 ^ n • t = x.val := by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨?_, y, hy⟩
    rw [← hy]
    change 2 • (2 ^ n • (y : A)) = 0
    rw [← mul_smul, ← pow_succ']
    exact y.property
  have hi : Function.Injective (fun x : f.range => decide (x.val = 0)) := by
    intro x y hxy
    apply Subtype.ext
    by_cases hx : x.val = 0
    · have hy : y.val = 0 := by simpa [hx] using hxy.symm
      exact hx.trans hy.symm
    have hy : y.val ≠ 0 := by simpa [hx] using hxy.symm
    exact h x y (spec x).1 (spec y).1 (spec x).2 (spec y).2 hx hy
  have hcard : Nat.card f.range ≤ 2 := by
    simpa using Nat.card_le_card_of_injective _ hi
  have hk : Nat.card f.ker = Nat.card (K n) :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hstep).toEquiv
  have hm := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, hk, mul_comm] at hm
  change Nat.card (K (n+1)) ≤ 2 * Nat.card (K n)
  exact hm.symm.le.trans (Nat.mul_le_mul_right _ hcard)

/-- An explicit bound on the extra depth needed to get a strict inequality. -/
lemma gain {s : ℕ → ℕ} {N : ℕ}
    (h : ∀ i, N ≤ i → s (i+1) ≤ 2 * s i) :
    let k := Nat.log 2 (s N) + 1 - 2 * N
    s (N+k) < 4 ^ (N+k) := by
  have bound (j : ℕ) : s (N+j) ≤ 2 ^ j * s N := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, pow_succ', mul_assoc]
      exact (h _ (by omega)).trans (Nat.mul_le_mul_left 2 ih)
  intro k
  have hlog : s N < 2 ^ (2 * N + k) := by
    apply Nat.lt_pow_of_log_lt (by decide)
    unfold k
    omega
  have hpow : 2 ^ k * 2 ^ (2 * N + k) = 4 ^ (N + k) := by
    rw [← pow_add, show k + (2 * N + k) = 2 * (N+k) by omega, pow_mul]
    rfl
  rw [← hpow]
  exact lt_of_le_of_lt (bound k) (Nat.mul_lt_mul_of_pos_left hlog (by positivity))

end

lemma strict_layer {A : Type*} [AddCommGroup A]
    (hfin : Finite {x : A // (2 : ℕ) • x = 0})
    (hpos : ∀ n : ℕ, 0 < Nat.card {x : A // (2 ^ n : ℕ) • x = 0})
    (hsep : ∀ x y : A, (2 : ℕ) • x = 0 → (2 : ℕ) • y = 0 →
      x ≠ 0 → y ≠ 0 → x ≠ y →
      ∃ (b : A →+ A →+ AddCircle (1 : ℚ)) (z : A) (d : ℕ),
        d ≠ 0 ∧ d • z = 0 ∧ (b x z ≠ 0 ∨ b y z ≠ 0)) :
    ∃ m : ℕ, 0 < Nat.card {x : A // (2 ^ m : ℕ) • x = 0} ∧
      Nat.card {x : A // (2 ^ m : ℕ) • x = 0} < 4 ^ m := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (uniform_lifts hfin hsep)
  let s (n : ℕ) := Nat.card {x : A // (2 ^ n : ℕ) • x = 0}
  have hstep (n : ℕ) (hn : N ≤ n) : s (n+1) ≤ 2 * s n := twofold (hN n hn)
  exact ⟨_, hpos _, gain hstep⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H2_R1.H2 := by
  intro hfin hsep K _ _ _ E _ hi hs
  have hf := hfin K E
  obtain ⟨_, _, _, hpos, _⟩ :=
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H2_R1.layer_profile hf
  refine strict_layer hf hpos ?_
  intro x y hx hy hnx hny hxy
  obtain ⟨b, z, hit⟩ := hsep K E hi hs x y hx hy hnx hny hxy
  obtain ⟨d, hd, hz⟩ := sha_torsion E z
  exact ⟨b, z, d, hd, hz, hit⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H2_R1_H2_R1
