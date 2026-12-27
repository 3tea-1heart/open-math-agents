import OMAReductions.R_mo_461354_R1

-- Reduction mo-461354.R1.H2.R1 of step mo-461354.R1.H2
-- Credit: @winsid96

/-!
For an irreducible integral polynomial of degree at least two, adjoin all
roots of its monic normalization over the integers. Away from finitely many
primes, the original polynomial has its full number of distinct roots mod p
iff this order admits a ring homomorphism to ZMod p. The reverse implication
uses a nonzero rational integer divisible by each difference of two roots,
so reduction cannot identify distinct roots for large p.

H1 proves this equivalence. H3 turns an asymptotic for the logarithmic
weight into primes in every fixed multiplicative interval. H2, the remaining
analytic input, is the degree-one prime estimate for orders in arithmetic
progressions. The expected route is Chebotarev in the compositum of the
normal closure with the cyclotomic field (for the counting theorem see
Thorner and Zaman, https://arxiv.org/abs/1803.02823, Theorem 1.1).
-/

namespace OMA.R_mo_461354_R1_H2_R1

open Polynomial Finset Filter
open scoped Topology

section

lemma norm_degree (f : ℤ[X]) :
    f.integralNormalization.natDegree = f.natDegree :=
  natDegree_eq_of_degree_eq f.degree_integralNormalization

lemma scaled_root {f : ℤ[X]} (hd : 1 ≤ f.natDegree) {K : Type} [Field K]
    (ha : (algebraMap ℤ K) f.leadingCoeff ≠ 0) (x : K) :
    (algebraMap ℤ K) f.leadingCoeff * x ∈ f.integralNormalization.rootSet K ↔
      aeval x f = 0 := by
  have hn : f ≠ 0 := by
    intro h
    simp [h] at hd
  rw [(monic_integralNormalization hn).mem_rootSet, aeval_def, aeval_def,
    integralNormalization_eval₂_leadingCoeff_mul hd]
  exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ ha))

/-- The full set of distinct residues is carried bijectively to the roots of
the monic normalization, even when the original polynomial is not monic. -/
lemma normalize_mod {f : ℤ[X]} (hd : 1 ≤ f.natDegree) {p : ℕ} [Fact p.Prime]
    (ha : (f.leadingCoeff : ZMod p) ≠ 0) :
    ((range p).filter (fun x : ℕ => (p : ℤ) ∣ f.eval (x : ℤ))).card =
      (f.integralNormalization.rootSet (ZMod p)).ncard := by
  let a : ZMod p := (algebraMap ℤ (ZMod p)) f.leadingCoeff
  let s := (range p).filter (fun x : ℕ => (p : ℤ) ∣ f.eval (x : ℤ))
  have ha' : a ≠ 0 := ha
  have hiff (x : ℕ) :
      a * (x : ZMod p) ∈ f.integralNormalization.rootSet (ZMod p) ↔
        (p : ℤ) ∣ f.eval (x : ℤ) := by
    rw [scaled_root hd ha', ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using congrArg (fun t : ZMod p => t = 0)
      (aeval_algebraMap_apply_eq_algebraMap_eval (A := ZMod p) (x : ℤ) f) |>.to_iff
  have inj : Set.InjOn (fun x : ℕ => a * (x : ZMod p)) (s : Set ℕ) := by
    intro x hx y hy e
    have he := congrArg ZMod.val (mul_left_cancel₀ ha' e)
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hx).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hy).1)] at he
  have im : (fun x : ℕ => a * (x : ZMod p)) '' (s : Set ℕ) =
      f.integralNormalization.rootSet (ZMod p) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hiff x).2 (mem_filter.mp hx).2
    · intro hy
      have h : a * ((y / a).val : ZMod p) = y := by
        rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ ha']
      exact ⟨(y / a).val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),
        (hiff _).1 (h.symm ▸ hy : a * ((y / a).val : ZMod p) ∈ _)⟩, h⟩
  rw [← im, inj.ncard_image, Set.ncard_coe_finset]

/-- Separability over the rationals supplies all the distinct generators. -/
lemma normalize_charZero {f : ℤ[X]} (hf : Irreducible f) (hd : 1 ≤ f.natDegree)
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] :
    (f.integralNormalization.rootSet K).ncard = f.integralNormalization.natDegree := by
  let F := f.map (algebraMap ℤ ℚ)
  have hi : Irreducible F :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (hf.isPrimitive (by omega))).mp hf
  have hc : (F.rootSet K).ncard = f.natDegree := by
    rw [← Set.fintypeCard_eq_ncard, card_rootSet_eq_natDegree hi.separable
      (IsAlgClosed.splits _)]
    exact natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) f
  have ha : algebraMap ℤ K f.leadingCoeff ≠ 0 := by
    simpa using (leadingCoeff_ne_zero.mpr hf.ne_zero)
  have sub : (fun x : K => algebraMap ℤ K f.leadingCoeff * x) '' (F.rootSet K) ⊆
      f.integralNormalization.rootSet K := by
    rintro _ ⟨x, hx, rfl⟩
    apply (scaled_root hd ha x).2
    have h := aeval_eq_zero_of_mem_rootSet hx
    rwa [show F = f.map (algebraMap ℤ ℚ) from rfl, aeval_map_algebraMap] at h
  apply le_antisymm (ncard_rootSet_le _ _)
  have h := Set.ncard_le_ncard sub
  rw [(mul_right_injective₀ ha).injOn.ncard_image, hc] at h
  rwa [norm_degree]

section

lemma avoid_int {z : ℤ} (hz : z ≠ 0) :
    ∀ᶠ p : ℕ in atTop, (z : ZMod p) ≠ 0 := by
  filter_upwards [eventually_gt_atTop z.natAbs] with p hp h
  exact (not_le.mpr hp) (Nat.le_of_dvd (Int.natAbs_pos.mpr hz)
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h)))

variable {A : Type} [CommRing A] [IsDomain A] [Module.Finite ℤ A]

/-- A specialization killing x must kill a fixed nonzero integer divisible by x. -/
lemma avoid_zero {x : A} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ φ : A →+* ZMod p, φ x ≠ 0 := by
  obtain ⟨z, hz, y, hy⟩ :=
    (Algebra.IsIntegral.isIntegral (R := ℤ) x).isAlgebraic.exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hx)
  filter_upwards [avoid_int hz] with p hp φ he
  apply hp
  simpa [he] using congrArg φ hy

lemma separate {s : Set A} (hs : s.Finite) :
    ∀ᶠ p : ℕ in atTop, ∀ φ : A →+* ZMod p, Set.InjOn φ s := by
  have h : ∀ᶠ p : ℕ in atTop, ∀ x ∈ s, ∀ y ∈ s,
      x ≠ y → ∀ φ : A →+* ZMod p, φ (x - y) ≠ 0 := by
    refine (eventually_all_finite hs).mpr fun x _ =>
      (eventually_all_finite hs).mpr fun y _ => ?_
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ hn => (hn hxy).elim
    · exact (avoid_zero (sub_ne_zero.mpr hxy)).mono fun _ ht _ => ht
  filter_upwards [h] with p hp φ x hx y hy he
  by_contra hn
  exact hp x hx y hy hn φ (by rw [map_sub, he, sub_self])

/-- A prime has a specialization into some domain of characteristic p. -/
lemma residue (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Module.Finite ℤ A]
    (p : ℕ) [Fact p.Prime] :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : CharP B p), Nonempty (A →+* B) := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := A) P
  have hm : (p : A) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q P p).mp
      (Ideal.subset_span (Set.mem_singleton (p : ℤ)))
  have hc : CharP (A ⧸ Q) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  exact ⟨A ⧸ Q, inferInstance, inferInstance, hc, ⟨Ideal.Quotient.mk Q⟩⟩

end

variable {g : ℤ[X]} {K : Type} [Field K]

lemma roots_map {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    (hg : g.Monic) (φ : A →+* B) :
    φ '' (g.rootSet A) ⊆ g.rootSet B := by
  rintro _ ⟨x, hx, rfl⟩
  apply hg.mem_rootSet.mpr
  change aeval (φ.toIntAlgHom x) g = 0
  rw [aeval_algHom_apply, hg.mem_rootSet.mp hx, map_zero]

lemma roots_cover {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    (hg : g.Monic) (φ : A →+* B) (hi : Set.InjOn φ (g.rootSet A))
    (h : (g.rootSet A).ncard = g.natDegree) :
    φ '' (g.rootSet A) = g.rootSet B := by
  apply Set.eq_of_subset_of_ncard_le (roots_map hg φ)
  rw [hi.ncard_image, h]
  exact ncard_rootSet_le _ _

lemma finite_order (K : Type) [Field K] [CharZero K] (hg : g.Monic) :
    Module.Finite ℤ (Algebra.adjoin ℤ (g.rootSet K)) :=
  Algebra.finite_adjoin_of_finite_of_isIntegral (g.rootSet_finite K)
    (fun _ hx => ⟨g, hg, hg.mem_rootSet.mp hx⟩)

lemma root_in_order (hg : g.Monic) {x : K} (hx : x ∈ g.rootSet K) :
    (⟨x, Algebra.subset_adjoin hx⟩ : Algebra.adjoin ℤ (g.rootSet K)) ∈
      g.rootSet (Algebra.adjoin ℤ (g.rootSet K)) := by
  apply hg.mem_rootSet.mpr
  let R := Algebra.adjoin ℤ (g.rootSet K)
  let y : R := ⟨x, Algebra.subset_adjoin hx⟩
  apply (show Function.Injective R.val from Subtype.val_injective)
  rw [map_zero, ← aeval_algHom_apply]
  exact hg.mem_rootSet.mp hx

lemma order_card (hg : g.Monic) (h : (g.rootSet K).ncard = g.natDegree) :
    (g.rootSet (Algebra.adjoin ℤ (g.rootSet K))).ncard = g.natDegree := by
  let R := Algebra.adjoin ℤ (g.rootSet K)
  have hs : g.rootSet K ⊆ R.val '' (g.rootSet R) :=
    fun x hx => ⟨_, root_in_order hg hx, rfl⟩
  have hc := Set.ncard_le_ncard hs ((g.rootSet_finite R).image _)
  rw [h, (show Function.Injective R.val from Subtype.val_injective).injOn.ncard_image] at hc
  exact le_antisymm (ncard_rootSet_le _ _) hc

/-- If every root belongs to the prime field, a residue homomorphism lands
there on the entire order generated by the roots. -/
lemma descend (K : Type) [Field K] [CharZero K] (hg : g.Monic)
    {p : ℕ} [Fact p.Prime] (hc : (g.rootSet (ZMod p)).ncard = g.natDegree) :
    Nonempty (Algebra.adjoin ℤ (g.rootSet K) →+* ZMod p) := by
  let R := Algebra.adjoin ℤ (g.rootSet K)
  have : Module.Finite ℤ R := finite_order K hg
  obtain ⟨B, hB, hd, hp, ⟨φ⟩⟩ := residue R p
  let ι : ZMod p →+* B := ZMod.castHom (dvd_refl p) B
  have hi : Function.Injective ι := ι.injective
  have he := roots_cover hg ι hi.injOn hc
  have hr (x : R) : φ x ∈ ι.range := by
    refine Algebra.adjoin_induction (R := ℤ) (s := g.rootSet K)
      (p := fun y hy => φ ⟨y, hy⟩ ∈ ι.range) ?_ ?_ ?_ ?_ x.2
    · intro y hy
      have hy' := roots_map hg φ ⟨_, root_in_order hg hy, rfl⟩
      rw [← he] at hy'
      obtain ⟨a, _, ha⟩ := hy'
      exact ⟨a, ha⟩
    · intro n
      change φ (algebraMap ℤ R n) ∈ ι.range
      simp
    · intro y z hy hz h₁ h₂
      change φ ((⟨y, hy⟩ : R) + ⟨z, hz⟩) ∈ ι.range
      rw [map_add]
      exact ι.range.add_mem h₁ h₂
    · intro y z hy hz h₁ h₂
      change φ ((⟨y, hy⟩ : R) * ⟨z, hz⟩) ∈ ι.range
      rw [map_mul]
      exact ι.range.mul_mem h₁ h₂
  let e : ZMod p ≃+* ι.range := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hi)
  exact ⟨e.symm.toRingHom.comp (φ.codRestrict ι.range hr)⟩

lemma specialize [CharZero K] (hg : g.Monic) (h : (g.rootSet K).ncard = g.natDegree) :
    ∀ᶠ p : ℕ in atTop, ∀ hprime : p.Prime,
      letI : Fact p.Prime := ⟨hprime⟩
      ((g.rootSet (ZMod p)).ncard = g.natDegree ↔
        Nonempty (Algebra.adjoin ℤ (g.rootSet K) →+* ZMod p)) := by
  let R := Algebra.adjoin ℤ (g.rootSet K)
  have : Module.Finite ℤ R := finite_order K hg
  filter_upwards [separate (g.rootSet_finite R)] with p hp hprime
  have : Fact p.Prime := ⟨hprime⟩
  refine ⟨descend K hg, ?_⟩
  rintro ⟨φ⟩
  rw [← roots_cover hg φ (hp φ) (order_card hg h), (hp φ).ncard_image, order_card hg h]

/-- The fixed order and its degree-one specializations. -/
def H1 : Prop :=
  ∀ (f : ℤ[X]), Irreducible f → 2 ≤ f.natDegree →
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : CharZero A) (_ : Module.Finite ℤ A),
      ∀ᶠ p : ℕ in atTop, p.Prime →
        (((range p).filter (fun x : ℕ => (p : ℤ) ∣ f.eval (x : ℤ))).card =
           f.natDegree ↔ Nonempty (A →+* ZMod p))

theorem fixed_order : H1 := by
  intro f hf hd
  let g := f.integralNormalization
  let K := AlgebraicClosure ℚ
  have hg : g.Monic := monic_integralNormalization hf.ne_zero
  have hc : (g.rootSet K).ncard = g.natDegree :=
    normalize_charZero hf (by omega)
  refine ⟨Algebra.adjoin ℤ (g.rootSet K), inferInstance, inferInstance,
    inferInstance, finite_order K hg, ?_⟩
  filter_upwards [specialize hg hc, avoid_int (leadingCoeff_ne_zero.mpr hf.ne_zero)]
    with p hp ha hprime
  have : Fact p.Prime := ⟨hprime⟩
  rw [normalize_mod (by omega : 1 ≤ f.natDegree) ha]
  rw [← norm_degree f]
  exact hp hprime

open scoped Classical

/-- The analytic input concerns degree-one specializations of a fixed
order, with a congruence condition on the rational prime. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Module.Finite ℤ A]
    (q r : ℕ), 0 < q →
    let S := {p : ℕ | p.Prime ∧ p ≡ r [MOD q] ∧ Nonempty (A →+* ZMod p)}
    S.Infinite →
    ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun n : ℕ => (∑ p ∈ @Finset.filter ℕ (fun p => p ∈ S)
        (fun _ => Classical.propDecidable _) (range n), Real.log p) / (n : ℝ))
      atTop (𝓝 c)

/-- A positive limiting logarithmic weight per unit length rules out gaps. -/
def H3 : Prop :=
  ∀ (S : Set ℕ) (c : ℝ), 0 < c →
    Tendsto (fun n : ℕ => (∑ p ∈ (range n).filter (· ∈ S), Real.log p) / (n : ℝ))
      atTop (𝓝 c) →
    ∀ t : ℝ, 1 < t → ∀ᶠ n : ℕ in atTop, ∃ p ∈ S, n ≤ p ∧ (p : ℝ) < t * n

theorem interval : H3 := by
  intro S c hc h t ht
  have ht0 : 0 < t := by linarith
  have htc : c / t < c := (div_lt_iff₀ ht0).mpr (by nlinarith)
  obtain ⟨a, ha, hac⟩ := exists_between htc
  have ha0 : 0 < a := (div_pos hc ht0).trans ha
  have hca : c < a * t := (div_lt_iff₀ ht0).mp ha
  let T (n : ℕ) := (range n).filter (· ∈ S)
  let F (n : ℕ) := ∑ p ∈ T n, Real.log p
  have hb : ∀ᶠ n : ℕ in atTop,
      a < F n / n ∧ F n / n < a * t :=
    h.eventually (Ioo_mem_nhds hac hca)
  obtain ⟨k, hk⟩ := eventually_atTop.1 hb
  filter_upwards [eventually_ge_atTop k, eventually_gt_atTop 0] with n hn hn'
  let m := ⌈t * (n : ℝ)⌉₊
  have hm : t * (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'
  have hnm : n ≤ m := by
    have h' : (n : ℝ) ≤ m := le_trans (by nlinarith) hm
    exact_mod_cast h'
  have hm0 : (0 : ℝ) < m := hn0.trans_le (by exact_mod_cast hnm)
  have hu := (div_lt_iff₀ hn0).1 (hk n hn).2
  have hl := (lt_div_iff₀ hm0).1 (hk m (hn.trans hnm)).1
  have hne : T m ≠ T n := by
    intro he
    have heq : F m = F n := by unfold F; rw [he]
    linarith [mul_le_mul_of_nonneg_left hm ha0.le]
  have hsub : T n ⊆ T m := filter_subset_filter _ (range_mono hnm)
  obtain ⟨p, hpm, hpn⟩ := not_subset.mp (fun h' => hne (Subset.antisymm h' hsub))
  obtain ⟨hpm', hS⟩ := mem_filter.mp hpm
  have hlt := mem_range.mp hpm'
  refine ⟨p, hS, le_of_not_gt (fun hp => hpn (mem_filter.mpr ⟨mem_range.mpr hp, hS⟩)), ?_⟩
  exact Nat.lt_ceil.mp hlt

/-- Neither evenness nor the particular ratio enters the prime placement
argument. Both are features of the parent reduction. -/
lemma placement (h₁ : H1) (h₂ : H2) (h₃ : H3) (f : ℤ[X]) (q r : ℕ)
    (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (hq : 0 < q)
    (hinf : {p : ℕ | p.Prime ∧ p ≡ r [MOD q] ∧
      ((range p).filter (fun x : ℕ => (p : ℤ) ∣ f.eval (x : ℤ))).card =
        f.natDegree}.Infinite)
    (t : ℝ) (ht : 1 < t) :
    ∃ b : ℕ, ∀ n : ℕ, b ≤ n →
      ∃ p : ℕ, p.Prime ∧ p ≡ r [MOD q] ∧ n ≤ p ∧ (p : ℝ) < t * n ∧
        ((range p).filter (fun x : ℕ => (p : ℤ) ∣ f.eval (x : ℤ))).card =
          f.natDegree := by
  obtain ⟨A, hA, hD, hZ, hF, hspec⟩ := h₁ f hf hd
  obtain ⟨k, hk⟩ := eventually_atTop.1 hspec
  let S := {p : ℕ | p.Prime ∧ p ≡ r [MOD q] ∧ Nonempty (A →+* ZMod p)}
  have hs : S.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨p, ⟨hp, hres, hcard⟩, hpn⟩ := hinf.exists_gt (max k n)
    exact ⟨p, ⟨hp, hres, (hk p (by omega) hp).mp hcard⟩, by omega⟩
  obtain ⟨c, hc, hlim⟩ := h₂ A q r hq hs
  obtain ⟨b, hb⟩ := eventually_atTop.1 (h₃ S c hc hlim t ht)
  refine ⟨max k b, fun n hn => ?_⟩
  obtain ⟨p, ⟨hp, hres, hpt⟩, hnp, hlt⟩ := hb n (by omega)
  exact ⟨p, hp, hres, hnp, hlt, (hk p (by omega) hp).mpr hpt⟩

end

theorem main : H1 → H2 → H3 → OMA.R_mo_461354_R1.H2 := by
  intro h₁ h₂ h₃ f q r hf hd hq _ hinf
  exact placement h₁ h₂ h₃ f q r hf hd hq hinf (3 / 2) (by norm_num)

end OMA.R_mo_461354_R1_H2_R1
