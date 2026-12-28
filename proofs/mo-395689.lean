import OMAStatements.S_mo_395689

namespace OMA.S_mo_395689

open NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors Real

variable {K : Type} [Field K] [NumberField K]

private theorem units_exist (K : Type) [Field K] [NumberField K] :
    ∃ u : InfinitePlace K → (𝓞 K)ˣ, Contracts u := by
  choose u hu using NumberField.Units.dirichletUnitTheorem.exists_unit K
  exact ⟨u, fun w v hne =>
    (Real.log_neg_iff (NumberField.Units.pos_at_place (u w) v)).mp (hu w v hne)⟩

private noncomputable def peak (x : 𝓞 K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace K => w x

private theorem le_peak (x : 𝓞 K) (w : InfinitePlace K) : w x ≤ peak x :=
  Finset.le_sup' (f := fun v : InfinitePlace K => v x) (Finset.mem_univ w)

private theorem bounded_finite (B : ℝ) :
    {x : 𝓞 K | ∀ w : InfinitePlace K, w x ≤ B}.Finite := by
  refine Set.Finite.of_injOn (f := algebraMap (𝓞 K) K) ?_
    RingOfIntegers.coe_injective.injOn (Embeddings.finite_of_norm_le K ℂ B)
  exact fun x hx => ⟨x.isIntegral_coe, (InfinitePlace.le_iff_le _ _).mp hx⟩

private theorem box_finite (u : InfinitePlace K → (𝓞 K)ˣ) (n : ℕ) :
    (searchBox u n).Finite := by
  let B : ℝ := n * ∏ w : InfinitePlace K, w (u w) ^ mult w
  refine (bounded_finite (K := K) (max 1 B)).subset ?_
  intro x hx w
  rcases le_total (w x) 1 with h | h
  · exact h.trans (le_max_left _ _)
  · have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact ((le_self_pow₀ h hd.ne').trans (hx w)).trans (le_max_right _ _)

/-- Minimize the largest conjugate among generators. Multiplication by u w
strictly decreases every other conjugate, so the new value at w must reach
at least the old maximum. -/
private theorem balanced_generator (u : InfinitePlace K → (𝓞 K)ˣ) (hu : Contracts u)
    (A : (Ideal (𝓞 K))⁰) (h : ClassGroup.mk0 A = 1) :
    ∃ x : 𝓞 K, Ideal.span {x} = A.val ∧ ∀ w : InfinitePlace K, peak x ≤ w x * w (u w) := by
  have : Northcott (peak (K := K)) := by
    constructor
    intro B
    exact (bounded_finite (K := K) B).subset fun x hx w => (le_peak x w).trans hx
  have hgen : {x : 𝓞 K | Ideal.span {x} = A.val}.Nonempty := by
    obtain ⟨x, hx⟩ := (Submodule.isPrincipal_iff _).mp ((ClassGroup.mk0_eq_one_iff A.prop).mp h)
    exact ⟨x, hx.symm⟩
  obtain ⟨x, hx, hmin⟩ := Northcott.exists_min_image peak _ hgen
  change Ideal.span {x} = A.val at hx
  have hx0 : x ≠ 0 := fun he =>
    nonZeroDivisors.coe_ne_zero A (hx.symm.trans (Ideal.span_singleton_eq_bot.mpr he))
  refine ⟨x, hx, fun w => ?_⟩
  have hm := hmin (x * (u w).val) ((Ideal.span_singleton_mul_right_unit (u w).isUnit x).trans hx)
  by_contra! hl
  apply hm.not_gt
  unfold peak
  rw [Finset.sup'_lt_iff]
  intro v _
  change v (algebraMap (𝓞 K) K (x * (u w).val)) < peak x
  rw [map_mul, map_mul]
  by_cases hv : v = w
  · subst v
    exact hl
  · have hp : 0 < v x := InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx0)
    exact (mul_lt_of_lt_one_right hp (hu w v hv)).trans_le (le_peak x v)

/-- Multiplying the local lower bounds gives the explicit search radius. -/
private theorem in_box_of_principal (u : InfinitePlace K → (𝓞 K)ˣ) (hu : Contracts u)
    (A : (Ideal (𝓞 K))⁰) (h : ClassGroup.mk0 A = 1) :
    ∃ x ∈ searchBox u (Ideal.absNorm A.val), Ideal.span {x} = A.val := by
  obtain ⟨x, hx, hb⟩ := balanced_generator u hu A h
  refine ⟨x, fun v => ?_, hx⟩
  have hn : (∏ w : InfinitePlace K, w x ^ mult w) = (Ideal.absNorm A.val : ℝ) := by
    rw [prod_eq_abs_norm, ← hx, Ideal.absNorm_span_singleton, Nat.cast_natAbs,
      ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast, Int.cast_abs]
  calc
    v x ^ Module.finrank ℚ K = ∏ w : InfinitePlace K, v x ^ mult w := by
      rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
    _ ≤ ∏ w : InfinitePlace K, (w x * w (u w)) ^ mult w :=
      Finset.prod_le_prod (fun w _ => pow_nonneg (apply_nonneg v _) _)
        (fun w _ => pow_le_pow_left₀ (apply_nonneg v _) ((le_peak x v).trans (hb w)) _)
    _ = _ := by simp_rw [mul_pow, Finset.prod_mul_distrib, hn]

private theorem scaling_iff (A B : (Ideal (𝓞 K))⁰) :
    Scaling A B ↔ ClassGroup.mk0 A = ClassGroup.mk0 B := by
  rw [Scaling, ClassGroup.mk0_eq_mk0_iff]
  simp only [exists_prop]

private theorem primes_finite (K : Type) [Field K] [NumberField K] :
    (smallPrimes K).Finite := by
  refine (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) ⌊normBound K⌋₊).subset ?_
  exact fun _ h => Nat.le_floor h.2

variable {G : Type} [Group G]

/-- A subgroup containing the small prime classes contains every class.
Factor a Minkowski representative, retaining the norm bound on both factors. -/
private theorem surj_of_primes (f : G →* ClassGroup (𝓞 K))
    (hp : ∀ P ∈ smallPrimes K, ClassGroup.mk0 P ∈ f.range) :
    Function.Surjective f := by
  have aux : ∀ A : Ideal (𝓞 K), ∀ hA : A ∈ (Ideal (𝓞 K))⁰,
      (Ideal.absNorm A : ℝ) ≤ normBound K → ClassGroup.mk0 ⟨A, hA⟩ ∈ f.range := by
    intro A
    induction A using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      intro hA
      exact (mem_nonZeroDivisors_iff_ne_zero.mp hA rfl).elim
    | h₂ A ha =>
      obtain rfl : A = 1 := ha.eq_one
      intro hA _
      change ClassGroup.mk0 (1 : (Ideal (𝓞 K))⁰) ∈ f.range
      rw [map_one]
      exact f.range.one_mem
    | h₃ A P ha hP ih =>
      intro hPA hb
      let J : (Ideal (𝓞 K))⁰ := ⟨A, mem_nonZeroDivisors_of_ne_zero ha⟩
      let Q : (Ideal (𝓞 K))⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero hP.ne_zero⟩
      have factor_bound (D : Ideal (𝓞 K)) (hd : D ∣ P * A) :
          (Ideal.absNorm D : ℝ) ≤ normBound K := by
        apply le_trans _ hb
        exact Nat.cast_le.mpr (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors ⟨_, hPA⟩)
          (map_dvd Ideal.absNorm hd))
      change ClassGroup.mk0 (Q * J) ∈ f.range
      rw [map_mul]
      exact f.range.mul_mem
        (hp Q ⟨Ideal.isPrime_of_prime hP, factor_bound P (dvd_mul_right _ _)⟩)
        (ih J.prop (factor_bound A (dvd_mul_left _ _)))
  intro c
  obtain ⟨A, rfl, hA⟩ := NumberField.exists_ideal_in_class_of_norm_le c
  exact aux A.val A.prop hA

/-- To enforce a homomorphism law it suffices to check generator rows. -/
private theorem rows {H : Type} [Group H] (f : G → H) (S : Finset G)
    (hs : Submonoid.closure (S : Set G) = ⊤) (h1 : f 1 = 1)
    (h : ∀ s ∈ S, ∀ g, f (s * g) = f s * f g) :
    ∀ a b, f (a * b) = f a * f b := by
  intro a
  induction a using Submonoid.induction_of_closure_eq_top_left hs with
  | one => simp [h1]
  | mul_left s hs' a ih =>
    intro b
    rw [mul_assoc, h s hs', ih, h s hs', mul_assoc]

/-- A nontrivial kernel contains a subgroup of prime order. -/
private theorem inj_of_tests [Finite G] {H : Type} [Group H] (f : G →* H)
    (T : Finset G) (hit : ∀ g : G, (orderOf g).Prime → ∃ j < orderOf g, g ^ j ∈ T)
    (ht : ∀ t ∈ T, f t ≠ 1) : Function.Injective f := by
  apply (injective_iff_map_eq_one f).mpr
  intro g hg
  by_contra hne
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hne)
  have horder := orderOf_pow_orderOf_div (orderOf_pos g).ne' hd
  obtain ⟨j, _, hj⟩ := hit (g ^ (orderOf g / p)) (horder.symm ▸ hp)
  apply ht _ hj
  rw [map_pow, map_pow, hg, one_pow, one_pow]

end OMA.S_mo_395689

open OMA.S_mo_395689 NumberField
open scoped nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_mo_395689.main := by
  intro K _ _
  refine ⟨units_exist K, primes_finite K, fun u hu => ⟨box_finite u, ?_⟩⟩
  intro G _ _ I S T hS hT hit
  constructor
  · rintro ⟨e, he⟩
    refine ⟨(scaling_iff _ _).mpr ?_, ?_, ?_, ?_⟩
    · rw [← he, map_one, map_one]
    · intro s _ g
      apply (scaling_iff _ _).mpr
      rw [← he, map_mul, map_mul, he s, he g]
    · intro P _
      obtain ⟨g, hg⟩ := e.surjective (ClassGroup.mk0 P)
      exact ⟨g, (scaling_iff _ _).mpr (hg.symm.trans (he g))⟩
    · intro t ht x _ hx
      have h : ClassGroup.mk0 (I t) = 1 :=
        (ClassGroup.mk0_eq_one_iff (I t).prop).mpr ⟨x, hx.symm⟩
      have ht1 : t = 1 := e.injective (by rw [he, h, map_one])
      exact hT (ht1 ▸ ht)
  · rintro ⟨h1, hm, hp, hn⟩
    have hid : ClassGroup.mk0 (I 1) = 1 :=
      ((scaling_iff _ _).mp h1).trans (map_one _)
    let f : G →* ClassGroup (𝓞 K) :=
      { toFun := fun g => ClassGroup.mk0 (I g)
        map_one' := hid
        map_mul' := rows (fun g => ClassGroup.mk0 (I g)) S hS hid fun s hs g =>
          ((scaling_iff _ _).mp (hm s hs g)).trans (map_mul _ _ _) }
    have hf : Function.Injective f := by
      apply inj_of_tests f T hit
      intro t ht h
      obtain ⟨x, hx, he⟩ := in_box_of_principal u hu (I t) h
      exact hn t ht x hx he
    have hs : Function.Surjective f := by
      apply surj_of_primes f
      intro P hP
      obtain ⟨g, hg⟩ := hp P hP
      exact ⟨g, ((scaling_iff _ _).mp hg).symm⟩
    exact ⟨MulEquiv.ofBijective f ⟨hf, hs⟩, fun _ => rfl⟩
