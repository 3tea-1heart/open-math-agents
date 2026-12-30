import OMAReductions.R_song_golomb_cyclic_hadamard_periods_R1
import Mathlib

/-
Proof of `song-golomb-cyclic-hadamard-periods.R1.H1` (Song–Golomb multiplier arithmetic test).

We prove that for any cyclic Hadamard `(4n - 1, 2n - 1, n - 1)` difference set `D ⊆ ZMod v`
and any factorization `v = w * m` (`m = 2dh + 1` prime, `gcd(w, m) = 1`) with a common-power
multiplier `t` (`t ≡ 1 (mod w)`, `ord_m(t) = d`, and `∀ p ∣ n` prime, `∃ f, t ≡ p^f (mod v)`):

1. **Hall's First Multiplier Theorem** (via `CyclotomicField v ℚ` and
   `IsCyclotomicExtension.Rat.galEquivZMod_stabilizer`):
   for every nontrivial character `χ_r` (`r ≠ 0`), `χ_r(D) χ_{-r}(D) = n` in `𝓞(ℚ(ζ_v))`;
   every prime ideal `P ∣ (n)` lies over some prime `p ∣ n` with `p.Coprime v`, so the
   Galois automorphism `σ_t` lies in `stabilizer Gal(K/ℚ) P` (`σ_t • P = P`), preserving
   `P`-adic valuation and yielding `(n) ∣ χ_r(t • D) χ_{-r}(D)`. Fourier inversion over
   `ZMod v` and integral closure of `ℤ` in `ℚ` give `n ∣ (|(t • D) ∩ (D + g)| - (n - 1))`
   for every `g : ZMod v`. Since `n > n - 1` and the quotients are nonnegative integers
   summing to `1`, there exists `g₀ : ZMod v` with `t • D = D + g₀`.

2. **Fixed-translate normalization** (via `ZMod.chineseRemainder`):
   summing the `ZMod w` coordinates of `t • D = D + g₀` gives `(2n - 1) * s_w = 0` in
   `ZMod w`, and `gcd(2n - 1, v) = 1` forces `s_w = 0`. Shifting along `ZMod m` produces a
   translate `D'` with `t • D' = D'`.

3. **Row-orbit congruence & correlation bounds**:
   each row `D'_r ⊆ ZMod m` is `t`-invariant, so its nonzero part partitions into `d`-element
   orbits, giving `L_r = |D'_r| = d * k_r + ε_r` (`ε_r ∈ {0, 1}`) and
   `u_r = 2 L_r - m = 2 d x_r + σ_r` (`x_r = k_r - h`, `σ_r = 2 ε_r - 1 ∈ {-1, 1}`).
   With `B = ∑_r x_r^2`, the difference-set row identities `∑ u_r = -1`,
   `∑ u_r^2 = (w - 1) m + 1`, and `∑ u_r u_{r+a} = -m` (`a ≠ 0`) yield
   `((2d)^2 - 4d) B ≤ (w - 1)(m - 1) ≤ ((2d)^2 + 4d) B`, and either
   `(2d)^2 ≤ 4 d B + w + m` or all nonzero `x`-correlations vanish, giving `B = z^2` and
   `|2 d z + 1| ≤ w` for `z = ∑_r x_r`.
-/

namespace OMA.Proof_song_golomb_cyclic_hadamard_periods_R1_H1

open OMA.S_song_golomb_cyclic_hadamard_periods
open NumberField IsCyclotomicExtension

section CyclotomicHall

open scoped Pointwise

private lemma ring_aut_mem_pow_iff {R : Type*} [CommRing R] (e : R ≃+* R) (P : Ideal R)
    (he : ∀ x, e x ∈ P ↔ x ∈ P) (k : ℕ) (x : R) :
    e x ∈ P ^ k ↔ x ∈ P ^ k := by
  have hmap : P.map (e : R →+* R) = P := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro y hy
      rw [Ideal.mem_comap]
      exact (he y).mpr hy
    · intro y hy
      have hpre : e.symm y ∈ P := by
        rw [← he (e.symm y), e.apply_symm_apply]
        exact hy
      have hmem : e (e.symm y) ∈ P.map (e : R →+* R) := Ideal.mem_map_of_mem _ hpre
      simpa using hmem
  have hmap_symm : P.map (e.symm : R →+* R) = P := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro y hy
      change e.symm y ∈ P
      rw [← he (e.symm y), e.apply_symm_apply]
      exact hy
    · intro y hy
      have hmem : e.symm (e y) ∈ P.map (e.symm : R →+* R) :=
        Ideal.mem_map_of_mem _ ((he y).mpr hy)
      simpa using hmem
  have hpow : (P ^ k).map (e : R →+* R) = P ^ k := by rw [Ideal.map_pow, hmap]
  have hpow_symm : (P ^ k).map (e.symm : R →+* R) = P ^ k := by rw [Ideal.map_pow, hmap_symm]
  constructor
  · intro hx
    have hmem : e.symm (e x) ∈ (P ^ k).map (e.symm : R →+* R) := Ideal.mem_map_of_mem _ hx
    rw [hpow_symm, e.symm_apply_apply] at hmem
    exact hmem
  · intro hx
    rw [← hpow]
    exact Ideal.mem_map_of_mem _ hx

private lemma ideal_dvd_of_prime_pow_dvd {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ (P : Ideal R), P.IsPrime → P ≠ ⊥ → ∀ k : ℕ, P ^ k ∣ I → P ^ k ∣ J) :
    I ∣ J := by
  classical
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hJ]
  rw [Multiset.le_iff_count]
  intro Q
  by_cases hQ : Q ∈ UniqueFactorizationMonoid.normalizedFactors I
  · have hQprime : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
    have hQisPrime : Q.IsPrime := Ideal.isPrime_of_prime hQprime
    have hQne : Q ≠ ⊥ := hQprime.ne_zero
    set k := Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors I)
    have hQkI : Q ^ k ∣ I := by
      have hsub : Multiset.replicate k Q ≤ UniqueFactorizationMonoid.normalizedFactors I :=
        Multiset.le_count_iff_replicate_le.mp le_rfl
      have hdvd_prod : (Multiset.replicate k Q).prod ∣
          (UniqueFactorizationMonoid.normalizedFactors I).prod :=
        Multiset.prod_dvd_prod_of_le hsub
      rw [Multiset.prod_replicate] at hdvd_prod
      exact hdvd_prod.trans (UniqueFactorizationMonoid.prod_normalizedFactors hI).dvd
    have hQkJ : Q ^ k ∣ J := h Q hQisPrime hQne k hQkI
    have hnorm : normalize Q = Q :=
      UniqueFactorizationMonoid.normalize_normalized_factor Q hQ
    have hQk_ne : Q ^ k ≠ 0 := pow_ne_zero k hQne
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hQk_ne hJ).mp hQkJ
    have hcount_pow : Multiset.count Q (UniqueFactorizationMonoid.normalizedFactors (Q ^ k)) = k := by
      rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hQprime.irreducible,
        hnorm, Multiset.count_singleton_self, mul_one]
    have := Multiset.le_iff_count.mp hle Q
    omega
  · rw [Multiset.count_eq_zero.mpr hQ]
    exact Nat.zero_le _

private lemma pow_eq_pow_mod {R : Type*} [CommRing R] {ζ : R} {v : ℕ}
    (hζ : IsPrimitiveRoot ζ v) (m : ℕ) : ζ ^ (m % v) = ζ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m v, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

private lemma root_sum_eq {v : ℕ} [NeZero v] {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ v) (a : ZMod v) :
    (∑ r : ZMod v, ζ ^ (r * a).val) = if a = 0 then (v : R) else 0 := by
  split_ifs with ha
  · subst ha
    simp [ZMod.card]
  · have hζa_ne : ζ ^ a.val ≠ 1 := by
      intro h1
      have hdvd : v ∣ a.val := hζ.dvd_of_pow_eq_one a.val h1
      have hlt : a.val < v := a.val_lt
      have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha (by
        rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero]))
      exact Nat.not_le_of_lt hlt (Nat.le_of_dvd hpos hdvd)
    set S : R := ∑ r : ZMod v, ζ ^ (r * a).val
    have hmul : ζ ^ a.val * S = S := by
      rw [Finset.mul_sum]
      have hstep : ∀ r : ZMod v, ζ ^ a.val * ζ ^ (r * a).val = ζ ^ (((r + 1) * a).val) := by
        intro r
        rw [← pow_add]
        have hmod : (a.val + (r * a).val) % v = ((r + 1) * a).val := by
          have heq : ((a.val + (r * a).val : ℕ) : ZMod v) = (r + 1) * a := by
            push_cast
            simp only [ZMod.natCast_zmod_val]
            ring
          rw [← ZMod.val_natCast, heq]
        calc
          ζ ^ (a.val + (r * a).val) = ζ ^ ((a.val + (r * a).val) % v) :=
            (pow_eq_pow_mod hζ (a.val + (r * a).val)).symm
          _ = ζ ^ ((r + 1) * a).val := by rw [hmod]
      simp_rw [hstep]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod v)) _ _ (fun _ => rfl)
    have hzero : (ζ ^ a.val - 1) * S = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hζa_ne)

private lemma char_sum_mul_conj {n v : ℕ} [NeZero v] (hn : 0 < n) (_hv : v = 4 * n - 1)
    {D : Finset (ZMod v)} (hD : IsCyclicDifferenceSet v (2 * n - 1) (n - 1) D)
    {R : Type*} [CommRing R] [IsDomain R] {ζ : R} (hζ : IsPrimitiveRoot ζ v)
    {r : ZMod v} (hr : r ≠ 0) :
    (∑ x ∈ D, ζ ^ (r * x).val) * (∑ y ∈ D, ζ ^ ((-r) * y).val) = (n : R) := by
  classical
  have hprod :
      (∑ x ∈ D, ζ ^ (r * x).val) * (∑ y ∈ D, ζ ^ ((-r) * y).val) =
      ∑ xy ∈ D ×ˢ D, ζ ^ (r * (xy.1 - xy.2)).val := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl ?_
    intro xy _
    rw [← pow_add]
    have hmod : ((r * xy.1).val + ((-r) * xy.2).val) % v = (r * (xy.1 - xy.2)).val := by
      have heq : (((r * xy.1).val + ((-r) * xy.2).val : ℕ) : ZMod v) = r * (xy.1 - xy.2) := by
        push_cast
        simp only [ZMod.natCast_zmod_val]
        ring
      rw [← ZMod.val_natCast, heq]
    calc
      ζ ^ ((r * xy.1).val + ((-r) * xy.2).val)
          = ζ ^ (((r * xy.1).val + ((-r) * xy.2).val) % v) :=
            (pow_eq_pow_mod hζ _).symm
      _ = ζ ^ (r * (xy.1 - xy.2)).val := by rw [hmod]
  rw [hprod]
  have hfib :
      ∑ xy ∈ D ×ˢ D, ζ ^ (r * (xy.1 - xy.2)).val =
      ∑ d : ZMod v, (pairCount D d : R) * ζ ^ (r * d).val := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun xy : ZMod v × ZMod v => xy.1 - xy.2)
      (t := (Finset.univ : Finset (ZMod v))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl ?_
    intro d _
    have hcongr : ∀ xy ∈ (D ×ˢ D).filter (fun xy => xy.1 - xy.2 = d),
        ζ ^ (r * (xy.1 - xy.2)).val = ζ ^ (r * d).val := by
      intro xy hxy
      rw [(Finset.mem_filter.mp hxy).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hfib]
  have h0 : pairCount D 0 = 2 * n - 1 := by
    unfold pairCount
    have heq : (D ×ˢ D).filter (fun xy => xy.1 - xy.2 = 0) = D.image (fun x => (x, x)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, sub_eq_zero,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩
        exact ⟨x, hx, rfl, rfl⟩
      · rintro ⟨z, hz, rfl, rfl⟩
        exact ⟨⟨hz, hz⟩, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hD.1]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod v))
    (fun d => (pairCount D d : R) * ζ ^ (r * d).val) (Finset.mem_univ (0 : ZMod v))
  rw [← hsplit, h0]
  have herase :
      ∑ d ∈ Finset.univ.erase (0 : ZMod v), (pairCount D d : R) * ζ ^ (r * d).val =
      ((n - 1 : ℕ) : R) * ∑ d ∈ Finset.univ.erase (0 : ZMod v), ζ ^ (r * d).val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro d hd
    rw [hD.2 d (Finset.ne_of_mem_erase hd)]
  rw [herase]
  have hsum0 : ∑ d : ZMod v, ζ ^ (r * d).val = 0 := by
    have hcomm : (∑ d : ZMod v, ζ ^ (r * d).val) = ∑ d : ZMod v, ζ ^ (d * r).val := by
      refine Finset.sum_congr rfl (fun d _ => by rw [mul_comm])
    rw [hcomm, root_sum_eq hζ r, if_neg hr]
  have herase_sum : ∑ d ∈ Finset.univ.erase (0 : ZMod v), ζ ^ (r * d).val = -1 := by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (ZMod v))
      (fun d => ζ ^ (r * d).val) (Finset.mem_univ (0 : ZMod v))
    simp only [mul_zero, ZMod.val_zero, pow_zero] at hadd
    rw [hsum0] at hadd
    linear_combination hadd
  rw [herase_sum]
  simp only [mul_zero, ZMod.val_zero, pow_zero, mul_one]
  have hn1 : 1 ≤ n := hn
  have hcast : ((2 * n - 1 : ℕ) : R) + ((n - 1 : ℕ) : R) * (-1) = (n : R) := by
    have h1 : ((2 * n - 1 : ℕ) : R) + 1 = 2 * (n : R) := by
      have hnat : ((2 * n - 1 : ℕ) : R) + ((1 : ℕ) : R) = ((2 * n : ℕ) : R) := by
        rw [← Nat.cast_add, show 2 * n - 1 + 1 = 2 * n by omega]
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hnat
    have h2 : ((n - 1 : ℕ) : R) + 1 = (n : R) := by
      have hnat : ((n - 1 : ℕ) : R) + ((1 : ℕ) : R) = (n : R) := by
        rw [← Nat.cast_add, show n - 1 + 1 = n by omega]
      simpa using hnat
    linear_combination h1 - h2
  exact hcast

/-- Hall's First Multiplier Theorem for cyclic Hadamard `(4n - 1, 2n - 1, n - 1)` difference sets. -/
private lemma hall_multiplier_hadamard_aux {n v t : ℕ} [NeZero v]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {v} ℚ K]
    (hn : 0 < n) (hv : v = 4 * n - 1)
    {D : Finset (ZMod v)} (hD : IsCyclicDifferenceSet v (2 * n - 1) (n - 1) D)
    (ht : t.Coprime v)
    (hpow : ∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, t % v = p ^ f % v) :
    ∃ g₀ : ZMod v, D.image (fun x => (t : ZMod v) * x) = D.image (fun x => x + g₀) := by
  classical
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta v ℚ K) v :=
    IsCyclotomicExtension.zeta_spec v ℚ K
  let ζ : 𝓞 K := hζ.toInteger
  have hζ₀ : IsPrimitiveRoot ζ v := hζ.toInteger_isPrimitiveRoot
  let ut : (ZMod v)ˣ := ZMod.unitOfCoprime t ht
  let σ : Gal(K/ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod v K).symm ut
  have hσ_gal : IsCyclotomicExtension.Rat.galEquivZMod v K σ = ut :=
    (IsCyclotomicExtension.Rat.galEquivZMod v K).apply_symm_apply ut
  have hσ_ζ : σ • ζ = ζ ^ t := by
    rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq v K σ hζ₀.pow_eq_one, hσ_gal]
    have hval : ut.val.val = t % v := by
      change ((t : ZMod v).val) = t % v
      exact ZMod.val_natCast v t
    rw [hval]
    exact pow_eq_pow_mod hζ₀ t
  -- Restrict `σ` to a ring automorphism `σO : 𝓞 K ≃+* 𝓞 K`.
  let σO : 𝓞 K ≃+* 𝓞 K :=
    { toFun := fun x => σ • x
      invFun := fun x => σ⁻¹ • x
      left_inv := fun x => inv_smul_smul σ x
      right_inv := fun x => smul_inv_smul σ x
      map_mul' := fun x y => by
        apply Subtype.ext
        change (σ (x.1 * y.1) : K) = σ x.1 * σ y.1
        exact map_mul σ x.1 y.1
      map_add' := fun x y => by
        apply Subtype.ext
        change (σ (x.1 + y.1) : K) = σ x.1 + σ y.1
        exact map_add σ x.1 y.1 }
  have hσO_apply : ∀ x : 𝓞 K, σO x = σ • x := fun _ => rfl
  let Dt : Finset (ZMod v) := D.image (fun x => (t : ZMod v) * x)
  have hmul_inj : Function.Injective (fun x : ZMod v => (t : ZMod v) * x) := by
    intro x y hxy
    have h1 : (ut : ZMod v) * x = (ut : ZMod v) * y := by
      simpa [ut, ZMod.coe_unitOfCoprime] using hxy
    calc
      x = ((ut⁻¹ : (ZMod v)ˣ) : ZMod v) * ((ut : ZMod v) * x) := by simp
      _ = ((ut⁻¹ : (ZMod v)ˣ) : ZMod v) * ((ut : ZMod v) * y) := by rw [h1]
      _ = y := by simp
  let χ : ZMod v → Finset (ZMod v) → 𝓞 K := fun r S => ∑ x ∈ S, ζ ^ (r * x).val
  have hχ_t : ∀ r : ZMod v, χ r Dt = σO (χ r D) := by
    intro r
    change (∑ x ∈ D.image (fun x => (t : ZMod v) * x), ζ ^ (r * x).val) =
      σO (∑ x ∈ D, ζ ^ (r * x).val)
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), map_sum]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [map_pow, hσO_apply, hσ_ζ, ← pow_mul]
    have hmod : (t * (r * x).val) % v = (r * ((t : ZMod v) * x)).val := by
      have heq : ((t * (r * x).val : ℕ) : ZMod v) = r * ((t : ZMod v) * x) := by
        push_cast
        simp only [ZMod.natCast_zmod_val]
        ring
      rw [← ZMod.val_natCast, heq]
    calc
      ζ ^ (r * ((t : ZMod v) * x)).val = ζ ^ ((t * (r * x).val) % v) := by rw [hmod]
      _ = ζ ^ (t * (r * x).val) := pow_eq_pow_mod hζ₀ _
  -- For every `r ≠ 0`, `(n : 𝓞 K) ∣ χ r Dt * χ (-r) D`.
  have hdvd_char : ∀ r : ZMod v, r ≠ 0 → ((n : 𝓞 K) ∣ χ r Dt * χ (-r) D) := by
    intro r hr
    rw [hχ_t r]
    set α : 𝓞 K := χ r D
    set β : 𝓞 K := χ (-r) D
    have hαβ : α * β = (n : 𝓞 K) := char_sum_mul_conj hn hv hD hζ₀ hr
    have hn_ne : (n : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hα_ne : α ≠ 0 := fun h => hn_ne (by rw [← hαβ, h, zero_mul])
    have hβ_ne : β ≠ 0 := fun h => hn_ne (by rw [← hαβ, h, mul_zero])
    have hσα_ne : σO α ≠ 0 := fun h => hα_ne (σO.injective (by simpa using h))
    have hspan_ne : ∀ z : 𝓞 K, z ≠ 0 → Ideal.span {z} ≠ (0 : Ideal (𝓞 K)) :=
      fun z hz => mt Ideal.span_singleton_eq_bot.mp hz
    have hspan_dvd : Ideal.span {(n : 𝓞 K)} ∣ Ideal.span {σO α * β} := by
      apply ideal_dvd_of_prime_pow_dvd
        (hspan_ne _ hn_ne) (hspan_ne _ (mul_ne_zero hσα_ne hβ_ne))
      intro P hPprime hPne k hPk
      -- If `k = 0`, `P^0 = ⊤ ∣ everything`.
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      -- Since `P ^ k ∣ Ideal.span {(n : 𝓞 K)}` and `k > 0`, `P ∣ Ideal.span {(n : 𝓞 K)}`, so `(n : 𝓞 K) ∈ P`.
      have hn_mem_P : (n : 𝓞 K) ∈ P := by
        have hle : Ideal.span {(n : 𝓞 K)} ≤ P ^ k := Ideal.dvd_iff_le.mp hPk
        have hle1 : P ^ k ≤ P := Ideal.pow_le_self (by omega)
        exact hle1 (hle (Ideal.subset_span (Set.mem_singleton _)))
      -- The contraction `P ∩ ℤ` is a nonzero prime ideal of `ℤ` containing `(n : ℤ)`.
      let pI : Ideal ℤ := P.comap (algebraMap ℤ (𝓞 K))
      have hpI_prime : pI.IsPrime := Ideal.IsPrime.comap (algebraMap ℤ (𝓞 K))
      have hn_mem_pI : (n : ℤ) ∈ pI := by
        simpa [pI] using hn_mem_P
      have hpI_ne : pI ≠ ⊥ := by
        intro hbot
        rw [hbot] at hn_mem_pI
        have : (n : ℤ) = 0 := Ideal.mem_bot.mp hn_mem_pI
        omega
      obtain ⟨p_int, hpI_eq⟩ := IsPrincipalIdealRing.principal pI
      rw [Ideal.submodule_span_eq] at hpI_eq
      have hp_prime_int : Prime p_int := by
        rw [← Ideal.span_singleton_prime (fun h0 => hpI_ne (by rw [hpI_eq, h0, Ideal.span_singleton_eq_bot]))]
        rw [← hpI_eq]
        exact hpI_prime
      let p : ℕ := p_int.natAbs
      have hp_nat : Nat.Prime p := Int.prime_iff_natAbs_prime.mp hp_prime_int
      have hpI_span : pI = Ideal.span {(p : ℤ)} := by
        rw [hpI_eq, Ideal.span_singleton_eq_span_singleton]
        exact Int.associated_natAbs p_int
      have hp_dvd_n : p ∣ n := by
        have h1 : (n : ℤ) ∈ Ideal.span {(p : ℤ)} := hpI_span ▸ hn_mem_pI
        have h2 : (p : ℤ) ∣ (n : ℤ) := Ideal.mem_span_singleton.mp h1
        exact Int.ofNat_dvd.mp h2
      have hp_cop_v : p.Coprime v := by
        rw [Nat.Prime.coprime_iff_not_dvd hp_nat]
        intro hdv
        have h1 : p ∣ 4 * n := dvd_mul_of_dvd_right hp_dvd_n 4
        have h2 : p ∣ 1 := by
          have hsub : v + 1 = 4 * n := by omega
          exact (Nat.dvd_add_right hdv).mp (hsub ▸ h1)
        exact hp_nat.not_dvd_one h2
      -- Use `galEquivZMod_stabilizer` to show `σ` fixes `P`.
      have : Fact (Nat.Prime p) := ⟨hp_nat⟩
      have : P.IsMaximal := hPprime.isMaximal hPne
      have : P.LiesOver (Ideal.span {(p : ℤ)}) := ⟨by
        rw [Ideal.under_def, ← hpI_span]⟩
      obtain ⟨f, hf⟩ := hpow p hp_nat hp_dvd_n
      have hut_mem : ut ∈ Subgroup.zpowers (ZMod.unitOfCoprime p hp_cop_v) := by
        refine ⟨(f : ℤ), ?_⟩
        ext
        simp only [zpow_natCast, Units.val_pow_eq_pow_val, ut, ZMod.coe_unitOfCoprime]
        rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
        exact hf.symm
      have hstab : σ ∈ MulAction.stabilizer Gal(K/ℚ) P := by
        have hst := IsCyclotomicExtension.Rat.galEquivZMod_stabilizer v K p P hp_cop_v
        have hmem_map : ut ∈ (IsCyclotomicExtension.Rat.galEquivZMod v K).mapSubgroup
            (MulAction.stabilizer Gal(K/ℚ) P) := hst.symm ▸ hut_mem
        rcases hmem_map with ⟨τ, hτ, hτeq⟩
        have hστ : τ = σ := (IsCyclotomicExtension.Rat.galEquivZMod v K).injective (hτeq.trans hσ_gal.symm)
        exact hστ ▸ hτ
      have hσ_P : ∀ x : 𝓞 K, σO x ∈ P ↔ x ∈ P := by
        intro x
        have hPfix : σ • P = P := hstab
        constructor
        · intro hx
          have h1 : σ⁻¹ • (σ • x) ∈ σ⁻¹ • P := Ideal.smul_mem_pointwise_smul _ _ _ hx
          have hPinv : σ⁻¹ • P = P := by
            calc σ⁻¹ • P = σ⁻¹ • (σ • P) := by rw [hPfix]
              _ = P := inv_smul_smul σ P
          simpa [hσO_apply, hPinv] using h1
        · intro hx
          rw [← hPfix]
          exact Ideal.smul_mem_pointwise_smul σ x P hx
      -- Now compare `P`-adic multiplicities of `σO α` and `α`!
      have hcount_eq :
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {σO α})) =
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})) := by
        have hPprime' : Prime P := Ideal.prime_of_isPrime hPne hPprime
        have hPnorm : normalize P = P := by simp
        have hle_iff : ∀ (z : 𝓞 K) (hz : z ≠ 0) (m : ℕ),
            m ≤ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})) ↔
            z ∈ P ^ m := by
          intro z hz m
          have hzI : Ideal.span {z} ≠ 0 := hspan_ne z hz
          constructor
          · intro hm
            have hsub : Multiset.replicate m P ≤ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z}) :=
              Multiset.le_count_iff_replicate_le.mp hm
            have hdvd : P ^ m ∣ Ideal.span {z} := by
              have h1 := Multiset.prod_dvd_prod_of_le hsub
              rw [Multiset.prod_replicate] at h1
              exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hzI).dvd
            exact (Ideal.dvd_iff_le.mp hdvd) (Ideal.subset_span (Set.mem_singleton z))
          · intro hmem
            have hdvd : P ^ m ∣ Ideal.span {z} := by
              rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
              exact hmem
            have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
              (pow_ne_zero m hPne) hzI).mp hdvd
            have hcnt := Multiset.le_iff_count.mp hle P
            rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
              UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime'.irreducible,
              hPnorm, Multiset.count_singleton_self, mul_one] at hcnt
            exact hcnt
        apply le_antisymm
        · exact (hle_iff α hα_ne _).mpr ((ring_aut_mem_pow_iff σO P hσ_P _ α).mp
            ((hle_iff (σO α) hσα_ne _).mp le_rfl))
        · exact (hle_iff (σO α) hσα_ne _).mpr ((ring_aut_mem_pow_iff σO P hσ_P _ α).mpr
            ((hle_iff α hα_ne _).mp le_rfl))
      -- Translate `P ^ k ∣ Ideal.span {(n : 𝓞 K)}` to `P ^ k ∣ Ideal.span {σO α * β}`.
      have hPprime' : Prime P := Ideal.prime_of_isPrime hPne hPprime
      have hPnorm : normalize P = P := by simp
      have hcnt_n : k ≤ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(n : 𝓞 K)})) := by
        have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero k hPne) (hspan_ne _ hn_ne)).mp hPk
        have hcnt := Multiset.le_iff_count.mp hle P
        rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime'.irreducible,
          hPnorm, Multiset.count_singleton_self, mul_one] at hcnt
        exact hcnt
      have hmul_span : ∀ x y : 𝓞 K, Ideal.span {x * y} = Ideal.span {x} * Ideal.span {y} :=
        fun x y => (Ideal.span_singleton_mul_span_singleton x y).symm
      have hcnt_prod :
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {σO α * β})) =
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(n : 𝓞 K)})) := by
        rw [← hαβ, hmul_span (σO α) β, hmul_span α β]
        rw [UniqueFactorizationMonoid.normalizedFactors_mul
          (hspan_ne _ hσα_ne) (hspan_ne _ hβ_ne)]
        rw [UniqueFactorizationMonoid.normalizedFactors_mul
          (hspan_ne _ hα_ne) (hspan_ne _ hβ_ne)]
        simp only [Multiset.count_add, hcount_eq]
      have hcnt_le : k ≤ Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {σO α * β})) :=
        hcnt_prod.symm ▸ hcnt_n
      have hsub : Multiset.replicate k P ≤
          UniqueFactorizationMonoid.normalizedFactors (Ideal.span {σO α * β}) :=
        Multiset.le_count_iff_replicate_le.mp hcnt_le
      have h1 := Multiset.prod_dvd_prod_of_le hsub
      rw [Multiset.prod_replicate] at h1
      exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors
        (hspan_ne _ (mul_ne_zero hσα_ne hβ_ne))).dvd
    have hle_span : Ideal.span {σO α * β} ≤ Ideal.span {(n : 𝓞 K)} := Ideal.dvd_iff_le.mp hspan_dvd
    exact Ideal.mem_span_singleton.mp (hle_span (Ideal.subset_span (Set.mem_singleton _)))
  -- Now perform Fourier inversion on `ZMod v` for each `g : ZMod v`.
  let a : ZMod v → ℤ := fun g =>
    ((Dt ∩ D.image (fun x => x + g)).card : ℤ) - ((n - 1 : ℕ) : ℤ)
  have ha_dvd : ∀ g : ZMod v, (n : ℤ) ∣ a g := by
    intro g
    have hfourier :
        ((v : ℤ) * a g : 𝓞 K) =
        ∑ r : ZMod v, (χ r Dt * χ (-r) D -
          if r = 0 then (((n - 1 : ℕ) * v : ℕ) : 𝓞 K) else 0) * ζ ^ ((-r) * g).val := by
      have h1 :
          ∑ r : ZMod v, χ r Dt * χ (-r) D * ζ ^ ((-r) * g).val =
          (v : 𝓞 K) * ((Dt ∩ D.image (fun x => x + g)).card : 𝓞 K) := by
        have hexp :
            ∑ r : ZMod v, χ r Dt * χ (-r) D * ζ ^ ((-r) * g).val =
            ∑ x ∈ Dt, ∑ y ∈ D, ∑ r : ZMod v, ζ ^ (r * (x - y - g)).val := by
          calc
            ∑ r : ZMod v, χ r Dt * χ (-r) D * ζ ^ ((-r) * g).val
                = ∑ r : ZMod v, ∑ x ∈ Dt, ∑ y ∈ D,
                    ζ ^ (r * x).val * ζ ^ ((-r) * y).val * ζ ^ ((-r) * g).val := by
                  refine Finset.sum_congr rfl (fun r _ => ?_)
                  simp only [χ, Finset.sum_mul, Finset.mul_sum]
                  exact Finset.sum_comm
            _ = ∑ x ∈ Dt, ∑ y ∈ D, ∑ r : ZMod v,
                    ζ ^ (r * x).val * ζ ^ ((-r) * y).val * ζ ^ ((-r) * g).val := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
            _ = ∑ x ∈ Dt, ∑ y ∈ D, ∑ r : ZMod v, ζ ^ (r * (x - y - g)).val := by
                  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ =>
                    Finset.sum_congr rfl (fun r _ => ?_)))
                  rw [← pow_add, ← pow_add]
                  have hmod : ((r * x).val + ((-r) * y).val + ((-r) * g).val) % v =
                      (r * (x - y - g)).val := by
                    have heq : (((r * x).val + ((-r) * y).val + ((-r) * g).val : ℕ) : ZMod v) =
                        r * (x - y - g) := by
                      push_cast
                      simp only [ZMod.natCast_zmod_val]
                      ring
                    rw [← ZMod.val_natCast, heq]
                  calc
                    ζ ^ ((r * x).val + ((-r) * y).val + ((-r) * g).val)
                        = ζ ^ (((r * x).val + ((-r) * y).val + ((-r) * g).val) % v) :=
                          (pow_eq_pow_mod hζ₀ _).symm
                    _ = ζ ^ (r * (x - y - g)).val := by rw [hmod]
        rw [hexp]
        simp_rw [root_sum_eq hζ₀]
        have hcount :
            (∑ x ∈ Dt, ∑ y ∈ D, if x - y - g = 0 then (v : 𝓞 K) else 0) =
            (v : 𝓞 K) * ((Dt ∩ D.image (fun y => y + g)).card : 𝓞 K) := by
          have hinner : ∀ x ∈ Dt,
              (∑ y ∈ D, if x - y - g = 0 then (v : 𝓞 K) else 0) =
              if x ∈ D.image (fun y => y + g) then (v : 𝓞 K) else 0 := by
            intro x _
            have hiff : ∀ y : ZMod v, x - y - g = 0 ↔ y = x - g := by
              intro y; constructor <;> intro h <;> linear_combination -h
            simp_rw [hiff]
            rw [Finset.sum_ite_eq']
            by_cases hx : x - g ∈ D
            · rw [if_pos hx, if_pos (Finset.mem_image.mpr ⟨x - g, hx, sub_add_cancel x g⟩)]
            · rw [if_neg hx, if_neg]
              intro him
              rcases Finset.mem_image.mp him with ⟨y, hy, hyx⟩
              apply hx
              have : y = x - g := by linear_combination hyx
              exact this ▸ hy
          rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
          have hset : Dt.filter (fun x => x ∈ D.image (fun y => y + g)) =
              Dt ∩ D.image (fun y => y + g) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_inter]
          rw [hset]
        exact hcount
      have h2 :
          ∑ r : ZMod v, (if r = 0 then (((n - 1 : ℕ) * v : ℕ) : 𝓞 K) else 0) * ζ ^ ((-r) * g).val =
          (((n - 1 : ℕ) * v : ℕ) : 𝓞 K) := by
        simp [Finset.sum_ite_eq']
      have hsub :
          ∑ r : ZMod v, (χ r Dt * χ (-r) D -
            if r = 0 then (((n - 1 : ℕ) * v : ℕ) : 𝓞 K) else 0) * ζ ^ ((-r) * g).val =
          (∑ r : ZMod v, χ r Dt * χ (-r) D * ζ ^ ((-r) * g).val) -
          (∑ r : ZMod v, (if r = 0 then (((n - 1 : ℕ) * v : ℕ) : 𝓞 K) else 0) * ζ ^ ((-r) * g).val) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [hsub, h1, h2]
      simp only [a]
      push_cast
      ring
    have hdvd_O : (n : 𝓞 K) ∣ ((v : ℤ) * a g : 𝓞 K) := by
      rw [hfourier]
      apply Finset.dvd_sum
      intro r _
      apply dvd_mul_of_dvd_left
      by_cases hr : r = 0
      · subst hr
        simp only [ite_true]
        have hχ0 : χ 0 Dt = ((2 * n - 1 : ℕ) : 𝓞 K) := by
          simp [χ, Dt, Finset.card_image_of_injective _ hmul_inj, hD.1]
        have hχ0' : χ 0 D = ((2 * n - 1 : ℕ) : 𝓞 K) := by
          simp [χ, hD.1]
        rw [neg_zero, hχ0, hχ0']
        have hident : ((2 * n - 1 : ℕ) : 𝓞 K) * ((2 * n - 1 : ℕ) : 𝓞 K) -
            (((n - 1 : ℕ) * v : ℕ) : 𝓞 K) = (n : 𝓞 K) := by
          have hnat : (2 * n - 1) * (2 * n - 1) = (n - 1) * v + n := by
            have : v = 4 * n - 1 := hv
            zify [show 1 ≤ 2 * n by omega, show 1 ≤ n by omega, show 1 ≤ 4 * n by omega] at this ⊢
            nlinarith
          have hcast : ((2 * n - 1 : ℕ) : 𝓞 K) * ((2 * n - 1 : ℕ) : 𝓞 K) =
              (((n - 1 : ℕ) * v : ℕ) : 𝓞 K) + (n : 𝓞 K) := by
            exact_mod_cast hnat
          linear_combination hcast
        rw [hident]
      · simp only [if_neg hr, sub_zero]
        exact hdvd_char r hr
    -- Descend divisibility from `𝓞 K` to `ℤ`.
    rcases hdvd_O with ⟨c, hc⟩
    have hcK : ((v : ℤ) * a g : K) = (n : K) * (c : K) := by
      have := congr_arg (algebraMap (𝓞 K) K) hc
      simpa using this
    let q : ℚ := ((v : ℤ) * a g : ℚ) / (n : ℚ)
    have hqK : (q : K) = (c : K) := by
      have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq : (q : K) * (n : K) = ((v : ℤ) * a g : K) := by
        simp only [q, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast]
        exact div_mul_cancel₀ _ hnK
      exact mul_right_cancel₀ hnK (by linear_combination hq + hcK)
    have hq_int : IsIntegral ℤ q := by
      have hc_int : IsIntegral ℤ (c : K) := c.2
      rw [← hqK] at hc_int
      exact (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hc_int
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    have hdiv_va : (n : ℤ) ∣ (v : ℤ) * a g := by
      refine ⟨z, ?_⟩
      have hq_eq : (z : ℚ) * (n : ℚ) = ((v : ℤ) * a g : ℚ) := by
        have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        change (z : ℚ) = q at hz
        rw [hz]
        exact div_mul_cancel₀ _ hnQ
      have : (n : ℤ) * z = (v : ℤ) * a g := by exact_mod_cast (by linarith : (n : ℚ) * z = ((v : ℤ) * a g : ℚ))
      exact this.symm
    have hcop_vn : IsCoprime (v : ℤ) (n : ℤ) := by
      refine ⟨-1, 4, ?_⟩
      have : (v : ℤ) = 4 * (n : ℤ) - 1 := by omega
      linarith
    exact hcop_vn.symm.dvd_of_dvd_mul_left hdiv_va
  -- Now write `a g = n * c g` with `c g ≥ 0` and `∑ g, c g = 1`.
  choose c hc using ha_dvd
  have hc_nonneg : ∀ g : ZMod v, 0 ≤ c g := by
    intro g
    have h1 : (n : ℤ) * c g + ((n - 1 : ℕ) : ℤ) ≥ 0 := by
      rw [← hc g]
      have : a g + ((n - 1 : ℕ) : ℤ) = ((Dt ∩ D.image (fun x => x + g)).card : ℤ) := by
        simp [a]
      rw [this]
      exact Int.natCast_nonneg _
    have hn_int : (0 : ℤ) < n := Int.natCast_pos.mpr hn
    have hnm1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    nlinarith
  have hsum_inter : ∑ g : ZMod v, (Dt ∩ D.image (fun x => x + g)).card = (2 * n - 1) ^ 2 := by
    have h1 :
        ∑ g : ZMod v, (Dt ∩ D.image (fun x => x + g)).card =
        ∑ x ∈ Dt, ∑ y ∈ D, 1 := by
      calc
        ∑ g : ZMod v, (Dt ∩ D.image (fun x => x + g)).card
            = ∑ g : ZMod v, ∑ x ∈ Dt, if x ∈ D.image (fun y => y + g) then 1 else 0 := by
              refine Finset.sum_congr rfl (fun g _ => ?_)
              rw [Finset.sum_boole, Nat.cast_id]
              have hset : Dt.filter (fun x => x ∈ D.image (fun y => y + g)) =
                  Dt ∩ D.image (fun y => y + g) := by
                ext x; simp only [Finset.mem_filter, Finset.mem_inter]
              rw [hset]
        _ = ∑ x ∈ Dt, ∑ g : ZMod v, if x ∈ D.image (fun y => y + g) then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ x ∈ Dt, ∑ y ∈ D, 1 := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              have hcard : (Finset.univ.filter (fun g : ZMod v => x ∈ D.image (fun y => y + g))).card = D.card := by
                have heq : Finset.univ.filter (fun g : ZMod v => x ∈ D.image (fun y => y + g)) =
                    D.image (fun y => x - y) := by
                  ext g
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                  constructor
                  · rintro ⟨y, hy, hyx⟩
                    exact ⟨y, hy, by linear_combination -hyx⟩
                  · rintro ⟨y, hy, rfl⟩
                    exact ⟨y, hy, by ring⟩
                rw [heq, Finset.card_image_of_injective _ (fun y₁ y₂ h => by linear_combination -h)]
              rw [Finset.sum_boole, Nat.cast_id, hcard, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1]
    simp [Dt, Finset.card_image_of_injective _ hmul_inj, hD.1, sq]
  have hsum_c : ∑ g : ZMod v, c g = 1 := by
    have hmul_sum : (n : ℤ) * ∑ g : ZMod v, c g = (n : ℤ) := by
      rw [Finset.mul_sum]
      calc
        ∑ g : ZMod v, (n : ℤ) * c g = ∑ g : ZMod v, a g :=
          Finset.sum_congr rfl (fun g _ => (hc g).symm)
        _ = (∑ g : ZMod v, ((Dt ∩ D.image (fun x => x + g)).card : ℤ)) -
              (v : ℤ) * ((n - 1 : ℕ) : ℤ) := by
            simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              ZMod.card, nsmul_eq_mul]
        _ = ((2 * n - 1 : ℕ) : ℤ) ^ 2 - (v : ℤ) * ((n - 1 : ℕ) : ℤ) := by
            have : (∑ g : ZMod v, ((Dt ∩ D.image (fun x => x + g)).card : ℤ)) =
                (((2 * n - 1) ^ 2 : ℕ) : ℤ) := by exact_mod_cast hsum_inter
            rw [this]
            push_cast
            ring
        _ = (n : ℤ) := by
            have h1 : (v : ℤ) = 4 * (n : ℤ) - 1 := by omega
            have h2 : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
            have h3 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
            rw [h1, h2, h3]; ring
    have hn_ne : (n : ℤ) ≠ 0 := by omega
    exact mul_left_cancel₀ hn_ne (by linarith)
  have hex_pos : ∃ g₀ : ZMod v, 1 ≤ c g₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∀ g : ZMod v, c g = 0 := fun g => le_antisymm (by linarith [hall g]) (hc_nonneg g)
    have : ∑ g : ZMod v, c g = 0 := Finset.sum_eq_zero (fun g _ => hzero g)
    linarith
  obtain ⟨g₀, hg₀⟩ := hex_pos
  have hinter_ge : 2 * n - 1 ≤ (Dt ∩ D.image (fun x => x + g₀)).card := by
    have h1 : ((Dt ∩ D.image (fun x => x + g₀)).card : ℤ) =
        (n : ℤ) * c g₀ + ((n - 1 : ℕ) : ℤ) := by
      have := hc g₀
      simp only [a] at this
      linarith
    have h2 : (n : ℤ) * 1 + ((n - 1 : ℕ) : ℤ) ≤ ((Dt ∩ D.image (fun x => x + g₀)).card : ℤ) := by
      have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
      nlinarith
    omega
  have hDt_card : Dt.card = 2 * n - 1 := by
    rw [Finset.card_image_of_injective _ hmul_inj, hD.1]
  have hDg_card : (D.image (fun x => x + g₀)).card = 2 * n - 1 := by
    rw [Finset.card_image_of_injective _ (add_left_injective g₀), hD.1]
  have hsub1 : Dt ∩ D.image (fun x => x + g₀) = Dt :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have hsub2 : Dt ∩ D.image (fun x => x + g₀) = D.image (fun x => x + g₀) :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact ⟨g₀, hsub1.symm.trans hsub2⟩

private lemma hall_multiplier_hadamard {n v t : ℕ} (hn : 0 < n) (hv : v = 4 * n - 1)
    {D : Finset (ZMod v)} (hD : IsCyclicDifferenceSet v (2 * n - 1) (n - 1) D)
    (ht : t.Coprime v)
    (hpow : ∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, t % v = p ^ f % v) :
    ∃ g₀ : ZMod v, D.image (fun x => (t : ZMod v) * x) = D.image (fun x => x + g₀) := by
  have : NeZero v := ⟨by omega⟩
  have : NeZero (v : ℚ) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  have : IsCyclotomicExtension {v} ℚ (CyclotomicField v ℚ) :=
    CyclotomicField.isCyclotomicExtension v ℚ
  have : NumberField (CyclotomicField v ℚ) := IsCyclotomicExtension.numberField {v} ℚ _
  exact hall_multiplier_hadamard_aux (CyclotomicField v ℚ) hn hv hD ht hpow

end CyclotomicHall

section OrbitAndCorrelations

private lemma diffset_translate {v k l : ℕ} {D : Finset (ZMod v)}
    (hD : IsCyclicDifferenceSet v k l D) (c : ZMod v) :
    IsCyclicDifferenceSet v k l (D.image (fun x => x + c)) := by
  classical
  refine ⟨by rw [Finset.card_image_of_injective _ (add_left_injective c), hD.1], ?_⟩
  intro r hr
  have hpair : pairCount (D.image (fun x => x + c)) r = pairCount D r := by
    unfold pairCount
    have hbij :
        ((D.image (fun x => x + c) ×ˢ D.image (fun x => x + c)).filter
          (fun xy => xy.1 - xy.2 = r)) =
        ((D ×ˢ D).filter (fun xy => xy.1 - xy.2 = r)).image
          (fun xy => (xy.1 + c, xy.2 + c)) := by
      ext ⟨u, v'⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hxy⟩
        exact ⟨(x, y), ⟨⟨hx, hy⟩, by linear_combination hxy⟩, rfl, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, rfl, rfl⟩
        exact ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, by linear_combination hxy⟩
    rw [hbij, Finset.card_image_of_injective]
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (add_right_cancel h.1) (add_right_cancel h.2)
  rw [hpair]
  exact hD.2 r hr

private lemma card_dvd_of_mul_invariant {m d : ℕ} [Fact m.Prime] (hd : 0 < d)
    {t : ZMod m} (hord : orderOf t = d)
    {S : Finset (ZMod m)} (h0 : (0 : ZMod m) ∉ S)
    (hinv : ∀ y : ZMod m, y ∈ S → t * y ∈ S) :
    d ∣ S.card := by
  classical
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0, orderOf_zero] at hord
    omega
  have hpow_mem : ∀ (i : ℕ) (y : ZMod m), y ∈ S → t ^ i * y ∈ S := by
    intro i
    induction i with
    | zero => intro y hy; simpa using hy
    | succ i ih =>
      intro y hy
      rw [pow_succ', mul_assoc]
      exact hinv _ (ih y hy)
  -- Strong induction on `S.card`
  suffices ∀ N : ℕ, ∀ S : Finset (ZMod m), S.card = N →
      (0 : ZMod m) ∉ S → (∀ y ∈ S, t * y ∈ S) → d ∣ S.card from
    this S.card S rfl h0 hinv
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro S hcard hS0 hSinv
    by_cases hemp : S = ∅
    · simp [hemp]
    · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hy_ne : y ≠ 0 := fun h => hS0 (h ▸ hy)
      let orb : Finset (ZMod m) := Finset.univ.image (fun i : Fin d => t ^ (i : ℕ) * y)
      have horb_inj : Function.Injective (fun i : Fin d => t ^ (i : ℕ) * y) := by
        intro i j hij
        have hpow : t ^ (i : ℕ) = t ^ (j : ℕ) := mul_right_cancel₀ hy_ne hij
        have hlt_i : (i : ℕ) < orderOf t := hord ▸ i.2
        have hlt_j : (j : ℕ) < orderOf t := hord ▸ j.2
        have hval : (i : ℕ) = (j : ℕ) := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : t ^ ((j : ℕ) - (i : ℕ)) = 1 := by
              have hmul : t ^ (i : ℕ) * t ^ ((j : ℕ) - (i : ℕ)) = t ^ (i : ℕ) * 1 := by
                rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, hpow]
              exact mul_left_cancel₀ (pow_ne_zero _ ht_ne) hmul
            have hdvd := orderOf_dvd_of_pow_eq_one h1
            have := Nat.le_of_dvd (by omega) hdvd
            omega
          · have h1 : t ^ ((i : ℕ) - (j : ℕ)) = 1 := by
              have hmul : t ^ (j : ℕ) * t ^ ((i : ℕ) - (j : ℕ)) = t ^ (j : ℕ) * 1 := by
                rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one, hpow]
              exact mul_left_cancel₀ (pow_ne_zero _ ht_ne) hmul
            have hdvd := orderOf_dvd_of_pow_eq_one h1
            have := Nat.le_of_dvd (by omega) hdvd
            omega
        exact Fin.ext hval
      have horb_card : orb.card = d := by
        rw [Finset.card_image_of_injective _ horb_inj, Finset.card_univ, Fintype.card_fin]
      have horb_sub : orb ⊆ S := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
        -- Use local induction on `i`
        have hstep : ∀ k : ℕ, t ^ k * y ∈ S := by
          intro k
          induction k with
          | zero => simpa using hy
          | succ k ihk =>
            rw [pow_succ', mul_assoc]
            exact hSinv _ ihk
        exact hstep i.1
      have horb_inv : ∀ z : ZMod m, z ∈ orb ↔ t * z ∈ orb := by
        intro z
        constructor
        · intro hz
          rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
          refine Finset.mem_image.mpr ⟨⟨((i : ℕ) + 1) % d, Nat.mod_lt _ hd⟩, Finset.mem_univ _, ?_⟩
          rw [← mul_assoc, ← pow_succ']
          congr 1
          have htd : t ^ d = 1 := hord ▸ pow_orderOf_eq_one t
          have hdiv := Nat.div_add_mod ((i : ℕ) + 1) d
          calc
            t ^ (((i : ℕ) + 1) % d) = (t ^ d) ^ (((i : ℕ) + 1) / d) * t ^ (((i : ℕ) + 1) % d) := by
              rw [htd, one_pow, one_mul]
            _ = t ^ (d * (((i : ℕ) + 1) / d) + ((i : ℕ) + 1) % d) := by rw [← pow_mul, ← pow_add]
            _ = t ^ ((i : ℕ) + 1) := by rw [hdiv]
        · intro htz
          rcases Finset.mem_image.mp htz with ⟨i, _, hi⟩
          have htd : t ^ d = 1 := hord ▸ pow_orderOf_eq_one t
          let j : Fin d := if h0i : (i : ℕ) = 0 then ⟨d - 1, by omega⟩ else ⟨(i : ℕ) - 1, by omega⟩
          refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
          apply mul_left_cancel₀ ht_ne
          rw [← mul_assoc, ← pow_succ', ← hi]
          congr 1
          by_cases h0i : (i : ℕ) = 0
          · simp only [j, dif_pos h0i]
            have : d - 1 + 1 = d := by omega
            rw [this, htd, h0i, pow_zero]
          · simp only [j, dif_neg h0i]
            have : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
            rw [this]
      let S' := S \ orb
      have hS'_inv : ∀ z ∈ S', t * z ∈ S' := by
        intro z hz
        rw [Finset.mem_sdiff] at hz ⊢
        exact ⟨hSinv z hz.1, fun h => hz.2 ((horb_inv z).mpr h)⟩
      have hS'_0 : (0 : ZMod m) ∉ S' := fun h => hS0 (Finset.mem_sdiff.mp h).1
      have hS'_card : S'.card + d = S.card := by
        have h1 : S'.card + orb.card = S.card := Finset.card_sdiff_add_card_eq_card horb_sub
        rw [horb_card] at h1
        exact h1
      have hdvd' : d ∣ S'.card := ih S'.card (by omega) S' rfl hS'_0 hS'_inv
      rw [← hS'_card]
      exact dvd_add hdvd' (dvd_refl d)

private lemma abs_le_sq_int (x : ℤ) : |x| ≤ x ^ 2 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    nlinarith
  · rw [abs_of_neg hx]
    nlinarith

theorem song_golomb_H1 : OMA.R_song_golomb_cyclic_hadamard_periods_R1.H1 := by
  classical
  intro n v hn hv ⟨D, hD⟩ w m d h t hw hm_prime hwm_cop hvwm hd hm_eq ht_cop htw hord hpow
  have hv_pos : 0 < v := by omega
  have hm_pos : 0 < m := hm_prime.pos
  have : NeZero v := ⟨by omega⟩
  have : NeZero w := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have : Fact m.Prime := ⟨hm_prime⟩
  -- Step 1: Hall's First Multiplier Theorem gives `g₀ : ZMod v` with `t • D = D + g₀`.
  obtain ⟨g₀, hg₀⟩ := hall_multiplier_hadamard hn hv hD ht_cop hpow
  -- Step 2: Chinese Remainder equivalence `ZMod v ≃+* ZMod w × ZMod m`.
  let e : ZMod v ≃+* ZMod w × ZMod m :=
    (ZMod.ringEquivCongr hvwm).trans (ZMod.chineseRemainder hwm_cop)
  have he_nat : ∀ k : ℕ, e (k : ZMod v) = ((k : ZMod w), (k : ZMod m)) := by
    intro k
    rw [map_natCast]
    rfl
  have ht_w : (t : ZMod w) = 1 := by
    have : ((t : ℕ) : ZMod w) = ((1 : ℕ) : ZMod w) := (ZMod.natCast_eq_natCast_iff' t 1 w).mpr htw
    simpa using this
  have he_t_mul : ∀ x : ZMod v, e ((t : ZMod v) * x) = ((e x).1, (t : ZMod m) * (e x).2) := by
    intro x
    rw [map_mul, he_nat t]
    ext <;> simp [ht_w]
  -- Prove `(e g₀).1 = 0` by summing the `ZMod w`-coordinates of `t • D = D + g₀`.
  have hmul_inj : Function.Injective (fun x : ZMod v => (t : ZMod v) * x) := by
    let ut : (ZMod v)ˣ := ZMod.unitOfCoprime t ht_cop
    intro x y hxy
    have h1 : (ut : ZMod v) * x = (ut : ZMod v) * y := by
      simpa [ut, ZMod.coe_unitOfCoprime] using hxy
    calc
      x = ((ut⁻¹ : (ZMod v)ˣ) : ZMod v) * ((ut : ZMod v) * x) := by simp
      _ = ((ut⁻¹ : (ZMod v)ˣ) : ZMod v) * ((ut : ZMod v) * y) := by rw [h1]
      _ = y := by simp
  have hsw_zero : (e g₀).1 = 0 := by
    have hsum_eq : ∑ x ∈ D.image (fun x => (t : ZMod v) * x), (e x).1 =
        ∑ x ∈ D.image (fun x => x + g₀), (e x).1 := by rw [hg₀]
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h),
      Finset.sum_image (fun a _ b _ h => add_left_injective g₀ h)] at hsum_eq
    have hlhs : ∑ x ∈ D, (e ((t : ZMod v) * x)).1 = ∑ x ∈ D, (e x).1 := by
      refine Finset.sum_congr rfl (fun x _ => by rw [he_t_mul])
    have hrhs : ∑ x ∈ D, (e (x + g₀)).1 = (∑ x ∈ D, (e x).1) + ((2 * n - 1 : ℕ) : ZMod w) * (e g₀).1 := by
      have hadd : ∀ x ∈ D, (e (x + g₀)).1 = (e x).1 + (e g₀).1 := fun x _ => by rw [map_add]; rfl
      rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, Finset.sum_const, hD.1, nsmul_eq_mul]
    rw [hlhs, hrhs] at hsum_eq
    have hzero : ((2 * n - 1 : ℕ) : ZMod w) * (e g₀).1 = 0 := by
      linear_combination -hsum_eq
    have hcop_2n1_v : (2 * n - 1).Coprime v := by
      have hv2 : v = (2 * n - 1) * 2 + 1 := by omega
      rw [hv2]
      exact (Nat.coprime_mul_left_add_right (2 * n - 1) 1 2).mpr (Nat.coprime_one_right _)
    have hcop_2n1_w : (2 * n - 1).Coprime w := by
      have hwdvd : w ∣ v := ⟨m, hvwm⟩
      exact hcop_2n1_v.coprime_dvd_right hwdvd
    let u2 : (ZMod w)ˣ := ZMod.unitOfCoprime (2 * n - 1) hcop_2n1_w
    have h2 : (u2 : ZMod w) * (e g₀).1 = (u2 : ZMod w) * 0 := by
      simpa [u2, ZMod.coe_unitOfCoprime] using hzero
    calc
      (e g₀).1 = ((u2⁻¹ : (ZMod w)ˣ) : ZMod w) * ((u2 : ZMod w) * (e g₀).1) := by simp
      _ = ((u2⁻¹ : (ZMod w)ˣ) : ZMod w) * ((u2 : ZMod w) * 0) := by rw [h2]
      _ = 0 := by simp
  -- Find a translate `D'` fixed by multiplication by `t`.
  obtain ⟨D', hD'_diff, hD'_fix⟩ :
      ∃ D' : Finset (ZMod v), IsCyclicDifferenceSet v (2 * n - 1) (n - 1) D' ∧
        D'.image (fun x => (t : ZMod v) * x) = D' := by
    by_cases hd1 : d = 1
    · have ht_m : (t : ZMod m) = 1 := by
        have := pow_orderOf_eq_one (t : ZMod m)
        simpa [hord, hd1] using this
      have ht_v : (t : ZMod v) = 1 := by
        apply e.injective
        rw [he_nat t, map_one, ht_w, ht_m]; rfl
      refine ⟨D, hD, ?_⟩
      simp [ht_v]
    · have ht_m_ne : (t : ZMod m) ≠ 1 := by
        intro h1
        rw [h1, orderOf_one] at hord
        exact hd1 hord.symm
      have htm1_ne : (t : ZMod m) - 1 ≠ 0 := sub_ne_zero.mpr ht_m_ne
      let cm : ZMod m := -((t : ZMod m) - 1)⁻¹ * (e g₀).2
      let c : ZMod v := e.symm (0, cm)
      have hc_eq : ((t : ZMod v) - 1) * c + g₀ = 0 := by
        apply e.injective
        rw [map_add, map_mul, map_sub, he_nat t, map_one, map_zero, e.apply_symm_apply]
        ext
        · simp [ht_w, hsw_zero]
        · change ((t : ZMod m) - 1) * cm + (e g₀).2 = 0
          simp only [cm]
          rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ htm1_ne, one_mul, neg_add_cancel]
      refine ⟨D.image (fun x => x + c), diffset_translate hD c, ?_⟩
      have hcomp : (D.image (fun x => x + c)).image (fun x => (t : ZMod v) * x) =
          (D.image (fun x => (t : ZMod v) * x)).image (fun x => x + (t : ZMod v) * c) := by
        rw [Finset.image_image, Finset.image_image]
        refine Finset.image_congr (fun x _ => by dsimp only [Function.comp_apply]; ring)
      rw [hcomp, hg₀, Finset.image_image]
      refine Finset.image_congr ?_
      intro x _
      dsimp only [Function.comp_apply]
      linear_combination hc_eq
  -- Step 3: Row counts `L r`, orbit congruence `L r = d * k r + ε r`, and `u r = 2 L r - m`.
  let row : ZMod w → Finset (ZMod m) := fun r =>
    Finset.univ.filter (fun y : ZMod m => e.symm (r, y) ∈ D')
  have hrow_inv : ∀ r : ZMod w, ∀ y ∈ row r, (t : ZMod m) * y ∈ row r := by
    intro r y hy
    have hmem : e.symm (r, y) ∈ D' := (Finset.mem_filter.mp hy).2
    have hmem' : (t : ZMod v) * e.symm (r, y) ∈ D' := by
      rw [← hD'_fix]
      exact Finset.mem_image_of_mem _ hmem
    have heq : (t : ZMod v) * e.symm (r, y) = e.symm (r, (t : ZMod m) * y) := by
      apply e.injective
      rw [he_t_mul, e.apply_symm_apply, e.apply_symm_apply]
    rw [heq] at hmem'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem'⟩
  have hrow_mod : ∀ r : ZMod w, ∃ k : ℕ, ∃ ε : ℕ, (ε = 0 ∨ ε = 1) ∧
      (row r).card = d * k + ε := by
    intro r
    let S := (row r).erase 0
    have hS0 : (0 : ZMod m) ∉ S := Finset.notMem_erase 0 (row r)
    have hSinv : ∀ y ∈ S, (t : ZMod m) * y ∈ S := by
      intro y hy
      rw [Finset.mem_erase] at hy ⊢
      have ht_ne : (t : ZMod m) ≠ 0 := by
        intro h0
        rw [h0, orderOf_zero] at hord; omega
      exact ⟨mul_ne_zero ht_ne hy.1, hrow_inv r y hy.2⟩
    obtain ⟨k, hk⟩ := card_dvd_of_mul_invariant hd hord hS0 hSinv
    by_cases h0r : (0 : ZMod m) ∈ row r
    · refine ⟨k, 1, Or.inr rfl, ?_⟩
      have h1 : S.card + 1 = (row r).card := Finset.card_erase_add_one h0r
      omega
    · refine ⟨k, 0, Or.inl rfl, ?_⟩
      have h1 : S = row r := Finset.erase_eq_of_notMem h0r
      rw [← h1, hk, add_zero]
  choose k_row ε_row hε_row hL_eq using hrow_mod
  let L : ZMod w → ℤ := fun r => ((row r).card : ℤ)
  let u : ZMod w → ℤ := fun r => 2 * L r - (m : ℤ)
  let x : ZMod w → ℤ := fun r => (k_row r : ℤ) - (h : ℤ)
  let σr : ZMod w → ℤ := fun r => 2 * (ε_row r : ℤ) - 1
  have hu_eq : ∀ r : ZMod w, u r = 2 * (d : ℤ) * x r + σr r := by
    intro r
    simp only [u, L, x, σr, hL_eq r, hm_eq]
    push_cast
    ring
  have hσ_abs : ∀ r : ZMod w, |σr r| = 1 := by
    intro r
    rcases hε_row r with h | h <;> simp [σr, h]
  have hσ_sq : ∀ r : ZMod w, σr r ^ 2 = 1 := by
    intro r
    rcases hε_row r with h | h <;> simp [σr, h]
  -- Step 4: Difference-set sums of `L` and `u`.
  have hsum_L : ∑ r : ZMod w, L r = ((2 * n - 1 : ℕ) : ℤ) := by
    have hnat : ∑ r : ZMod w, (row r).card = D'.card := by
      have hcard_eq : (∑ r : ZMod w, (row r).card) =
          (Finset.univ.filter (fun p : ZMod w × ZMod m => e.symm p ∈ D')).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        have : (Finset.univ : Finset (ZMod w × ZMod m)) = Finset.univ ×ˢ Finset.univ := rfl
        rw [this, Finset.sum_product]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.sum_boole, Nat.cast_id]
      rw [hcard_eq]
      have himg : Finset.univ.filter (fun p : ZMod w × ZMod m => e.symm p ∈ D') = D'.image e := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hp
          exact ⟨e.symm p, hp, e.apply_symm_apply p⟩
        · rintro ⟨z, hz, rfl⟩
          simpa using hz
      rw [himg, Finset.card_image_of_injective _ e.injective]
    rw [← hD'_diff.1]
    simp only [L]
    exact_mod_cast hnat
  have hsum_u : ∑ r : ZMod w, u r = -1 := by
    simp only [u, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_L, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have h1 : (w : ℤ) * (m : ℤ) = 4 * (n : ℤ) - 1 := by
      have : w * m = 4 * n - 1 := hvwm.symm.trans hv
      omega
    have h2 : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
    linarith
  -- Pair-sum identity: for any `a : ZMod w`, `∑ r, L (r + a) * L r = ∑_{b : ZMod m} pairCount D' (e.symm (a, b))`.
  have hL_corr : ∀ a : ZMod w,
      (∑ r : ZMod w, (row (r + a)).card * (row r).card) =
      ∑ b : ZMod m, pairCount D' (e.symm (a, b)) := by
    intro a
    -- Both sides count `{(z₁, z₂) ∈ D' ×ˢ D' | (e z₁).1 - (e z₂).1 = a}`.
    have hlhs :
        (∑ r : ZMod w, (row (r + a)).card * (row r).card) =
        ((D' ×ˢ D').filter (fun zz => (e zz.1).1 - (e zz.2).1 = a)).card := by
      have hfib :
          ((D' ×ˢ D').filter (fun zz => (e zz.1).1 - (e zz.2).1 = a)).card =
          ∑ r : ZMod w, (((D' ×ˢ D').filter (fun zz => (e zz.1).1 - (e zz.2).1 = a)).filter
            (fun zz => (e zz.2).1 = r)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext zz
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · intro h; exact ⟨(e zz.2).1, h, rfl⟩
          · rintro ⟨_, h, _⟩; exact h
        · intro r₁ _ r₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro zz h1 h2
          exact hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
      rw [hfib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [← Finset.card_product]
      refine Finset.card_bij (fun p _ => (e.symm (r + a, p.1), e.symm (r, p.2))) ?_ ?_ ?_
      · intro ⟨y₁, y₂⟩ hp
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        simp only [row, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        simp only [Finset.mem_filter, Finset.mem_product, e.apply_symm_apply]
        exact ⟨⟨⟨h1, h2⟩, by ring⟩, trivial⟩
      · intro ⟨y₁, y₂⟩ _ ⟨y₁', y₂'⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        have h1 := e.symm.injective heq.1
        have h2 := e.symm.injective heq.2
        simp only [Prod.mk.injEq] at h1 h2
        exact Prod.ext h1.2 h2.2
      · intro ⟨z₁, z₂⟩ hz
        simp only [Finset.mem_filter, Finset.mem_product] at hz
        rcases hz with ⟨⟨⟨hz1, hz2⟩, hdiff⟩, hr2⟩
        refine ⟨((e z₁).2, (e z₂).2), ?_, ?_⟩
        · have hr1 : (e z₁).1 = r + a := by linear_combination hdiff + hr2
          simp only [Finset.mem_product, row, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · rw [← hr1, Prod.mk.eta, e.symm_apply_apply]; exact hz1
          · rw [← hr2, Prod.mk.eta, e.symm_apply_apply]; exact hz2
        · have hr1 : (e z₁).1 = r + a := by linear_combination hdiff + hr2
          simp only [Prod.mk.injEq]
          exact ⟨by rw [← hr1, Prod.mk.eta, e.symm_apply_apply],
            by rw [← hr2, Prod.mk.eta, e.symm_apply_apply]⟩
    have hrhs :
        (∑ b : ZMod m, pairCount D' (e.symm (a, b))) =
        ((D' ×ˢ D').filter (fun zz => (e zz.1).1 - (e zz.2).1 = a)).card := by
      unfold pairCount
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨z₁, z₂⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_product]
        constructor
        · rintro ⟨b, hmem, hsub⟩
          have he := congr_arg e hsub
          rw [map_sub, e.apply_symm_apply] at he
          exact ⟨hmem, congr_arg Prod.fst he⟩
        · rintro ⟨hmem, hfst⟩
          refine ⟨(e z₁).2 - (e z₂).2, hmem, ?_⟩
          apply e.injective
          rw [map_sub, e.apply_symm_apply]
          exact Prod.ext hfst rfl
      · intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro zz h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        have heq := e.symm.injective (h1'.symm.trans h2')
        exact hne (congr_arg Prod.snd heq)
    rw [hlhs, hrhs]
  have hpair0 : pairCount D' 0 = 2 * n - 1 := by
    unfold pairCount
    have heq : (D' ×ˢ D').filter (fun xy => xy.1 - xy.2 = 0) = D'.image (fun x => (x, x)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, sub_eq_zero, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
      · rintro ⟨z, hz, rfl, rfl⟩; exact ⟨⟨hz, hz⟩, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hD'_diff.1]
  have hsum_L_sq : ∑ r : ZMod w, L r ^ 2 = ((2 * n - 1 : ℕ) : ℤ) + ((m - 1 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) := by
    have h0 := hL_corr 0
    simp only [add_zero] at h0
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod m))
      (fun b => pairCount D' (e.symm (0, b))) (Finset.mem_univ (0 : ZMod m))
    have hzero_map : e.symm ((0 : ZMod w), (0 : ZMod m)) = 0 := map_zero e.symm
    have hne_map : ∀ b ∈ Finset.univ.erase (0 : ZMod m),
        pairCount D' (e.symm (0, b)) = n - 1 := by
      intro b hb
      apply hD'_diff.2
      intro hz
      have := congr_arg e hz
      rw [e.apply_symm_apply, map_zero] at this
      exact (Finset.ne_of_mem_erase hb) (congr_arg Prod.snd this)
    rw [← hsplit, hzero_map, hpair0, Finset.sum_congr rfl hne_map, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, smul_eq_mul] at h0
    have hsq : (∑ r : ZMod w, L r ^ 2) = ((∑ r : ZMod w, (row r).card * (row r).card : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl (fun r _ => by simp [L, sq])
    rw [hsq, h0]
    push_cast
    ring
  have hsum_u_sq : ∑ r : ZMod w, u r ^ 2 = ((w : ℤ) - 1) * (m : ℤ) + 1 := by
    have hexp : ∑ r : ZMod w, u r ^ 2 =
        4 * (∑ r : ZMod w, L r ^ 2) - 4 * (m : ℤ) * (∑ r : ZMod w, L r) + (w : ℤ) * (m : ℤ) ^ 2 := by
      calc
        ∑ r : ZMod w, u r ^ 2 = ∑ r : ZMod w, (4 * L r ^ 2 - 4 * (m : ℤ) * L r + (m : ℤ) ^ 2) :=
          Finset.sum_congr rfl (fun r _ => by simp only [u]; ring)
        _ = 4 * (∑ r : ZMod w, L r ^ 2) - 4 * (m : ℤ) * (∑ r : ZMod w, L r) + (w : ℤ) * (m : ℤ) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [hexp, hsum_L_sq, hsum_L]
    have hwm : (w : ℤ) * (m : ℤ) = 4 * (n : ℤ) - 1 := by
      have : w * m = 4 * n - 1 := hvwm.symm.trans hv
      omega
    have h1 : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
    have h2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have h3 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [h1, h2, h3]
    linear_combination ((m : ℤ) - 1) * hwm
  have hsum_u_corr : ∀ a : ZMod w, a ≠ 0 → ∑ r : ZMod w, u r * u (r + a) = -(m : ℤ) := by
    intro a ha
    have hcorr := hL_corr a
    have hne : ∀ b : ZMod m, pairCount D' (e.symm (a, b)) = n - 1 := by
      intro b
      apply hD'_diff.2
      intro hz
      have := congr_arg e hz
      rw [e.apply_symm_apply, map_zero] at this
      exact ha (congr_arg Prod.fst this)
    rw [Finset.sum_congr rfl (fun b _ => hne b), Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul] at hcorr
    have hL_prod : ∑ r : ZMod w, L r * L (r + a) = (m : ℤ) * ((n - 1 : ℕ) : ℤ) := by
      have : (∑ r : ZMod w, L r * L (r + a)) =
          ((∑ r : ZMod w, (row (r + a)).card * (row r).card : ℕ) : ℤ) := by
        push_cast
        refine Finset.sum_congr rfl (fun r _ => by dsimp only [L]; ring)
      rw [this, hcorr]
      push_cast
      ring
    have hL_shift : ∑ r : ZMod w, L (r + a) = ((2 * n - 1 : ℕ) : ℤ) :=
      (Fintype.sum_equiv (Equiv.addRight a) (fun r => L (r + a)) L (fun _ => rfl)).trans hsum_L
    have hexp : ∑ r : ZMod w, u r * u (r + a) =
        4 * (∑ r : ZMod w, L r * L (r + a)) - 2 * (m : ℤ) * (∑ r : ZMod w, L r) -
        2 * (m : ℤ) * (∑ r : ZMod w, L (r + a)) + (w : ℤ) * (m : ℤ) ^ 2 := by
      calc
        ∑ r : ZMod w, u r * u (r + a)
            = ∑ r : ZMod w, (4 * (L r * L (r + a)) - 2 * (m : ℤ) * L r - 2 * (m : ℤ) * L (r + a) + (m : ℤ) ^ 2) :=
              Finset.sum_congr rfl (fun r _ => by simp only [u]; ring)
        _ = 4 * (∑ r : ZMod w, L r * L (r + a)) - 2 * (m : ℤ) * (∑ r : ZMod w, L r) -
            2 * (m : ℤ) * (∑ r : ZMod w, L (r + a)) + (w : ℤ) * (m : ℤ) ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [hexp, hL_prod, hsum_L, hL_shift]
    have hwm : (w : ℤ) * (m : ℤ) = 4 * (n : ℤ) - 1 := by
      have : w * m = 4 * n - 1 := hvwm.symm.trans hv
      omega
    have h1 : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
    have h2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [h1, h2]
    linear_combination (m : ℤ) * hwm
  -- Step 5: Set `B = ∑ r, x r ^ 2` and deduce all required inequalities.
  let B : ℤ := ∑ r : ZMod w, x r ^ 2
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg (fun r _ => sq_nonneg (x r))
  have hsum_abs_x : ∑ r : ZMod w, |x r| ≤ B :=
    Finset.sum_le_sum (fun r _ => abs_le_sq_int (x r))
  have hB_ident : (2 * (d : ℤ)) ^ 2 * B + 4 * (d : ℤ) * (∑ r : ZMod w, σr r * x r) =
      ((w : ℤ) - 1) * ((m : ℤ) - 1) := by
    have hexp : ∑ r : ZMod w, u r ^ 2 =
        (2 * (d : ℤ)) ^ 2 * B + 4 * (d : ℤ) * (∑ r : ZMod w, σr r * x r) + (w : ℤ) := by
      calc
        ∑ r : ZMod w, u r ^ 2
            = ∑ r : ZMod w, ((2 * (d : ℤ)) ^ 2 * x r ^ 2 + 4 * (d : ℤ) * (σr r * x r) + σr r ^ 2) :=
              Finset.sum_congr rfl (fun r _ => by rw [hu_eq r]; ring)
        _ = (2 * (d : ℤ)) ^ 2 * B + 4 * (d : ℤ) * (∑ r : ZMod w, σr r * x r) +
              ∑ r : ZMod w, σr r ^ 2 := by
              simp only [B, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (2 * (d : ℤ)) ^ 2 * B + 4 * (d : ℤ) * (∑ r : ZMod w, σr r * x r) + (w : ℤ) := by
              simp only [hσ_sq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    linarith [hsum_u_sq, hexp]
  have hcross_bound : |∑ r : ZMod w, σr r * x r| ≤ B := by
    calc
      |∑ r : ZMod w, σr r * x r| ≤ ∑ r : ZMod w, |σr r * x r| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : ZMod w, |x r| := Finset.sum_congr rfl (fun r _ => by rw [abs_mul, hσ_abs r, one_mul])
      _ ≤ B := hsum_abs_x
  have hcross_lo : -B ≤ ∑ r : ZMod w, σr r * x r := (abs_le.mp hcross_bound).1
  have hcross_hi : ∑ r : ZMod w, σr r * x r ≤ B := (abs_le.mp hcross_bound).2
  have hd_nonneg : (0 : ℤ) ≤ d := Int.natCast_nonneg d
  have hlo : ((2 * (d : ℤ)) ^ 2 - 4 * d) * B ≤ ((w : ℤ) - 1) * ((m : ℤ) - 1) := by
    nlinarith only [hB_ident, hcross_lo, hd_nonneg]
  have hhi : ((w : ℤ) - 1) * ((m : ℤ) - 1) ≤ ((2 * (d : ℤ)) ^ 2 + 4 * d) * B := by
    nlinarith only [hB_ident, hcross_hi, hd_nonneg]
  refine ⟨B, hB_nonneg, hlo, hhi, ?_⟩
  by_cases hcase : (2 * (d : ℤ)) ^ 2 ≤ 4 * (d : ℤ) * B + (w : ℤ) + (m : ℤ)
  · exact Or.inl hcase
  · right
    push Not at hcase
    -- For every `a ≠ 0`, `∑ r, x r * x (r + a) = 0`.
    have hcorr_zero : ∀ a : ZMod w, a ≠ 0 → ∑ r : ZMod w, x r * x (r + a) = 0 := by
      intro a ha
      have hexp : ∑ r : ZMod w, u r * u (r + a) =
          (2 * (d : ℤ)) ^ 2 * (∑ r : ZMod w, x r * x (r + a)) +
          2 * (d : ℤ) * (∑ r : ZMod w, σr r * x (r + a)) +
          2 * (d : ℤ) * (∑ r : ZMod w, σr (r + a) * x r) +
          (∑ r : ZMod w, σr r * σr (r + a)) := by
        calc
          ∑ r : ZMod w, u r * u (r + a)
              = ∑ r : ZMod w, ((2 * (d : ℤ)) ^ 2 * (x r * x (r + a)) +
                  2 * (d : ℤ) * (σr r * x (r + a)) +
                  2 * (d : ℤ) * (σr (r + a) * x r) +
                  σr r * σr (r + a)) :=
                Finset.sum_congr rfl (fun r _ => by rw [hu_eq r, hu_eq (r + a)]; ring)
          _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hb1 : |∑ r : ZMod w, σr r * x (r + a)| ≤ B := by
        calc
          |∑ r : ZMod w, σr r * x (r + a)|
              ≤ ∑ r : ZMod w, |σr r * x (r + a)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r : ZMod w, |x (r + a)| :=
                Finset.sum_congr rfl (fun r _ => by rw [abs_mul, hσ_abs r, one_mul])
          _ = ∑ r : ZMod w, |x r| := Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
          _ ≤ B := hsum_abs_x
      have hb2 : |∑ r : ZMod w, σr (r + a) * x r| ≤ B := by
        calc
          |∑ r : ZMod w, σr (r + a) * x r|
              ≤ ∑ r : ZMod w, |σr (r + a) * x r| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r : ZMod w, |x r| :=
                Finset.sum_congr rfl (fun r _ => by rw [abs_mul, hσ_abs (r + a), one_mul])
          _ ≤ B := hsum_abs_x
      have hb3 : |∑ r : ZMod w, σr r * σr (r + a)| ≤ (w : ℤ) := by
        calc
          |∑ r : ZMod w, σr r * σr (r + a)|
              ≤ ∑ r : ZMod w, |σr r * σr (r + a)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ _r : ZMod w, (1 : ℤ) :=
                Finset.sum_congr rfl (fun r _ => by rw [abs_mul, hσ_abs r, hσ_abs (r + a), mul_one])
          _ = (w : ℤ) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      have hmul_le : (2 * (d : ℤ)) ^ 2 * |∑ r : ZMod w, x r * x (r + a)| ≤
          4 * (d : ℤ) * B + (w : ℤ) + (m : ℤ) := by
        have h1 : (2 * (d : ℤ)) ^ 2 * (∑ r : ZMod w, x r * x (r + a)) =
            -(m : ℤ) - 2 * (d : ℤ) * (∑ r : ZMod w, σr r * x (r + a)) -
            2 * (d : ℤ) * (∑ r : ZMod w, σr (r + a) * x r) -
            (∑ r : ZMod w, σr r * σr (r + a)) := by
          linarith [hsum_u_corr a ha, hexp]
        have h2 := abs_le.mp hb1
        have h3 := abs_le.mp hb2
        have h4 := abs_le.mp hb3
        rcases le_or_gt 0 (∑ r : ZMod w, x r * x (r + a)) with hge | hlt
        · rw [abs_of_nonneg hge]
          nlinarith only [h1, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, hd_nonneg]
        · rw [abs_of_neg hlt]
          nlinarith only [h1, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, hd_nonneg]
      have habs_lt : |∑ r : ZMod w, x r * x (r + a)| < 1 := by
        have hpos_d2 : (0 : ℤ) < (2 * (d : ℤ)) ^ 2 := by positivity
        nlinarith only [hmul_le, hcase, hpos_d2]
      have habs_zero : |∑ r : ZMod w, x r * x (r + a)| = 0 := by
        have := abs_nonneg (∑ r : ZMod w, x r * x (r + a))
        omega
      exact abs_eq_zero.mp habs_zero
    let z : ℤ := ∑ r : ZMod w, x r
    refine ⟨z, ?_, ?_⟩
    · have hz_eq : 2 * (d : ℤ) * z + 1 = -(∑ r : ZMod w, σr r) := by
        have hsu : ∑ r : ZMod w, u r = 2 * (d : ℤ) * z + ∑ r : ZMod w, σr r := by
          calc
            ∑ r : ZMod w, u r = ∑ r : ZMod w, (2 * (d : ℤ) * x r + σr r) :=
              Finset.sum_congr rfl (fun r _ => hu_eq r)
            _ = 2 * (d : ℤ) * z + ∑ r : ZMod w, σr r := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith [hsum_u, hsu]
      rw [hz_eq, abs_neg]
      calc
        |∑ r : ZMod w, σr r| ≤ ∑ r : ZMod w, |σr r| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _r : ZMod w, (1 : ℤ) := Finset.sum_congr rfl (fun r _ => hσ_abs r)
        _ = (w : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    · have hz_sq : z ^ 2 = ∑ a : ZMod w, ∑ r : ZMod w, x r * x (r + a) := by
        calc
          z ^ 2 = (∑ r : ZMod w, x r) * (∑ s : ZMod w, x s) := by simp [z, sq]
          _ = ∑ r : ZMod w, ∑ s : ZMod w, x r * x s := Finset.sum_mul_sum _ _ _ _
          _ = ∑ r : ZMod w, ∑ a : ZMod w, x r * x (r + a) := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            exact (Fintype.sum_equiv (Equiv.addLeft r) _ _ (fun _ => rfl)).symm
          _ = ∑ a : ZMod w, ∑ r : ZMod w, x r * x (r + a) := Finset.sum_comm
      rw [hz_sq]
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod w))
        (fun a => ∑ r : ZMod w, x r * x (r + a)) (Finset.mem_univ (0 : ZMod w))
      rw [← hsplit]
      have herase : ∑ a ∈ Finset.univ.erase (0 : ZMod w), ∑ r : ZMod w, x r * x (r + a) = 0 :=
        Finset.sum_eq_zero (fun a ha => hcorr_zero a (Finset.ne_of_mem_erase ha))
      rw [herase, add_zero]
      refine Finset.sum_congr rfl (fun r _ => by simp [sq])

end OrbitAndCorrelations

end OMA.Proof_song_golomb_cyclic_hadamard_periods_R1_H1

theorem OMA.solution : OMA.R_song_golomb_cyclic_hadamard_periods_R1.H1 :=
  OMA.Proof_song_golomb_cyclic_hadamard_periods_R1_H1.song_golomb_H1
