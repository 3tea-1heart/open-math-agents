import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1_H1_R1
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Proof of the Direct Summand property for finite injective extensions of formal
power series rings `MvPowerSeries (Fin d) K -> B` over any field `K`.

1. Reduce to `B` an integral domain by passing to `B / P` for a prime `P` lying
   over `bot` (using Going Up for integral extensions).
2. Split on `ringChar K`:
   - Characteristic `p > 0`: Hochster's Frobenius splitting. Pick an `A`-linear
     map `psi : B -> A` with `psi 1 = c != 0` by clearing denominators of an
     `F`-linear retraction `L -> F`. Choose `e` so `c` has a nonzero coefficient
     at multi-index `beta` with `beta i < p^e`. Using a `K`-linear functional
     `mu` on `(K, frob^e)` with `mu (coeff beta c) = 1`, build an additive map
     `tau : A -> A` satisfying `tau (a^(p^e) * f) = a * tau f` and `IsUnit (tau c)`.
     Then `b |-> (tau c)^(-1) * tau (psi (b^(p^e)))` splits `A -> B`.
   - Characteristic `0`: Prove `MvPowerSeries (Fin d) K` is completely integrally
     closed (by induction on `d` via `PowerSeries` and `MvPowerSeries.finSuccEquiv`),
     hence integrally closed. Then normalized field trace
     `b |-> (finrank F L)^(-1) * trace F L b` lands in `A` and splits `A -> B`.
-/

namespace DirectSummandPowerSeries

/-! ### Section 1: Domain property and Completely Integrally Closed rings -/

lemma isDomain_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] [IsDomain R]
    (e : R ≃+* S) : IsDomain S := by
  have : Nontrivial S := e.injective.nontrivial
  have : NoZeroDivisors S :=
    ⟨fun {a b} hab => by
      have h1 : e.symm a * e.symm b = 0 := by
        rw [← map_mul, hab, map_zero]
      rcases mul_eq_zero.mp h1 with ha | hb
      · left; exact e.symm.injective (by simpa using ha)
      · right; exact e.symm.injective (by simpa using hb)⟩
  exact NoZeroDivisors.to_isDomain S

lemma isDomain_mvPowerSeries (d : ℕ) (K : Type*) [Field K] :
    IsDomain (MvPowerSeries (Fin d) K) := by
  induction d with
  | zero =>
    exact isDomain_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) K).toRingEquiv.symm
  | succ n ih =>
    have : IsDomain (MvPowerSeries (Fin n) K) := ih
    exact isDomain_of_ringEquiv (MvPowerSeries.finSuccEquiv K n).toRingEquiv.symm

/-- A domain `R` is completely integrally closed if whenever `r != 0` and
`h^n | r * g^n` for all `n : ℕ`, we have `h | g`. -/
def IsCIC (R : Type*) [CommRing R] [IsDomain R] : Prop :=
  ∀ (g h r : R), h ≠ 0 → r ≠ 0 → (∀ n : ℕ, h ^ n ∣ r * g ^ n) → h ∣ g

lemma isCIC_of_field (K : Type*) [Field K] : IsCIC K := by
  intro g h _ hh _ _
  exact ⟨h⁻¹ * g, by rw [← mul_assoc, mul_inv_cancel₀ hh, one_mul]⟩

lemma isCIC_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    (e : R ≃+* S) (hR : IsCIC R) : IsCIC S := by
  intro g h r hh hr hdiv
  have hh' : e.symm h ≠ 0 := fun h0 => hh (e.symm.injective (by simpa using h0))
  have hr' : e.symm r ≠ 0 := fun h0 => hr (e.symm.injective (by simpa using h0))
  have hdiv' : ∀ n : ℕ, (e.symm h) ^ n ∣ e.symm r * (e.symm g) ^ n := by
    intro n
    obtain ⟨q, hq⟩ := hdiv n
    refine ⟨e.symm q, ?_⟩
    have := congrArg e.symm hq
    simpa [map_mul, map_pow] using this
  obtain ⟨q, hq⟩ := hR (e.symm g) (e.symm h) (e.symm r) hh' hr' hdiv'
  refine ⟨e q, ?_⟩
  have := congrArg e hq
  simpa [map_mul] using this

section PowerSeriesCIC

open Classical in
section
variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
private lemma exists_coeff_ne_zero {f : PowerSeries R} (hf : f ≠ 0) :
    ∃ k : ℕ, PowerSeries.coeff k f ≠ 0 := by
  by_contra h
  push Not at h
  apply hf
  ext k
  simpa using h k

private noncomputable def psOrd (f : PowerSeries R) (hf : f ≠ 0) : ℕ :=
  Nat.find (exists_coeff_ne_zero hf)

omit [IsDomain R] in
private lemma psOrd_congr {f g : PowerSeries R} (hf : f ≠ 0) (hg : g ≠ 0) (h : f = g) :
    psOrd f hf = psOrd g hg := by
  subst h; rfl

omit [IsDomain R] in
private lemma coeff_lt_psOrd {f : PowerSeries R} (hf : f ≠ 0) {k : ℕ} (hk : k < psOrd f hf) :
    PowerSeries.coeff k f = 0 := by
  by_contra hne
  exact Nat.find_min (exists_coeff_ne_zero hf) hk hne

omit [IsDomain R] in
private lemma coeff_psOrd_ne_zero {f : PowerSeries R} (hf : f ≠ 0) :
    PowerSeries.coeff (psOrd f hf) f ≠ 0 :=
  Nat.find_spec (exists_coeff_ne_zero hf)

omit [IsDomain R] in
private lemma coeff_mul_lt_add {f g : PowerSeries R} {a b k : ℕ}
    (hf : ∀ i < a, PowerSeries.coeff i f = 0)
    (hg : ∀ j < b, PowerSeries.coeff j g = 0)
    (hk : k < a + b) :
    PowerSeries.coeff k (f * g) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases ha : p.1 < a
  · rw [hf p.1 ha, zero_mul]
  · have hb : p.2 < b := by omega
    rw [hg p.2 hb, mul_zero]

omit [IsDomain R] in
private lemma coeff_mul_eq_add {f g : PowerSeries R} {a b : ℕ}
    (hf : ∀ i < a, PowerSeries.coeff i f = 0)
    (hg : ∀ j < b, PowerSeries.coeff j g = 0) :
    PowerSeries.coeff (a + b) (f * g) = PowerSeries.coeff a f * PowerSeries.coeff b g := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases ha : p.1 < a
    · rw [hf p.1 ha, zero_mul]
    · by_cases hb : p.2 < b
      · rw [hg p.2 hb, mul_zero]
      · exfalso; apply hne
        exact Prod.ext (by omega) (by omega)
  · intro h
    exfalso; apply h
    rw [Finset.HasAntidiagonal.mem_antidiagonal]

private lemma psOrd_mul {f g : PowerSeries R} (hf : f ≠ 0) (hg : g ≠ 0) :
    psOrd (f * g) (mul_ne_zero hf hg) = psOrd f hf + psOrd g hg := by
  apply le_antisymm
  · refine Nat.find_min' (exists_coeff_ne_zero (mul_ne_zero hf hg)) ?_
    rw [coeff_mul_eq_add (fun _ hk => coeff_lt_psOrd hf hk) (fun _ hk => coeff_lt_psOrd hg hk)]
    exact mul_ne_zero (coeff_psOrd_ne_zero hf) (coeff_psOrd_ne_zero hg)
  · by_contra hlt
    push Not at hlt
    have h0 := coeff_mul_lt_add (fun _ hk => coeff_lt_psOrd hf hk)
      (fun _ hk => coeff_lt_psOrd hg hk) hlt
    exact coeff_psOrd_ne_zero (mul_ne_zero hf hg) h0

private lemma psOrd_pow {f : PowerSeries R} (hf : f ≠ 0) (n : ℕ) :
    psOrd (f ^ n) (pow_ne_zero n hf) = n * psOrd f hf := by
  induction n with
  | zero =>
    simp only [zero_mul]
    have h0 : PowerSeries.coeff 0 (f ^ 0 : PowerSeries R) ≠ 0 := by simp
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (exists_coeff_ne_zero (pow_ne_zero 0 hf)) h0)
  | succ n ih =>
    rw [psOrd_congr (pow_ne_zero (n + 1) hf) (mul_ne_zero hf (pow_ne_zero n hf)) (pow_succ' f n),
      psOrd_mul hf (pow_ne_zero n hf), ih]
    ring

private lemma psOrd_le_of_dvd {a b : PowerSeries R} (hab : a ∣ b) (hb : b ≠ 0) :
    psOrd a (fun ha => hb (by rcases hab with ⟨q, rfl⟩; simp [ha])) ≤ psOrd b hb := by
  rcases hab with ⟨q, rfl⟩
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hq : q ≠ 0 := right_ne_zero_of_mul hb
  rw [psOrd_mul ha hq]
  omega

private lemma psOrd_X_pow (k : ℕ) :
    psOrd ((PowerSeries.X : PowerSeries R) ^ k) (pow_ne_zero k PowerSeries.X_ne_zero) = k := by
  apply le_antisymm
  · refine Nat.find_min' (exists_coeff_ne_zero (pow_ne_zero k PowerSeries.X_ne_zero)) ?_
    simp [PowerSeries.coeff_X_pow]
  · by_contra hlt
    push Not at hlt
    have h0 : PowerSeries.coeff (psOrd ((PowerSeries.X : PowerSeries R) ^ k)
        (pow_ne_zero k PowerSeries.X_ne_zero)) ((PowerSeries.X : PowerSeries R) ^ k) = 0 := by
      rw [PowerSeries.coeff_X_pow, if_neg (ne_of_lt hlt)]
    exact coeff_psOrd_ne_zero _ h0

private lemma X_pow_dvd_of_psOrd {f : PowerSeries R} (hf : f ≠ 0) {k : ℕ} (hk : k ≤ psOrd f hf) :
    (PowerSeries.X : PowerSeries R) ^ k ∣ f := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro j hj
  exact coeff_lt_psOrd hf (lt_of_lt_of_le hj hk)

private lemma X_pow_dvd_of_mul_unit0 {h u : PowerSeries R} (hh0 : PowerSeries.coeff 0 h ≠ 0)
    {k : ℕ} (hdvd : (PowerSeries.X : PowerSeries R) ^ k ∣ h * u) :
    (PowerSeries.X : PowerSeries R) ^ k ∣ u := by
  by_cases hu : u = 0
  · subst hu; exact dvd_zero _
  · have hh : h ≠ 0 := fun h0 => hh0 (by simp [h0])
    have hord_h : psOrd h hh = 0 :=
      Nat.eq_zero_of_le_zero (Nat.find_min' (exists_coeff_ne_zero hh) hh0)
    have hord_hu : k ≤ psOrd (h * u) (mul_ne_zero hh hu) := by
      have := psOrd_le_of_dvd hdvd (mul_ne_zero hh hu)
      rwa [psOrd_X_pow k] at this
    rw [psOrd_mul hh hu, hord_h, zero_add] at hord_hu
    exact X_pow_dvd_of_psOrd hu hord_hu

private lemma isCIC_powerSeries_unit0 (hR : IsCIC R) {h r : PowerSeries R}
    (hh0 : PowerSeries.coeff 0 h ≠ 0) (hr0 : PowerSeries.coeff 0 r ≠ 0) :
    ∀ g : PowerSeries R, (∀ n : ℕ, h ^ n ∣ r * g ^ n) → h ∣ g := by
  have step : ∀ g : PowerSeries R, (∀ n : ℕ, h ^ n ∣ r * g ^ n) →
      ∃ c : R, ∃ g' : PowerSeries R,
        g - PowerSeries.C c * h = PowerSeries.X * g' ∧
        (∀ n : ℕ, h ^ n ∣ r * g' ^ n) := by
    intro g hdiv
    have hdiv0 : ∀ n : ℕ, (PowerSeries.coeff 0 h) ^ n ∣
        PowerSeries.coeff 0 r * (PowerSeries.coeff 0 g) ^ n := by
      intro n
      obtain ⟨q, hq⟩ := hdiv n
      refine ⟨PowerSeries.coeff 0 q, ?_⟩
      have h0 := congrArg (PowerSeries.coeff 0) hq
      simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow] using h0
    obtain ⟨c, hc⟩ := hR (PowerSeries.coeff 0 g) (PowerSeries.coeff 0 h)
      (PowerSeries.coeff 0 r) hh0 hr0 hdiv0
    have hXdvd : (PowerSeries.X : PowerSeries R) ∣ g - PowerSeries.C c * h := by
      rw [← pow_one (PowerSeries.X : PowerSeries R), PowerSeries.X_pow_dvd_iff]
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_mul,
        PowerSeries.constantCoeff_C]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hc, mul_comm, sub_self]
    obtain ⟨g', hg'⟩ := hXdvd
    refine ⟨c, g', hg', fun n => ?_⟩
    have hsum : h ^ n ∣ r * (g - PowerSeries.C c * h) ^ n := by
      rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
      refine Finset.dvd_sum fun j hj => ?_
      have hjn : j ≤ n := Finset.mem_range_succ_iff.mp hj
      obtain ⟨q, hq⟩ := hdiv j
      have hpow : h ^ n = h ^ j * h ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjn]
      rw [hpow]
      have hterm : r * (g ^ j * (-(PowerSeries.C c * h)) ^ (n - j) * ↑(n.choose j)) =
          (r * g ^ j) * ((-(PowerSeries.C c)) ^ (n - j) * h ^ (n - j) * ↑(n.choose j)) := by
        rw [show -(PowerSeries.C c * h) = (-PowerSeries.C c) * h by ring, mul_pow]
        ring
      rw [hterm, hq]
      refine ⟨q * ((-PowerSeries.C c) ^ (n - j) * ↑(n.choose j)), ?_⟩
      ring
    rw [hg', mul_pow] at hsum
    obtain ⟨u, hu⟩ := hsum
    have hXn_dvd_hu : (PowerSeries.X : PowerSeries R) ^ n ∣ h ^ n * u := by
      refine ⟨r * g' ^ n, ?_⟩
      rw [← hu]; ring
    have hhn0 : PowerSeries.coeff 0 (h ^ n) ≠ 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact pow_ne_zero n hh0
    obtain ⟨u', hu'⟩ := X_pow_dvd_of_mul_unit0 hhn0 hXn_dvd_hu
    refine ⟨u', ?_⟩
    have heq : (PowerSeries.X : PowerSeries R) ^ n * (r * g' ^ n) =
        (PowerSeries.X : PowerSeries R) ^ n * (h ^ n * u') := by
      calc (PowerSeries.X : PowerSeries R) ^ n * (r * g' ^ n)
          = r * ((PowerSeries.X : PowerSeries R) ^ n * g' ^ n) := by ring
        _ = h ^ n * u := hu
        _ = h ^ n * ((PowerSeries.X : PowerSeries R) ^ n * u') := by rw [hu']
        _ = (PowerSeries.X : PowerSeries R) ^ n * (h ^ n * u') := by ring
    exact mul_left_cancel₀ (pow_ne_zero n PowerSeries.X_ne_zero) heq
  intro g hdiv
  let P : Type _ := { f : PowerSeries R // ∀ n : ℕ, h ^ n ∣ r * f ^ n }
  let next : P → R × P := fun f =>
    let hs := step f.1 f.2
    (hs.choose, ⟨hs.choose_spec.choose, hs.choose_spec.choose_spec.2⟩)
  have hnext : ∀ f : P,
      f.1 - PowerSeries.C (next f).1 * h = PowerSeries.X * (next f).2.1 := fun f =>
    (step f.1 f.2).choose_spec.choose_spec.1
  let seq : ℕ → P := Nat.rec ⟨g, hdiv⟩ (fun _ prev => (next prev).2)
  let cseq : ℕ → R := fun k => (next (seq k)).1
  have hseq_step : ∀ k : ℕ,
      (seq k).1 - PowerSeries.C (cseq k) * h = PowerSeries.X * (seq (k + 1)).1 :=
    fun k => hnext (seq k)
  let q : PowerSeries R := PowerSeries.mk cseq
  refine ⟨q, ?_⟩
  have hrem : ∀ k : ℕ,
      g - (∑ j ∈ Finset.range k, PowerSeries.C (cseq j) * PowerSeries.X ^ j) * h =
        PowerSeries.X ^ k * (seq k).1 := by
    intro k
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul]
      calc g - ((∑ j ∈ Finset.range k, PowerSeries.C (cseq j) * PowerSeries.X ^ j) * h +
            PowerSeries.C (cseq k) * PowerSeries.X ^ k * h)
          = (g - (∑ j ∈ Finset.range k, PowerSeries.C (cseq j) * PowerSeries.X ^ j) * h) -
            PowerSeries.X ^ k * (PowerSeries.C (cseq k) * h) := by ring
        _ = PowerSeries.X ^ k * (seq k).1 -
            PowerSeries.X ^ k * (PowerSeries.C (cseq k) * h) := by rw [ih]
        _ = PowerSeries.X ^ k * ((seq k).1 - PowerSeries.C (cseq k) * h) := by ring
        _ = PowerSeries.X ^ k * (PowerSeries.X * (seq (k + 1)).1) := by rw [hseq_step k]
        _ = PowerSeries.X ^ (k + 1) * (seq (k + 1)).1 := by rw [pow_succ]; ring
  have hq_lt : ∀ k j : ℕ, j ≤ k →
      PowerSeries.coeff j (q - ∑ i ∈ Finset.range (k + 1),
        PowerSeries.C (cseq i) * PowerSeries.X ^ i) = 0 := by
    intro k j hjk
    rw [map_sub, map_sum, PowerSeries.coeff_mk]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      simp [hne.symm]
    · intro hj
      exact (hj (Finset.mem_range.mpr (by omega))).elim
  have hdiff : g - q * h = 0 := by
    ext k
    rw [map_zero]
    let Qk : PowerSeries R := ∑ j ∈ Finset.range (k + 1), PowerSeries.C (cseq j) * PowerSeries.X ^ j
    have hsplit : g - q * h = (g - Qk * h) - (q - Qk) * h := by ring
    rw [hsplit, map_sub, hrem (k + 1)]
    have h1 : PowerSeries.coeff k (PowerSeries.X ^ (k + 1) * (seq (k + 1)).1) = 0 := by
      have hdvd : (PowerSeries.X : PowerSeries R) ^ (k + 1) ∣
          PowerSeries.X ^ (k + 1) * (seq (k + 1)).1 := dvd_mul_right _ _
      exact PowerSeries.X_pow_dvd_iff.mp hdvd k (Nat.lt_succ_self k)
    have h2 : PowerSeries.coeff k ((q - Qk) * h) = 0 := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [hq_lt k p.1 (by omega), zero_mul]
    rw [h1, h2, sub_self]
  have heq : g = q * h := sub_eq_zero.mp hdiff
  rw [heq, mul_comm]

lemma isCIC_powerSeries (hR : IsCIC R) : IsCIC (PowerSeries R) := by
  intro g h r hh hr hdiv
  by_cases hg : g = 0
  · subst hg; exact dvd_zero h
  let d : ℕ := psOrd h hh
  have hd_le_g : d ≤ psOrd g hg := by
    by_contra hlt
    push Not at hlt
    let n : ℕ := psOrd r hr + 1
    have hn_def : n = psOrd r hr + 1 := rfl
    have hne : r * g ^ n ≠ 0 := mul_ne_zero hr (pow_ne_zero n hg)
    have hle := psOrd_le_of_dvd (hdiv n) hne
    rw [psOrd_pow hh n, psOrd_mul hr (pow_ne_zero n hg), psOrd_pow hg n] at hle
    have hle1 : n * d ≤ psOrd r hr + n * psOrd g hg := hle
    have hle2 : n * (psOrd g hg + 1) ≤ n * d := Nat.mul_le_mul_left n hlt
    nlinarith
  obtain ⟨h', hh'⟩ := X_pow_dvd_of_psOrd hh (le_refl d)
  obtain ⟨g', hg'⟩ := X_pow_dvd_of_psOrd hg hd_le_g
  have hh'_ne : h' ≠ 0 := fun h0 => hh (by rw [hh', h0, mul_zero])
  have hh'0 : PowerSeries.coeff 0 h' ≠ 0 := by
    have hord := psOrd_mul (pow_ne_zero d PowerSeries.X_ne_zero) hh'_ne
    rw [psOrd_X_pow d] at hord
    have hord_eq : psOrd ((PowerSeries.X : PowerSeries R) ^ d * h')
        (mul_ne_zero (pow_ne_zero d PowerSeries.X_ne_zero) hh'_ne) = d :=
      psOrd_congr _ hh hh'.symm
    have hord_h' : psOrd h' hh'_ne = 0 := by omega
    simpa [hord_h'] using coeff_psOrd_ne_zero hh'_ne
  have hdiv' : ∀ n : ℕ, h' ^ n ∣ r * g' ^ n := by
    intro n
    obtain ⟨q, hq⟩ := hdiv n
    refine ⟨q, ?_⟩
    rw [hh', hg', mul_pow, mul_pow] at hq
    have hXd : (PowerSeries.X : PowerSeries R) ^ (d * n) ≠ 0 :=
      pow_ne_zero (d * n) PowerSeries.X_ne_zero
    have heq : (PowerSeries.X : PowerSeries R) ^ (d * n) * (r * g' ^ n) =
        (PowerSeries.X : PowerSeries R) ^ (d * n) * (h' ^ n * q) := by
      calc (PowerSeries.X : PowerSeries R) ^ (d * n) * (r * g' ^ n)
          = r * (((PowerSeries.X : PowerSeries R) ^ d) ^ n * g' ^ n) := by rw [← pow_mul]; ring
        _ = ((PowerSeries.X : PowerSeries R) ^ d) ^ n * h' ^ n * q := hq
        _ = (PowerSeries.X : PowerSeries R) ^ (d * n) * (h' ^ n * q) := by rw [← pow_mul]; ring
    exact mul_left_cancel₀ hXd heq
  let m : ℕ := psOrd r hr
  obtain ⟨r', hr'⟩ := X_pow_dvd_of_psOrd hr (le_refl m)
  have hr'_ne : r' ≠ 0 := fun h0 => hr (by rw [hr', h0, mul_zero])
  have hr'0 : PowerSeries.coeff 0 r' ≠ 0 := by
    have hord := psOrd_mul (pow_ne_zero m PowerSeries.X_ne_zero) hr'_ne
    rw [psOrd_X_pow m] at hord
    have hord_eq : psOrd ((PowerSeries.X : PowerSeries R) ^ m * r')
        (mul_ne_zero (pow_ne_zero m PowerSeries.X_ne_zero) hr'_ne) = m :=
      psOrd_congr _ hr hr'.symm
    have hord_r' : psOrd r' hr'_ne = 0 := by omega
    simpa [hord_r'] using coeff_psOrd_ne_zero hr'_ne
  have hdiv'' : ∀ n : ℕ, h' ^ n ∣ r' * g' ^ n := by
    intro n
    obtain ⟨q, hq⟩ := hdiv' n
    rw [hr'] at hq
    have hXm : (PowerSeries.X : PowerSeries R) ^ m ∣ h' ^ n * q :=
      ⟨r' * g' ^ n, by rw [← hq]; ring⟩
    have hhn0 : PowerSeries.coeff 0 (h' ^ n) ≠ 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact pow_ne_zero n hh'0
    obtain ⟨q', hq'⟩ := X_pow_dvd_of_mul_unit0 hhn0 hXm
    refine ⟨q', ?_⟩
    have heq : (PowerSeries.X : PowerSeries R) ^ m * (r' * g' ^ n) =
        (PowerSeries.X : PowerSeries R) ^ m * (h' ^ n * q') := by
      calc (PowerSeries.X : PowerSeries R) ^ m * (r' * g' ^ n)
          = (PowerSeries.X : PowerSeries R) ^ m * r' * g' ^ n := by ring
        _ = h' ^ n * q := hq
        _ = h' ^ n * ((PowerSeries.X : PowerSeries R) ^ m * q') := by rw [hq']
        _ = (PowerSeries.X : PowerSeries R) ^ m * (h' ^ n * q') := by ring
    exact mul_left_cancel₀ (pow_ne_zero m PowerSeries.X_ne_zero) heq
  obtain ⟨q, hq⟩ := isCIC_powerSeries_unit0 hR hh'0 hr'0 g' hdiv''
  refine ⟨q, ?_⟩
  rw [hh', hg', hq]
  ring

end

end PowerSeriesCIC

lemma isCIC_mvPowerSeries (d : ℕ) (K : Type*) [Field K] :
    @IsCIC (MvPowerSeries (Fin d) K) _ (isDomain_mvPowerSeries d K) := by
  induction d with
  | zero =>
    have : IsDomain (MvPowerSeries (Fin 0) K) := isDomain_mvPowerSeries 0 K
    exact isCIC_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) K).toRingEquiv.symm
      (isCIC_of_field K)
  | succ n ih =>
    have : IsDomain (MvPowerSeries (Fin n) K) := isDomain_mvPowerSeries n K
    have : IsDomain (MvPowerSeries (Fin (n + 1)) K) := isDomain_mvPowerSeries (n + 1) K
    exact isCIC_of_ringEquiv (MvPowerSeries.finSuccEquiv K n).toRingEquiv.symm
      (isCIC_powerSeries ih)

lemma isIntegrallyClosed_of_isCIC {A : Type*} [CommRing A] [IsDomain A] (hCIC : IsCIC A) :
    IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  obtain ⟨p, hp_monic, hp_eval⟩ := hx
  obtain ⟨⟨g, h_s⟩, hx_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
  dsimp only at hx_eq
  let h : A := h_s.1
  have hh_ne : h ≠ 0 := nonZeroDivisors.ne_zero h_s.2
  have hh_alg : algebraMap A (FractionRing A) h ≠ 0 :=
    fun h0 => hh_ne (IsFractionRing.injective A (FractionRing A) (by simpa using h0))
  have hx_mul : algebraMap A (FractionRing A) h * x = algebraMap A (FractionRing A) g := by
    rw [← hx_eq, IsLocalization.mk'_spec']
  let m : ℕ := p.natDegree
  have hpow_span : ∀ n : ℕ, ∃ c : Fin m → A,
      x ^ n = ∑ i : Fin m, algebraMap A (FractionRing A) (c i) * x ^ i.val := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hnm : n < m
      · refine ⟨fun i => if i.val = n then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single ⟨n, hnm⟩]
        · simp
        · intro i _ hne
          have : i.val ≠ n := fun h => hne (Fin.ext h)
          simp [this]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · have hm_le : m ≤ n := not_lt.mp hnm
        have hxm : x ^ m =
            ∑ j ∈ Finset.range m,
              algebraMap A (FractionRing A) (-p.coeff j) * x ^ j := by
          have hev := hp_eval
          rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
            hp_monic.coeff_natDegree, map_one, one_mul] at hev
          have hsub := eq_neg_of_add_eq_zero_right hev
          rw [hsub, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_neg, neg_mul]
        have hxn : x ^ n =
            ∑ j ∈ Finset.range m,
              algebraMap A (FractionRing A) (-p.coeff j) * x ^ (n - m + j) := by
          calc x ^ n = x ^ (n - m) * x ^ m := by rw [← pow_add, Nat.sub_add_cancel hm_le]
            _ = x ^ (n - m) * ∑ j ∈ Finset.range m,
                algebraMap A (FractionRing A) (-p.coeff j) * x ^ j := by rw [hxm]
            _ = ∑ j ∈ Finset.range m,
                algebraMap A (FractionRing A) (-p.coeff j) * x ^ (n - m + j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [pow_add]; ring
        have hlt : ∀ j ∈ Finset.range m, n - m + j < n := by
          intro j hj
          have := Finset.mem_range.mp hj
          omega
        choose d hd using fun j (hj : j ∈ Finset.range m) => ih (n - m + j) (hlt j hj)
        refine ⟨fun i => ∑ j : Fin m, -p.coeff j.val * d j.val (Finset.mem_range.mpr j.isLt) i, ?_⟩
        rw [hxn, ← Finset.sum_coe_sort (Finset.range m)]
        calc (∑ j : Finset.range m,
              algebraMap A (FractionRing A) (-p.coeff j.val) * x ^ (n - m + j.val))
            = ∑ j : Fin m,
              algebraMap A (FractionRing A) (-p.coeff j.val) * x ^ (n - m + j.val) := by
              refine Finset.sum_equiv (Equiv.ofBijective
                (fun j : Finset.range m => (⟨j.val, Finset.mem_range.mp j.2⟩ : Fin m))
                ⟨fun a b hab => Subtype.ext (congrArg Fin.val hab),
                 fun j => ⟨⟨j.val, Finset.mem_range.mpr j.isLt⟩, rfl⟩⟩)
                (fun _ => by simp) (fun _ _ => rfl)
          _ = ∑ j : Fin m, algebraMap A (FractionRing A) (-p.coeff j.val) *
              ∑ i : Fin m, algebraMap A (FractionRing A)
                (d j.val (Finset.mem_range.mpr j.isLt) i) * x ^ i.val := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hd j.val (Finset.mem_range.mpr j.isLt)]
          _ = ∑ j : Fin m, ∑ i : Fin m,
              algebraMap A (FractionRing A)
                (-p.coeff j.val * d j.val (Finset.mem_range.mpr j.isLt) i) * x ^ i.val := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_mul, mul_assoc]
          _ = ∑ i : Fin m, ∑ j : Fin m,
              algebraMap A (FractionRing A)
                (-p.coeff j.val * d j.val (Finset.mem_range.mpr j.isLt) i) * x ^ i.val :=
              Finset.sum_comm
          _ = ∑ i : Fin m, algebraMap A (FractionRing A)
                (∑ j : Fin m, -p.coeff j.val * d j.val (Finset.mem_range.mpr j.isLt) i) *
                x ^ i.val := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_sum, Finset.sum_mul]
  have hdiv : ∀ n : ℕ, h ^ n ∣ h ^ m * g ^ n := by
    intro n
    obtain ⟨c, hc⟩ := hpow_span n
    let a : A := ∑ i : Fin m, c i * h ^ (m - i.val) * g ^ i.val
    refine ⟨a, ?_⟩
    apply IsFractionRing.injective A (FractionRing A)
    have h1 : algebraMap A (FractionRing A) (h ^ m) * x ^ n =
        algebraMap A (FractionRing A) a := by
      rw [hc, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have him : i.val ≤ m := le_of_lt i.isLt
      have hhi : algebraMap A (FractionRing A) (h ^ m) * x ^ i.val =
          algebraMap A (FractionRing A) (h ^ (m - i.val) * g ^ i.val) := by
        rw [map_mul, map_pow, map_pow, map_pow, ← hx_mul, mul_pow, ← mul_assoc,
          ← pow_add, Nat.sub_add_cancel him]
      calc algebraMap A (FractionRing A) (h ^ m) *
            (algebraMap A (FractionRing A) (c i) * x ^ i.val)
          = algebraMap A (FractionRing A) (c i) *
            (algebraMap A (FractionRing A) (h ^ m) * x ^ i.val) := by ring
        _ = algebraMap A (FractionRing A) (c i) *
            algebraMap A (FractionRing A) (h ^ (m - i.val) * g ^ i.val) := by rw [hhi]
        _ = algebraMap A (FractionRing A) (c i * h ^ (m - i.val) * g ^ i.val) := by
            simp only [map_mul, mul_assoc]
    have h2 : algebraMap A (FractionRing A) (h ^ n) * (algebraMap A (FractionRing A) (h ^ m) * x ^ n) =
        algebraMap A (FractionRing A) (h ^ m * g ^ n) := by
      rw [map_mul, map_pow, map_pow, map_pow, ← hx_mul, mul_pow]
      ring
    rw [h1, ← map_mul] at h2
    exact h2.symm
  obtain ⟨y, hy⟩ := hCIC g h (h ^ m) hh_ne (pow_ne_zero m hh_ne) hdiv
  refine ⟨y, ?_⟩
  apply mul_left_cancel₀ hh_alg
  rw [hx_mul, hy, map_mul]

/-! ### Section 2: Characteristic 0 direct summand via normalized field trace -/

section CharZeroCase

lemma split_domain_charZero {d : ℕ} {K : Type} [Field K] [CharZero K]
    {B : Type} [CommRing B] [IsDomain B]
    [Algebra (MvPowerSeries (Fin d) K) B]
    (hfin : Module.Finite (MvPowerSeries (Fin d) K) B)
    (hinj : Function.Injective (algebraMap (MvPowerSeries (Fin d) K) B)) :
    ∃ π : B →ₗ[MvPowerSeries (Fin d) K] MvPowerSeries (Fin d) K, π 1 = 1 := by
  classical
  let A := MvPowerSeries (Fin d) K
  have : IsDomain A := isDomain_mvPowerSeries d K
  have hCIC : IsCIC A := isCIC_mvPowerSeries d K
  have hIC : IsIntegrallyClosed A := isIntegrallyClosed_of_isCIC hCIC
  let F := FractionRing A
  let L := FractionRing B
  have hmap_nzd : ∀ x ∈ nonZeroDivisors A, algebraMap A B x ∈ nonZeroDivisors B := by
    intro x hx
    rw [mem_nonZeroDivisors_iff_ne_zero] at hx ⊢
    intro h0
    exact hx (hinj (by simpa using h0))
  let φ : F →+* L :=
    IsLocalization.map L (algebraMap A B) (show nonZeroDivisors A ≤
      (nonZeroDivisors B).comap (algebraMap A B) from hmap_nzd)
  let _ : Algebra F L := φ.toAlgebra
  have hcomm : ∀ a : A, algebraMap F L (algebraMap A F a) =
      algebraMap B L (algebraMap A B a) := fun a => by
    change φ (algebraMap A F a) = _
    exact IsLocalization.map_eq _ a
  have : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq (fun a => (hcomm a).symm)
  have hIntAB : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hinv_mem : ∀ b : B, b ≠ 0 → ∃ a : A, a ≠ 0 ∧ ∃ b' : B, b * b' = algebraMap A B a := by
    intro b hb
    obtain ⟨p, hp_monic, hp_eval⟩ := hIntAB.isIntegral b
    have hp_ne : p ≠ 0 := hp_monic.ne_zero
    let k : ℕ := p.natTrailingDegree
    have hk_ne : p.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp_ne
    have hk_le : k ≤ p.natDegree := Polynomial.natTrailingDegree_le_natDegree p
    have hcoeff_lt : ∀ j < k, p.coeff j = 0 := fun j hj =>
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj
    let qpoly : Polynomial A := ∑ i ∈ Finset.range (p.natDegree - k),
      Polynomial.C (p.coeff (k + 1 + i)) * Polynomial.X ^ i
    have hp_factor : p = Polynomial.X ^ k * (Polynomial.C (p.coeff k) + Polynomial.X * qpoly) := by
      refine Polynomial.ext fun n => ?_
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hkn
      · rw [Polynomial.coeff_add, Polynomial.coeff_C]
        by_cases h0 : n - k = 0
        · have hnk : n = k := by omega
          subst hnk
          simp
        · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero h0
          rw [if_neg h0, zero_add, ht, Polynomial.coeff_X_mul]
          dsimp only [qpoly]
          rw [Polynomial.finsetSum_coeff]
          by_cases hlt : t < p.natDegree - k
          · rw [Finset.sum_eq_single t]
            · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
              congr 1; omega
            · intro i _ hne
              rw [Polynomial.coeff_C_mul_X_pow, if_neg hne.symm]
            · intro hmem; exact (hmem (Finset.mem_range.mpr hlt)).elim
          · rw [Finset.sum_eq_zero]
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (n := n) (by omega)
            · intro i hi
              rw [Polynomial.coeff_C_mul_X_pow, if_neg]
              have := Finset.mem_range.mp hi
              omega
      · exact hcoeff_lt n (not_le.mp hkn)
    have heval := hp_eval
    rw [hp_factor, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at heval
    have hzero : Polynomial.eval₂ (algebraMap A B) b
        (Polynomial.C (p.coeff k) + Polynomial.X * qpoly) = 0 :=
      (mul_eq_zero.mp heval).resolve_left (pow_ne_zero k hb)
    rw [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hzero
    refine ⟨-p.coeff k, neg_ne_zero.mpr hk_ne, Polynomial.eval₂ (algebraMap A B) b qpoly, ?_⟩
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_right hzero
  have hFD : Module.Finite F L := by
    obtain ⟨s, hs⟩ := hfin
    rw [Module.finite_def]
    refine ⟨s.image (algebraMap B L), ?_⟩
    rw [eq_top_iff]
    intro z _
    obtain ⟨⟨num, den⟩, hz_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors B) z
    dsimp only at hz_eq
    rw [← hz_eq]
    have hden_ne : (den : B) ≠ 0 := nonZeroDivisors.ne_zero den.2
    obtain ⟨a, ha_ne, b', hb'⟩ := hinv_mem den hden_ne
    have hnum_mem : num * b' ∈ Submodule.span A (s : Set B) := by
      rw [hs]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at hnum_mem
    obtain ⟨l, hl⟩ := hnum_mem
    have hden_L : algebraMap B L den ≠ 0 :=
      fun h0 => hden_ne (IsFractionRing.injective B L (by simpa using h0))
    have ha_F : algebraMap A F a ≠ 0 :=
      fun h0 => ha_ne (IsFractionRing.injective A F (by rw [h0, map_zero]))
    have hz_eq : IsLocalization.mk' L num den =
        (algebraMap A F a)⁻¹ • algebraMap B L (num * b') := by
      apply mul_left_cancel₀ hden_L
      have h1 : algebraMap B L den * IsLocalization.mk' L num den = algebraMap B L num :=
        IsLocalization.mk'_spec' L num den
      rw [h1, Algebra.smul_def, map_inv₀, map_mul]
      have h2 : algebraMap B L den * ((algebraMap F L (algebraMap A F a))⁻¹ *
          (algebraMap B L num * algebraMap B L b')) =
          algebraMap B L num * ((algebraMap F L (algebraMap A F a))⁻¹ *
            algebraMap B L (den * b')) := by
        rw [map_mul]; ring
      have ha_L : algebraMap F L (algebraMap A F a) ≠ 0 :=
        (map_ne_zero_iff (algebraMap F L) (algebraMap F L).injective).mpr ha_F
      rw [h2, hb', ← hcomm a, inv_mul_cancel₀ ha_L, mul_one]
    rw [hz_eq]
    refine Submodule.smul_mem _ _ ?_
    rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun b hb => ?_
    rw [Algebra.smul_def, map_mul, ← hcomm, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b.1, b.2, rfl⟩)
  have htr_mem : ∀ b : B, ∃ a : A, algebraMap A F a = Algebra.trace F L (algebraMap B L b) := by
    intro b
    have hint_b : IsIntegral A (algebraMap B L b) := (hIntAB.isIntegral b).algebraMap
    have hint_tr : IsIntegral A (Algebra.trace F L (algebraMap B L b)) :=
      Algebra.isIntegral_trace hint_b
    exact hIC.isIntegral_iff.mp hint_tr
  choose trA htrA using htr_mem
  have htrA_add : ∀ x y : B, trA (x + y) = trA x + trA y := fun x y => by
    apply IsFractionRing.injective A F
    rw [map_add, htrA, htrA, htrA, map_add, map_add]
  have htrA_smul : ∀ (a : A) (x : B), trA (a • x) = a * trA x := fun a x => by
    apply IsFractionRing.injective A F
    rw [map_mul, htrA, htrA, Algebra.smul_def, map_mul, ← hcomm a, ← Algebra.smul_def,
      LinearMap.map_smul, smul_eq_mul]
  let t : B →ₗ[A] A :=
    { toFun := trA
      map_add' := htrA_add
      map_smul' := htrA_smul }
  let n : ℕ := Module.finrank F L
  have hn_pos : 0 < n := Module.finrank_pos
  have ht1 : t 1 = (n : A) := by
    apply IsFractionRing.injective A F
    change algebraMap A F (trA 1) = algebraMap A F (n : A)
    rw [htrA 1, map_one, show (1 : L) = algebraMap F L 1 from (map_one _).symm,
      Algebra.trace_algebraMap, nsmul_eq_mul, mul_one, map_natCast]
  have hn_unit : IsUnit (n : A) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have hconst : MvPowerSeries.constantCoeff (n : A) = (n : K) := map_natCast _ n
    rw [hconst]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (ne_of_gt hn_pos))
  obtain ⟨u, hu⟩ := hn_unit
  refine ⟨(u⁻¹ : Aˣ).val • t, ?_⟩
  simp only [LinearMap.smul_apply, ht1, ← hu, smul_eq_mul, Units.inv_mul]

end CharZeroCase

/-! ### Section 3: Characteristic `p > 0` direct summand via Hochster Frobenius splitting -/

section CharPCase

lemma coeff_pow_prime_pow {d p : ℕ} {K : Type*} [Field K] [Fact p.Prime] [CharP K p]
    (e : ℕ) (a : MvPowerSeries (Fin d) K) (γ : Fin d →₀ ℕ) :
    MvPowerSeries.coeff γ (a ^ (p ^ e)) =
      if ∀ i : Fin d, p ^ e ∣ γ i then
        (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i => γ i / p ^ e) a) ^ (p ^ e)
      else 0 := by
  let q : ℕ := p ^ e
  have hq_pos : 0 < q := pow_pos (Fact.out : p.Prime).pos e
  have : CharP (MvPowerSeries (Fin d) K) p :=
    ((MvPowerSeries.C : K →+* MvPowerSeries (Fin d) K).charP_iff_charP p).mp inferInstance
  let S : Finset (Fin d →₀ ℕ) :=
    (Fintype.piFinset fun i : Fin d => Finset.range (γ i + 1)).image
      Finsupp.equivFunOnFinite.symm
  let P : MvPowerSeries (Fin d) K :=
    ∑ α ∈ S, MvPowerSeries.monomial α (MvPowerSeries.coeff α a)
  let h : MvPowerSeries (Fin d) K := a - P
  have hmemS : ∀ α : Fin d →₀ ℕ, (∀ i, α i ≤ γ i) → α ∈ S := by
    intro α hα
    rw [Finset.mem_image]
    refine ⟨fun i => α i, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hα i))
    · ext i; simp
  have hh_zero : ∀ α : Fin d →₀ ℕ, (∀ i, α i ≤ γ i) → MvPowerSeries.coeff α h = 0 := by
    intro α hα
    dsimp only [h, P]
    rw [map_sub, map_sum, Finset.sum_eq_single α]
    · simp
    · intro β _ hne
      rw [MvPowerSeries.coeff_monomial, if_neg hne.symm]
    · intro hnot
      exact (hnot (hmemS α hα)).elim
  have hhq_zero : MvPowerSeries.coeff γ (h ^ q) = 0 := by
    have hq_eq : h ^ q = h * h ^ (q - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hq_pos]
    rw [hq_eq, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hle : ∀ i, x.1 i ≤ γ i := fun i => by
      have := congrArg (fun f : Fin d →₀ ℕ => f i) hx
      simp only [Finsupp.coe_add, Pi.add_apply] at this
      omega
    rw [hh_zero x.1 hle, zero_mul]
  have ha_eq : a = P + h := by simp [h]
  have haq : MvPowerSeries.coeff γ (a ^ q) = MvPowerSeries.coeff γ (P ^ q) := by
    rw [ha_eq, add_pow_char_pow, map_add, hhq_zero, add_zero]
  rw [haq]
  dsimp only [P]
  rw [sum_pow_char_pow, map_sum]
  have hmon_pow : ∀ (m : ℕ) (α : Fin d →₀ ℕ),
      (MvPowerSeries.monomial α (MvPowerSeries.coeff α a)) ^ m =
        MvPowerSeries.monomial (m • α) ((MvPowerSeries.coeff α a) ^ m) := by
    intro m α
    induction m with
    | zero =>
      simp only [pow_zero, zero_smul]
      ext β
      by_cases h0 : β = 0
      · subst h0; simp [MvPowerSeries.coeff_one]
      · simp [MvPowerSeries.coeff_one, h0]
    | succ k ih =>
      rw [pow_succ, ih, MvPowerSeries.monomial_mul_monomial, pow_succ, succ_nsmul]
  simp_rw [hmon_pow (p ^ e), MvPowerSeries.coeff_monomial]
  split_ifs with hdiv
  · let ν : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => γ i / q
    have hν_apply (i : Fin d) : ν i = γ i / q :=
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun i => γ i / q)) i
    have hqν : q • ν = γ := by
      ext i
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hν_apply]
      exact Nat.mul_div_cancel' (hdiv i)
    have hνS : ν ∈ S := hmemS ν fun i => by
      rw [hν_apply]
      exact Nat.div_le_self (γ i) q
    rw [Finset.sum_eq_single ν]
    · rw [if_pos hqν.symm]
    · intro α _ hne
      rw [if_neg]
      intro heq
      apply hne
      ext i
      have hi := congrArg (fun f : Fin d →₀ ℕ => f i) (heq.symm.trans hqν.symm)
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
      exact Nat.eq_of_mul_eq_mul_left hq_pos hi
    · intro hnot; exact (hnot hνS).elim
  · refine Finset.sum_eq_zero fun α _ => ?_
    rw [if_neg]
    intro heq
    apply hdiv
    intro i
    have hi := congrArg (fun f : Fin d →₀ ℕ => f i) heq
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
    exact ⟨α i, hi⟩

private def FrobMod (K : Type*) : Type _ := K

private lemma exists_frob_functional {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (e : ℕ) {c0 : K} (hc0 : c0 ≠ 0) :
    ∃ μ : K → K,
      (∀ x y, μ (x + y) = μ x + μ y) ∧
      (∀ r x, μ (r ^ (p ^ e) * x) = r * μ x) ∧
      μ c0 = 1 := by
  let frob : K →+* K := iterateFrobenius K p e
  have hfrob : ∀ r : K, frob r = r ^ (p ^ e) := fun r => by
    simp [frob, iterateFrobenius_def]
  let toF : K ≃ FrobMod K := Equiv.refl K
  let _ : CommRing (FrobMod K) := inferInstanceAs (CommRing K)
  let _ : Algebra K (FrobMod K) := frob.toAlgebra
  have hsmul : ∀ (r x : K), r • toF x = toF (r ^ (p ^ e) * x) := fun r x => by
    change frob r * x = r ^ (p ^ e) * x
    rw [hfrob]
  let c0' : FrobMod K := toF c0
  let S : Submodule K (FrobMod K) := Submodule.span K ({c0'} : Set (FrobMod K))
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  have hS_inj : ∀ r : K, r • c0' = 0 → r = 0 := fun r hr => by
    rw [show c0' = toF c0 from rfl, hsmul] at hr
    have hmul : r ^ (p ^ e) * c0 = 0 := hr
    exact (pow_eq_zero_iff (ne_of_gt (pow_pos (Fact.out : p.Prime).pos e))).mp
      ((mul_eq_zero.mp hmul).resolve_right hc0)
  let fS : S →ₗ[K] K :=
    { toFun := fun s => (Submodule.mem_span_singleton.mp s.2).choose
      map_add' := fun s₁ s₂ => by
        have h1 := (Submodule.mem_span_singleton.mp s₁.2).choose_spec
        have h2 := (Submodule.mem_span_singleton.mp s₂.2).choose_spec
        have h12 := (Submodule.mem_span_singleton.mp (s₁ + s₂).2).choose_spec
        have heq : ((Submodule.mem_span_singleton.mp (s₁ + s₂).2).choose -
            ((Submodule.mem_span_singleton.mp s₁.2).choose +
             (Submodule.mem_span_singleton.mp s₂.2).choose)) • c0' = 0 := by
          rw [sub_smul, add_smul, h1, h2, h12, Submodule.coe_add, sub_self]
        exact sub_eq_zero.mp (hS_inj _ heq)
      map_smul' := fun r s => by
        have h1 := (Submodule.mem_span_singleton.mp s.2).choose_spec
        have hr := (Submodule.mem_span_singleton.mp (r • s).2).choose_spec
        have heq : ((Submodule.mem_span_singleton.mp (r • s).2).choose -
            r * (Submodule.mem_span_singleton.mp s.2).choose) • c0' = 0 := by
          rw [sub_smul, mul_smul, h1, hr, SetLike.val_smul, sub_self]
        exact sub_eq_zero.mp (hS_inj _ heq) }
  have hfS_c0 : fS ⟨c0', Submodule.subset_span (Set.mem_singleton c0')⟩ = 1 := by
    have h1 := (Submodule.mem_span_singleton.mp
      (Submodule.subset_span (Set.mem_singleton c0') : c0' ∈ S)).choose_spec
    have heq : ((Submodule.mem_span_singleton.mp
        (Submodule.subset_span (Set.mem_singleton c0') : c0' ∈ S)).choose - 1) • c0' = 0 := by
      rw [sub_smul, h1, one_smul, sub_self]
    exact sub_eq_zero.mp (hS_inj _ heq)
  let proj : FrobMod K →ₗ[K] S := Submodule.projectionOnto S T hST
  let μ : FrobMod K →ₗ[K] K := fS.comp proj
  refine ⟨fun x => μ (toF x), fun x y => map_add μ (toF x) (toF y), fun r x => ?_, ?_⟩
  · have h1 : μ (r • toF x) = r • μ (toF x) := μ.map_smul r (toF x)
    rw [hsmul, smul_eq_mul] at h1
    exact h1
  · change fS (proj c0') = 1
    have hproj : proj c0' = ⟨c0', Submodule.subset_span (Set.mem_singleton c0')⟩ :=
      Submodule.projectionOnto_apply_left hST
        ⟨c0', Submodule.subset_span (Set.mem_singleton c0')⟩
    rw [hproj, hfS_c0]

lemma split_domain_charP {d p : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p]
    {B : Type} [CommRing B] [IsDomain B]
    [Algebra (MvPowerSeries (Fin d) K) B]
    (hfin : Module.Finite (MvPowerSeries (Fin d) K) B)
    (hinj : Function.Injective (algebraMap (MvPowerSeries (Fin d) K) B)) :
    ∃ π : B →ₗ[MvPowerSeries (Fin d) K] MvPowerSeries (Fin d) K, π 1 = 1 := by
  classical
  let A := MvPowerSeries (Fin d) K
  have : IsDomain A := isDomain_mvPowerSeries d K
  have : CharP A p :=
    ((MvPowerSeries.C : K →+* A).charP_iff_charP p).mp inferInstance
  have : CharP B p :=
    ⟨fun n => by
      rw [← map_natCast (algebraMap A B), ← map_zero (algebraMap A B), hinj.eq_iff,
        CharP.cast_eq_zero_iff A p n]⟩
  -- Step 1: Construct an A-linear map psi : B -> A with psi 1 = c != 0
  let F := FractionRing A
  let L := FractionRing B
  have hmap_nzd : ∀ x ∈ nonZeroDivisors A, algebraMap A B x ∈ nonZeroDivisors B := by
    intro x hx
    rw [mem_nonZeroDivisors_iff_ne_zero] at hx ⊢
    intro h0
    exact hx (hinj (by simpa using h0))
  let φ : F →+* L :=
    IsLocalization.map L (algebraMap A B) (show nonZeroDivisors A ≤
      (nonZeroDivisors B).comap (algebraMap A B) from hmap_nzd)
  let _ : Algebra F L := φ.toAlgebra
  have hcomm : ∀ a : A, algebraMap F L (algebraMap A F a) =
      algebraMap B L (algebraMap A B a) := fun a => by
    change φ (algebraMap A F a) = _
    exact IsLocalization.map_eq _ a
  -- Existence of an F-linear retraction ψ₀ : L →ₗ[F] F with ψ₀ 1 = 1
  let S1 : Submodule F L := Submodule.span F ({(1 : L)} : Set L)
  obtain ⟨T1, hST1⟩ := Submodule.exists_isCompl S1
  have h1_inj : ∀ r : F, r • (1 : L) = 0 → r = 0 := fun r hr => by
    rw [Algebra.smul_def, mul_one] at hr
    exact φ.injective (by simpa using hr)
  let f1 : S1 →ₗ[F] F :=
    { toFun := fun s => (Submodule.mem_span_singleton.mp s.2).choose
      map_add' := fun s₁ s₂ => by
        have h1 := (Submodule.mem_span_singleton.mp s₁.2).choose_spec
        have h2 := (Submodule.mem_span_singleton.mp s₂.2).choose_spec
        have h12 := (Submodule.mem_span_singleton.mp (s₁ + s₂).2).choose_spec
        have heq : ((Submodule.mem_span_singleton.mp (s₁ + s₂).2).choose -
            ((Submodule.mem_span_singleton.mp s₁.2).choose +
             (Submodule.mem_span_singleton.mp s₂.2).choose)) • (1 : L) = 0 := by
          rw [sub_smul, add_smul, h1, h2, h12, Submodule.coe_add, sub_self]
        exact sub_eq_zero.mp (h1_inj _ heq)
      map_smul' := fun r s => by
        have h1 := (Submodule.mem_span_singleton.mp s.2).choose_spec
        have hr := (Submodule.mem_span_singleton.mp (r • s).2).choose_spec
        have heq : ((Submodule.mem_span_singleton.mp (r • s).2).choose -
            r * (Submodule.mem_span_singleton.mp s.2).choose) • (1 : L) = 0 := by
          rw [sub_smul, mul_smul, h1, hr, SetLike.val_smul, sub_self]
        exact sub_eq_zero.mp (h1_inj _ heq) }
  let ψ₀ : L →ₗ[F] F := f1.comp (Submodule.projectionOnto S1 T1 hST1)
  have hψ₀_one : ψ₀ 1 = 1 := by
    dsimp only [ψ₀, LinearMap.comp_apply]
    have hproj : Submodule.projectionOnto S1 T1 hST1 (1 : L) =
        ⟨1, Submodule.subset_span (Set.mem_singleton 1)⟩ :=
      Submodule.projectionOnto_apply_left hST1
        ⟨1, Submodule.subset_span (Set.mem_singleton 1)⟩
    rw [hproj]
    have h1 := (Submodule.mem_span_singleton.mp
      (Submodule.subset_span (Set.mem_singleton (1 : L)) : (1 : L) ∈ S1)).choose_spec
    have heq : ((Submodule.mem_span_singleton.mp
        (Submodule.subset_span (Set.mem_singleton (1 : L)) : (1 : L) ∈ S1)).choose - 1) •
        (1 : L) = 0 := by
      rw [sub_smul, h1, one_smul, sub_self]
    exact sub_eq_zero.mp (h1_inj _ heq)
  -- Clear denominators over a finite A-generating set of B
  obtain ⟨s, hs⟩ := hfin
  let pair (b : s) :=
    (IsLocalization.mk'_surjective (nonZeroDivisors A) (ψ₀ (algebraMap B L b.1))).choose
  let num (b : s) : A := (pair b).1
  let den (b : s) : nonZeroDivisors A := (pair b).2
  have hfrac (b : s) : IsLocalization.mk' F (num b) (den b) = ψ₀ (algebraMap B L b.1) :=
    (IsLocalization.mk'_surjective (nonZeroDivisors A) (ψ₀ (algebraMap B L b.1))).choose_spec
  let c : A := ∏ b : s, (den b).1
  have hc_ne : c ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun b _ => nonZeroDivisors.ne_zero (den b).2
  have hcle : ∀ b : s, ∃ a : A,
      algebraMap A F a = algebraMap A F c * ψ₀ (algebraMap B L b.1) := by
    intro b
    let rest : A := ∏ b' ∈ Finset.univ.erase b, (den b').1
    have hc_eq : c = (den b).1 * rest := (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)).symm
    refine ⟨rest * num b, ?_⟩
    rw [hc_eq, map_mul, map_mul, ← hfrac b]
    calc algebraMap A F rest * algebraMap A F (num b)
        = algebraMap A F rest * (algebraMap A F (den b).1 * IsLocalization.mk' F (num b) (den b)) := by
          rw [IsLocalization.mk'_spec']
      _ = algebraMap A F (den b).1 * algebraMap A F rest * IsLocalization.mk' F (num b) (den b) := by
          ring
  choose a_gen ha_gen using hcle
  have hpsi_mem : ∀ x : B, ∃ y : A,
      algebraMap A F y = algebraMap A F c * ψ₀ (algebraMap B L x) := by
    intro x
    have hx_mem : x ∈ Submodule.span A (s : Set B) := by rw [hs]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at hx_mem
    obtain ⟨l, hl⟩ := hx_mem
    refine ⟨l.sum fun b r => r * a_gen b, ?_⟩
    rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum, map_sum,
      map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, ha_gen b, Algebra.smul_def, map_mul, ← hcomm,
      show algebraMap F L (algebraMap A F (l b)) * algebraMap B L b.1 =
        (algebraMap A F (l b)) • algebraMap B L b.1 from (Algebra.smul_def _ _).symm,
      LinearMap.map_smul, smul_eq_mul]
    ring
  choose ψ_fun hψ_fun using hpsi_mem
  let ψ : B →ₗ[A] A :=
    { toFun := ψ_fun
      map_add' := fun x y => by
        apply IsFractionRing.injective A F
        rw [map_add, hψ_fun, hψ_fun, hψ_fun, map_add, map_add, mul_add]
      map_smul' := fun a x => by
        apply IsFractionRing.injective A F
        rw [RingHom.id_apply, smul_eq_mul, map_mul, hψ_fun, hψ_fun, Algebra.smul_def, map_mul,
          ← hcomm, show algebraMap F L (algebraMap A F a) * algebraMap B L x =
            (algebraMap A F a) • algebraMap B L x from (Algebra.smul_def _ _).symm,
          LinearMap.map_smul, smul_eq_mul]
        ring }
  have hψ_one : ψ 1 = c := by
    apply IsFractionRing.injective A F
    change algebraMap A F (ψ_fun 1) = algebraMap A F c
    rw [hψ_fun 1, map_one, hψ₀_one, mul_one]
  -- Step 2: Pick nonzero coefficient coeff β c and e with β i < p ^ e
  have hex_beta : ∃ β : Fin d →₀ ℕ, MvPowerSeries.coeff β c ≠ 0 := by
    by_contra h
    push Not at h
    exact hc_ne (by ext β; exact h β)
  obtain ⟨β, hβ_ne⟩ := hex_beta
  let e : ℕ := (Finset.univ.sup fun i : Fin d => β i) + 1
  let q : ℕ := p ^ e
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq_pos : 0 < q := pow_pos (Fact.out : p.Prime).pos e
  have hβ_lt : ∀ i : Fin d, β i < q := by
    intro i
    have hle : β i ≤ Finset.univ.sup fun j : Fin d => β j :=
      Finset.le_sup (f := fun j : Fin d => β j) (Finset.mem_univ i)
    have hlt1 : β i < e := Nat.lt_succ_of_le hle
    have hlt2 : e < 2 ^ e := Nat.lt_two_pow_self
    have hpow : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp_ge2 e
    exact lt_of_lt_of_le (lt_trans hlt1 hlt2) hpow
  -- Step 3: Build τ : A → A from a Frobenius-semilinear functional μ : K → K
  obtain ⟨μ, hμ_add, hμ_smul, hμ_c⟩ := exists_frob_functional e hβ_ne
  let τ : A → A := fun f δ => μ (MvPowerSeries.coeff (q • δ + β) f)
  have hμ_zero : μ 0 = 0 := by
    have h : μ 0 + μ 0 = μ 0 + 0 := by rw [← hμ_add, add_zero, add_zero]
    exact add_left_cancel h
  have hμ_sum : ∀ (t : Finset ((Fin d →₀ ℕ) × (Fin d →₀ ℕ)))
      (g : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) → K), μ (∑ i ∈ t, g i) = ∑ i ∈ t, μ (g i) := by
    intro t g
    induction t using Finset.induction_on with
    | empty => simp [hμ_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, hμ_add, ih, Finset.sum_insert ha]
  have hτ_add : ∀ f g : A, τ (f + g) = τ f + τ g := by
    intro f g
    ext δ
    change μ (MvPowerSeries.coeff (q • δ + β) (f + g)) =
      μ (MvPowerSeries.coeff (q • δ + β) f) + μ (MvPowerSeries.coeff (q • δ + β) g)
    rw [map_add, hμ_add]
  have hτ_frob : ∀ a f : A, τ (a ^ q * f) = a * τ f := by
    intro a f
    ext δ
    change μ (MvPowerSeries.coeff (q • δ + β) (a ^ q * f)) = MvPowerSeries.coeff δ (a * τ f)
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, hμ_sum]
    let emb : ((Fin d →₀ ℕ) × (Fin d →₀ ℕ)) ↪ ((Fin d →₀ ℕ) × (Fin d →₀ ℕ)) :=
      ⟨fun z => (q • z.1, q • z.2 + β), fun z₁ z₂ h => by
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        have h1' : z₁.1 = z₂.1 := by
          ext i
          have hi := congrArg (fun g : Fin d →₀ ℕ => g i) h1
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
          exact Nat.eq_of_mul_eq_mul_left hq_pos hi
        have h2' : z₁.2 = z₂.2 := by
          ext i
          have hi := congrArg (fun g : Fin d →₀ ℕ => g i) h2
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
            smul_eq_mul] at hi
          exact Nat.eq_of_mul_eq_mul_left hq_pos (Nat.add_right_cancel hi)
        exact Prod.ext h1' h2'⟩
    have hsub : (Finset.HasAntidiagonal.antidiagonal δ).map emb ⊆
        Finset.HasAntidiagonal.antidiagonal (q • δ + β) := by
      intro z hz
      rw [Finset.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hw ⊢
      change q • w.1 + (q • w.2 + β) = q • δ + β
      rw [← add_assoc, ← smul_add, hw]
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun w _ => ?_
      change μ (MvPowerSeries.coeff (q • w.1) (a ^ q) *
        MvPowerSeries.coeff (q • w.2 + β) f) = _
      rw [coeff_pow_prime_pow e a (q • w.1)]
      have hdiv : ∀ i : Fin d, q ∣ (q • w.1) i := fun i => by
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact dvd_mul_right q (w.1 i)
      rw [if_pos hdiv]
      have hdiv_eq : (Finsupp.equivFunOnFinite.symm fun i => (q • w.1) i / q) = w.1 := by
        ext i
        have happly : (Finsupp.equivFunOnFinite.symm fun i => (q • w.1) i / q) i = (q • w.1) i / q :=
          congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun i => (q • w.1) i / q)) i
        rw [happly]
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          Nat.mul_div_cancel_left _ hq_pos]
      rw [hdiv_eq, hμ_smul]
      rfl
    · intro z hz hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
      rw [coeff_pow_prime_pow e a z.1]
      by_cases hdiv : ∀ i : Fin d, q ∣ z.1 i
      · exfalso
        apply hnot
        rw [Finset.mem_map]
        let ν : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => z.1 i / q
        have hν_apply (i : Fin d) : ν i = z.1 i / q :=
          congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun i => z.1 i / q)) i
        have hqν : q • ν = z.1 := by
          ext i
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hν_apply]
          exact Nat.mul_div_cancel' (hdiv i)
        have hν_le : ∀ i : Fin d, ν i ≤ δ i := fun i => by
          have hi := congrArg (fun g : Fin d →₀ ℕ => g i) hz
          have hqνi := congrArg (fun g : Fin d →₀ ℕ => g i) hqν
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
            smul_eq_mul] at hi hqνi
          have hβi := hβ_lt i
          by_contra hgt
          push Not at hgt
          have : q * (δ i + 1) ≤ q * ν i := Nat.mul_le_mul_left q hgt
          nlinarith
        let σ : Fin d →₀ ℕ := δ - ν
        refine ⟨(ν, σ), ?_, ?_⟩
        · rw [Finset.HasAntidiagonal.mem_antidiagonal]
          ext i
          simp only [Finsupp.coe_add, Pi.add_apply, σ, Finsupp.tsub_apply]
          exact Nat.add_sub_of_le (hν_le i)
        · change (q • ν, q • σ + β) = z
          apply Prod.ext hqν
          ext i
          have hi := congrArg (fun g : Fin d →₀ ℕ => g i) hz
          have hqνi := congrArg (fun g : Fin d →₀ ℕ => g i) hqν
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
            smul_eq_mul, σ, Finsupp.tsub_apply] at hi hqνi ⊢
          have hle := hν_le i
          have h1 : q * (δ i - ν i) + q * ν i = q * δ i := by
            rw [← mul_add, Nat.sub_add_cancel hle]
          omega
      · rw [if_neg hdiv, zero_mul, hμ_zero]
  have hτc_unit : IsUnit (τ c) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have hconst : MvPowerSeries.constantCoeff (τ c) = 1 := by
      change μ (MvPowerSeries.coeff (q • (0 : Fin d →₀ ℕ) + β) c) = 1
      simpa using hμ_c
    rw [hconst]
    exact isUnit_one
  -- Step 4: Define θ(b) = τ(ψ(b^q)) and normalize by (τ c)⁻¹
  let θ : B →ₗ[A] A :=
    { toFun := fun b => τ (ψ (b ^ q))
      map_add' := fun x y => by
        rw [add_pow_char_pow, map_add, hτ_add]
      map_smul' := fun a b => by
        rw [Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def, LinearMap.map_smul,
          smul_eq_mul, hτ_frob, RingHom.id_apply, smul_eq_mul] }
  have hθ1 : θ 1 = τ c := by
    change τ (ψ ((1 : B) ^ q)) = τ c
    rw [one_pow, hψ_one]
  obtain ⟨u, hu⟩ := hτc_unit
  refine ⟨(u⁻¹ : Aˣ).val • θ, ?_⟩
  simp only [LinearMap.smul_apply, hθ1, ← hu, smul_eq_mul, Units.inv_mul]

end CharPCase

end DirectSummandPowerSeries

theorem OMA.solution :
    OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1_H1_R1.H2 := by
  intro d K _ B _ _ hfin hinj
  let A := MvPowerSeries (Fin d) K
  have : IsDomain A := DirectSummandPowerSeries.isDomain_mvPowerSeries d K
  have hInt : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hcomap_bot : Ideal.comap (algebraMap A B) (⊥ : Ideal B) = ⊥ := by
    ext a
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact ⟨fun h => hinj (by simpa using h), fun h => by simp [h]⟩
  obtain ⟨P, _, hP_prime, hP_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := A) (S := B)
      (⊥ : Ideal A) (⊥ : Ideal B) (le_of_eq hcomap_bot)
  have : P.IsPrime := hP_prime
  let B' := B ⧸ P
  have : IsDomain B' := Ideal.Quotient.isDomain P
  have hfin' : Module.Finite A B' :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A P).toLinearMap Ideal.Quotient.mk_surjective
  have hinj' : Function.Injective (algebraMap A B') := by
    rw [RingHom.injective_iff_ker_eq_bot]
    ext a
    simp only [RingHom.mem_ker, Ideal.mem_bot]
    change Ideal.Quotient.mk P (algebraMap A B a) = 0 ↔ a = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have : a ∈ Ideal.comap (algebraMap A B) P ↔ a = 0 := by
      rw [hP_over]; simp
    exact this
  have hsplit' : ∃ π' : B' →ₗ[A] A, π' 1 = 1 := by
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
    · have : Fact (ringChar K).Prime := ⟨hp⟩
      exact DirectSummandPowerSeries.split_domain_charP hfin' hinj'
    · have : CharP K 0 := by simpa [h0] using ringChar.charP K
      have : CharZero K := CharP.charP_to_charZero K
      exact DirectSummandPowerSeries.split_domain_charZero hfin' hinj'
  obtain ⟨π', hπ'⟩ := hsplit'
  refine ⟨π'.comp (Ideal.Quotient.mkₐ A P).toLinearMap, ?_⟩
  simpa using hπ'
