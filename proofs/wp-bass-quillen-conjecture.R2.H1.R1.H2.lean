import OMAReductions.R_wp_bass_quillen_conjecture_R2_H1_R1

/-!
# Proof of `wp-bass-quillen-conjecture.R2.H1.R1.H2` (Quillen Patching Theorem)

Proves Quillen's 1976 patching theorem for finitely generated projective modules over
`MvPolynomial (Fin n) A`: if `P` is a rank-`r` vector bundle over `B = MvPolynomial (Fin n) A`
whose base change to `MvPolynomial (Fin n) (Localization.AtPrime p.asIdeal)` is free for every
prime `p : PrimeSpectrum A`, then `P` is extended from the rank-`r` vector bundle `M = A ⊗[B] P`
over `A`.

Architecture:
1. **Localization away & 2-element Zariski gluing** for scalars, polynomials, and matrices over
   coprime elements `f, g : A` (`IsCoprime f g`).
2. **Quillen's matrix lifting & splitting lemma**: for any ring hom `φ : R →+* Q` inverting `s : R`
   (surjective up to powers of `s`, kernel killed by powers of `s`) and `Ψ, Ψi ∈ M_m(Q[S][T])` with
   `Ψ(S, 0) = Ψi(S, 0) = 1`, `Ψ * Ψi = 1 = Ψi * Ψ`, and `Ψ * E0 = E0 * Ψ`, scaling `T ↦ s^N * T`
   lifts `(Ψ, Ψi)` to exact inverse matrices over `R[S][T]` commuting with `E0`.
3. **1-variable matrix Quillen patching (`quillen_patching_mat`)**: for an idempotent matrix
   `E ∈ M_m(A[X])`, the set `I = {f : A | IsExtendedMat (mapMatPoly (algebraMap A A_f) E)}` is an
   ideal of `A` not contained in any prime ideal (by spreading out from `Localization.AtPrime`),
   hence `1 ∈ I`, so `IsExtendedMat E` holds globally over `A`.
4. **Module ↔ Idempotent Matrix bridge**: every finitely generated projective `A[X]`-module `P`
   is isomorphic to `LinearMap.range E.mulVecLin`, local freeness yields `IsExtendedMat` via
   `U = A₁ * B₀`, `V = A₀ * B₁`, and global `IsExtendedMat E` yields `P ≃ₗ[A[X]] A[X] ⊗[A] (A ⊗[A[X]] P)`.
5. **Induction on `n` for `MvPolynomial (Fin n) A`**: base case `n = 0` via `isEmptyAlgEquiv`;
   step `n + 1` via `MvPolynomial.finSuccEquiv` + 1-variable Quillen patching over `MvPolynomial (Fin n) A`.
-/

namespace OMA.P_wp_bass_quillen_conjecture_R2_H1_R1_H2

open TensorProduct Matrix Polynomial OMA.S_wp_bass_quillen_conjecture
  OMA.R_wp_bass_quillen_conjecture_R2_H1_R1

/-! ### Section 1: Localization away and 2-element Zariski gluing -/

private noncomputable def liftAway {R S : Type} [CommRing R] [CommRing S]
    (x : R) (φ : R →+* S) (h : IsUnit (φ x)) : Localization.Away x →+* S :=
  IsLocalization.lift (M := Submonoid.powers x) (g := φ) fun ⟨_, k, hk⟩ => by
    subst hk
    rw [map_pow]
    exact h.pow k

@[simp]
private lemma liftAway_algebraMap {R S : Type} [CommRing R] [CommRing S]
    (x : R) (φ : R →+* S) (h : IsUnit (φ x)) (r : R) :
    liftAway x φ h (algebraMap R (Localization.Away x) r) = φ r :=
  IsLocalization.lift_eq _ r

private noncomputable def awayToProdLeft {A : Type} [CommRing A] (f g : A) :
    Localization.Away f →+* Localization.Away (f * g) :=
  liftAway f (algebraMap A (Localization.Away (f * g))) <| by
    have hfg : IsUnit (algebraMap A (Localization.Away (f * g)) (f * g)) :=
      IsLocalization.Away.algebraMap_isUnit (f * g)
    rw [map_mul] at hfg
    exact isUnit_of_mul_isUnit_left hfg

private noncomputable def awayToProdRight {A : Type} [CommRing A] (f g : A) :
    Localization.Away g →+* Localization.Away (f * g) :=
  liftAway g (algebraMap A (Localization.Away (f * g))) <| by
    have hfg : IsUnit (algebraMap A (Localization.Away (f * g)) (f * g)) :=
      IsLocalization.Away.algebraMap_isUnit (f * g)
    rw [map_mul] at hfg
    exact isUnit_of_mul_isUnit_right hfg

@[simp]
private lemma awayToProdLeft_algebraMap {A : Type} [CommRing A] (f g : A) (r : A) :
    awayToProdLeft f g (algebraMap A (Localization.Away f) r) =
      algebraMap A (Localization.Away (f * g)) r :=
  liftAway_algebraMap f _ _ r

@[simp]
private lemma awayToProdRight_algebraMap {A : Type} [CommRing A] (f g : A) (r : A) :
    awayToProdRight f g (algebraMap A (Localization.Away g) r) =
      algebraMap A (Localization.Away (f * g)) r :=
  liftAway_algebraMap g _ _ r

private lemma awayToProdLeft_comp {A : Type} [CommRing A] (f g : A) :
    (awayToProdLeft f g).comp (algebraMap A (Localization.Away f)) =
      algebraMap A (Localization.Away (f * g)) := by
  ext r
  exact awayToProdLeft_algebraMap f g r

private lemma awayToProdRight_comp {A : Type} [CommRing A] (f g : A) :
    (awayToProdRight f g).comp (algebraMap A (Localization.Away g)) =
      algebraMap A (Localization.Away (f * g)) := by
  ext r
  exact awayToProdRight_algebraMap f g r

private lemma eq_of_away_eq {A : Type} [CommRing A] {f g : A} (hcop : IsCoprime f g)
    {x y : A}
    (hf : algebraMap A (Localization.Away f) x = algebraMap A (Localization.Away f) y)
    (hg : algebraMap A (Localization.Away g) x = algebraMap A (Localization.Away g) y) :
    x = y := by
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq f hf
  obtain ⟨l, hl⟩ := IsLocalization.Away.exists_of_eq g hg
  obtain ⟨u, v, huv⟩ := hcop.pow (m := k) (n := l)
  calc x = (u * f ^ k + v * g ^ l) * x := by rw [huv, one_mul]
    _ = u * (f ^ k * x) + v * (g ^ l * x) := by ring
    _ = u * (f ^ k * y) + v * (g ^ l * y) := by rw [hk, hl]
    _ = (u * f ^ k + v * g ^ l) * y := by ring
    _ = y := by rw [huv, one_mul]

private lemma glue_away {A : Type} [CommRing A] {f g : A} (hcop : IsCoprime f g)
    (xf : Localization.Away f) (xg : Localization.Away g)
    (hagree : awayToProdLeft f g xf = awayToProdRight f g xg) :
    ∃ x : A, algebraMap A (Localization.Away f) x = xf ∧
      algebraMap A (Localization.Away g) x = xg := by
  obtain ⟨k1, a1, ha1⟩ := IsLocalization.Away.surj f xf
  obtain ⟨k2, a2, ha2⟩ := IsLocalization.Away.surj g xg
  let k := max k1 k2
  let r1 : A := a1 * f ^ (k - k1)
  let r2 : A := a2 * g ^ (k - k2)
  have hr1 : xf * algebraMap A (Localization.Away f) f ^ k =
      algebraMap A (Localization.Away f) r1 := by
    have hk : k1 + (k - k1) = k := Nat.add_sub_cancel' (le_max_left k1 k2)
    calc xf * algebraMap A (Localization.Away f) f ^ k
        = (xf * algebraMap A (Localization.Away f) f ^ k1) *
            algebraMap A (Localization.Away f) f ^ (k - k1) := by
          rw [mul_assoc, ← pow_add, hk]
      _ = algebraMap A (Localization.Away f) a1 *
            algebraMap A (Localization.Away f) (f ^ (k - k1)) := by
          rw [ha1, map_pow]
      _ = algebraMap A (Localization.Away f) r1 := by rw [← map_mul]
  have hr2 : xg * algebraMap A (Localization.Away g) g ^ k =
      algebraMap A (Localization.Away g) r2 := by
    have hk : k2 + (k - k2) = k := Nat.add_sub_cancel' (le_max_right k1 k2)
    calc xg * algebraMap A (Localization.Away g) g ^ k
        = (xg * algebraMap A (Localization.Away g) g ^ k2) *
            algebraMap A (Localization.Away g) g ^ (k - k2) := by
          rw [mul_assoc, ← pow_add, hk]
      _ = algebraMap A (Localization.Away g) a2 *
            algebraMap A (Localization.Away g) (g ^ (k - k2)) := by
          rw [ha2, map_pow]
      _ = algebraMap A (Localization.Away g) r2 := by rw [← map_mul]
  have heq_fg : algebraMap A (Localization.Away (f * g)) (g ^ k * r1) =
      algebraMap A (Localization.Away (f * g)) (f ^ k * r2) := by
    have hL := congrArg (awayToProdLeft f g) hr1
    have hR := congrArg (awayToProdRight f g) hr2
    simp only [map_mul, map_pow, awayToProdLeft_algebraMap, awayToProdRight_algebraMap] at hL hR
    calc algebraMap A (Localization.Away (f * g)) (g ^ k * r1)
        = algebraMap A (Localization.Away (f * g)) g ^ k *
            algebraMap A (Localization.Away (f * g)) r1 := by rw [map_mul, map_pow]
      _ = algebraMap A (Localization.Away (f * g)) g ^ k *
            (awayToProdLeft f g xf * algebraMap A (Localization.Away (f * g)) f ^ k) := by
          rw [← hL]
      _ = algebraMap A (Localization.Away (f * g)) f ^ k *
            (awayToProdRight f g xg * algebraMap A (Localization.Away (f * g)) g ^ k) := by
          rw [hagree]; ring
      _ = algebraMap A (Localization.Away (f * g)) f ^ k *
            algebraMap A (Localization.Away (f * g)) r2 := by rw [hR]
      _ = algebraMap A (Localization.Away (f * g)) (f ^ k * r2) := by
            simp [map_mul, map_pow]
  obtain ⟨l, hl⟩ := IsLocalization.Away.exists_of_eq (f * g) heq_fg
  let K := k + l
  let r1' : A := f ^ l * r1
  let r2' : A := g ^ l * r2
  have hcross : g ^ K * r1' = f ^ K * r2' := by
    have h1 : (f * g) ^ l * (g ^ k * r1) = g ^ K * r1' := by
      simp only [K, r1', mul_pow, pow_add]; ring
    have h2 : (f * g) ^ l * (f ^ k * r2) = f ^ K * r2' := by
      simp only [K, r2', mul_pow, pow_add]; ring
    rw [← h1, ← h2, hl]
  obtain ⟨u, v, huv⟩ := hcop.pow (m := K) (n := K)
  refine ⟨u * r1' + v * r2', ?_, ?_⟩
  · have huf : f ^ K * (u * r1' + v * r2') = r1' := by
      calc f ^ K * (u * r1' + v * r2')
          = u * f ^ K * r1' + v * (f ^ K * r2') := by ring
        _ = u * f ^ K * r1' + v * (g ^ K * r1') := by rw [← hcross]
        _ = (u * f ^ K + v * g ^ K) * r1' := by ring
        _ = r1' := by rw [huv, one_mul]
    have hmul : algebraMap A (Localization.Away f) (u * r1' + v * r2') *
        algebraMap A (Localization.Away f) f ^ K =
        xf * algebraMap A (Localization.Away f) f ^ K := by
      calc algebraMap A (Localization.Away f) (u * r1' + v * r2') *
            algebraMap A (Localization.Away f) f ^ K
          = algebraMap A (Localization.Away f) (f ^ K * (u * r1' + v * r2')) := by
            rw [map_mul, map_pow, mul_comm]
        _ = algebraMap A (Localization.Away f) r1' := by rw [huf]
        _ = algebraMap A (Localization.Away f) f ^ l *
              algebraMap A (Localization.Away f) r1 := by simp [r1']
        _ = algebraMap A (Localization.Away f) f ^ l *
              (xf * algebraMap A (Localization.Away f) f ^ k) := by rw [← hr1]
        _ = xf * algebraMap A (Localization.Away f) f ^ K := by
            simp only [K, pow_add]; ring
    exact (IsLocalization.Away.algebraMap_pow_isUnit f K).mul_right_cancel hmul
  · have hug : g ^ K * (u * r1' + v * r2') = r2' := by
      calc g ^ K * (u * r1' + v * r2')
          = u * (g ^ K * r1') + v * g ^ K * r2' := by ring
        _ = u * (f ^ K * r2') + v * g ^ K * r2' := by rw [hcross]
        _ = (u * f ^ K + v * g ^ K) * r2' := by ring
        _ = r2' := by rw [huv, one_mul]
    have hmul : algebraMap A (Localization.Away g) (u * r1' + v * r2') *
        algebraMap A (Localization.Away g) g ^ K =
        xg * algebraMap A (Localization.Away g) g ^ K := by
      calc algebraMap A (Localization.Away g) (u * r1' + v * r2') *
            algebraMap A (Localization.Away g) g ^ K
          = algebraMap A (Localization.Away g) (g ^ K * (u * r1' + v * r2')) := by
            rw [map_mul, map_pow, mul_comm]
        _ = algebraMap A (Localization.Away g) r2' := by rw [hug]
        _ = algebraMap A (Localization.Away g) g ^ l *
              algebraMap A (Localization.Away g) r2 := by simp [r2']
        _ = algebraMap A (Localization.Away g) g ^ l *
              (xg * algebraMap A (Localization.Away g) g ^ k) := by rw [← hr2]
        _ = xg * algebraMap A (Localization.Away g) g ^ K := by
            simp only [K, pow_add]; ring
    exact (IsLocalization.Away.algebraMap_pow_isUnit g K).mul_right_cancel hmul

private lemma glue_poly_away {A : Type} [CommRing A] {f g : A} (hcop : IsCoprime f g)
    (pf : Polynomial (Localization.Away f)) (pg : Polynomial (Localization.Away g))
    (hagree : pf.map (awayToProdLeft f g) = pg.map (awayToProdRight f g)) :
    ∃ p : Polynomial A, p.map (algebraMap A (Localization.Away f)) = pf ∧
      p.map (algebraMap A (Localization.Away g)) = pg := by
  have hcoeff : ∀ d : ℕ, ∃ c : A,
      algebraMap A (Localization.Away f) c = pf.coeff d ∧
      algebraMap A (Localization.Away g) c = pg.coeff d := fun d => by
    apply glue_away hcop (pf.coeff d) (pg.coeff d)
    have h := congrArg (fun q => q.coeff d) hagree
    simpa [Polynomial.coeff_map] using h
  choose c hc_f hc_g using hcoeff
  set N := max pf.natDegree pg.natDegree + 1
  refine ⟨∑ d ∈ Finset.range N, Polynomial.monomial d (c d), ?_, ?_⟩
  · ext d
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hd
    · exact hc_f d
    · rw [map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · ext d
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hd
    · exact hc_g d
    · rw [map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma eq_poly_of_away_eq {A : Type} [CommRing A] {f g : A} (hcop : IsCoprime f g)
    {p q : Polynomial A}
    (hf : p.map (algebraMap A (Localization.Away f)) = q.map (algebraMap A (Localization.Away f)))
    (hg : p.map (algebraMap A (Localization.Away g)) = q.map (algebraMap A (Localization.Away g))) :
    p = q := by
  ext d
  apply eq_of_away_eq hcop
  · have h := congrArg (fun r => r.coeff d) hf
    simpa [Polynomial.coeff_map] using h
  · have h := congrArg (fun r => r.coeff d) hg
    simpa [Polynomial.coeff_map] using h

private lemma awayToProdRight_surj {A : Type} [CommRing A] (f g : A)
    (z : Localization.Away (f * g)) :
    ∃ (k : ℕ) (r : Localization.Away g),
      z * (awayToProdRight f g (algebraMap A (Localization.Away g) f)) ^ k =
        awayToProdRight f g r := by
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (f * g) z
  let r : Localization.Away g :=
    IsLocalization.mk' (Localization.Away g) a (⟨g ^ k, k, rfl⟩ : Submonoid.powers g)
  refine ⟨k, r, ?_⟩
  have hgk : r * algebraMap A (Localization.Away g) (g ^ k) =
      algebraMap A (Localization.Away g) a := by
    have := IsLocalization.mk'_spec' (Localization.Away g) a (⟨g ^ k, k, rfl⟩ : Submonoid.powers g)
    simpa [r, mul_comm] using this
  have hmap := congrArg (awayToProdRight f g) hgk
  simp only [map_mul, map_pow, awayToProdRight_algebraMap] at hmap
  have hunit : IsUnit (algebraMap A (Localization.Away (f * g)) g ^ k) := by
    have hfg : IsUnit (algebraMap A (Localization.Away (f * g)) (f * g)) :=
      IsLocalization.Away.algebraMap_isUnit (f * g)
    rw [map_mul] at hfg
    exact (isUnit_of_mul_isUnit_right hfg).pow k
  apply hunit.mul_right_cancel
  calc (z * awayToProdRight f g (algebraMap A (Localization.Away g) f) ^ k) *
        algebraMap A (Localization.Away (f * g)) g ^ k
      = z * (algebraMap A (Localization.Away (f * g)) f ^ k *
          algebraMap A (Localization.Away (f * g)) g ^ k) := by
        rw [awayToProdRight_algebraMap, mul_assoc]
    _ = z * algebraMap A (Localization.Away (f * g)) (f * g) ^ k := by
        rw [map_mul, mul_pow]
    _ = algebraMap A (Localization.Away (f * g)) a := ha
    _ = awayToProdRight f g r * algebraMap A (Localization.Away (f * g)) g ^ k := hmap.symm

private lemma awayToProdRight_ker {A : Type} [CommRing A] (f g : A)
    {r : Localization.Away g} (hr : awayToProdRight f g r = 0) :
    ∃ k : ℕ, (algebraMap A (Localization.Away g) f) ^ k * r = 0 := by
  obtain ⟨j, a, ha⟩ := IsLocalization.Away.surj g r
  have ha0 : algebraMap A (Localization.Away (f * g)) a = 0 := by
    have h := congrArg (awayToProdRight f g) ha
    simp only [map_mul, map_pow, awayToProdRight_algebraMap, hr, zero_mul] at h
    exact h.symm
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (f * g)
    (show algebraMap A (Localization.Away (f * g)) a =
      algebraMap A (Localization.Away (f * g)) 0 by simpa using ha0)
  rw [mul_zero] at hk
  refine ⟨k, ?_⟩
  have hunit : IsUnit (algebraMap A (Localization.Away g) g ^ (j + k)) :=
    IsLocalization.Away.algebraMap_pow_isUnit g (j + k)
  apply hunit.mul_right_cancel
  rw [zero_mul]
  calc (algebraMap A (Localization.Away g) f ^ k * r) *
        algebraMap A (Localization.Away g) g ^ (j + k)
      = algebraMap A (Localization.Away g) f ^ k *
          algebraMap A (Localization.Away g) g ^ k *
          (r * algebraMap A (Localization.Away g) g ^ j) := by
        rw [pow_add]; ring
    _ = algebraMap A (Localization.Away g) ((f * g) ^ k * a) := by
        rw [ha, map_mul, map_pow, map_mul, mul_pow]
    _ = 0 := by rw [hk, map_zero]

private lemma awayToProdLeft_surj {A : Type} [CommRing A] (f g : A)
    (z : Localization.Away (f * g)) :
    ∃ (k : ℕ) (r : Localization.Away f),
      z * (awayToProdLeft f g (algebraMap A (Localization.Away f) g)) ^ k =
        awayToProdLeft f g r := by
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (f * g) z
  let r : Localization.Away f :=
    IsLocalization.mk' (Localization.Away f) a (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)
  refine ⟨k, r, ?_⟩
  have hfk : r * algebraMap A (Localization.Away f) (f ^ k) =
      algebraMap A (Localization.Away f) a := by
    have := IsLocalization.mk'_spec' (Localization.Away f) a (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)
    simpa [r, mul_comm] using this
  have hmap := congrArg (awayToProdLeft f g) hfk
  simp only [map_mul, map_pow, awayToProdLeft_algebraMap] at hmap
  have hunit : IsUnit (algebraMap A (Localization.Away (f * g)) f ^ k) := by
    have hfg : IsUnit (algebraMap A (Localization.Away (f * g)) (f * g)) :=
      IsLocalization.Away.algebraMap_isUnit (f * g)
    rw [map_mul] at hfg
    exact (isUnit_of_mul_isUnit_left hfg).pow k
  apply hunit.mul_right_cancel
  calc (z * awayToProdLeft f g (algebraMap A (Localization.Away f) g) ^ k) *
        algebraMap A (Localization.Away (f * g)) f ^ k
      = z * (algebraMap A (Localization.Away (f * g)) f ^ k *
          algebraMap A (Localization.Away (f * g)) g ^ k) := by
        rw [awayToProdLeft_algebraMap]; ring
    _ = z * algebraMap A (Localization.Away (f * g)) (f * g) ^ k := by
        rw [map_mul, mul_pow]
    _ = algebraMap A (Localization.Away (f * g)) a := ha
    _ = awayToProdLeft f g r * algebraMap A (Localization.Away (f * g)) f ^ k := hmap.symm

private lemma awayToProdLeft_ker {A : Type} [CommRing A] (f g : A)
    {r : Localization.Away f} (hr : awayToProdLeft f g r = 0) :
    ∃ k : ℕ, (algebraMap A (Localization.Away f) g) ^ k * r = 0 := by
  obtain ⟨j, a, ha⟩ := IsLocalization.Away.surj f r
  have ha0 : algebraMap A (Localization.Away (f * g)) a = 0 := by
    have h := congrArg (awayToProdLeft f g) ha
    simp only [map_mul, map_pow, awayToProdLeft_algebraMap, hr, zero_mul] at h
    exact h.symm
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (f * g)
    (show algebraMap A (Localization.Away (f * g)) a =
      algebraMap A (Localization.Away (f * g)) 0 by simpa using ha0)
  rw [mul_zero] at hk
  refine ⟨k, ?_⟩
  have hunit : IsUnit (algebraMap A (Localization.Away f) f ^ (j + k)) :=
    IsLocalization.Away.algebraMap_pow_isUnit f (j + k)
  apply hunit.mul_right_cancel
  rw [zero_mul]
  calc (algebraMap A (Localization.Away f) g ^ k * r) *
        algebraMap A (Localization.Away f) f ^ (j + k)
      = algebraMap A (Localization.Away f) f ^ k *
          algebraMap A (Localization.Away f) g ^ k *
          (r * algebraMap A (Localization.Away f) f ^ j) := by
        rw [pow_add]; ring
    _ = algebraMap A (Localization.Away f) ((f * g) ^ k * a) := by
        rw [ha, map_mul, map_pow, map_mul, mul_pow]
    _ = 0 := by rw [hk, map_zero]

/-! ### Section 2: 2-variable polynomial ring homs and Quillen's lifting lemma -/

private noncomputable def mapMat {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) S :=
  M.map φ

private lemma mapMat_mul {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (M N : Matrix (Fin m) (Fin m) R) :
    mapMat φ (M * N) = mapMat φ M * mapMat φ N := by
  ext i j
  simp [mapMat, Matrix.mul_apply, map_sum, map_mul]

private lemma mapMat_one {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ} :
    mapMat φ (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [mapMat, Matrix.one_apply, h]

private lemma mapMat_sub {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (M N : Matrix (Fin m) (Fin m) R) :
    mapMat φ (M - N) = mapMat φ M - mapMat φ N := by
  ext i j; simp [mapMat]

private lemma mapMat_add {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (M N : Matrix (Fin m) (Fin m) R) :
    mapMat φ (M + N) = mapMat φ M + mapMat φ N := by
  ext i j; simp [mapMat]

private lemma mapMat_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (ψ : S →+* T) (φ : R →+* S) {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    mapMat (ψ.comp φ) M = mapMat ψ (mapMat φ M) := by
  ext i j; rfl

private noncomputable def mapMatPoly {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (Polynomial R)) : Matrix (Fin m) (Fin m) (Polynomial S) :=
  mapMat (Polynomial.mapRingHom φ) M

private lemma mapMatPoly_mul {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (M N : Matrix (Fin m) (Fin m) (Polynomial R)) :
    mapMatPoly φ (M * N) = mapMatPoly φ M * mapMatPoly φ N :=
  mapMat_mul (Polynomial.mapRingHom φ) M N

private lemma mapMatPoly_sub {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (M N : Matrix (Fin m) (Fin m) (Polynomial R)) :
    mapMatPoly φ (M - N) = mapMatPoly φ M - mapMatPoly φ N :=
  mapMat_sub (Polynomial.mapRingHom φ) M N

private lemma mapMatPoly_one {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ} :
    mapMatPoly φ (1 : Matrix (Fin m) (Fin m) (Polynomial R)) = 1 :=
  mapMat_one (Polynomial.mapRingHom φ)

private lemma mapMatPoly_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (ψ : S →+* T) (φ : R →+* S) {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial R)) :
    mapMatPoly (ψ.comp φ) M = mapMatPoly ψ (mapMatPoly φ M) := by
  ext i j
  simp [mapMatPoly, mapMat, Polynomial.map_map]

private noncomputable def evalZeroMat {R : Type} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (Polynomial R)) : Matrix (Fin m) (Fin m) (Polynomial R) :=
  mapMat (Polynomial.C.comp (Polynomial.evalRingHom 0)) M

private lemma evalZeroMat_mul {R : Type} [CommRing R] {m : ℕ}
    (M N : Matrix (Fin m) (Fin m) (Polynomial R)) :
    evalZeroMat (M * N) = evalZeroMat M * evalZeroMat N :=
  mapMat_mul _ M N

private lemma evalZeroMat_add {R : Type} [CommRing R] {m : ℕ}
    (M N : Matrix (Fin m) (Fin m) (Polynomial R)) :
    evalZeroMat (M + N) = evalZeroMat M + evalZeroMat N :=
  mapMat_add _ M N

private lemma evalZeroMat_sub {R : Type} [CommRing R] {m : ℕ}
    (M N : Matrix (Fin m) (Fin m) (Polynomial R)) :
    evalZeroMat (M - N) = evalZeroMat M - evalZeroMat N :=
  mapMat_sub _ M N

private lemma evalZeroMat_one {R : Type} [CommRing R] {m : ℕ} :
    evalZeroMat (1 : Matrix (Fin m) (Fin m) (Polynomial R)) = 1 :=
  mapMat_one _

private lemma evalZeroMat_idem {R : Type} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (Polynomial R)) :
    evalZeroMat (evalZeroMat M) = evalZeroMat M := by
  ext i j; simp [evalZeroMat, mapMat]

private lemma evalZeroMat_mapMatPoly {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (Polynomial R)) :
    evalZeroMat (mapMatPoly φ M) = mapMatPoly φ (evalZeroMat M) := by
  ext i j
  simp [evalZeroMat, mapMatPoly, mapMat, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]

private noncomputable def evalShiftHom (R : Type) [CommRing R] :
    Polynomial R →+* Polynomial (Polynomial R) :=
  Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
    (Polynomial.C Polynomial.X + Polynomial.X)

private noncomputable def scaleTHom {R : Type} [CommRing R] (s : R) :
    Polynomial (Polynomial R) →+* Polynomial (Polynomial R) :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (Polynomial.C s) * Polynomial.X)

private noncomputable def evalSubstHom {R : Type} [CommRing R] (p : Polynomial R) :
    Polynomial R →+* Polynomial R :=
  Polynomial.eval₂RingHom Polynomial.C p

private noncomputable def evalTwoHom {R : Type} [CommRing R] (p q : Polynomial R) :
    Polynomial (Polynomial R) →+* Polynomial R :=
  Polynomial.eval₂RingHom (evalSubstHom p) q

private noncomputable def mapSTHom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    Polynomial (Polynomial R) →+* Polynomial (Polynomial S) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom φ)

private lemma scaleTHom_coeff {R : Type} [CommRing R] (s : R)
    (P : Polynomial (Polynomial R)) (t : ℕ) :
    (scaleTHom s P).coeff t = Polynomial.C (s ^ t) * P.coeff t := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n a =>
    have hterm : Polynomial.C a * (Polynomial.C (Polynomial.C s) * Polynomial.X) ^ n =
        Polynomial.monomial n (Polynomial.C (s ^ n) * a) := by
      rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
        mul_comm a, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [scaleTHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, hterm,
      Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · rw [mul_zero]

private lemma scaleTHom_comp {R : Type} [CommRing R] (s1 s2 : R) :
    (scaleTHom s1).comp (scaleTHom s2) = scaleTHom (s1 * s2) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext r; simp [scaleTHom]
    · simp [scaleTHom]
  · simp [scaleTHom]; ring

private lemma mapSTHom_scaleTHom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (s : R) :
    (mapSTHom φ).comp (scaleTHom s) = (scaleTHom (φ s)).comp (mapSTHom φ) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext r; simp [mapSTHom, scaleTHom]
    · simp [mapSTHom, scaleTHom]
  · simp [mapSTHom, scaleTHom]

private lemma evalZero_evalShiftHom {R : Type} [CommRing R] :
    (Polynomial.evalRingHom (0 : Polynomial R)).comp (evalShiftHom R) = RingHom.id (Polynomial R) := by
  apply Polynomial.ringHom_ext'
  · ext r; simp [evalShiftHom]
  · simp [evalShiftHom]

private lemma evalTwoHom_evalShiftHom {R : Type} [CommRing R] (p q : Polynomial R) :
    (evalTwoHom p q).comp (evalShiftHom R) = evalSubstHom (p + q) := by
  apply Polynomial.ringHom_ext'
  · ext r; simp [evalTwoHom, evalSubstHom, evalShiftHom]
  · simp [evalTwoHom, evalSubstHom, evalShiftHom]

private lemma evalTwoHom_C {R : Type} [CommRing R] (p q : Polynomial R) :
    (evalTwoHom p q).comp Polynomial.C = evalSubstHom p := by
  apply Polynomial.ringHom_ext'
  · ext r; simp [evalTwoHom, evalSubstHom]
  · simp [evalTwoHom, evalSubstHom]

private lemma evalTwoHom_scaleTHom {R : Type} [CommRing R] (s : R) (p q : Polynomial R) :
    (evalTwoHom p q).comp (scaleTHom s) = evalTwoHom p (Polynomial.C s * q) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext r; simp [evalTwoHom, evalSubstHom, scaleTHom]
    · simp [evalTwoHom, evalSubstHom, scaleTHom]
  · simp [evalTwoHom, evalSubstHom, scaleTHom]

private lemma mapRingHom_evalTwoHom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (p q : Polynomial R) :
    (Polynomial.mapRingHom φ).comp (evalTwoHom p q) =
      (evalTwoHom (p.map φ) (q.map φ)).comp (mapSTHom φ) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext r; simp [evalTwoHom, evalSubstHom, mapSTHom]
    · simp [evalTwoHom, evalSubstHom, mapSTHom]
  · simp [evalTwoHom, evalSubstHom, mapSTHom]

private lemma lift_polyST_scale_T {R Q : Type} [CommRing R] [CommRing Q]
    (φ : R →+* Q) (s : R)
    (hsurj : ∀ z : Q, ∃ (k : ℕ) (r : R), z * (φ s) ^ k = φ r)
    (P : Polynomial (Polynomial Q)) (h0 : P.coeff 0 = 0) :
    ∃ (k : ℕ) (P' : Polynomial (Polynomial R)),
      P'.coeff 0 = 0 ∧ mapSTHom φ P' = scaleTHom (φ s ^ k) P := by
  have hterm : ∀ t : ℕ, ∃ (kt : ℕ) (pt : Polynomial R),
      pt.map φ = Polynomial.C ((φ s) ^ kt) * P.coeff t := by
    intro t
    have hcoeff : ∀ d : ℕ, ∃ (kd : ℕ) (rd : R),
        ((P.coeff t).coeff d) * (φ s) ^ kd = φ rd := fun d => hsurj ((P.coeff t).coeff d)
    choose kd rd hrd using hcoeff
    set D := (P.coeff t).natDegree + 1
    let kt := (Finset.range D).sup kd
    refine ⟨kt, ∑ d ∈ Finset.range D, Polynomial.monomial d (rd d * s ^ (kt - kd d)), ?_⟩
    ext d
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hd
    · have hle : kd d ≤ kt := Finset.le_sup (f := kd) (Finset.mem_range.mpr hd)
      have hadd : kd d + (kt - kd d) = kt := Nat.add_sub_cancel' hle
      have hpow : (φ s) ^ kt = (φ s) ^ kd d * (φ s) ^ (kt - kd d) := by rw [← pow_add, hadd]
      rw [map_mul, map_pow, ← hrd d, hpow]
      ring
    · have hgt : (P.coeff t).natDegree < d := by omega
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  choose kt pt hpt using hterm
  set Tdeg := P.natDegree + 1
  let k := (Finset.range Tdeg).sup kt
  let P' : Polynomial (Polynomial R) :=
    ∑ t ∈ Finset.range Tdeg,
      if t = 0 then 0 else Polynomial.monomial t (Polynomial.C (s ^ (k * t - kt t)) * pt t)
  refine ⟨k, P', ?_, ?_⟩
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with ht
    · simp
    · simp [Polynomial.coeff_monomial, ht]
  · ext t
    rw [mapSTHom, Polynomial.coe_mapRingHom, Polynomial.coeff_map, scaleTHom_coeff,
      Polynomial.finsetSum_coeff]
    have hsum : (∑ x ∈ Finset.range Tdeg,
        (if x = 0 then (0 : Polynomial (Polynomial R))
          else Polynomial.monomial x (Polynomial.C (s ^ (k * x - kt x)) * pt x)).coeff t) =
        if t < Tdeg ∧ t ≠ 0 then Polynomial.C (s ^ (k * t - kt t)) * pt t else 0 := by
      have h1 : ∀ x ∈ Finset.range Tdeg,
          (if x = 0 then (0 : Polynomial (Polynomial R))
            else Polynomial.monomial x (Polynomial.C (s ^ (k * x - kt x)) * pt x)).coeff t =
          if x = t then (if t = 0 then 0 else Polynomial.C (s ^ (k * t - kt t)) * pt t) else 0 := by
        intro x _
        by_cases hx0 : x = 0
        · subst hx0
          by_cases ht0 : 0 = t
          · subst ht0; simp
          · simp [ht0]
        · simp only [hx0, ↓reduceIte, Polynomial.coeff_monomial]
          by_cases hxt : x = t
          · subst hxt; simp [hx0]
          · simp [hxt]
      rw [Finset.sum_congr rfl h1]
      simp only [Finset.sum_ite_eq', Finset.mem_range]
      by_cases ht : t < Tdeg <;> by_cases ht0 : t = 0 <;> simp [ht, ht0]
    rw [hsum]
    split_ifs with h
    · rcases h with ⟨hlt, hne⟩
      have hle1 : kt t ≤ k := Finset.le_sup (f := kt) (Finset.mem_range.mpr hlt)
      have hle2 : k ≤ k * t := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hne)
      have hsub : kt t + (k * t - kt t) = k * t := Nat.add_sub_cancel' (hle1.trans hle2)
      simp only [Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, hpt t]
      rw [RingHom.map_pow φ, ← mul_assoc, ← Polynomial.C_mul, ← pow_add,
        add_comm (k * t - kt t), hsub, ← pow_mul]
    · simp only [Polynomial.coe_mapRingHom, Polynomial.map_zero]
      by_cases ht0 : t = 0
      · subst ht0; simp [h0]
      · have hge : P.natDegree < t := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hge, mul_zero]

private lemma kill_polyST_scale_T {R Q : Type} [CommRing R] [CommRing Q]
    (φ : R →+* Q) (s : R)
    (hker : ∀ r : R, φ r = 0 → ∃ k : ℕ, s ^ k * r = 0)
    (D : Polynomial (Polynomial R)) (h0 : D.coeff 0 = 0) (hmap : mapSTHom φ D = 0) :
    ∃ k : ℕ, scaleTHom (s ^ k) D = 0 := by
  have hterm : ∀ t : ℕ, ∃ kt : ℕ, Polynomial.C (s ^ kt) * D.coeff t = 0 := by
    intro t
    have hcoeff : ∀ d : ℕ, ∃ kd : ℕ, s ^ kd * (D.coeff t).coeff d = 0 := fun d => by
      apply hker
      have h1 := congrArg (fun p => (p.coeff t).coeff d) hmap
      simpa [mapSTHom, Polynomial.coeff_map] using h1
    choose kd hkd using hcoeff
    set L := (D.coeff t).natDegree + 1
    let kt := (Finset.range L).sup kd
    refine ⟨kt, ?_⟩
    ext d
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
    by_cases hd : d < L
    · have hle : kd d ≤ kt := Finset.le_sup (f := kd) (Finset.mem_range.mpr hd)
      have hadd : kd d + (kt - kd d) = kt := Nat.add_sub_cancel' hle
      rw [← hadd, pow_add, mul_comm (s ^ kd d), mul_assoc, hkd d, mul_zero]
    · have hgt : (D.coeff t).natDegree < d := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  choose kt hkt using hterm
  set Tdeg := D.natDegree + 1
  let k := (Finset.range Tdeg).sup kt
  refine ⟨k, ?_⟩
  ext t
  rw [scaleTHom_coeff, Polynomial.coeff_zero]
  by_cases ht0 : t = 0
  · subst ht0; rw [h0, mul_zero]
  · by_cases hlt : t < Tdeg
    · have hle1 : kt t ≤ k := Finset.le_sup (f := kt) (Finset.mem_range.mpr hlt)
      have hle2 : k ≤ k * t := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero ht0)
      have hsub : kt t + (k * t - kt t) = k * t := Nat.add_sub_cancel' (hle1.trans hle2)
      rw [← pow_mul, ← hsub, pow_add, mul_comm (s ^ kt t), Polynomial.C_mul, mul_assoc,
        hkt t, mul_zero]
    · have hgt : D.natDegree < t := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

private lemma lift_matrix_scale_T {R Q : Type} [CommRing R] [CommRing Q]
    (φ : R →+* Q) (s : R)
    (hsurj : ∀ z : Q, ∃ (k : ℕ) (r : R), z * (φ s) ^ k = φ r)
    (hker : ∀ r : R, φ r = 0 → ∃ k : ℕ, s ^ k * r = 0)
    {m : ℕ} (E0 : Matrix (Fin m) (Fin m) R)
    (Ψ Ψi : Matrix (Fin m) (Fin m) (Polynomial (Polynomial Q)))
    (hΨ0 : mapMat (Polynomial.evalRingHom 0) Ψ = 1)
    (hΨi0 : mapMat (Polynomial.evalRingHom 0) Ψi = 1)
    (hLR : Ψ * Ψi = 1) (hRL : Ψi * Ψ = 1)
    (hcomm : Ψ * mapMat (Polynomial.C.comp (Polynomial.C.comp φ)) E0 =
      mapMat (Polynomial.C.comp (Polynomial.C.comp φ)) E0 * Ψ) :
    ∃ (N : ℕ) (B Bi : Matrix (Fin m) (Fin m) (Polynomial (Polynomial R))),
      B * Bi = 1 ∧ Bi * B = 1 ∧
      B * mapMat (Polynomial.C.comp Polynomial.C) E0 =
        mapMat (Polynomial.C.comp Polynomial.C) E0 * B ∧
      mapMat (mapSTHom φ) B = mapMat (scaleTHom (φ s ^ N)) Ψ ∧
      mapMat (mapSTHom φ) Bi = mapMat (scaleTHom (φ s ^ N)) Ψi := by
  have hΨ_sub0 : ∀ i j, ((Ψ - 1) i j).coeff 0 = 0 := fun i j => by
    have h := congrArg (fun M => M i j) hΨ0
    simp only [mapMat, Matrix.map_apply, Polynomial.coe_evalRingHom,
      ← Polynomial.coeff_zero_eq_eval_zero] at h
    rw [Matrix.sub_apply, Polynomial.coeff_sub, h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hΨi_sub0 : ∀ i j, ((Ψi - 1) i j).coeff 0 = 0 := fun i j => by
    have h := congrArg (fun M => M i j) hΨi0
    simp only [mapMat, Matrix.map_apply, Polynomial.coe_evalRingHom,
      ← Polynomial.coeff_zero_eq_eval_zero] at h
    rw [Matrix.sub_apply, Polynomial.coeff_sub, h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hlift1 : ∀ i j : Fin m, ∃ (k : ℕ) (P' : Polynomial (Polynomial R)),
      P'.coeff 0 = 0 ∧ mapSTHom φ P' = scaleTHom (φ s ^ k) ((Ψ - 1) i j) :=
    fun i j => lift_polyST_scale_T φ s hsurj ((Ψ - 1) i j) (hΨ_sub0 i j)
  have hlift2 : ∀ i j : Fin m, ∃ (k : ℕ) (P' : Polynomial (Polynomial R)),
      P'.coeff 0 = 0 ∧ mapSTHom φ P' = scaleTHom (φ s ^ k) ((Ψi - 1) i j) :=
    fun i j => lift_polyST_scale_T φ s hsurj ((Ψi - 1) i j) (hΨi_sub0 i j)
  choose k1 P1 hP1_0 hP1_map using hlift1
  choose k2 P2 hP2_0 hP2_map using hlift2
  let K1 := max (Finset.univ.sup fun p : Fin m × Fin m => k1 p.1 p.2)
                (Finset.univ.sup fun p : Fin m × Fin m => k2 p.1 p.2)
  let B1 : Matrix (Fin m) (Fin m) (Polynomial (Polynomial R)) :=
    1 + Matrix.of fun i j => scaleTHom (s ^ (K1 - k1 i j)) (P1 i j)
  let Bi1 : Matrix (Fin m) (Fin m) (Polynomial (Polynomial R)) :=
    1 + Matrix.of fun i j => scaleTHom (s ^ (K1 - k2 i j)) (P2 i j)
  have hB1_map : mapMat (mapSTHom φ) B1 = mapMat (scaleTHom (φ s ^ K1)) Ψ := by
    ext i j
    have hle : k1 i j ≤ K1 :=
      (Finset.le_sup (f := fun p : Fin m × Fin m => k1 p.1 p.2) (Finset.mem_univ (i, j))).trans
        (le_max_left _ _)
    have hsub : (K1 - k1 i j) + k1 i j = K1 := Nat.sub_add_cancel hle
    simp only [B1, mapMat, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, map_add]
    have hcomp := congrArg (fun f => f (P1 i j)) (mapSTHom_scaleTHom φ (s ^ (K1 - k1 i j)))
    simp only [RingHom.comp_apply, map_pow] at hcomp
    rw [hcomp, hP1_map i j]
    have hcomp2 := congrArg (fun f => f ((Ψ - 1) i j))
      (scaleTHom_comp (φ s ^ (K1 - k1 i j)) (φ s ^ k1 i j))
    simp only [RingHom.comp_apply, ← pow_add, hsub] at hcomp2
    rw [hcomp2, Matrix.sub_apply, map_sub]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hBi1_map : mapMat (mapSTHom φ) Bi1 = mapMat (scaleTHom (φ s ^ K1)) Ψi := by
    ext i j
    have hle : k2 i j ≤ K1 :=
      (Finset.le_sup (f := fun p : Fin m × Fin m => k2 p.1 p.2) (Finset.mem_univ (i, j))).trans
        (le_max_right _ _)
    have hsub : (K1 - k2 i j) + k2 i j = K1 := Nat.sub_add_cancel hle
    simp only [Bi1, mapMat, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, map_add]
    have hcomp := congrArg (fun f => f (P2 i j)) (mapSTHom_scaleTHom φ (s ^ (K1 - k2 i j)))
    simp only [RingHom.comp_apply, map_pow] at hcomp
    rw [hcomp, hP2_map i j]
    have hcomp2 := congrArg (fun f => f ((Ψi - 1) i j))
      (scaleTHom_comp (φ s ^ (K1 - k2 i j)) (φ s ^ k2 i j))
    simp only [RingHom.comp_apply, ← pow_add, hsub] at hcomp2
    rw [hcomp2, Matrix.sub_apply, map_sub]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hB1_0 : mapMat (Polynomial.evalRingHom 0) B1 = 1 := by
    apply Matrix.ext; intro i j
    simp only [B1, mapMat, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply]
    rw [map_add]
    simp only [Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero,
      scaleTHom_coeff, hP1_0 i j, mul_zero, add_zero]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hBi1_0 : mapMat (Polynomial.evalRingHom 0) Bi1 = 1 := by
    apply Matrix.ext; intro i j
    simp only [Bi1, mapMat, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply]
    rw [map_add]
    simp only [Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero,
      scaleTHom_coeff, hP2_0 i j, mul_zero, add_zero]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  let E0R : Matrix (Fin m) (Fin m) (Polynomial (Polynomial R)) :=
    mapMat (Polynomial.C.comp Polynomial.C) E0
  let D1 := B1 * Bi1 - 1
  let D2 := Bi1 * B1 - 1
  let D3 := B1 * E0R - E0R * B1
  have hD1_0 : ∀ i j, (D1 i j).coeff 0 = 0 := fun i j => by
    have h : mapMat (Polynomial.evalRingHom 0) D1 = 0 := by
      simp [D1, mapMat_sub, mapMat_mul, mapMat_one, hB1_0, hBi1_0]
    have hij := congrArg (fun M => M i j) h
    simpa [mapMat, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero] using hij
  have hD2_0 : ∀ i j, (D2 i j).coeff 0 = 0 := fun i j => by
    have h : mapMat (Polynomial.evalRingHom 0) D2 = 0 := by
      simp [D2, mapMat_sub, mapMat_mul, mapMat_one, hB1_0, hBi1_0]
    have hij := congrArg (fun M => M i j) h
    simpa [mapMat, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero] using hij
  have hD3_0 : ∀ i j, (D3 i j).coeff 0 = 0 := fun i j => by
    have h : mapMat (Polynomial.evalRingHom 0) D3 = 0 := by
      simp [D3, mapMat_sub, mapMat_mul, hB1_0]
    have hij := congrArg (fun M => M i j) h
    simpa [mapMat, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero] using hij
  have hE0_map : mapMat (mapSTHom φ) E0R = mapMat (Polynomial.C.comp (Polynomial.C.comp φ)) E0 := by
    ext i j; simp [E0R, mapMat, mapSTHom]
  have hE0_scale : mapMat (scaleTHom (φ s ^ K1))
      (mapMat (Polynomial.C.comp (Polynomial.C.comp φ)) E0) =
      mapMat (Polynomial.C.comp (Polynomial.C.comp φ)) E0 := by
    ext i j; simp [mapMat, scaleTHom]
  have hD1_map : ∀ i j, mapSTHom φ (D1 i j) = 0 := fun i j => by
    have h : mapMat (mapSTHom φ) D1 = 0 := by
      rw [mapMat_sub, mapMat_mul, mapMat_one, hB1_map, hBi1_map, ← mapMat_mul, hLR, mapMat_one,
        sub_self]
    exact congrArg (fun M => M i j) h
  have hD2_map : ∀ i j, mapSTHom φ (D2 i j) = 0 := fun i j => by
    have h : mapMat (mapSTHom φ) D2 = 0 := by
      rw [mapMat_sub, mapMat_mul, mapMat_one, hB1_map, hBi1_map, ← mapMat_mul, hRL, mapMat_one,
        sub_self]
    exact congrArg (fun M => M i j) h
  have hD3_map : ∀ i j, mapSTHom φ (D3 i j) = 0 := fun i j => by
    have h : mapMat (mapSTHom φ) D3 = 0 := by
      rw [mapMat_sub, mapMat_mul, mapMat_mul, hB1_map, hE0_map, ← hE0_scale,
        ← mapMat_mul, ← mapMat_mul, hcomm, sub_self]
    exact congrArg (fun M => M i j) h
  have hk1_kill : ∀ i j, ∃ k, scaleTHom (s ^ k) (D1 i j) = 0 :=
    fun i j => kill_polyST_scale_T φ s hker (D1 i j) (hD1_0 i j) (hD1_map i j)
  have hk2_kill : ∀ i j, ∃ k, scaleTHom (s ^ k) (D2 i j) = 0 :=
    fun i j => kill_polyST_scale_T φ s hker (D2 i j) (hD2_0 i j) (hD2_map i j)
  have hk3_kill : ∀ i j, ∃ k, scaleTHom (s ^ k) (D3 i j) = 0 :=
    fun i j => kill_polyST_scale_T φ s hker (D3 i j) (hD3_0 i j) (hD3_map i j)
  choose m1 hm1 using hk1_kill
  choose m2 hm2 using hk2_kill
  choose m3 hm3 using hk3_kill
  let K2 := max (Finset.univ.sup fun p : Fin m × Fin m => m1 p.1 p.2)
            (max (Finset.univ.sup fun p : Fin m × Fin m => m2 p.1 p.2)
                 (Finset.univ.sup fun p : Fin m × Fin m => m3 p.1 p.2))
  let B := mapMat (scaleTHom (s ^ K2)) B1
  let Bi := mapMat (scaleTHom (s ^ K2)) Bi1
  have hscale_kill : ∀ (P : Polynomial (Polynomial R)) (a : ℕ),
      a ≤ K2 → scaleTHom (s ^ a) P = 0 → scaleTHom (s ^ K2) P = 0 := by
    intro P a ha hPa
    have hsub : (K2 - a) + a = K2 := Nat.sub_add_cancel ha
    have hc := congrArg (fun f => f P) (scaleTHom_comp (s ^ (K2 - a)) (s ^ a))
    simp only [RingHom.comp_apply, ← pow_add, hsub] at hc
    rw [← hc, hPa, map_zero]
  refine ⟨K1 + K2, B, Bi, ?_, ?_, ?_, ?_, ?_⟩
  · apply sub_eq_zero.mp
    rw [← mapMat_one (scaleTHom (s ^ K2)), ← mapMat_mul, ← mapMat_sub]
    apply Matrix.ext; intro i j
    simp only [mapMat, Matrix.map_apply, Matrix.zero_apply]
    have ha : m1 i j ≤ K2 :=
      (Finset.le_sup (f := fun p : Fin m × Fin m => m1 p.1 p.2) (Finset.mem_univ (i, j))).trans
        (le_max_left _ _)
    exact hscale_kill (D1 i j) (m1 i j) ha (hm1 i j)
  · apply sub_eq_zero.mp
    rw [← mapMat_one (scaleTHom (s ^ K2)), ← mapMat_mul, ← mapMat_sub]
    apply Matrix.ext; intro i j
    simp only [mapMat, Matrix.map_apply, Matrix.zero_apply]
    have ha : m2 i j ≤ K2 :=
      (Finset.le_sup (f := fun p : Fin m × Fin m => m2 p.1 p.2) (Finset.mem_univ (i, j))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    exact hscale_kill (D2 i j) (m2 i j) ha (hm2 i j)
  · apply sub_eq_zero.mp
    have hE0_fix : mapMat (scaleTHom (s ^ K2)) E0R = E0R := by
      ext i j; simp [E0R, mapMat, scaleTHom]
    change B * E0R - E0R * B = 0
    rw [← hE0_fix, ← mapMat_mul, ← mapMat_mul, ← mapMat_sub]
    apply Matrix.ext; intro i j
    simp only [mapMat, Matrix.map_apply, Matrix.zero_apply]
    have ha : m3 i j ≤ K2 :=
      (Finset.le_sup (f := fun p : Fin m × Fin m => m3 p.1 p.2) (Finset.mem_univ (i, j))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    exact hscale_kill (D3 i j) (m3 i j) ha (hm3 i j)
  · rw [← mapMat_comp, mapSTHom_scaleTHom, mapMat_comp, hB1_map, ← mapMat_comp,
      map_pow, scaleTHom_comp, ← pow_add, add_comm K2 K1]
  · rw [← mapMat_comp, mapSTHom_scaleTHom, mapMat_comp, hBi1_map, ← mapMat_comp,
      map_pow, scaleTHom_comp, ← pow_add, add_comm K2 K1]

/-! ### Section 3: 1-variable matrix Quillen patching (`IsExtendedMat`) -/

private def IsExtendedMat {R : Type} [CommRing R] {m : ℕ}
    (E : Matrix (Fin m) (Fin m) (Polynomial R)) : Prop :=
  let E0 := evalZeroMat E
  ∃ U V : Matrix (Fin m) (Fin m) (Polynomial R),
    E * U = U ∧ U * E0 = U ∧ E0 * V = V ∧ V * E = V ∧ U * V = E ∧ V * U = E0

private lemma isExtendedMat_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    {E : Matrix (Fin m) (Fin m) (Polynomial R)} (h : IsExtendedMat E) :
    IsExtendedMat (mapMatPoly φ E) := by
  obtain ⟨U, V, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨mapMatPoly φ U, mapMatPoly φ V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mapMatPoly_mul, h1]
  · rw [evalZeroMat_mapMatPoly, ← mapMatPoly_mul, h2]
  · rw [evalZeroMat_mapMatPoly, ← mapMatPoly_mul, h3]
  · rw [← mapMatPoly_mul, h4]
  · rw [← mapMatPoly_mul, h5]
  · rw [evalZeroMat_mapMatPoly, ← mapMatPoly_mul, h6]

private lemma isExtendedMat_normalized {R : Type} [CommRing R] {m : ℕ}
    {E : Matrix (Fin m) (Fin m) (Polynomial R)} (h : IsExtendedMat E) :
    let E0 := evalZeroMat E
    ∃ U V : Matrix (Fin m) (Fin m) (Polynomial R),
      E * U = U ∧ U * E0 = U ∧ E0 * V = V ∧ V * E = V ∧ U * V = E ∧ V * U = E0 ∧
      evalZeroMat U = E0 ∧ evalZeroMat V = E0 := by
  obtain ⟨U, V, h1, h2, h3, h4, h5, h6⟩ := h
  set E0 := evalZeroMat E
  have hE0_idem : E0 * E0 = E0 := by
    have hE_idem : E * E = E := by
      calc E * E = (U * V) * (U * V) := by rw [h5]
        _ = U * (V * U) * V := by simp [Matrix.mul_assoc]
        _ = (U * E0) * V := by rw [h6]
        _ = U * V := by rw [h2]
        _ = E := h5
    rw [← evalZeroMat_mul, hE_idem]
  have hU0V0 : evalZeroMat U * evalZeroMat V = E0 := by
    rw [← evalZeroMat_mul, h5]
  have hV0U0 : evalZeroMat V * evalZeroMat U = E0 := by
    rw [← evalZeroMat_mul, h6, evalZeroMat_idem]
  have hU0_left : E0 * evalZeroMat U = evalZeroMat U := by
    rw [← evalZeroMat_mul, h1]
  have hU0_right : evalZeroMat U * E0 = evalZeroMat U := by
    have hE0_id : evalZeroMat E0 = E0 := evalZeroMat_idem E
    rw [← hE0_id, ← evalZeroMat_mul, h2]
  have hV0_left : E0 * evalZeroMat V = evalZeroMat V := by
    have hE0_id : evalZeroMat E0 = E0 := evalZeroMat_idem E
    rw [← hE0_id, ← evalZeroMat_mul, h3]
  have hV0_right : evalZeroMat V * E0 = evalZeroMat V := by
    rw [← evalZeroMat_mul, h4]
  refine ⟨U * evalZeroMat V, evalZeroMat U * V, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, h1]
  · rw [Matrix.mul_assoc, hV0_right]
  · rw [← Matrix.mul_assoc, hU0_left]
  · rw [Matrix.mul_assoc, h4]
  · calc (U * evalZeroMat V) * (evalZeroMat U * V)
        = U * (evalZeroMat V * evalZeroMat U) * V := by simp [Matrix.mul_assoc]
      _ = (U * E0) * V := by rw [hV0U0]
      _ = U * V := by rw [h2]
      _ = E := h5
  · calc (evalZeroMat U * V) * (U * evalZeroMat V)
        = evalZeroMat U * (V * U) * evalZeroMat V := by simp [Matrix.mul_assoc]
      _ = (evalZeroMat U * E0) * evalZeroMat V := by rw [h6]
      _ = evalZeroMat U * evalZeroMat V := by rw [hU0_right]
      _ = E0 := hU0V0
  · rw [evalZeroMat_mul, evalZeroMat_idem, hU0V0]
  · rw [evalZeroMat_mul, evalZeroMat_idem, hU0V0]

private lemma quillen_split_theta {A : Type} [CommRing A] {m : ℕ}
    (E0A : Matrix (Fin m) (Fin m) A) {f g : A} (hcop : IsCoprime f g)
    (Θ Θi : Matrix (Fin m) (Fin m) (Polynomial (Localization.Away (f * g))))
    (hΘ_inv : Θ * Θi = 1) (hΘi_inv : Θi * Θ = 1)
    (hΘi_0 : evalZeroMat Θi = 1)
    (hΘ_comm : Θ * mapMat (Polynomial.C.comp (algebraMap A (Localization.Away (f * g)))) E0A =
      mapMat (Polynomial.C.comp (algebraMap A (Localization.Away (f * g)))) E0A * Θ) :
    ∃ (Α Αi : Matrix (Fin m) (Fin m) (Polynomial (Localization.Away f)))
      (Β Βi : Matrix (Fin m) (Fin m) (Polynomial (Localization.Away g))),
      Α * Αi = 1 ∧ Αi * Α = 1 ∧ Β * Βi = 1 ∧ Βi * Β = 1 ∧
      Α * mapMat (Polynomial.C.comp (algebraMap A (Localization.Away f))) E0A =
        mapMat (Polynomial.C.comp (algebraMap A (Localization.Away f))) E0A * Α ∧
      Β * mapMat (Polynomial.C.comp (algebraMap A (Localization.Away g))) E0A =
        mapMat (Polynomial.C.comp (algebraMap A (Localization.Away g))) E0A * Β ∧
      mapMatPoly (awayToProdRight f g) Β * mapMatPoly (awayToProdLeft f g) Α = Θ := by
  let Af := Localization.Away f
  let Ag := Localization.Away g
  let Afg := Localization.Away (f * g)
  let φf : A →+* Af := algebraMap A Af
  let φg : A →+* Ag := algebraMap A Ag
  let φfg : A →+* Afg := algebraMap A Afg
  let ψf : Af →+* Afg := awayToProdLeft f g
  let ψg : Ag →+* Afg := awayToProdRight f g
  have hψf_comp : ψf.comp φf = φfg := awayToProdLeft_comp f g
  have hψg_comp : ψg.comp φg = φfg := awayToProdRight_comp f g
  let E0fg : Matrix (Fin m) (Fin m) (Polynomial Afg) := mapMat (Polynomial.C.comp φfg) E0A
  let Ψ : Matrix (Fin m) (Fin m) (Polynomial (Polynomial Afg)) :=
    mapMat (evalShiftHom Afg) Θ * mapMat Polynomial.C Θi
  let Ψi : Matrix (Fin m) (Fin m) (Polynomial (Polynomial Afg)) :=
    mapMat Polynomial.C Θ * mapMat (evalShiftHom Afg) Θi
  have hΨ_LR : Ψ * Ψi = 1 := by
    calc Ψ * Ψi
        = mapMat (evalShiftHom Afg) Θ * (mapMat Polynomial.C Θi * mapMat Polynomial.C Θ) *
            mapMat (evalShiftHom Afg) Θi := by simp [Ψ, Ψi, Matrix.mul_assoc]
      _ = mapMat (evalShiftHom Afg) (Θ * Θi) := by
          rw [← mapMat_mul, hΘi_inv, mapMat_one, mul_one, ← mapMat_mul]
      _ = 1 := by rw [hΘ_inv, mapMat_one]
  have hΨ_RL : Ψi * Ψ = 1 := by
    calc Ψi * Ψ
        = mapMat Polynomial.C Θ * (mapMat (evalShiftHom Afg) Θi * mapMat (evalShiftHom Afg) Θ) *
            mapMat Polynomial.C Θi := by simp [Ψ, Ψi, Matrix.mul_assoc]
      _ = mapMat Polynomial.C (Θ * Θi) := by
          rw [← mapMat_mul, hΘi_inv, mapMat_one, mul_one, ← mapMat_mul]
      _ = 1 := by rw [hΘ_inv, mapMat_one]
  have hΨ_0 : mapMat (Polynomial.evalRingHom 0) Ψ = 1 := by
    rw [mapMat_mul, ← mapMat_comp, ← mapMat_comp, evalZero_evalShiftHom]
    have hC0 : (Polynomial.evalRingHom (0 : Polynomial Afg)).comp Polynomial.C =
        RingHom.id (Polynomial Afg) := RingHom.ext fun _ => by simp
    rw [hC0]
    have hid : ∀ M : Matrix (Fin m) (Fin m) (Polynomial Afg), mapMat (RingHom.id _) M = M :=
      fun M => by apply Matrix.ext; intro i j; rfl
    rw [hid, hid, hΘ_inv]
  have hΨi_0 : mapMat (Polynomial.evalRingHom 0) Ψi = 1 := by
    rw [mapMat_mul, ← mapMat_comp, ← mapMat_comp, evalZero_evalShiftHom]
    have hC0 : (Polynomial.evalRingHom (0 : Polynomial Afg)).comp Polynomial.C =
        RingHom.id (Polynomial Afg) := RingHom.ext fun _ => by simp
    rw [hC0]
    have hid : ∀ M : Matrix (Fin m) (Fin m) (Polynomial Afg), mapMat (RingHom.id _) M = M :=
      fun M => by apply Matrix.ext; intro i j; rfl
    rw [hid, hid, hΘ_inv]
  have hE0fg_ST_shift : mapMat (evalShiftHom Afg) E0fg =
      mapMat (S := Polynomial (Polynomial Afg)) (Polynomial.C.comp (Polynomial.C.comp φfg)) E0A := by
    apply Matrix.ext; intro i j
    simp [E0fg, mapMat, evalShiftHom]
  have hE0fg_ST_C : mapMat Polynomial.C E0fg =
      mapMat (S := Polynomial (Polynomial Afg)) (Polynomial.C.comp (Polynomial.C.comp φfg)) E0A := by
    apply Matrix.ext; intro i j
    simp [E0fg, mapMat]
  have hΘi_comm : Θi * E0fg = E0fg * Θi := by
    calc Θi * E0fg = Θi * (E0fg * (Θ * Θi)) := by rw [hΘ_inv, mul_one]
      _ = Θi * ((E0fg * Θ) * Θi) := by rw [Matrix.mul_assoc]
      _ = Θi * ((Θ * E0fg) * Θi) := by rw [hΘ_comm]
      _ = (Θi * Θ) * E0fg * Θi := by simp [Matrix.mul_assoc]
      _ = E0fg * Θi := by rw [hΘi_inv, one_mul]
  have hΨ_comm : Ψ * mapMat (S := Polynomial (Polynomial Afg))
        (Polynomial.C.comp (Polynomial.C.comp φfg)) E0A =
      mapMat (S := Polynomial (Polynomial Afg))
        (Polynomial.C.comp (Polynomial.C.comp φfg)) E0A * Ψ := by
    calc mapMat (evalShiftHom Afg) Θ * mapMat Polynomial.C Θi *
          mapMat (S := Polynomial (Polynomial Afg)) (Polynomial.C.comp (Polynomial.C.comp φfg)) E0A
        = mapMat (evalShiftHom Afg) Θ * mapMat Polynomial.C (Θi * E0fg) := by
          rw [← hE0fg_ST_C, Matrix.mul_assoc, ← mapMat_mul]
      _ = mapMat (evalShiftHom Afg) Θ * mapMat Polynomial.C (E0fg * Θi) := by rw [hΘi_comm]
      _ = (mapMat (evalShiftHom Afg) Θ * mapMat (evalShiftHom Afg) E0fg) *
            mapMat Polynomial.C Θi := by
          rw [mapMat_mul, hE0fg_ST_C, ← hE0fg_ST_shift, Matrix.mul_assoc]
      _ = mapMat (evalShiftHom Afg) (E0fg * Θ) * mapMat Polynomial.C Θi := by
          rw [← mapMat_mul, hΘ_comm]
      _ = mapMat (S := Polynomial (Polynomial Afg))
            (Polynomial.C.comp (Polynomial.C.comp φfg)) E0A * Ψ := by
          rw [mapMat_mul, hE0fg_ST_shift, Matrix.mul_assoc]
  have hE0fg_via_g :
      mapMat (S := Polynomial (Polynomial Afg))
        (Polynomial.C.comp (Polynomial.C.comp φfg)) E0A =
      mapMat (S := Polynomial (Polynomial Afg))
        (Polynomial.C.comp (Polynomial.C.comp ψg)) (mapMat φg E0A) := by
    apply Matrix.ext; intro i j
    simp only [mapMat, Matrix.map_apply, RingHom.comp_apply]
    congr 2
    exact (RingHom.congr_fun hψg_comp (E0A i j)).symm
  have hE0fg_via_f :
      mapMat (S := Polynomial (Polynomial Afg))
        (Polynomial.C.comp (Polynomial.C.comp φfg)) E0A =
      mapMat (S := Polynomial (Polynomial Afg))
        (Polynomial.C.comp (Polynomial.C.comp ψf)) (mapMat φf E0A) := by
    apply Matrix.ext; intro i j
    simp only [mapMat, Matrix.map_apply, RingHom.comp_apply]
    congr 2
    exact (RingHom.congr_fun hψf_comp (E0A i j)).symm
  obtain ⟨N1, B1, Bi1, hB1_LR, hB1_RL, hB1_comm, hB1_map, hBi1_map⟩ :=
    lift_matrix_scale_T ψg (φg f) (awayToProdRight_surj f g)
      (fun _ hr => awayToProdRight_ker f g hr)
      (mapMat φg E0A) Ψ Ψi hΨ_0 hΨi_0 hΨ_LR hΨ_RL (by rwa [← hE0fg_via_g])
  obtain ⟨N2, C1, Ci1, hC1_LR, hC1_RL, hC1_comm, hC1_map, hCi1_map⟩ :=
    lift_matrix_scale_T ψf (φf g) (awayToProdLeft_surj f g)
      (fun _ hr => awayToProdLeft_ker f g hr)
      (mapMat φf E0A) Ψ Ψi hΨ_0 hΨi_0 hΨ_LR hΨ_RL (by rwa [← hE0fg_via_f])
  let N := max N1 N2
  let B := mapMat (scaleTHom (φg f ^ (N - N1))) B1
  let Bi := mapMat (scaleTHom (φg f ^ (N - N1))) Bi1
  let C := mapMat (scaleTHom (φf g ^ (N - N2))) C1
  let Ci := mapMat (scaleTHom (φf g ^ (N - N2))) Ci1
  have hN1 : (N - N1) + N1 = N := Nat.sub_add_cancel (le_max_left N1 N2)
  have hN2 : (N - N2) + N2 = N := Nat.sub_add_cancel (le_max_right N1 N2)
  have hB_LR : B * Bi = 1 := by rw [← mapMat_mul, hB1_LR, mapMat_one]
  have hB_RL : Bi * B = 1 := by rw [← mapMat_mul, hB1_RL, mapMat_one]
  have hC_LR : C * Ci = 1 := by rw [← mapMat_mul, hC1_LR, mapMat_one]
  have hC_RL : Ci * C = 1 := by rw [← mapMat_mul, hC1_RL, mapMat_one]
  have hB_comm : B * mapMat (Polynomial.C.comp Polynomial.C) (mapMat φg E0A) =
      mapMat (Polynomial.C.comp Polynomial.C) (mapMat φg E0A) * B := by
    have hfix : mapMat (scaleTHom (φg f ^ (N - N1)))
        (mapMat (Polynomial.C.comp Polynomial.C) (mapMat φg E0A)) =
        mapMat (Polynomial.C.comp Polynomial.C) (mapMat φg E0A) := by
      apply Matrix.ext; intro i j; simp [mapMat, scaleTHom]
    rw [← hfix, ← mapMat_mul, ← mapMat_mul, hB1_comm]
  have hC_comm : C * mapMat (Polynomial.C.comp Polynomial.C) (mapMat φf E0A) =
      mapMat (Polynomial.C.comp Polynomial.C) (mapMat φf E0A) * C := by
    have hfix : mapMat (scaleTHom (φf g ^ (N - N2)))
        (mapMat (Polynomial.C.comp Polynomial.C) (mapMat φf E0A)) =
        mapMat (Polynomial.C.comp Polynomial.C) (mapMat φf E0A) := by
      apply Matrix.ext; intro i j; simp [mapMat, scaleTHom]
    rw [← hfix, ← mapMat_mul, ← mapMat_mul, hC1_comm]
  have hB_map : mapMat (mapSTHom ψg) B = mapMat (scaleTHom (φfg f ^ N)) Ψ := by
    have hfgf : ψg (φg f) = φfg f := liftAway_algebraMap g _ _ f
    rw [← mapMat_comp, mapSTHom_scaleTHom, mapMat_comp, hB1_map, ← mapMat_comp,
      map_pow, hfgf, scaleTHom_comp, ← pow_add, hN1]
  have hC_map : mapMat (mapSTHom ψf) C = mapMat (scaleTHom (φfg g ^ N)) Ψ := by
    have hfgg : ψf (φf g) = φfg g := liftAway_algebraMap f _ _ g
    rw [← mapMat_comp, mapSTHom_scaleTHom, mapMat_comp, hC1_map, ← mapMat_comp,
      map_pow, hfgg, scaleTHom_comp, ← pow_add, hN2]
  obtain ⟨c, d, hcd⟩ := hcop.pow (m := N) (n := N)
  let pS : Polynomial A := Polynomial.C (d * g ^ N) * Polynomial.X
  let qB : Polynomial A := Polynomial.C c * Polynomial.X
  let qA : Polynomial A := Polynomial.C d * Polynomial.X
  let Β : Matrix (Fin m) (Fin m) (Polynomial Ag) :=
    mapMat (evalTwoHom (pS.map φg) (qB.map φg)) B
  let Βi : Matrix (Fin m) (Fin m) (Polynomial Ag) :=
    mapMat (evalTwoHom (pS.map φg) (qB.map φg)) Bi
  let Α : Matrix (Fin m) (Fin m) (Polynomial Af) :=
    mapMat (evalTwoHom 0 (qA.map φf)) C
  let Αi : Matrix (Fin m) (Fin m) (Polynomial Af) :=
    mapMat (evalTwoHom 0 (qA.map φf)) Ci
  have hΒ_LR : Β * Βi = 1 := by rw [← mapMat_mul, hB_LR, mapMat_one]
  have hΒ_RL : Βi * Β = 1 := by rw [← mapMat_mul, hB_RL, mapMat_one]
  have hΑ_LR : Α * Αi = 1 := by rw [← mapMat_mul, hC_LR, mapMat_one]
  have hΑ_RL : Αi * Α = 1 := by rw [← mapMat_mul, hC_RL, mapMat_one]
  have hE0g_eval : mapMat (evalTwoHom (pS.map φg) (qB.map φg))
      (mapMat (Polynomial.C.comp Polynomial.C) (mapMat φg E0A)) =
      mapMat (Polynomial.C.comp φg) E0A := by
    apply Matrix.ext; intro i j
    simp [mapMat, evalTwoHom, evalSubstHom]
  have hE0f_eval : mapMat (evalTwoHom 0 (qA.map φf))
      (mapMat (Polynomial.C.comp Polynomial.C) (mapMat φf E0A)) =
      mapMat (Polynomial.C.comp φf) E0A := by
    apply Matrix.ext; intro i j
    simp [mapMat, evalTwoHom, evalSubstHom]
  have hΒ_comm : Β * mapMat (Polynomial.C.comp φg) E0A =
      mapMat (Polynomial.C.comp φg) E0A * Β := by
    rw [← hE0g_eval, ← mapMat_mul, ← mapMat_mul, hB_comm]
  have hΑ_comm : Α * mapMat (Polynomial.C.comp φf) E0A =
      mapMat (Polynomial.C.comp φf) E0A * Α := by
    rw [← hE0f_eval, ← mapMat_mul, ← mapMat_mul, hC_comm]
  have hprod_Θ : mapMatPoly ψg Β * mapMatPoly ψf Α = Θ := by
    have hpS_g : (pS.map φg).map ψg = pS.map φfg := by
      rw [Polynomial.map_map]; congr 1
    have hqB_g : (qB.map φg).map ψg = qB.map φfg := by
      rw [Polynomial.map_map]; congr 1
    have hqA_f : (qA.map φf).map ψf = qA.map φfg := by
      rw [Polynomial.map_map]; congr 1
    have hΒ_fg : mapMatPoly ψg Β =
        mapMat (evalSubstHom (pS.map φfg + Polynomial.C (φfg f ^ N) * qB.map φfg)) Θ *
        mapMat (evalSubstHom (pS.map φfg)) Θi := by
      rw [mapMatPoly, ← mapMat_comp, mapRingHom_evalTwoHom, mapMat_comp, hB_map,
        hpS_g, hqB_g, ← mapMat_comp, evalTwoHom_scaleTHom]
      rw [mapMat_mul, ← mapMat_comp, ← mapMat_comp, evalTwoHom_evalShiftHom, evalTwoHom_C]
    have hΑ_fg : mapMatPoly ψf Α =
        mapMat (evalSubstHom (Polynomial.C (φfg g ^ N) * qA.map φfg)) Θ := by
      rw [mapMatPoly, ← mapMat_comp, mapRingHom_evalTwoHom, mapMat_comp, hC_map,
        Polynomial.map_zero, hqA_f, ← mapMat_comp, evalTwoHom_scaleTHom]
      rw [mapMat_mul, ← mapMat_comp, ← mapMat_comp, evalTwoHom_evalShiftHom, evalTwoHom_C, zero_add]
      have h0eq : evalSubstHom (0 : Polynomial Afg) =
          Polynomial.C.comp (Polynomial.evalRingHom 0) := by
        apply Polynomial.ringHom_ext'
        · ext r; simp [evalSubstHom]
        · simp [evalSubstHom]
      rw [h0eq]
      change _ * evalZeroMat Θi = _
      rw [hΘi_0, mul_one]
    have harg1 : pS.map φfg + Polynomial.C (φfg f ^ N) * qB.map φfg = Polynomial.X := by
      simp only [pS, qB, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      rw [← mul_assoc, ← Polynomial.C_mul, ← add_mul, ← Polynomial.C_add,
        ← map_pow, ← map_mul, ← map_add]
      have h1 : d * g ^ N + f ^ N * c = 1 := by
        rw [mul_comm (f ^ N) c, add_comm]
        exact hcd
      rw [h1, map_one, map_one, one_mul]
    have harg2 : Polynomial.C (φfg g ^ N) * qA.map φfg = pS.map φfg := by
      simp only [pS, qA, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      rw [← mul_assoc, ← Polynomial.C_mul, ← map_pow, ← map_mul, mul_comm (g ^ N) d]
    have hid_eval : evalSubstHom (Polynomial.X : Polynomial Afg) =
        RingHom.id (Polynomial Afg) := by
      apply Polynomial.ringHom_ext'
      · ext r; simp [evalSubstHom]
      · simp [evalSubstHom]
    rw [hΒ_fg, hΑ_fg, harg1, harg2, hid_eval]
    have hM_id : mapMat (RingHom.id (Polynomial Afg)) Θ = Θ := by
      apply Matrix.ext; intro i j; rfl
    rw [hM_id, Matrix.mul_assoc, ← mapMat_mul, hΘi_inv, mapMat_one, mul_one]
  exact ⟨Α, Αi, Β, Βi, hΑ_LR, hΑ_RL, hΒ_LR, hΒ_RL, hΑ_comm, hΒ_comm, hprod_Θ⟩

private lemma isExtendedMat_of_isCoprime {A : Type} [CommRing A] {m : ℕ}
    (E : Matrix (Fin m) (Fin m) (Polynomial A)) (hE : E * E = E)
    {f g : A} (hcop : IsCoprime f g)
    (hf : IsExtendedMat (mapMatPoly (algebraMap A (Localization.Away f)) E))
    (hg : IsExtendedMat (mapMatPoly (algebraMap A (Localization.Away g)) E)) :
    IsExtendedMat E := by
  let Af := Localization.Away f
  let Ag := Localization.Away g
  let Afg := Localization.Away (f * g)
  let φf : A →+* Af := algebraMap A Af
  let φg : A →+* Ag := algebraMap A Ag
  let φfg : A →+* Afg := algebraMap A Afg
  let ψf : Af →+* Afg := awayToProdLeft f g
  let ψg : Ag →+* Afg := awayToProdRight f g
  have hψf_comp : ψf.comp φf = φfg := awayToProdLeft_comp f g
  have hψg_comp : ψg.comp φg = φfg := awayToProdRight_comp f g
  obtain ⟨Uf, Vf, hUf1, hUf2, hVf1, hVf2, hUVf, hVUf, hUf0, hVf0⟩ := isExtendedMat_normalized hf
  obtain ⟨Ug, Vg, hUg1, hUg2, hVg1, hVg2, hUVg, hVUg, hUg0, hVg0⟩ := isExtendedMat_normalized hg
  let E0A : Matrix (Fin m) (Fin m) A := mapMat (Polynomial.evalRingHom 0) E
  let Ef := mapMatPoly φf E
  let Eg := mapMatPoly φg E
  let Efg := mapMatPoly φfg E
  let E0f := evalZeroMat Ef
  let E0g := evalZeroMat Eg
  let E0fg := evalZeroMat Efg
  have hE0f_eq : E0f = mapMat (Polynomial.C.comp φf) E0A := by
    apply Matrix.ext; intro i j
    simp [E0f, Ef, E0A, evalZeroMat, mapMatPoly, mapMat,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
  have hE0g_eq : E0g = mapMat (Polynomial.C.comp φg) E0A := by
    apply Matrix.ext; intro i j
    simp [E0g, Eg, E0A, evalZeroMat, mapMatPoly, mapMat,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
  have hE0fg_eq : E0fg = mapMat (Polynomial.C.comp φfg) E0A := by
    apply Matrix.ext; intro i j
    simp [E0fg, Efg, E0A, evalZeroMat, mapMatPoly, mapMat,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
  have hEf_fg : mapMatPoly ψf Ef = Efg := by
    rw [← mapMatPoly_comp, hψf_comp]
  have hEg_fg : mapMatPoly ψg Eg = Efg := by
    rw [← mapMatPoly_comp, hψg_comp]
  have hE0f_fg : mapMatPoly ψf E0f = E0fg := by
    rw [← evalZeroMat_mapMatPoly, hEf_fg]
  have hE0g_fg : mapMatPoly ψg E0g = E0fg := by
    rw [← evalZeroMat_mapMatPoly, hEg_fg]
  have hE0fg_idem : E0fg * E0fg = E0fg := by
    have hEfg_idem : Efg * Efg = Efg := by rw [← mapMatPoly_mul, hE]
    rw [← evalZeroMat_mul, hEfg_idem]
  -- Transition matrix Θ and Θi over Afg[X]
  let Uf_fg := mapMatPoly ψf Uf
  let Vf_fg := mapMatPoly ψf Vf
  let Ug_fg := mapMatPoly ψg Ug
  let Vg_fg := mapMatPoly ψg Vg
  have hUf_fg1 : Efg * Uf_fg = Uf_fg := by rw [← hEf_fg, ← mapMatPoly_mul, hUf1]
  have hUf_fg2 : Uf_fg * E0fg = Uf_fg := by rw [← hE0f_fg, ← mapMatPoly_mul, hUf2]
  have hVf_fg1 : E0fg * Vf_fg = Vf_fg := by rw [← hE0f_fg, ← mapMatPoly_mul, hVf1]
  have hVf_fg2 : Vf_fg * Efg = Vf_fg := by rw [← hEf_fg, ← mapMatPoly_mul, hVf2]
  have hUVf_fg : Uf_fg * Vf_fg = Efg := by rw [← hEf_fg, ← mapMatPoly_mul, hUVf]
  have hVUf_fg : Vf_fg * Uf_fg = E0fg := by rw [← hE0f_fg, ← mapMatPoly_mul, hVUf]
  have hUg_fg1 : Efg * Ug_fg = Ug_fg := by rw [← hEg_fg, ← mapMatPoly_mul, hUg1]
  have hUg_fg2 : Ug_fg * E0fg = Ug_fg := by rw [← hE0g_fg, ← mapMatPoly_mul, hUg2]
  have hVg_fg1 : E0fg * Vg_fg = Vg_fg := by rw [← hE0g_fg, ← mapMatPoly_mul, hVg1]
  have hVg_fg2 : Vg_fg * Efg = Vg_fg := by rw [← hEg_fg, ← mapMatPoly_mul, hVg2]
  have hUVg_fg : Ug_fg * Vg_fg = Efg := by rw [← hEg_fg, ← mapMatPoly_mul, hUVg]
  have hVUg_fg : Vg_fg * Ug_fg = E0fg := by rw [← hE0g_fg, ← mapMatPoly_mul, hVUg]
  have hUf_fg0 : evalZeroMat Uf_fg = E0fg := by
    rw [evalZeroMat_mapMatPoly, hUf0, hE0f_fg]
  have hVf_fg0 : evalZeroMat Vf_fg = E0fg := by
    rw [evalZeroMat_mapMatPoly, hVf0, hE0f_fg]
  have hUg_fg0 : evalZeroMat Ug_fg = E0fg := by
    rw [evalZeroMat_mapMatPoly, hUg0, hE0g_fg]
  have hVg_fg0 : evalZeroMat Vg_fg = E0fg := by
    rw [evalZeroMat_mapMatPoly, hVg0, hE0g_fg]
  let Θ : Matrix (Fin m) (Fin m) (Polynomial Afg) := Vg_fg * Uf_fg + (1 - E0fg)
  let Θi : Matrix (Fin m) (Fin m) (Polynomial Afg) := Vf_fg * Ug_fg + (1 - E0fg)
  have hΘ_inv : Θ * Θi = 1 := by
    calc (Vg_fg * Uf_fg + (1 - E0fg)) * (Vf_fg * Ug_fg + (1 - E0fg))
        = Vg_fg * (Uf_fg * Vf_fg) * Ug_fg + Vg_fg * (Uf_fg - Uf_fg * E0fg) +
          (Vf_fg - E0fg * Vf_fg) * Ug_fg + (1 - E0fg - E0fg + E0fg * E0fg) := by
          noncomm_ring
      _ = Vg_fg * Efg * Ug_fg + 0 + 0 + (1 - E0fg) := by
          rw [hUVf_fg, hUf_fg2, sub_self, mul_zero, hVf_fg1, sub_self, zero_mul, hE0fg_idem]
          abel
      _ = Vg_fg * Ug_fg + (1 - E0fg) := by rw [hVg_fg2, add_zero, add_zero]
      _ = 1 := by rw [hVUg_fg]; abel
  have hΘi_inv : Θi * Θ = 1 := by
    calc (Vf_fg * Ug_fg + (1 - E0fg)) * (Vg_fg * Uf_fg + (1 - E0fg))
        = Vf_fg * (Ug_fg * Vg_fg) * Uf_fg + Vf_fg * (Ug_fg - Ug_fg * E0fg) +
          (Vg_fg - E0fg * Vg_fg) * Uf_fg + (1 - E0fg - E0fg + E0fg * E0fg) := by
          noncomm_ring
      _ = Vf_fg * Efg * Uf_fg + 0 + 0 + (1 - E0fg) := by
          rw [hUVg_fg, hUg_fg2, sub_self, mul_zero, hVg_fg1, sub_self, zero_mul, hE0fg_idem]
          abel
      _ = Vf_fg * Uf_fg + (1 - E0fg) := by rw [hVf_fg2, add_zero, add_zero]
      _ = 1 := by rw [hVUf_fg]; abel
  have hΘ_comm : Θ * E0fg = E0fg * Θ := by
    calc (Vg_fg * Uf_fg + (1 - E0fg)) * E0fg
        = Vg_fg * (Uf_fg * E0fg) + (E0fg - E0fg * E0fg) := by noncomm_ring
      _ = Vg_fg * Uf_fg := by rw [hUf_fg2, hE0fg_idem, sub_self, add_zero]
      _ = (E0fg * Vg_fg) * Uf_fg + (E0fg - E0fg * E0fg) := by
          rw [hVg_fg1, hE0fg_idem, sub_self, add_zero]
      _ = E0fg * (Vg_fg * Uf_fg + (1 - E0fg)) := by noncomm_ring
  have hΘi_0 : evalZeroMat Θi = 1 := by
    rw [evalZeroMat_add, evalZeroMat_mul, evalZeroMat_sub, evalZeroMat_one, hVf_fg0, hUg_fg0,
      evalZeroMat_idem, hE0fg_idem]
    abel
  obtain ⟨Α, Αi, Β, Βi, hΑ_LR, hΑ_RL, hΒ_LR, hΒ_RL, hΑ_comm', hΒ_comm', hprod_Θ⟩ :=
    quillen_split_theta E0A hcop Θ Θi hΘ_inv hΘi_inv hΘi_0 (by rwa [← hE0fg_eq])
  have hΑ_comm : Α * E0f = E0f * Α := by rwa [← hE0f_eq] at hΑ_comm'
  have hΒ_comm : Β * E0g = E0g * Β := by rwa [← hE0g_eq] at hΒ_comm'
  have hΒi_comm : Βi * E0g = E0g * Βi := by
    calc Βi * E0g = Βi * (E0g * (Β * Βi)) := by rw [hΒ_LR, mul_one]
      _ = Βi * ((E0g * Β) * Βi) := by rw [Matrix.mul_assoc]
      _ = Βi * ((Β * E0g) * Βi) := by rw [hΒ_comm]
      _ = (Βi * Β) * E0g * Βi := by simp [Matrix.mul_assoc]
      _ = E0g * Βi := by rw [hΒ_RL, one_mul]
  have hΑi_comm : Αi * E0f = E0f * Αi := by
    calc Αi * E0f = Αi * (E0f * (Α * Αi)) := by rw [hΑ_LR, mul_one]
      _ = Αi * ((E0f * Α) * Αi) := by rw [Matrix.mul_assoc]
      _ = Αi * ((Α * E0f) * Αi) := by rw [hΑ_comm]
      _ = (Αi * Α) * E0f * Αi := by simp [Matrix.mul_assoc]
      _ = E0f * Αi := by rw [hΑ_RL, one_mul]
  -- Adjusted pairs (U'f, V'f) over Af[X] and (U'g, V'g) over Ag[X]
  let U'f := Uf * Αi
  let V'f := Α * Vf
  let U'g := Ug * Β
  let V'g := Βi * Vg
  have hU_agree : mapMatPoly ψf U'f = mapMatPoly ψg U'g := by
    have h1 : mapMatPoly ψf U'f = Uf_fg * mapMatPoly ψf Αi := by
      exact mapMatPoly_mul ψf Uf Αi
    have h2 : mapMatPoly ψg U'g = Ug_fg * mapMatPoly ψg Β := by
      exact mapMatPoly_mul ψg Ug Β
    have hΑ_fg_LR : mapMatPoly ψf Α * mapMatPoly ψf Αi = 1 := by
      rw [← mapMatPoly_mul, hΑ_LR, mapMatPoly_one]
    have hUgΘ : Ug_fg * Θ = Uf_fg := by
      calc Ug_fg * (Vg_fg * Uf_fg + (1 - E0fg))
          = (Ug_fg * Vg_fg) * Uf_fg + (Ug_fg - Ug_fg * E0fg) := by noncomm_ring
        _ = Efg * Uf_fg + 0 := by rw [hUVg_fg, hUg_fg2, sub_self]
        _ = Uf_fg := by rw [add_zero, hUf_fg1]
    rw [h1, h2]
    calc Uf_fg * mapMatPoly ψf Αi
        = (Ug_fg * Θ) * mapMatPoly ψf Αi := by rw [hUgΘ]
      _ = Ug_fg * (mapMatPoly ψg Β * mapMatPoly ψf Α) * mapMatPoly ψf Αi := by rw [← hprod_Θ]
      _ = Ug_fg * mapMatPoly ψg Β * (mapMatPoly ψf Α * mapMatPoly ψf Αi) := by
          simp [Matrix.mul_assoc]
      _ = Ug_fg * mapMatPoly ψg Β := by rw [hΑ_fg_LR, mul_one]
  have hV_agree : mapMatPoly ψf V'f = mapMatPoly ψg V'g := by
    have h1 : mapMatPoly ψf V'f = mapMatPoly ψf Α * Vf_fg := by
      exact mapMatPoly_mul ψf Α Vf
    have h2 : mapMatPoly ψg V'g = mapMatPoly ψg Βi * Vg_fg := by
      exact mapMatPoly_mul ψg Βi Vg
    have hΒ_fg_RL : mapMatPoly ψg Βi * mapMatPoly ψg Β = 1 := by
      rw [← mapMatPoly_mul, hΒ_RL, mapMatPoly_one]
    have hΘVf : Θ * Vf_fg = Vg_fg := by
      calc (Vg_fg * Uf_fg + (1 - E0fg)) * Vf_fg
          = Vg_fg * (Uf_fg * Vf_fg) + (Vf_fg - E0fg * Vf_fg) := by noncomm_ring
        _ = Vg_fg * Efg + 0 := by rw [hUVf_fg, hVf_fg1, sub_self]
        _ = Vg_fg := by rw [add_zero, hVg_fg2]
    rw [h1, h2]
    calc mapMatPoly ψf Α * Vf_fg
        = (mapMatPoly ψg Βi * mapMatPoly ψg Β) * mapMatPoly ψf Α * Vf_fg := by
          rw [hΒ_fg_RL, one_mul]
      _ = mapMatPoly ψg Βi * ((mapMatPoly ψg Β * mapMatPoly ψf Α) * Vf_fg) := by
          simp [Matrix.mul_assoc]
      _ = mapMatPoly ψg Βi * (Θ * Vf_fg) := by rw [hprod_Θ]
      _ = mapMatPoly ψg Βi * Vg_fg := by rw [hΘVf]
  -- Glue U'f, U'g -> U and V'f, V'g -> V entrywise
  have hglueU : ∀ i j : Fin m, ∃ p : Polynomial A,
      p.map φf = U'f i j ∧ p.map φg = U'g i j := fun i j =>
    glue_poly_away hcop (U'f i j) (U'g i j) (congrArg (fun M => M i j) hU_agree)
  have hglueV : ∀ i j : Fin m, ∃ p : Polynomial A,
      p.map φf = V'f i j ∧ p.map φg = V'g i j := fun i j =>
    glue_poly_away hcop (V'f i j) (V'g i j) (congrArg (fun M => M i j) hV_agree)
  choose U_ent hU_f hU_g using hglueU
  choose V_ent hV_f hV_g using hglueV
  let U : Matrix (Fin m) (Fin m) (Polynomial A) := Matrix.of U_ent
  let V : Matrix (Fin m) (Fin m) (Polynomial A) := Matrix.of V_ent
  have hU_map_f : mapMatPoly φf U = U'f := by apply Matrix.ext; intro i j; exact hU_f i j
  have hU_map_g : mapMatPoly φg U = U'g := by apply Matrix.ext; intro i j; exact hU_g i j
  have hV_map_f : mapMatPoly φf V = V'f := by apply Matrix.ext; intro i j; exact hV_f i j
  have hV_map_g : mapMatPoly φg V = V'g := by apply Matrix.ext; intro i j; exact hV_g i j
  have hmat_eq : ∀ M N : Matrix (Fin m) (Fin m) (Polynomial A),
      mapMatPoly φf M = mapMatPoly φf N → mapMatPoly φg M = mapMatPoly φg N → M = N := by
    intro M N hMf hMg
    apply Matrix.ext; intro i j
    exact eq_poly_of_away_eq hcop (congrArg (fun X => X i j) hMf) (congrArg (fun X => X i j) hMg)
  refine ⟨U, V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hmat_eq
    · rw [mapMatPoly_mul, hU_map_f]
      change Ef * (Uf * Αi) = Uf * Αi
      rw [← Matrix.mul_assoc, hUf1]
    · rw [mapMatPoly_mul, hU_map_g]
      change Eg * (Ug * Β) = Ug * Β
      rw [← Matrix.mul_assoc, hUg1]
  · apply hmat_eq
    · rw [mapMatPoly_mul, hU_map_f, ← evalZeroMat_mapMatPoly]
      change Uf * Αi * E0f = Uf * Αi
      rw [Matrix.mul_assoc, hΑi_comm, ← Matrix.mul_assoc, hUf2]
    · rw [mapMatPoly_mul, hU_map_g, ← evalZeroMat_mapMatPoly]
      change Ug * Β * E0g = Ug * Β
      rw [Matrix.mul_assoc, hΒ_comm, ← Matrix.mul_assoc, hUg2]
  · apply hmat_eq
    · rw [mapMatPoly_mul, hV_map_f, ← evalZeroMat_mapMatPoly]
      change E0f * (Α * Vf) = Α * Vf
      rw [← Matrix.mul_assoc, ← hΑ_comm, Matrix.mul_assoc, hVf1]
    · rw [mapMatPoly_mul, hV_map_g, ← evalZeroMat_mapMatPoly]
      change E0g * (Βi * Vg) = Βi * Vg
      rw [← Matrix.mul_assoc, ← hΒi_comm, Matrix.mul_assoc, hVg1]
  · apply hmat_eq
    · rw [mapMatPoly_mul, hV_map_f]
      change Α * Vf * Ef = Α * Vf
      rw [Matrix.mul_assoc, hVf2]
    · rw [mapMatPoly_mul, hV_map_g]
      change Βi * Vg * Eg = Βi * Vg
      rw [Matrix.mul_assoc, hVg2]
  · apply hmat_eq
    · rw [mapMatPoly_mul, hU_map_f, hV_map_f]
      change (Uf * Αi) * (Α * Vf) = Ef
      calc (Uf * Αi) * (Α * Vf) = Uf * (Αi * Α) * Vf := by simp [Matrix.mul_assoc]
        _ = Uf * Vf := by rw [hΑ_RL, mul_one]
        _ = Ef := hUVf
    · rw [mapMatPoly_mul, hU_map_g, hV_map_g]
      change (Ug * Β) * (Βi * Vg) = Eg
      calc (Ug * Β) * (Βi * Vg) = Ug * (Β * Βi) * Vg := by simp [Matrix.mul_assoc]
        _ = Ug * Vg := by rw [hΒ_LR, mul_one]
        _ = Eg := hUVg
  · apply hmat_eq
    · rw [mapMatPoly_mul, hV_map_f, hU_map_f,
        ← evalZeroMat_mapMatPoly]
      change (Α * Vf) * (Uf * Αi) = E0f
      calc (Α * Vf) * (Uf * Αi) = Α * (Vf * Uf) * Αi := by simp [Matrix.mul_assoc]
        _ = Α * E0f * Αi := by rw [hVUf]
        _ = E0f * (Α * Αi) := by rw [hΑ_comm, Matrix.mul_assoc]
        _ = E0f := by rw [hΑ_LR, mul_one]
    · rw [mapMatPoly_mul, hV_map_g, hU_map_g,
        ← evalZeroMat_mapMatPoly]
      change (Βi * Vg) * (Ug * Β) = E0g
      calc (Βi * Vg) * (Ug * Β) = Βi * (Vg * Ug) * Β := by simp [Matrix.mul_assoc]
        _ = Βi * E0g * Β := by rw [hVUg]
        _ = E0g * (Βi * Β) := by rw [hΒi_comm, Matrix.mul_assoc]
        _ = E0g := by rw [hΒ_RL, mul_one]

/-! ### Section 4: Spreading out from `Localization.AtPrime` and Ideal patching -/

private lemma spread_out_atPrime {A : Type} [CommRing A] {m : ℕ}
    (E : Matrix (Fin m) (Fin m) (Polynomial A))
    (p : PrimeSpectrum A)
    (hp : IsExtendedMat (mapMatPoly (algebraMap A (Localization.AtPrime p.asIdeal)) E)) :
    ∃ f : A, f ∉ p.asIdeal ∧ IsExtendedMat (mapMatPoly (algebraMap A (Localization.Away f)) E) := by
  let Ap := Localization.AtPrime p.asIdeal
  let φp : A →+* Ap := algebraMap A Ap
  obtain ⟨U, V, h1, h2, h3, h4, h5, h6⟩ := hp
  have hlift_poly : ∀ q : Polynomial Ap, ∃ (s : A) (_ : s ∉ p.asIdeal) (q' : Polynomial A),
      Polynomial.C (φp s) * q = q'.map φp := by
    intro q
    have hc : ∀ d : ℕ, ∃ (a : A) (s : p.asIdeal.primeCompl), q.coeff d * φp s = φp a := fun d => by
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.asIdeal.primeCompl (q.coeff d)
      exact ⟨a, s, hs⟩
    choose a s hs using hc
    set D := q.natDegree + 1
    let S : p.asIdeal.primeCompl := ∏ d ∈ Finset.range D, s d
    refine ⟨S.1, S.2, ∑ d ∈ Finset.range D,
      Polynomial.monomial d (a d * ∏ e ∈ (Finset.range D).erase d, (s e).1), ?_⟩
    ext d
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hd
    · have hS_eq : S.1 = (s d).1 * ∏ e ∈ (Finset.range D).erase d, (s e).1 := by
        simpa [S] using (Finset.mul_prod_erase (Finset.range D) (fun e => (s e).1)
          (Finset.mem_range.mpr hd)).symm
      rw [hS_eq, map_mul, map_mul]
      calc φp (s d).1 * φp (∏ e ∈ (Finset.range D).erase d, (s e).1) * q.coeff d
          = (q.coeff d * φp (s d).1) * φp (∏ e ∈ (Finset.range D).erase d, (s e).1) := by ring
        _ = φp (a d) * φp (∏ e ∈ (Finset.range D).erase d, (s e).1) := by rw [hs d]
    · have hgt : q.natDegree < d := by omega
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  have hU_lift : ∀ i j : Fin m, ∃ (s : A) (_ : s ∉ p.asIdeal) (q' : Polynomial A),
      Polynomial.C (φp s) * U i j = q'.map φp := fun i j => hlift_poly (U i j)
  have hV_lift : ∀ i j : Fin m, ∃ (s : A) (_ : s ∉ p.asIdeal) (q' : Polynomial A),
      Polynomial.C (φp s) * V i j = q'.map φp := fun i j => hlift_poly (V i j)
  choose sU hsU U' hU' using hU_lift
  choose sV hsV V' hV' using hV_lift
  let f1_sub : p.asIdeal.primeCompl :=
    (∏ ij : Fin m × Fin m, (⟨sU ij.1 ij.2, hsU ij.1 ij.2⟩ : p.asIdeal.primeCompl)) *
    (∏ ij : Fin m × Fin m, (⟨sV ij.1 ij.2, hsV ij.1 ij.2⟩ : p.asIdeal.primeCompl))
  let f1 : A := f1_sub.1
  have hf1_mem : f1 ∉ p.asIdeal := f1_sub.2
  let Af1 := Localization.Away f1
  let φ1 : A →+* Af1 := algebraMap A Af1
  let toP : Af1 →+* Ap := liftAway f1 φp (IsLocalization.map_units Ap f1_sub)
  have htoP_comp : toP.comp φ1 = φp :=
    RingHom.ext fun r => liftAway_algebraMap f1 φp (IsLocalization.map_units Ap f1_sub) r
  have hdiv_U : ∀ i j : Fin m, sU i j ∣ f1 := fun i j => by
    have h1 : sU i j ∣ ∏ ij : Fin m × Fin m, sU ij.1 ij.2 :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))
    have hf1_val : f1 = (∏ ij : Fin m × Fin m, sU ij.1 ij.2) *
        (∏ ij : Fin m × Fin m, sV ij.1 ij.2) := by
      simp [f1, f1_sub]
    rw [hf1_val]
    exact dvd_mul_of_dvd_left h1 _
  have hdiv_V : ∀ i j : Fin m, sV i j ∣ f1 := fun i j => by
    have h1 : sV i j ∣ ∏ ij : Fin m × Fin m, sV ij.1 ij.2 :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))
    have hf1_val : f1 = (∏ ij : Fin m × Fin m, sU ij.1 ij.2) *
        (∏ ij : Fin m × Fin m, sV ij.1 ij.2) := by
      simp [f1, f1_sub]
    rw [hf1_val]
    exact dvd_mul_of_dvd_right h1 _
  have hunit_sU : ∀ i j : Fin m, IsUnit (φ1 (sU i j)) := fun i j => by
    obtain ⟨c, hc⟩ := hdiv_U i j
    have hu : IsUnit (φ1 f1) := IsLocalization.Away.algebraMap_isUnit f1
    have hfac : φ1 f1 = φ1 (sU i j) * φ1 c := by rw [← map_mul, ← hc]
    rw [hfac] at hu
    exact isUnit_of_mul_isUnit_left hu
  have hunit_sV : ∀ i j : Fin m, IsUnit (φ1 (sV i j)) := fun i j => by
    obtain ⟨c, hc⟩ := hdiv_V i j
    have hu : IsUnit (φ1 f1) := IsLocalization.Away.algebraMap_isUnit f1
    have hfac : φ1 f1 = φ1 (sV i j) * φ1 c := by rw [← map_mul, ← hc]
    rw [hfac] at hu
    exact isUnit_of_mul_isUnit_left hu
  let U1 : Matrix (Fin m) (Fin m) (Polynomial Af1) :=
    Matrix.of fun i j => Polynomial.C (((hunit_sU i j).unit⁻¹ : Af1ˣ) : Af1) * (U' i j).map φ1
  let V1 : Matrix (Fin m) (Fin m) (Polynomial Af1) :=
    Matrix.of fun i j => Polynomial.C (((hunit_sV i j).unit⁻¹ : Af1ˣ) : Af1) * (V' i j).map φ1
  have hU1_map : mapMatPoly toP U1 = U := by
    apply Matrix.ext; intro i j
    simp only [U1, mapMatPoly, mapMat, Matrix.map_apply, Matrix.of_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
      htoP_comp]
    have hinv_eq : toP (((hunit_sU i j).unit⁻¹ : Af1ˣ) : Af1) * φp (sU i j) = 1 := by
      have h := congrArg toP (hunit_sU i j).unit.inv_mul
      have h1 : toP (φ1 (sU i j)) = φp (sU i j) := RingHom.congr_fun htoP_comp (sU i j)
      have hspec : ((hunit_sU i j).unit : Af1) = φ1 (sU i j) := (hunit_sU i j).unit_spec
      rw [map_mul, hspec, h1, map_one] at h
      exact h
    calc Polynomial.C (toP (((hunit_sU i j).unit⁻¹ : Af1ˣ) : Af1)) * (U' i j).map φp
        = Polynomial.C (toP (((hunit_sU i j).unit⁻¹ : Af1ˣ) : Af1)) *
            (Polynomial.C (φp (sU i j)) * U i j) := by rw [← hU' i j]
      _ = Polynomial.C (toP (((hunit_sU i j).unit⁻¹ : Af1ˣ) : Af1) * φp (sU i j)) * U i j := by
          rw [← mul_assoc, ← Polynomial.C_mul]
      _ = U i j := by rw [hinv_eq, map_one, one_mul]
  have hV1_map : mapMatPoly toP V1 = V := by
    apply Matrix.ext; intro i j
    simp only [V1, mapMatPoly, mapMat, Matrix.map_apply, Matrix.of_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
      htoP_comp]
    have hinv_eq : toP (((hunit_sV i j).unit⁻¹ : Af1ˣ) : Af1) * φp (sV i j) = 1 := by
      have h := congrArg toP (hunit_sV i j).unit.inv_mul
      have h1 : toP (φ1 (sV i j)) = φp (sV i j) := RingHom.congr_fun htoP_comp (sV i j)
      have hspec : ((hunit_sV i j).unit : Af1) = φ1 (sV i j) := (hunit_sV i j).unit_spec
      rw [map_mul, hspec, h1, map_one] at h
      exact h
    calc Polynomial.C (toP (((hunit_sV i j).unit⁻¹ : Af1ˣ) : Af1)) * (V' i j).map φp
        = Polynomial.C (toP (((hunit_sV i j).unit⁻¹ : Af1ˣ) : Af1)) *
            (Polynomial.C (φp (sV i j)) * V i j) := by rw [← hV' i j]
      _ = Polynomial.C (toP (((hunit_sV i j).unit⁻¹ : Af1ˣ) : Af1) * φp (sV i j)) * V i j := by
          rw [← mul_assoc, ← Polynomial.C_mul]
      _ = V i j := by rw [hinv_eq, map_one, one_mul]
  -- Collect the 6 error matrices over Af1[X]
  let E1 := mapMatPoly φ1 E
  let E01 := evalZeroMat E1
  let D : Fin 6 → Matrix (Fin m) (Fin m) (Polynomial Af1)
    | 0 => E1 * U1 - U1
    | 1 => U1 * E01 - U1
    | 2 => E01 * V1 - V1
    | 3 => V1 * E1 - V1
    | 4 => U1 * V1 - E1
    | 5 => V1 * U1 - E01
  have hD_map : ∀ k : Fin 6, mapMatPoly toP (D k) = 0 := by
    have hE1_toP : mapMatPoly toP E1 = mapMatPoly φp E := by
      rw [← mapMatPoly_comp, htoP_comp]
    have hE01_toP : mapMatPoly toP E01 = evalZeroMat (mapMatPoly φp E) := by
      rw [← evalZeroMat_mapMatPoly, hE1_toP]
    intro k
    fin_cases k
    · change mapMatPoly toP (E1 * U1 - U1) = 0
      rw [mapMatPoly_sub, mapMatPoly_mul, hE1_toP, hU1_map, h1, sub_self]
    · change mapMatPoly toP (U1 * E01 - U1) = 0
      rw [mapMatPoly_sub, mapMatPoly_mul, hE01_toP, hU1_map, h2, sub_self]
    · change mapMatPoly toP (E01 * V1 - V1) = 0
      rw [mapMatPoly_sub, mapMatPoly_mul, hE01_toP, hV1_map, h3, sub_self]
    · change mapMatPoly toP (V1 * E1 - V1) = 0
      rw [mapMatPoly_sub, mapMatPoly_mul, hE1_toP, hV1_map, h4, sub_self]
    · change mapMatPoly toP (U1 * V1 - E1) = 0
      rw [mapMatPoly_sub, mapMatPoly_mul, hE1_toP, hU1_map, hV1_map, h5, sub_self]
    · change mapMatPoly toP (V1 * U1 - E01) = 0
      rw [mapMatPoly_sub, mapMatPoly_mul, hE01_toP, hU1_map, hV1_map, h6, sub_self]
  have hkill_poly : ∀ (q : Polynomial Af1), q.map toP = 0 →
      ∃ t : p.asIdeal.primeCompl, Polynomial.C (φ1 t.1) * q = 0 := by
    intro q hq
    have hc : ∀ d : ℕ, ∃ t : p.asIdeal.primeCompl, φ1 t.1 * q.coeff d = 0 := fun d => by
      obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj f1 (q.coeff d)
      have ha0 : φp a = 0 := by
        have h1 := congrArg toP ha
        have hq0 : toP (q.coeff d) = 0 := by
          have := congrArg (fun r => r.coeff d) hq
          simpa [Polynomial.coeff_map] using this
        have hta : toP (φ1 a) = φp a := RingHom.congr_fun htoP_comp a
        rw [map_mul, hq0, zero_mul] at h1
        exact (h1.trans hta).symm
      obtain ⟨t, ht⟩ := IsLocalization.exists_of_eq (M := p.asIdeal.primeCompl) (S := Ap)
        (show φp a = φp 0 by simpa using ha0)
      rw [mul_zero] at ht
      refine ⟨t, ?_⟩
      apply (IsLocalization.Away.algebraMap_pow_isUnit f1 k).mul_right_cancel
      rw [zero_mul, mul_assoc, ha, ← map_mul, ht, map_zero]
    choose t ht using hc
    set L := q.natDegree + 1
    let T : p.asIdeal.primeCompl := ∏ d ∈ Finset.range L, t d
    refine ⟨T, ?_⟩
    ext d
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
    by_cases hd : d < L
    · have hT_eq : T.1 = (t d).1 * ∏ e ∈ (Finset.range L).erase d, (t e).1 := by
        simpa [T] using (Finset.mul_prod_erase (Finset.range L) (fun e => (t e).1)
          (Finset.mem_range.mpr hd)).symm
      rw [hT_eq, map_mul, mul_comm (φ1 (t d).1), mul_assoc, ht d, mul_zero]
    · have hgt : q.natDegree < d := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  have hkill_D : ∀ (k : Fin 6) (i j : Fin m),
      ∃ t : p.asIdeal.primeCompl, Polynomial.C (φ1 t.1) * (D k i j) = 0 := fun k i j =>
    hkill_poly (D k i j) (congrArg (fun M => M i j) (hD_map k))
  choose tD htD using hkill_D
  let f2_sub : p.asIdeal.primeCompl := ∏ x : Fin 6 × Fin m × Fin m, tD x.1 x.2.1 x.2.2
  let f_sub : p.asIdeal.primeCompl := f1_sub * f2_sub
  let f : A := f_sub.1
  let Af := Localization.Away f
  let φf : A →+* Af := algebraMap A Af
  let toF : Af1 →+* Af := awayToProdLeft f1 f2_sub.1
  have htoF_comp : toF.comp φ1 = φf := awayToProdLeft_comp f1 f2_sub.1
  have hD_zero : ∀ k : Fin 6, mapMatPoly toF (D k) = 0 := by
    intro k
    apply Matrix.ext; intro i j
    simp only [mapMatPoly, mapMat, Matrix.map_apply, Matrix.zero_apply, Polynomial.coe_mapRingHom]
    have hdiv : (tD k i j).1 ∣ f := by
      have h1 : (tD k i j).1 ∣ f2_sub.1 := by
        simpa [f2_sub, Submonoid.coe_finsetProd] using
          Finset.dvd_prod_of_mem (fun x : Fin 6 × Fin m × Fin m => (tD x.1 x.2.1 x.2.2).1)
            (Finset.mem_univ (k, i, j))
      exact dvd_mul_of_dvd_right h1 f1
    have hunit_t : IsUnit (φf (tD k i j).1) := by
      obtain ⟨c, hc⟩ := hdiv
      have hu : IsUnit (φf f) := IsLocalization.Away.algebraMap_isUnit f
      have hfac : φf f = φf (tD k i j).1 * φf c := by rw [← map_mul, ← hc]
      rw [hfac] at hu
      exact isUnit_of_mul_isUnit_left hu
    have hinv_t : ((hunit_t.unit⁻¹ : Afˣ) : Af) * φf (tD k i j).1 = 1 := by
      have h := hunit_t.unit.inv_mul
      rw [hunit_t.unit_spec] at h
      exact h
    have hmul : Polynomial.C (φf (tD k i j).1) * ((D k i j).map toF) = 0 := by
      have h := congrArg (Polynomial.mapRingHom toF) (htD k i j)
      have htf : toF (φ1 (tD k i j).1) = φf (tD k i j).1 :=
        awayToProdLeft_algebraMap f1 f2_sub.1 (tD k i j).1
      simpa [Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, htf] using h
    calc (D k i j).map toF
        = 1 * ((D k i j).map toF) := (one_mul _).symm
      _ = Polynomial.C (((hunit_t.unit⁻¹ : Afˣ) : Af) * φf (tD k i j).1) *
            ((D k i j).map toF) := by rw [hinv_t, map_one]
      _ = Polynomial.C ((hunit_t.unit⁻¹ : Afˣ) : Af) *
            (Polynomial.C (φf (tD k i j).1) * ((D k i j).map toF)) := by
          rw [Polynomial.C_mul, mul_assoc]
      _ = 0 := by rw [hmul, mul_zero]
  have hE1_toF : mapMatPoly toF E1 = mapMatPoly φf E := by
    rw [← mapMatPoly_comp, htoF_comp]
  have hE01_toF : mapMatPoly toF E01 = evalZeroMat (mapMatPoly φf E) := by
    rw [← evalZeroMat_mapMatPoly, hE1_toF]
  refine ⟨f, f_sub.2, mapMatPoly toF U1, mapMatPoly toF V1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hD_zero 0
    change mapMatPoly toF (E1 * U1 - U1) = 0 at h
    rw [mapMatPoly_sub, mapMatPoly_mul, hE1_toF] at h
    exact sub_eq_zero.mp h
  · have h := hD_zero 1
    change mapMatPoly toF (U1 * E01 - U1) = 0 at h
    rw [mapMatPoly_sub, mapMatPoly_mul, hE01_toF] at h
    exact sub_eq_zero.mp h
  · have h := hD_zero 2
    change mapMatPoly toF (E01 * V1 - V1) = 0 at h
    rw [mapMatPoly_sub, mapMatPoly_mul, hE01_toF] at h
    exact sub_eq_zero.mp h
  · have h := hD_zero 3
    change mapMatPoly toF (V1 * E1 - V1) = 0 at h
    rw [mapMatPoly_sub, mapMatPoly_mul, hE1_toF] at h
    exact sub_eq_zero.mp h
  · have h := hD_zero 4
    change mapMatPoly toF (U1 * V1 - E1) = 0 at h
    rw [mapMatPoly_sub, mapMatPoly_mul, hE1_toF] at h
    exact sub_eq_zero.mp h
  · have h := hD_zero 5
    change mapMatPoly toF (V1 * U1 - E01) = 0 at h
    rw [mapMatPoly_sub, mapMatPoly_mul, hE01_toF] at h
    exact sub_eq_zero.mp h

private theorem quillen_patching_mat {A : Type} [CommRing A] {m : ℕ}
    (E : Matrix (Fin m) (Fin m) (Polynomial A)) (hE : E * E = E)
    (hloc : ∀ p : PrimeSpectrum A,
      IsExtendedMat (mapMatPoly (algebraMap A (Localization.AtPrime p.asIdeal)) E)) :
    IsExtendedMat E := by
  let S : Set A := {f : A | IsExtendedMat (mapMatPoly (algebraMap A (Localization.Away f)) E)}
  have h0 : (0 : A) ∈ S := by
    change IsExtendedMat (mapMatPoly (algebraMap A (Localization.Away (0 : A))) E)
    have hsub : Subsingleton (Localization.Away (0 : A)) := by
      have hu : IsUnit (algebraMap A (Localization.Away (0 : A)) 0) :=
        IsLocalization.Away.algebraMap_isUnit (0 : A)
      rw [map_zero] at hu
      have h01 : (0 : Localization.Away (0 : A)) = 1 := by
        have hmul : ((hu.unit : Localization.Away (0 : A)) *
            ((hu.unit⁻¹ : (Localization.Away (0 : A))ˣ) : Localization.Away (0 : A))) = 1 :=
          hu.unit.mul_inv
        rw [hu.unit_spec, zero_mul] at hmul
        exact hmul
      exact subsingleton_of_zero_eq_one h01
    refine ⟨0, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Subsingleton.elim _ _
  have hsmul : ∀ (r f : A), f ∈ S → r * f ∈ S := by
    intro r f hf
    let ψ : Localization.Away f →+* Localization.Away (r * f) := awayToProdRight r f
    have hcomp : ψ.comp (algebraMap A (Localization.Away f)) =
        algebraMap A (Localization.Away (r * f)) := awayToProdRight_comp r f
    have hmap := isExtendedMat_map ψ hf
    rwa [← mapMatPoly_comp, hcomp] at hmap
  have hadd : ∀ {f g : A}, f ∈ S → g ∈ S → f + g ∈ S := by
    intro f g hf hg
    let B := Localization.Away (f + g)
    let φB : A →+* B := algebraMap A B
    let EB := mapMatPoly φB E
    have hEB : EB * EB = EB := by rw [← mapMatPoly_mul, hE]
    have hcopB : IsCoprime (φB f) (φB g) := by
      have hu : IsUnit (φB (f + g)) := IsLocalization.Away.algebraMap_isUnit (f + g)
      rw [map_add] at hu
      refine ⟨((hu.unit⁻¹ : Bˣ) : B), ((hu.unit⁻¹ : Bˣ) : B), ?_⟩
      calc ((hu.unit⁻¹ : Bˣ) : B) * φB f + ((hu.unit⁻¹ : Bˣ) : B) * φB g
          = ((hu.unit⁻¹ : Bˣ) : B) * (φB f + φB g) := by ring
        _ = 1 := hu.unit.inv_mul
    have hfB : IsExtendedMat (mapMatPoly (algebraMap B (Localization.Away (φB f))) EB) := by
      let ψ : Localization.Away f →+* Localization.Away (φB f) :=
        liftAway f ((algebraMap B (Localization.Away (φB f))).comp φB)
          (IsLocalization.Away.algebraMap_isUnit (φB f))
      have hcomp : ψ.comp (algebraMap A (Localization.Away f)) =
          (algebraMap B (Localization.Away (φB f))).comp φB :=
        RingHom.ext fun a => liftAway_algebraMap f _ (IsLocalization.Away.algebraMap_isUnit (φB f)) a
      have hmap := isExtendedMat_map ψ hf
      rw [← mapMatPoly_comp, hcomp, mapMatPoly_comp] at hmap
      exact hmap
    have hgB : IsExtendedMat (mapMatPoly (algebraMap B (Localization.Away (φB g))) EB) := by
      let ψ : Localization.Away g →+* Localization.Away (φB g) :=
        liftAway g ((algebraMap B (Localization.Away (φB g))).comp φB)
          (IsLocalization.Away.algebraMap_isUnit (φB g))
      have hcomp : ψ.comp (algebraMap A (Localization.Away g)) =
          (algebraMap B (Localization.Away (φB g))).comp φB :=
        RingHom.ext fun a => liftAway_algebraMap g _ (IsLocalization.Away.algebraMap_isUnit (φB g)) a
      have hmap := isExtendedMat_map ψ hg
      rw [← mapMatPoly_comp, hcomp, mapMatPoly_comp] at hmap
      exact hmap
    exact isExtendedMat_of_isCoprime EB hEB hcopB hfB hgB
  let I : Ideal A :=
    { carrier := S
      zero_mem' := h0
      add_mem' := hadd
      smul_mem' := fun r _ hf => hsmul r _ hf }
  have hI_top : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm_max, hIm⟩ := Ideal.exists_le_maximal I hne
    have hm_prime : m.IsPrime := hm_max.isPrime
    obtain ⟨f, hf_not, hf_ext⟩ := spread_out_atPrime E ⟨m, hm_prime⟩ (hloc ⟨m, hm_prime⟩)
    exact hf_not (hIm hf_ext)
  have h1 : (1 : A) ∈ S := by
    have : (1 : A) ∈ I := by rw [hI_top]; trivial
    exact this
  let toA : Localization.Away (1 : A) →+* A := liftAway (1 : A) (RingHom.id A) isUnit_one
  have hcomp : toA.comp (algebraMap A (Localization.Away (1 : A))) = RingHom.id A :=
    RingHom.ext fun a => liftAway_algebraMap (1 : A) (RingHom.id A) isUnit_one a
  have hmap := isExtendedMat_map toA h1
  rw [← mapMatPoly_comp, hcomp] at hmap
  have hEq : mapMatPoly (RingHom.id A) E = E := by
    ext i j; simp [mapMatPoly, mapMat]
  rwa [hEq] at hmap

/-! ### Section 5: Module ↔ Idempotent Matrix bridge -/

private lemma exists_idempotent_matrix {R : Type} [CommRing R]
    (P : Type) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] :
    ∃ (m : ℕ) (E : Matrix (Fin m) (Fin m) R),
      E * E = E ∧ Nonempty (P ≃ₗ[R] LinearMap.range E.mulVecLin) := by
  obtain ⟨m, gen, hgen⟩ := Module.Finite.exists_fin (R := R) (M := P)
  let s : (Fin m → R) →ₗ[R] P := Fintype.linearCombination R gen
  have hs : Function.Surjective s := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact hgen
  obtain ⟨i, hi⟩ := Module.projective_lifting_property s LinearMap.id hs
  have hsi : ∀ p : P, s (i p) = p := fun p => LinearMap.congr_fun hi p
  let E : Matrix (Fin m) (Fin m) R := LinearMap.toMatrix' (i.comp s)
  have hEtoLin : Matrix.toLin' E = i.comp s := Matrix.toLin'_toMatrix' (i.comp s)
  have hElin : E.mulVecLin = i.comp s := hEtoLin
  have hE_idem : E * E = E := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, hEtoLin]
    apply LinearMap.ext
    intro v
    simp [LinearMap.comp_apply, hsi (s v)]
  have hto_mem : ∀ p : P, i p ∈ LinearMap.range E.mulVecLin := fun p => by
    refine ⟨i p, ?_⟩
    rw [hElin]
    simp [LinearMap.comp_apply, hsi p]
  let eP : P ≃ₗ[R] LinearMap.range E.mulVecLin :=
    { toFun := fun p => ⟨i p, hto_mem p⟩
      map_add' := fun p q => by apply Subtype.ext; simp
      map_smul' := fun r p => by apply Subtype.ext; simp
      invFun := fun v => s v.1
      left_inv := hsi
      right_inv := fun ⟨v, w, hw⟩ => by
        apply Subtype.ext
        change i (s v) = v
        rw [← hw, hElin]
        simp [LinearMap.comp_apply, hsi (s w)] }
  exact ⟨m, E, hE_idem, ⟨eP⟩⟩

private noncomputable def baseChangeRangeIdempotent {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] {m : ℕ} (E : Matrix (Fin m) (Fin m) R) (hE : E * E = E) :
    (S ⊗[R] LinearMap.range E.mulVecLin) ≃ₗ[S]
      LinearMap.range (E.map (algebraMap R S)).mulVecLin := by
  let ES := E.map (algebraMap R S)
  have hES : ES * ES = ES := by
    change mapMat (algebraMap R S) E * mapMat (algebraMap R S) E = mapMat (algebraMap R S) E
    rw [← mapMat_mul, hE]
  have hmem_E : ∀ v : Fin m → R, v ∈ LinearMap.range E.mulVecLin → E.mulVec v = v := by
    rintro v ⟨w, rfl⟩
    change E.mulVec (E.mulVec w) = E.mulVec w
    rw [Matrix.mulVec_mulVec, hE]
  have hmem_ES : ∀ w : Fin m → S, w ∈ LinearMap.range ES.mulVecLin → ES.mulVec w = w := by
    rintro w ⟨u, rfl⟩
    change ES.mulVec (ES.mulVec u) = ES.mulVec u
    rw [Matrix.mulVec_mulVec, hES]
  have hmap_mulVec : ∀ v : Fin m → R,
      ES.mulVec (fun j => algebraMap R S (v j)) = fun j => algebraMap R S (E.mulVec v j) := by
    intro v
    ext i
    simp [ES, Matrix.mulVec, dotProduct, map_sum, map_mul]
  let bilin : S →ₗ[S] LinearMap.range E.mulVecLin →ₗ[R] LinearMap.range ES.mulVecLin :=
    { toFun := fun s =>
        { toFun := fun v =>
            ⟨s • fun j => algebraMap R S (v.1 j), by
              refine ⟨s • fun j => algebraMap R S (v.1 j), ?_⟩
              change ES.mulVec (s • fun j => algebraMap R S (v.1 j)) = _
              rw [Matrix.mulVec_smul, hmap_mulVec, hmem_E v.1 v.2]⟩
          map_add' := fun v1 v2 => by apply Subtype.ext; ext i; simp [mul_add]
          map_smul' := fun r v => by
            apply Subtype.ext
            ext i
            simp [Algebra.smul_def]
            ring }
      map_add' := fun s1 s2 => by
        apply LinearMap.ext; intro v; apply Subtype.ext; ext i; simp [add_mul]
      map_smul' := fun s1 s2 => by
        apply LinearMap.ext; intro v; apply Subtype.ext; ext i; simp [mul_assoc] }
  let fwd : (S ⊗[R] LinearMap.range E.mulVecLin) →ₗ[S] LinearMap.range ES.mulVecLin :=
    AlgebraTensorModule.lift bilin
  have hfwd_tmul : ∀ (s : S) (v : LinearMap.range E.mulVecLin),
      (fwd (s ⊗ₜ[R] v)).1 = s • fun j => algebraMap R S (v.1 j) := fun _ _ => rfl
  let colVec (j : Fin m) : LinearMap.range E.mulVecLin :=
    ⟨E.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
  let bwd : LinearMap.range ES.mulVecLin →ₗ[S] (S ⊗[R] LinearMap.range E.mulVecLin) :=
    { toFun := fun w => ∑ j : Fin m, w.1 j ⊗ₜ[R] colVec j
      map_add' := fun w1 w2 => by
        simp only [Submodule.coe_add, Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun s w => by
        simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          Finset.smul_sum, TensorProduct.smul_tmul'] }
  have hbwd_apply : ∀ w : LinearMap.range ES.mulVecLin,
      bwd w = ∑ j : Fin m, w.1 j ⊗ₜ[R] colVec j := fun _ => rfl
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext
    intro w
    apply Subtype.ext
    ext i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hbwd_apply, map_sum,
      AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, hfwd_tmul, Pi.smul_apply, smul_eq_mul]
    have hw : (ES.mulVec w.1) i = w.1 i := congrFun (hmem_ES w.1 w.2) i
    rw [← hw]
    simp only [ES, Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change w.1 j * algebraMap R S (E.mulVec (Pi.single j 1) i) = algebraMap R S (E i j) * w.1 j
    simp [Matrix.mulVec_single, mul_comm]
  · apply AlgebraTensorModule.ext
    intro s v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hbwd_apply, hfwd_tmul,
      Pi.smul_apply, smul_eq_mul]
    have hstep : ∀ j : Fin m,
        (s * algebraMap R S (v.1 j)) ⊗ₜ[R] colVec j = s ⊗ₜ[R] (v.1 j • colVec j) := by
      intro j
      rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
    simp_rw [hstep, ← TensorProduct.tmul_sum]
    congr 1
    apply Subtype.ext
    ext i
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    have hv : (E.mulVec v.1) i = v.1 i := congrFun (hmem_E v.1 v.2) i
    rw [← hv]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    change v.1 j * E.mulVec (Pi.single j 1) i = E i j * v.1 j
    simp [Matrix.mulVec_single, mul_comm]

private lemma isExtendedMat_of_free_range {S : Type} [CommRing S] {m : ℕ}
    (E : Matrix (Fin m) (Fin m) (Polynomial S)) (hE : E * E = E)
    (hfree : Module.Free (Polynomial S) (LinearMap.range E.mulVecLin)) :
    IsExtendedMat E := by
  by_cases hnt : Nontrivial S
  · have : Nontrivial (Polynomial S) := inferInstance
    let Q := LinearMap.range E.mulVecLin
    have hfinQ : Module.Finite (Polynomial S) Q :=
      Module.Finite.of_surjective E.mulVecLin.rangeRestrict fun ⟨_, w, hw⟩ => ⟨w, Subtype.ext hw⟩
    let I := Module.Free.ChooseBasisIndex (Polynomial S) Q
    let b := Module.Free.chooseBasis (Polynomial S) Q
    have : Fintype I := Module.Free.ChooseBasisIndex.fintype (Polynomial S) Q
    let d := Fintype.card I
    let eI : I ≃ Fin d := Fintype.equivFin I
    let bFin : Module.Basis (Fin d) (Polynomial S) Q := b.reindex eI
    let eQ : (Fin d → Polynomial S) ≃ₗ[Polynomial S] Q :=
      (Finsupp.linearEquivFunOnFinite (Polynomial S) (Polynomial S) (Fin d)).symm.trans
        bFin.repr.symm
    let incl : Q →ₗ[Polynomial S] (Fin m → Polynomial S) := Submodule.subtype _
    let proj : (Fin m → Polynomial S) →ₗ[Polynomial S] Q := E.mulVecLin.rangeRestrict
    have hincl_proj : incl.comp proj = E.mulVecLin := rfl
    have hproj_incl : proj.comp incl = LinearMap.id := by
      apply LinearMap.ext
      rintro ⟨v, w, hw⟩
      apply Subtype.ext
      change E.mulVec v = v
      rw [← hw]
      change E.mulVec (E.mulVec w) = E.mulVec w
      rw [Matrix.mulVec_mulVec, hE]
    let A1 : Matrix (Fin m) (Fin d) (Polynomial S) := LinearMap.toMatrix' (incl.comp eQ.toLinearMap)
    let B1 : Matrix (Fin d) (Fin m) (Polynomial S) := LinearMap.toMatrix' (eQ.symm.toLinearMap.comp proj)
    have hAB : A1 * B1 = E := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact LinearMap.congr_fun hincl_proj v
    have hBA : B1 * A1 = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_one]
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
      have hpi : proj (incl (eQ v)) = eQ v := LinearMap.congr_fun hproj_incl (eQ v)
      rw [hpi, eQ.symm_apply_apply]
    let ev0 : Polynomial S →+* Polynomial S := Polynomial.C.comp (Polynomial.evalRingHom 0)
    let A0 : Matrix (Fin m) (Fin d) (Polynomial S) := A1.map ev0
    let B0 : Matrix (Fin d) (Fin m) (Polynomial S) := B1.map ev0
    have hAB0 : A0 * B0 = evalZeroMat E := by
      have hmul : A0 * B0 = (A1 * B1).map ev0 := by
        apply Matrix.ext; intro i j; simp [A0, B0, Matrix.mul_apply, map_sum, map_mul]
      rw [hmul, hAB]; rfl
    have hBA0 : B0 * A0 = 1 := by
      have hmul : B0 * A0 = (B1 * A1).map ev0 := by
        apply Matrix.ext; intro i j; simp [A0, B0, Matrix.mul_apply, map_sum, map_mul]
      rw [hmul, hBA]
      apply Matrix.ext; intro i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    refine ⟨A1 * B0, A0 * B1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc E * (A1 * B0) = (A1 * B1) * (A1 * B0) := by rw [hAB]
        _ = A1 * (B1 * A1) * B0 := by simp [Matrix.mul_assoc]
        _ = A1 * B0 := by rw [hBA, Matrix.mul_one]
    · calc (A1 * B0) * evalZeroMat E = (A1 * B0) * (A0 * B0) := by rw [hAB0]
        _ = A1 * (B0 * A0) * B0 := by simp [Matrix.mul_assoc]
        _ = A1 * B0 := by rw [hBA0, Matrix.mul_one]
    · calc evalZeroMat E * (A0 * B1) = (A0 * B0) * (A0 * B1) := by rw [hAB0]
        _ = A0 * (B0 * A0) * B1 := by simp [Matrix.mul_assoc]
        _ = A0 * B1 := by rw [hBA0, Matrix.mul_one]
    · calc (A0 * B1) * E = (A0 * B1) * (A1 * B1) := by rw [hAB]
        _ = A0 * (B1 * A1) * B1 := by simp [Matrix.mul_assoc]
        _ = A0 * B1 := by rw [hBA, Matrix.mul_one]
    · calc (A1 * B0) * (A0 * B1) = A1 * (B0 * A0) * B1 := by simp [Matrix.mul_assoc]
        _ = A1 * B1 := by rw [hBA0, Matrix.mul_one]
        _ = E := hAB
    · calc (A0 * B1) * (A1 * B0) = A0 * (B1 * A1) * B0 := by simp [Matrix.mul_assoc]
        _ = A0 * B0 := by rw [hBA, Matrix.mul_one]
        _ = evalZeroMat E := hAB0
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton S := hnt
    refine ⟨0, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Subsingleton.elim _ _

private lemma polynomial_patching {A : Type} [CommRing A]
    (P : Type) [AddCommGroup P] [Module (Polynomial A) P]
    [Module.Finite (Polynomial A) P] [Module.Projective (Polynomial A) P]
    (hloc : ∀ p : PrimeSpectrum A,
      let T := Polynomial (Localization.AtPrime p.asIdeal)
      let _ : Algebra (Polynomial A) T :=
        (Polynomial.mapRingHom (algebraMap A (Localization.AtPrime p.asIdeal))).toAlgebra
      Module.Free T (T ⊗[Polynomial A] P)) :
    let _ : Algebra (Polynomial A) A := (Polynomial.evalRingHom (0 : A)).toAlgebra
    Nonempty (P ≃ₗ[Polynomial A] (Polynomial A ⊗[A] (A ⊗[Polynomial A] P))) := by
  obtain ⟨m, E, hE, ⟨eP⟩⟩ := exists_idempotent_matrix (R := Polynomial A) P
  have hloc_mat : ∀ p : PrimeSpectrum A,
      IsExtendedMat (mapMatPoly (algebraMap A (Localization.AtPrime p.asIdeal)) E) := by
    intro p
    let Ap := Localization.AtPrime p.asIdeal
    let T := Polynomial Ap
    let : Algebra (Polynomial A) T := (Polynomial.mapRingHom (algebraMap A Ap)).toAlgebra
    have hfreeP : Module.Free T (T ⊗[Polynomial A] P) := hloc p
    let e1 : (T ⊗[Polynomial A] P) ≃ₗ[T] (T ⊗[Polynomial A] LinearMap.range E.mulVecLin) :=
      LinearEquiv.baseChange (Polynomial A) T P _ eP
    let e2 : (T ⊗[Polynomial A] LinearMap.range E.mulVecLin) ≃ₗ[T]
        LinearMap.range (mapMatPoly (algebraMap A Ap) E).mulVecLin :=
      baseChangeRangeIdempotent E hE
    have hfreeQ : Module.Free T (LinearMap.range (mapMatPoly (algebraMap A Ap) E).mulVecLin) :=
      Module.Free.of_equiv (e1.trans e2)
    have hET : mapMatPoly (algebraMap A Ap) E * mapMatPoly (algebraMap A Ap) E =
        mapMatPoly (algebraMap A Ap) E := by rw [mapMatPoly, ← mapMat_mul, hE]
    exact isExtendedMat_of_free_range _ hET hfreeQ
  obtain ⟨U, V, hU1, hU2, hV1, hV2, hUV, hVU⟩ := quillen_patching_mat E hE hloc_mat
  let E0A : Matrix (Fin m) (Fin m) A := mapMat (Polynomial.evalRingHom 0) E
  have hE0A : E0A * E0A = E0A := by rw [← mapMat_mul, hE]
  let M : Type := LinearMap.range E0A.mulVecLin
  let eBC : (Polynomial A ⊗[A] M) ≃ₗ[Polynomial A] LinearMap.range (evalZeroMat E).mulVecLin :=
    baseChangeRangeIdempotent E0A hE0A
  let eUV : LinearMap.range (evalZeroMat E).mulVecLin ≃ₗ[Polynomial A]
      LinearMap.range E.mulVecLin :=
    { toFun := fun v => ⟨U.mulVec v.1, ⟨U.mulVec v.1, by
        change E.mulVec (U.mulVec v.1) = U.mulVec v.1
        rw [Matrix.mulVec_mulVec, hU1]⟩⟩
      map_add' := fun v1 v2 => by apply Subtype.ext; exact Matrix.mulVec_add U v1.1 v2.1
      map_smul' := fun r v => by apply Subtype.ext; simp [Matrix.mulVec_smul]
      invFun := fun w => ⟨V.mulVec w.1, ⟨V.mulVec w.1, by
        change (evalZeroMat E).mulVec (V.mulVec w.1) = V.mulVec w.1
        rw [Matrix.mulVec_mulVec, hV1]⟩⟩
      left_inv := fun ⟨v, u, hu⟩ => by
        apply Subtype.ext
        change V.mulVec (U.mulVec v) = v
        rw [Matrix.mulVec_mulVec, hVU, ← hu]
        change (evalZeroMat E).mulVec ((evalZeroMat E).mulVec u) = (evalZeroMat E).mulVec u
        have hE0_idem : evalZeroMat E * evalZeroMat E = evalZeroMat E := by
          rw [← evalZeroMat_mul, hE]
        rw [Matrix.mulVec_mulVec, hE0_idem]
      right_inv := fun ⟨w, u, hu⟩ => by
        apply Subtype.ext
        change U.mulVec (V.mulVec w) = w
        rw [Matrix.mulVec_mulVec, hUV, ← hu]
        change E.mulVec (E.mulVec u) = E.mulVec u
        rw [Matrix.mulVec_mulVec, hE] }
  let ePM : P ≃ₗ[Polynomial A] (Polynomial A ⊗[A] M) := eP.trans (eUV.symm.trans eBC.symm)
  let : Algebra (Polynomial A) A := (Polynomial.evalRingHom (0 : A)).toAlgebra
  have : IsScalarTower A (Polynomial A) A :=
    IsScalarTower.of_algebraMap_eq fun a => (Polynomial.eval_C (a := a) (x := 0)).symm
  let eM_spec : (A ⊗[Polynomial A] P) ≃ₗ[A] M :=
    (LinearEquiv.baseChange (Polynomial A) A P _ ePM).trans
      ((AlgebraTensorModule.cancelBaseChange A (Polynomial A) A A M).trans
        (TensorProduct.lid A M))
  exact ⟨ePM.trans (LinearEquiv.baseChange A (Polynomial A) M _ eM_spec.symm)⟩

/-! ### Section 6: Induction on `n` for `MvPolynomial (Fin n) A` -/

private lemma free_baseChange_via_hom {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (P : Type) [AddCommGroup P] [Module R P]
    (hfree : Module.Free S (S ⊗[R] P)) :
    Module.Free T (T ⊗[R] P) := by
  let e : (T ⊗[S] (S ⊗[R] P)) ≃ₗ[T] (T ⊗[R] P) :=
    AlgebraTensorModule.cancelBaseChange R S T T P
  exact Module.Free.of_equiv e

private lemma free_baseChange_triangle {R S1 S2 T : Type}
    [CommRing R] [CommRing S1] [CommRing S2] [CommRing T]
    [Algebra R S1] [Algebra R S2] [Algebra S1 T] [Algebra S2 T]
    (hcomm : (algebraMap S1 T).comp (algebraMap R S1) = (algebraMap S2 T).comp (algebraMap R S2))
    (P : Type) [AddCommGroup P] [Module R P]
    (hfree : Module.Free S1 (S1 ⊗[R] P)) :
    Module.Free T (T ⊗[S2] (S2 ⊗[R] P)) := by
  let _ : Algebra R T := ((algebraMap S2 T).comp (algebraMap R S2)).toAlgebra
  have : IsScalarTower R S2 T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R S1 T :=
    IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun hcomm r).symm
  have hfreeT : Module.Free T (T ⊗[R] P) := free_baseChange_via_hom (S := S1) P hfree
  let e : (T ⊗[S2] (S2 ⊗[R] P)) ≃ₗ[T] (T ⊗[R] P) :=
    AlgebraTensorModule.cancelBaseChange R S2 T T P
  exact Module.Free.of_equiv e.symm

private lemma baseChange_equiv_of_ringEquiv {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra B A]
    (hAB : ∀ b : B, algebraMap A B (algebraMap B A b) = b)
    (P : Type) [AddCommGroup P] [Module B P] :
    Nonempty (P ≃ₗ[B] (B ⊗[A] (A ⊗[B] P))) := by
  have : IsScalarTower B A B := IsScalarTower.of_algebraMap_eq fun b => (hAB b).symm
  let e1 : (B ⊗[A] (A ⊗[B] P)) ≃ₗ[B] (B ⊗[B] P) :=
    AlgebraTensorModule.cancelBaseChange B A B B P
  let e2 : (B ⊗[B] P) ≃ₗ[B] P := TensorProduct.lid B P
  exact ⟨(e1.trans e2).symm⟩

private lemma mvPolynomial_patching :
    ∀ (n : ℕ) (A : Type) [CommRing A]
      (P : Type) [AddCommGroup P] [Module (MvPolynomial (Fin n) A) P]
      [Module.Finite (MvPolynomial (Fin n) A) P]
      [Module.Projective (MvPolynomial (Fin n) A) P],
      (∀ p : PrimeSpectrum A,
        let T := MvPolynomial (Fin n) (Localization.AtPrime p.asIdeal)
        let _ : Algebra (MvPolynomial (Fin n) A) T :=
          (MvPolynomial.map (algebraMap A (Localization.AtPrime p.asIdeal))).toAlgebra
        Module.Free T (T ⊗[MvPolynomial (Fin n) A] P)) →
      let _ : Algebra (MvPolynomial (Fin n) A) A :=
        (MvPolynomial.constantCoeff : MvPolynomial (Fin n) A →+* A).toAlgebra
      Nonempty (P ≃ₗ[MvPolynomial (Fin n) A]
        (MvPolynomial (Fin n) A ⊗[A] (A ⊗[MvPolynomial (Fin n) A] P)))
  | 0, A, _, P, _, _, _, _, _ => by
    let B := MvPolynomial (Fin 0) A
    let : Algebra B A := (MvPolynomial.constantCoeff : B →+* A).toAlgebra
    let e0 : B ≃ₐ[A] A := MvPolynomial.isEmptyAlgEquiv A (Fin 0)
    have he0_eq : (e0 : B →+* A) = MvPolynomial.constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change e0 (algebraMap A B a) = MvPolynomial.constantCoeff (MvPolynomial.C a)
        rw [e0.commutes]; simp
      · intro i; exact Fin.elim0 i
    have hAB : ∀ b : B, algebraMap A B (algebraMap B A b) = b := fun b => by
      have h1 : e0.symm (e0 b) = b := e0.symm_apply_apply b
      have h2 : e0 b = MvPolynomial.constantCoeff b := RingHom.congr_fun he0_eq b
      have h3 : e0.symm (MvPolynomial.constantCoeff b) =
          algebraMap A B (MvPolynomial.constantCoeff b) :=
        e0.symm.commutes (MvPolynomial.constantCoeff b)
      rw [h2, h3] at h1
      exact h1
    exact baseChange_equiv_of_ringEquiv hAB P
  | n + 1, A, _, P, _, _, _, _, hloc => by
    let B := MvPolynomial (Fin (n + 1)) A
    let A' := MvPolynomial (Fin n) A
    let e : B ≃ₐ[A] Polynomial A' := MvPolynomial.finSuccEquiv A n
    let : Algebra B (Polynomial A') := e.toRingHom.toAlgebra
    let P1 : Type := Polynomial A' ⊗[B] P
    have : Module.Finite (Polynomial A') P1 := inferInstance
    have : Module.Projective (Polynomial A') P1 := inferInstance
    -- Step 1: Verify local freeness of P1 over Polynomial (Localization.AtPrime q.asIdeal) for q : PrimeSpectrum A'
    have hloc1 : ∀ q : PrimeSpectrum A',
        let Tq := Polynomial (Localization.AtPrime q.asIdeal)
        let _ : Algebra (Polynomial A') Tq :=
          (Polynomial.mapRingHom (algebraMap A' (Localization.AtPrime q.asIdeal))).toAlgebra
        Module.Free Tq (Tq ⊗[Polynomial A'] P1) := by
      intro q
      let p : PrimeSpectrum A := PrimeSpectrum.comap (MvPolynomial.C : A →+* A') q
      let Ap := Localization.AtPrime p.asIdeal
      let Aq := Localization.AtPrime q.asIdeal
      let Tp := MvPolynomial (Fin (n + 1)) Ap
      let Tq := Polynomial Aq
      let : Algebra B Tp := (MvPolynomial.map (algebraMap A Ap)).toAlgebra
      let : Algebra (Polynomial A') Tq := (Polynomial.mapRingHom (algebraMap A' Aq)).toAlgebra
      let mapApAq : Ap →+* Aq :=
        IsLocalization.map (M := p.asIdeal.primeCompl) (T := q.asIdeal.primeCompl) Aq
          (MvPolynomial.C : A →+* A') (fun _ ha => ha)
      let ψ : Tp →+* Tq :=
        MvPolynomial.eval₂Hom (Polynomial.C.comp mapApAq)
          (Fin.cases Polynomial.X fun i => Polynomial.C (algebraMap A' Aq (MvPolynomial.X i)))
      let : Algebra Tp Tq := ψ.toAlgebra
      have hcompat : ψ.comp (MvPolynomial.map (algebraMap A Ap)) =
          (Polynomial.mapRingHom (algebraMap A' Aq)).comp e.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a
          change ψ (MvPolynomial.map (algebraMap A Ap) (MvPolynomial.C a)) =
            Polynomial.map (algebraMap A' Aq) (e (MvPolynomial.C a))
          rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
          have heC : e (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := e.commutes a
          rw [heC, Polynomial.map_C]
          change Polynomial.C (mapApAq (algebraMap A Ap a)) =
            Polynomial.C (algebraMap A' Aq (MvPolynomial.C a))
          congr 1
          exact IsLocalization.map_eq _ a
        · intro i
          refine Fin.cases ?_ ?_ i
          · change ψ (MvPolynomial.map (algebraMap A Ap) (MvPolynomial.X 0)) =
              Polynomial.map (algebraMap A' Aq) (e (MvPolynomial.X 0))
            rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', Fin.cases_zero,
              MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
          · intro j
            change ψ (MvPolynomial.map (algebraMap A Ap) (MvPolynomial.X j.succ)) =
              Polynomial.map (algebraMap A' Aq) (e (MvPolynomial.X j.succ))
            rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', Fin.cases_succ,
              MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
      exact free_baseChange_triangle (R := B) (S1 := Tp) (S2 := Polynomial A') (T := Tq)
        hcompat P (hloc p)
    -- Step 2: Apply 1-variable Quillen patching over A'
    let : Algebra (Polynomial A') A' := (Polynomial.evalRingHom (0 : A')).toAlgebra
    obtain ⟨eP1⟩ := polynomial_patching P1 hloc1
    let Q : Type := A' ⊗[Polynomial A'] P1
    have : Module.Finite A' Q := inferInstance
    have : Module.Projective A' Q := inferInstance
    -- Step 3: Verify local freeness of Q over MvPolynomial (Fin n) (Localization.AtPrime p.asIdeal)
    have hlocQ : ∀ p : PrimeSpectrum A,
        let Tp' := MvPolynomial (Fin n) (Localization.AtPrime p.asIdeal)
        let _ : Algebra A' Tp' :=
          (MvPolynomial.map (algebraMap A (Localization.AtPrime p.asIdeal))).toAlgebra
        Module.Free Tp' (Tp' ⊗[A'] Q) := by
      intro p
      let Ap := Localization.AtPrime p.asIdeal
      let Tp := MvPolynomial (Fin (n + 1)) Ap
      let Tp' := MvPolynomial (Fin n) Ap
      let : Algebra B Tp := (MvPolynomial.map (algebraMap A Ap)).toAlgebra
      let : Algebra A' Tp' := (MvPolynomial.map (algebraMap A Ap)).toAlgebra
      let : Algebra B A' := ((Polynomial.evalRingHom (0 : A')).comp e.toRingHom).toAlgebra
      have : IsScalarTower B (Polynomial A') A' :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      let : Algebra B Tp' := ((MvPolynomial.map (algebraMap A Ap)).comp (algebraMap B A')).toAlgebra
      have : IsScalarTower B A' Tp' := IsScalarTower.of_algebraMap_eq fun _ => rfl
      let ev0_Tp : Tp →+* Tp' :=
        MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 0 MvPolynomial.X)
      let : Algebra Tp Tp' := ev0_Tp.toAlgebra
      have hcompat : ev0_Tp.comp (MvPolynomial.map (algebraMap A Ap)) = algebraMap B Tp' := by
        apply MvPolynomial.ringHom_ext
        · intro a
          change ev0_Tp (MvPolynomial.map (algebraMap A Ap) (MvPolynomial.C a)) =
            MvPolynomial.map (algebraMap A Ap) (Polynomial.eval 0 (e (MvPolynomial.C a)))
          rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
          have heC : e (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := e.commutes a
          rw [heC, Polynomial.eval_C, MvPolynomial.map_C]
        · intro i
          refine Fin.cases ?_ ?_ i
          · change ev0_Tp (MvPolynomial.map (algebraMap A Ap) (MvPolynomial.X 0)) =
              MvPolynomial.map (algebraMap A Ap) (Polynomial.eval 0 (e (MvPolynomial.X 0)))
            rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', Fin.cases_zero,
              MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval_X, map_zero]
          · intro j
            change ev0_Tp (MvPolynomial.map (algebraMap A Ap) (MvPolynomial.X j.succ)) =
              MvPolynomial.map (algebraMap A Ap) (Polynomial.eval 0 (e (MvPolynomial.X j.succ)))
            rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', Fin.cases_succ,
              MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval_C, MvPolynomial.map_X]
      have : IsScalarTower B Tp Tp' :=
        IsScalarTower.of_algebraMap_eq fun b => (RingHom.congr_fun hcompat b).symm
      have hfree_Tp : Module.Free Tp (Tp ⊗[B] P) := hloc p
      have hfree_Tp'P : Module.Free Tp' (Tp' ⊗[B] P) := free_baseChange_via_hom (S := Tp) P hfree_Tp
      let eQB : Q ≃ₗ[A'] (A' ⊗[B] P) := AlgebraTensorModule.cancelBaseChange B (Polynomial A') A' A' P
      let eChain : (Tp' ⊗[A'] Q) ≃ₗ[Tp'] (Tp' ⊗[B] P) :=
        (LinearEquiv.baseChange A' Tp' Q _ eQB).trans
          (AlgebraTensorModule.cancelBaseChange B A' Tp' Tp' P)
      exact Module.Free.of_equiv eChain.symm
    -- Step 4: Apply IH to Q over A' = MvPolynomial (Fin n) A
    let : Algebra A' A := (MvPolynomial.constantCoeff : A' →+* A).toAlgebra
    obtain ⟨eQ⟩ := mvPolynomial_patching n A Q hlocQ
    -- Step 5: Assemble P ≃ₗ[B] B ⊗[A] (A ⊗[B] P)
    let M : Type := A ⊗[A'] Q
    -- P ≃ₗ[B] P1 (via e), P1 ≃ₗ[Polynomial A'] Polynomial A' ⊗[A'] Q ≃ₗ[Polynomial A'] Polynomial A' ⊗[A'] (A' ⊗[A] M) ≃ₗ[Polynomial A'] Polynomial A' ⊗[A] M
    have : IsScalarTower A A' (Polynomial A') :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    let eP1_M : P1 ≃ₗ[Polynomial A'] (Polynomial A' ⊗[A] M) :=
      eP1.trans ((LinearEquiv.baseChange A' (Polynomial A') Q _ eQ).trans
        (AlgebraTensorModule.cancelBaseChange A A' (Polynomial A') (Polynomial A') M))
    -- Pull back P1 ≃ₗ[Polynomial A'] Polynomial A' ⊗[A] M along e : B ≃ₐ[A] Polynomial A'
    let invPP1 : P1 →ₗ[B] P :=
      AlgebraTensorModule.lift
        { toFun := fun q => (e.symm q) • LinearMap.id
          map_add' := fun q1 q2 => by apply LinearMap.ext; intro p; simp [add_smul]
          map_smul' := fun b q => by
            apply LinearMap.ext; intro p
            change e.symm (e b * q) • p = b • (e.symm q • p)
            rw [map_mul, e.symm_apply_apply, mul_smul] }
    let ePP1 : P ≃ₗ[B] P1 :=
      { toFun := fun p => 1 ⊗ₜ[B] p
        map_add' := fun p q => by simp [TensorProduct.tmul_add]
        map_smul' := fun b p => by
          simp only [RingHom.id_apply]
          rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
        invFun := invPP1
        left_inv := fun p => by
          change (e.symm 1) • p = p
          rw [map_one, one_smul]
        right_inv := fun x => by
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul q p =>
            change (1 : Polynomial A') ⊗ₜ[B] (e.symm q • p) = q ⊗ₜ[B] p
            rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
            change e (e.symm q) ⊗ₜ[B] p = q ⊗ₜ[B] p
            rw [e.apply_symm_apply]
          | add x y hx hy =>
            simp only [map_add, TensorProduct.tmul_add]
            dsimp only at hx hy
            rw [hx, hy] }
    let eBM : (Polynomial A' ⊗[A] M) ≃ₗ[B] (B ⊗[A] M) :=
      { toFun := TensorProduct.lift
          { toFun := fun q =>
              ({ toFun := fun m => e.symm q ⊗ₜ[A] m
                 map_add' := fun m1 m2 => by simp [TensorProduct.tmul_add]
                 map_smul' := fun a m => TensorProduct.tmul_smul (R := A) a (e.symm q) m } :
                M →ₗ[A] (B ⊗[A] M))
            map_add' := fun q1 q2 => by
              apply LinearMap.ext; intro m; simp [TensorProduct.add_tmul]
            map_smul' := fun a q => by
              apply LinearMap.ext; intro m
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                RingHom.id_apply, map_smul, TensorProduct.smul_tmul'] }
        map_add' := fun x y => map_add _ x y
        map_smul' := fun b x => by
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul q m =>
            change (e.symm (e b * q)) ⊗ₜ[A] m = b • (e.symm q ⊗ₜ[A] m)
            rw [map_mul, e.symm_apply_apply, TensorProduct.smul_tmul', smul_eq_mul]
          | add x y hx hy => simp [smul_add, map_add, hx, hy]
        invFun := TensorProduct.lift
          { toFun := fun b =>
              ({ toFun := fun m => e b ⊗ₜ[A] m
                 map_add' := fun m1 m2 => by simp [TensorProduct.tmul_add]
                 map_smul' := fun a m => TensorProduct.tmul_smul (R := A) a (e b) m } :
                M →ₗ[A] (Polynomial A' ⊗[A] M))
            map_add' := fun b1 b2 => by
              apply LinearMap.ext; intro m; simp [TensorProduct.add_tmul]
            map_smul' := fun a b => by
              apply LinearMap.ext; intro m
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                RingHom.id_apply, map_smul, TensorProduct.smul_tmul'] }
        left_inv := fun x => by
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul q m => simp [e.apply_symm_apply]
          | add x y hx hy => simp [map_add, hx, hy]
        right_inv := fun x => by
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul b m => simp [e.symm_apply_apply]
          | add x y hx hy => simp [map_add, hx, hy] }
    let ePM : P ≃ₗ[B] (B ⊗[A] M) := ePP1.trans ((eP1_M.restrictScalars B).trans eBM)
    let : Algebra B A := (MvPolynomial.constantCoeff : B →+* A).toAlgebra
    have : IsScalarTower A B A := IsScalarTower.of_algebraMap_eq fun a => by
      change a = MvPolynomial.constantCoeff (MvPolynomial.C a)
      simp
    let eM_spec : (A ⊗[B] P) ≃ₗ[A] M :=
      (LinearEquiv.baseChange B A P _ ePM).trans
        ((AlgebraTensorModule.cancelBaseChange A B A A M).trans (TensorProduct.lid A M))
    exact ⟨ePM.trans (LinearEquiv.baseChange A B M _ eM_spec.symm)⟩

private lemma quillen_patching_H2 : OMA.R_wp_bass_quillen_conjecture_R2_H1_R1.H2 := by
  intro A _ _ n r _ P _ _ hbundle hloc
  have : Module.Finite (MvPolynomial (Fin n) A) P := hbundle.1
  have : Module.Projective (MvPolynomial (Fin n) A) P := hbundle.2.1
  let B := MvPolynomial (Fin n) A
  let : Algebra B A := (MvPolynomial.constantCoeff : B →+* A).toAlgebra
  let M : Type := A ⊗[B] P
  have hM_bundle : IsVectorBundle A M r := changeBundle hbundle
  obtain ⟨e⟩ := mvPolynomial_patching n A P hloc
  exact ⟨M, inferInstance, inferInstance, hM_bundle, ⟨e⟩⟩

end OMA.P_wp_bass_quillen_conjecture_R2_H1_R1_H2

theorem OMA.solution : OMA.R_wp_bass_quillen_conjecture_R2_H1_R1.H2 :=
  OMA.P_wp_bass_quillen_conjecture_R2_H1_R1_H2.quillen_patching_H2
