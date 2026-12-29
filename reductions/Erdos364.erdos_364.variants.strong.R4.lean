import FormalConjectures.ErdosProblems.«364»
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Reduction R4 of `Erdos364.erdos_364.variants.strong`: isolate the uniform effective
Granville radical inequality for squarefree binary forms (`H1`) and the basic
enumeration properties of `Nat.nth Nat.Powerful` (`H2`).

Applying `H1` in degree `d = 4` with `m = 4` to the moving cubic
`f(X) = X (X + u) (X + v)` (homogenized to `X Y (X + u Y) (X + v Y)`) at `(n, 1)`
yields an explicit uniform upper bound on any powerful triple `n < n + u < n + v`
with `v ≤ n ^ c` and `0 < c ≤ 1 / (64 G)`. Choosing `c = min (1 / (64 G)) (log 2 / B)`
forces every two-step gap in `Nat.nth Nat.Powerful` strictly above `(Nat.nth Nat.Powerful k) ^ c`.

Attribution:
- Adapted from `PalomarArchive/saasom--erdos-364-strong--e734fdb2ded1` (`Erdos364Solution.lean`)
  and `saasom/effective-granville-ridout-roth` (`EffectiveGranville/Charts.lean`, `Statement.lean`),
  Copyright Sigurd Høystad and collaborators, licensed under Apache-2.0.
- The proof of `H1` transitively depends on Apache-2.0 modules from `openai/math`
  (`0a7d702ba75db81ba09de7600adeefcd637588c1`).
- Problem definitions and statement adapted from Formal Conjectures,
  Copyright 2025 The Formal Conjectures Authors, Apache-2.0.
- Credit: @wojcik-kacper
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R4

open Nat (Powerful)
open Real Polynomial

/-- Effective Granville radical inequality for primitive separable binary forms,
with an abstract uniform multiplier `G d m > 1`. -/
def H1 : Prop :=
  ∃ G : ℕ → ℕ → ℝ, (∀ d m : ℕ, 1 < G d m) ∧
    ∀ (f : Polynomial ℤ) (d : ℕ), f.IsPrimitive → (f.map (Int.castRingHom ℚ)).Separable →
      f.natDegree ≤ d → d ≤ f.natDegree + 1 → 2 ≤ d →
      ∀ (m : ℕ), 1 ≤ m → ∀ (a q : ℤ), IsCoprime a q →
        (∑ i ∈ f.support, f.coeff i * a ^ i * q ^ (d - i)) ≠ 0 →
        (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) * G d m <
          Real.log (max |(a : ℝ)| |(q : ℝ)|) →
        (d : ℝ) * Real.log (max |(a : ℝ)| |(q : ℝ)|) -
          Real.log (∏ p ∈ (∑ i ∈ f.support, f.coeff i * a ^ i * q ^ (d - i)).natAbs.primeFactors,
            (p : ℝ)) <
          (2 + 1 / (m : ℝ) / 2) * Real.log (max |(a : ℝ)| |(q : ℝ)|)

/-- Basic enumeration properties of `Nat.nth Nat.Powerful`. -/
def H2 : Prop :=
  Nat.nth Nat.Powerful 0 = 0 ∧
    Nat.nth Nat.Powerful 1 = 1 ∧
    StrictMono (Nat.nth Nat.Powerful) ∧
    ∀ k : ℕ, Nat.Powerful (Nat.nth Nat.Powerful k)

section Proof

private theorem powerful_mul {a b : ℕ} (ha : Powerful a) (hb : Powerful b) :
    Powerful (a * b) := by
  intro p hp
  obtain ⟨hp', hdiv, hne⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨ha', hb'⟩ := mul_ne_zero_iff.mp hne
  rcases hp'.dvd_mul.mp hdiv with h | h
  · exact dvd_mul_of_dvd_left (ha p (Nat.mem_primeFactors.mpr ⟨hp', h, ha'⟩)) _
  · exact dvd_mul_of_dvd_right (hb p (Nat.mem_primeFactors.mpr ⟨hp', h, hb'⟩)) _

private theorem rad_sq_dvd {m : ℕ} (hm : 0 < m) (h : Powerful m) :
    (∏ p ∈ m.primeFactors, p) ^ 2 ∣ m := by
  rw [← Finset.prod_pow]
  refine dvd_trans ?_ (Nat.prod_primeFactors_pow_factorization hm.ne').symm.dvd
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p ?_
  exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hm.ne').mp (h p hp)

private theorem log_rad_nonneg (n : ℕ) : 0 ≤ log (∏ p ∈ n.primeFactors, (p : ℝ)) := by
  apply log_nonneg
  have h1 : 1 ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.one_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le
  rw [← Nat.cast_prod]
  exact_mod_cast h1

private theorem log_rad_le {m : ℕ} {x : ℝ} (hm : 0 < m) (h : Powerful m)
    (hsize : (m : ℝ) ≤ x ^ 3) :
    log (∏ p ∈ m.primeFactors, (p : ℝ)) ≤ 3 / 2 * log x := by
  have hr : (0 : ℝ) < ∏ p ∈ m.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hs : (∏ p ∈ m.primeFactors, (p : ℝ)) ^ 2 ≤ (m : ℝ) := by
    have hd := Nat.le_of_dvd hm (rad_sq_dvd hm h)
    rw [← Nat.cast_prod, ← Nat.cast_pow]
    exact_mod_cast hd
  have hl := log_le_log (by positivity) (hs.trans hsize)
  rw [log_pow, log_pow] at hl
  norm_num at hl
  linarith

private theorem height_one {f : Polynomial ℤ} (hf : f ≠ 0) :
    1 ≤ 1 + log (∑ i ∈ f.support, |(f.coeff i : ℝ)|) := by
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt Polynomial.support_eq_empty.mp hf)
  have hci : (1 : ℝ) ≤ |(f.coeff i : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Polynomial.mem_support_iff.mp hi)
  have hsum : (1 : ℝ) ≤ ∑ j ∈ f.support, |(f.coeff j : ℝ)| :=
    hci.trans (Finset.single_le_sum (f := fun j => |(f.coeff j : ℝ)|) (fun _ _ => abs_nonneg _) hi)
  linarith [log_nonneg hsum]

private theorem cubic_additive
    {G : ℕ → ℕ → ℝ} (hG1 : 1 < G 4 4)
    (hG : ∀ (f : Polynomial ℤ) (d : ℕ), f.IsPrimitive → (f.map (Int.castRingHom ℚ)).Separable →
      f.natDegree ≤ d → d ≤ f.natDegree + 1 → 2 ≤ d →
      ∀ (m : ℕ), 1 ≤ m → ∀ (a q : ℤ), IsCoprime a q →
        (∑ i ∈ f.support, f.coeff i * a ^ i * q ^ (d - i)) ≠ 0 →
        (1 + log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) * G d m <
          log (max |(a : ℝ)| |(q : ℝ)|) →
        (d : ℝ) * log (max |(a : ℝ)| |(q : ℝ)|) -
          log (∏ p ∈ (∑ i ∈ f.support, f.coeff i * a ^ i * q ^ (d - i)).natAbs.primeFactors,
            (p : ℝ)) <
          (2 + 1 / (m : ℝ) / 2) * log (max |(a : ℝ)| |(q : ℝ)|))
    (n u v : ℕ) (hn : 0 < n) (hu : 0 < u) (huv : u < v) :
    7 / 4 * log n <
      log (∏ p ∈ (n * (n + u) * (n + v)).primeFactors, (p : ℝ)) +
        4 * (1 + log ((1 + (u : ℝ)) * (1 + (v : ℝ)))) * G 4 4 := by
  let f : ℤ[X] := (X + C ((0 : ℕ) : ℤ)) * (X + C (u : ℤ)) * (X + C (v : ℤ))
  have hm0 : (X + C ((0 : ℕ) : ℤ)).Monic := monic_X_add_C _
  have hmu : (X + C (u : ℤ)).Monic := monic_X_add_C _
  have hmv : (X + C (v : ℤ)).Monic := monic_X_add_C _
  have hmon : f.Monic := (hm0.mul hmu).mul hmv
  have hprim : f.IsPrimitive := hmon.isPrimitive
  have hdeg : f.natDegree = 3 := by
    rw [show f = (X + C ((0 : ℕ) : ℤ)) * (X + C (u : ℤ)) * (X + C (v : ℤ)) from rfl,
      natDegree_mul (hm0.mul hmu).ne_zero hmv.ne_zero,
      natDegree_mul hm0.ne_zero hmu.ne_zero]
    simp only [natDegree_X_add_C]
  have hsep : (f.map (Int.castRingHom ℚ)).Separable := by
    have cop {a b : ℕ} (h : a < b) : IsCoprime (X - C (-(a : ℚ))) (X - C (-(b : ℚ))) :=
      isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr (neg_injective.ne (by exact_mod_cast h.ne))).isUnit
    have lin (t : ℕ) : (X + C (t : ℤ)).map (Int.castRingHom ℚ) = X - C (-(t : ℚ)) := by simp
    have hmap : f.map (Int.castRingHom ℚ) =
        (X - C (-((0 : ℕ) : ℚ))) * (X - C (-(u : ℚ))) * (X - C (-(v : ℚ))) := by
      simp only [f, Polynomial.map_mul, lin]
    rw [hmap]
    exact (separable_X_sub_C.mul separable_X_sub_C (cop hu)).mul separable_X_sub_C
      ((cop (hu.trans huv)).mul_left (cop huv))
  have hnorm : ∑ i ∈ f.support, |(f.coeff i : ℝ)| = (1 + (u : ℝ)) * (1 + (v : ℝ)) := by
    have lin (t i : ℕ) : 0 ≤ (X + C (t : ℤ)).coeff i := by
      rw [coeff_add, coeff_X, coeff_C]
      split_ifs <;> positivity
    have mul {p q : ℤ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i) (i : ℕ) :
        0 ≤ (p * q).coeff i := by
      rw [coeff_mul]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg (hp _) (hq _)
    calc
      ∑ i ∈ f.support, |(f.coeff i : ℝ)| = ((f.eval 1 : ℤ) : ℝ) := by
        rw [eval_eq_sum, Polynomial.sum_def, Int.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h : 0 ≤ f.coeff i := mul (mul (lin 0) (lin u)) (lin v) i
        rw [one_pow, mul_one, abs_of_nonneg (by exact_mod_cast h)]
      _ = (1 + (u : ℝ)) * (1 + (v : ℝ)) := by simp [f]
  have heval : ∑ i ∈ f.support, f.coeff i * (n : ℤ) ^ i * (1 : ℤ) ^ (4 - i) =
      ((n * (n + u) * (n + v) : ℕ) : ℤ) := by
    calc
      _ = f.eval (n : ℤ) := by simp [eval_eq_sum, Polynomial.sum_def]
      _ = _ := by simp [f]
  have hval : ∑ i ∈ f.support, f.coeff i * (n : ℤ) ^ i * (1 : ℤ) ^ (4 - i) ≠ 0 := by
    rw [heval]; positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hH : log (max |((n : ℤ) : ℝ)| |((1 : ℤ) : ℝ)|) = log n := by
    simp [max_eq_left hn']
  have hh_pos : 0 < (1 + log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) * G 4 4 :=
    mul_pos (zero_lt_one.trans_le (height_one hprim.ne_zero)) (zero_lt_one.trans hG1)
  have hrad_nn : 0 ≤ log (∏ p ∈ (n * (n + u) * (n + v)).primeFactors, (p : ℝ)) :=
    log_rad_nonneg _
  rcases lt_or_ge ((1 + log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) * G 4 4) (log n) with hl | hl
  · have hg := hG f 4 hprim hsep (by omega) (by omega) (by decide) 4 (by decide) n 1
      isCoprime_one_right hval (by rwa [hH])
    rw [hH, heval, Int.natAbs_natCast] at hg
    rw [hnorm] at hh_pos
    have hlog_nn : 0 ≤ log n := log_nonneg hn'
    norm_num at hg
    linarith only [hg, hh_pos, hlog_nn]
  · have hlog_nn : 0 ≤ log n := log_nonneg hn'
    rw [hnorm] at hl hh_pos
    linarith only [hl, hrad_nn, hlog_nn, hh_pos]

private theorem triple_cutoff
    {G : ℕ → ℕ → ℝ} (hG1 : 1 < G 4 4)
    (hG : ∀ (f : Polynomial ℤ) (d : ℕ), f.IsPrimitive → (f.map (Int.castRingHom ℚ)).Separable →
      f.natDegree ≤ d → d ≤ f.natDegree + 1 → 2 ≤ d →
      ∀ (m : ℕ), 1 ≤ m → ∀ (a q : ℤ), IsCoprime a q →
        (∑ i ∈ f.support, f.coeff i * a ^ i * q ^ (d - i)) ≠ 0 →
        (1 + log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) * G d m <
          log (max |(a : ℝ)| |(q : ℝ)|) →
        (d : ℝ) * log (max |(a : ℝ)| |(q : ℝ)|) -
          log (∏ p ∈ (∑ i ∈ f.support, f.coeff i * a ^ i * q ^ (d - i)).natAbs.primeFactors,
            (p : ℝ)) <
          (2 + 1 / (m : ℝ) / 2) * log (max |(a : ℝ)| |(q : ℝ)|))
    (n u v : ℕ) (hn : 0 < n) (hu : 0 < u) (huv : u < v)
    (h₀ : Powerful n) (h₁ : Powerful (n + u)) (h₂ : Powerful (n + v))
    (c : ℝ) (hc : 0 < c) (hsmall : c ≤ 1 / (64 * G 4 4))
    (hgap : (v : ℝ) ≤ (n : ℝ) ^ c) :
    (n : ℝ) < exp (8 * (3 / 2 * log 2 + 4 * G 4 4 * (1 + 2 * log 2))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : c ≤ 1 := hsmall.trans (div_le_self (by norm_num) (by linarith))
  have hv : (v : ℝ) ≤ n := hgap.trans (by
    simpa only [rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' hle)
  have hu' : (u : ℝ) < v := by exact_mod_cast huv
  have size : ((n * (n + u) * (n + v) : ℕ) : ℝ) ≤ (2 * (n : ℝ)) ^ 3 := by
    push_cast
    rw [pow_succ, sq]
    gcongr <;> linarith
  have hr := log_rad_le (by positivity) (powerful_mul (powerful_mul h₀ h₁) h₂) size
  rw [log_mul (by norm_num) (by positivity)] at hr
  have hv1 : 1 ≤ (n : ℝ) ^ c := one_le_rpow hn' hc.le
  have h1 : 1 + (v : ℝ) ≤ 2 * (n : ℝ) ^ c := by linarith
  have h2 : 1 + (u : ℝ) ≤ 2 * (n : ℝ) ^ c := by linarith
  have hh := log_le_log (by positivity) (mul_le_mul h2 h1 (by positivity) (by positivity))
  rw [← sq, log_pow, log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
    log_rpow (by positivity)] at hh
  push_cast at hh
  have hh' : 1 + log ((1 + (u : ℝ)) * (1 + (v : ℝ))) ≤ 1 + 2 * log 2 + 2 * c * log n := by
    linarith
  have hgr := cubic_additive hG1 hG n u v hn hu huv
  have hs := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by linarith : (0 : ℝ) < 64 * G 4 4)).mp hsmall)
    (log_nonneg hn')
  have hmul := mul_le_mul_of_nonneg_right hh' (by linarith : (0 : ℝ) ≤ G 4 4)
  exact Real.lt_exp_of_log_lt (by linarith only [hgr, hr, hs, hmul])

end Proof

theorem main : H1 → H2 → type_of% @Erdos364.erdos_364.variants.strong := by
  rintro ⟨G, hGpos, hG⟩ ⟨hzero, hone, hmono, hmem⟩
  have hG1 : 1 < G 4 4 := hGpos 4 4
  have htwo : 0 < log 2 := log_pos (by norm_num)
  let logBound : ℝ := 8 * (3 / 2 * log 2 + 4 * G 4 4 * (1 + 2 * log 2))
  have hL : 0 < logBound := by dsimp [logBound]; positivity
  let c : ℝ := min (1 / (64 * G 4 4)) (log 2 / logBound)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, fun k => ?_⟩
  have ha := hmono (show k < k + 1 by omega)
  have hb := hmono (show k + 1 < k + 2 by omega)
  have hgap : (2 : ℝ) ≤ (Nat.nth Powerful (k + 2) : ℝ) - Nat.nth Powerful k := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 2 + Nat.nth Powerful k ≤ Nat.nth Powerful (k + 2) by omega)
  rcases k with _ | _ | k
  · rw [hzero, Nat.cast_zero, zero_rpow hc.ne']
    rw [hzero, Nat.cast_zero] at hgap
    exact lt_of_lt_of_le (by norm_num) hgap
  · rw [hone, Nat.cast_one, one_rpow]
    rw [hone, Nat.cast_one] at hgap
    exact lt_of_lt_of_le (by norm_num) hgap
  · by_contra! h
    have hn : 0 < Nat.nth Powerful (k + 2) := hzero ▸ hmono (show 0 < k + 2 by omega)
    have hv : ((Nat.nth Powerful (k + 4) - Nat.nth Powerful (k + 2) : ℕ) : ℝ) ≤
        (Nat.nth Powerful (k + 2) : ℝ) ^ c := by
      rwa [Nat.cast_sub (ha.trans hb).le]
    have ha' : Nat.nth Powerful (k + 2) < Nat.nth Powerful (k + 3) := ha
    have hb' : Nat.nth Powerful (k + 3) < Nat.nth Powerful (k + 4) := hb
    have hcut := triple_cutoff hG1 hG
      (Nat.nth Powerful (k + 2))
      (Nat.nth Powerful (k + 3) - Nat.nth Powerful (k + 2))
      (Nat.nth Powerful (k + 4) - Nat.nth Powerful (k + 2))
      hn (Nat.sub_pos_of_lt ha') (Nat.sub_lt_sub_right ha'.le hb') (hmem _)
      (by rw [Nat.add_sub_of_le ha'.le]; exact hmem _)
      (by rw [Nat.add_sub_of_le (ha'.trans hb').le]; exact hmem _)
      c hc (min_le_left _ _) hv
    have hlt := (log_lt_iff_lt_exp (by positivity)).mpr hcut
    have hclog : c * logBound ≤ log 2 := (le_div_iff₀ hL).mp (min_le_right _ _)
    have hpow : (Nat.nth Powerful (k + 2) : ℝ) ^ c < 2 := by
      rw [← log_lt_log_iff (by positivity) (by norm_num), log_rpow (by positivity)]
      exact (mul_lt_mul_of_pos_left hlt hc).trans_le hclog
    have htwo_le : (2 : ℝ) ≤ ((Nat.nth Powerful (k + 4) - Nat.nth Powerful (k + 2) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ Nat.nth Powerful (k + 4) - Nat.nth Powerful (k + 2) by omega)
    exact hpow.not_ge (htwo_le.trans hv)

end OMA.R_Erdos364_erdos_364_variants_strong_R4
