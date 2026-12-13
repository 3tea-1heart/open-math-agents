import OMAReductions.R_wp_berge_conjecture_R1

/-!
# Orientation-Reversing Lens-Space Symmetry (`L(p, q) ≃ₜ L(p, p - q)`) and `q = 1` vs `2 ≤ q ≤ p / 2` Split for Berge's Conjecture (`R1.H2`)

Unconditionally proves that conjugating the second coordinate of `S³ ⊂ ℂ²` descends to a
homeomorphism `LensSpace p q ≃ₜ LensSpace p (p - q)` for `q ≤ p`. This reduces the open Berge
conjecture (`3 ≤ p`, `1 ≤ q < p`, `p.Coprime q`) to the canonical half-range `1 ≤ q ≤ p / 2`,
and splits into:
- `H1`: `q = 1` (`L(p, 1)` surgeries, `3 ≤ p`);
- `H2`: `2 ≤ q ≤ p / 2` (which unconditionally forces `5 ≤ p` by coprimality).
-/

namespace OMA.R_wp_berge_conjecture_R1_H2_R1

open Topology
open OMA.S_wp_berge_conjecture

private def conjS3 (x : Sphere3) : Sphere3 :=
  ⟨(x.1.1, starRingEnd ℂ x.1.2), by simpa [Complex.normSq_conj] using x.2⟩

private lemma continuous_conjS3 : Continuous conjS3 :=
  Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (Complex.continuous_conj.comp (continuous_snd.comp continuous_subtype_val)))
    _

private lemma conjS3_invol (x : Sphere3) : conjS3 (conjS3 x) = x :=
  Subtype.ext (Prod.ext rfl (Complex.conj_conj _))

private lemma circle_conj_pow_eq {p q : ℕ} (hq : q ≤ p) {u : Circle} (hu : u ^ p = 1) :
    (starRingEnd ℂ (u : ℂ)) ^ q = (u : ℂ) ^ (p - q) := by
  have hnorm : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  have hne : (u : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hmul_conj : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hpow1 : (u : ℂ) ^ q * (starRingEnd ℂ (u : ℂ)) ^ q = 1 := by
    rw [← mul_pow, hmul_conj, one_pow]
  have hpow2 : (u : ℂ) ^ q * (u : ℂ) ^ (p - q) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hq]
    have hcoe : ((u ^ p : Circle) : ℂ) = (u : ℂ) ^ p := by simp
    rw [← hcoe, hu]
    simp
  exact mul_left_cancel₀ (pow_ne_zero q hne) (hpow1.trans hpow2.symm)

private lemma lensSpace_conj_homeo (p q : ℕ) (hq : q ≤ p) :
    Nonempty (LensSpace p q ≃ₜ LensSpace p (p - q)) := by
  have hmap1 : ∀ x y : Sphere3,
      (∃ u : Circle, u ^ p = 1 ∧ y.val.1 = (u : ℂ) * x.val.1 ∧ y.val.2 = (u : ℂ) ^ q * x.val.2) →
      Quot.mk (fun a b : Sphere3 => ∃ u : Circle, u ^ p = 1 ∧
        b.val.1 = (u : ℂ) * a.val.1 ∧ b.val.2 = (u : ℂ) ^ (p - q) * a.val.2) (conjS3 x) =
      Quot.mk _ (conjS3 y) := by
    rintro x y ⟨u, hu, h1, h2⟩
    apply Quot.sound
    refine ⟨u, hu, h1, ?_⟩
    change starRingEnd ℂ y.val.2 = (u : ℂ) ^ (p - q) * starRingEnd ℂ x.val.2
    rw [h2, map_mul, map_pow, circle_conj_pow_eq hq hu]
  have hmap2 : ∀ x y : Sphere3,
      (∃ u : Circle, u ^ p = 1 ∧ y.val.1 = (u : ℂ) * x.val.1 ∧
        y.val.2 = (u : ℂ) ^ (p - q) * x.val.2) →
      Quot.mk (fun a b : Sphere3 => ∃ u : Circle, u ^ p = 1 ∧
        b.val.1 = (u : ℂ) * a.val.1 ∧ b.val.2 = (u : ℂ) ^ q * a.val.2) (conjS3 x) =
      Quot.mk _ (conjS3 y) := by
    rintro x y ⟨u, hu, h1, h2⟩
    apply Quot.sound
    refine ⟨u, hu, h1, ?_⟩
    change starRingEnd ℂ y.val.2 = (u : ℂ) ^ q * starRingEnd ℂ x.val.2
    have hsub : p - (p - q) = q := Nat.sub_sub_self hq
    rw [h2, map_mul, map_pow, circle_conj_pow_eq (Nat.sub_le p q) hu, hsub]
  let f : LensSpace p q → LensSpace p (p - q) :=
    Quot.lift (fun x => Quot.mk _ (conjS3 x)) hmap1
  let g : LensSpace p (p - q) → LensSpace p q :=
    Quot.lift (fun x => Quot.mk _ (conjS3 x)) hmap2
  have hf : Continuous f :=
    continuous_quot_lift _ (continuous_quot_mk.comp continuous_conjS3)
  have hg : Continuous g :=
    continuous_quot_lift _ (continuous_quot_mk.comp continuous_conjS3)
  have hgf : ∀ z : LensSpace p q, g (f z) = z := by
    intro z
    induction z using Quot.ind with
    | _ x => change Quot.mk _ (conjS3 (conjS3 x)) = Quot.mk _ x; rw [conjS3_invol]
  have hfg : ∀ z : LensSpace p (p - q), f (g z) = z := by
    intro z
    induction z using Quot.ind with
    | _ x => change Quot.mk _ (conjS3 (conjS3 x)) = Quot.mk _ x; rw [conjS3_invol]
  exact ⟨{ toFun := f, invFun := g, left_inv := hgf, right_inv := hfg,
           continuous_toFun := hf, continuous_invFun := hg }⟩

private lemma coprime_sub_right {p q : ℕ} (hq : q ≤ p) (hcop : p.Coprime q) :
    p.Coprime (p - q) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have hd1 : Nat.gcd p (p - q) ∣ p := Nat.gcd_dvd_left p (p - q)
  have hd2 : Nat.gcd p (p - q) ∣ p - q := Nat.gcd_dvd_right p (p - q)
  have hdq : Nat.gcd p (p - q) ∣ q := by
    have h := Nat.dvd_sub hd1 hd2
    rwa [Nat.sub_sub_self hq] at h
  have hdg : Nat.gcd p (p - q) ∣ Nat.gcd p q := Nat.dvd_gcd hd1 hdq
  rwa [hcop.gcd_eq_one] at hdg

/-- Cyclic lens space surgeries `L(p, 1)` with `3 ≤ p`. -/
def H1 : Prop :=
  ∀ k : C(Circle, Sphere3),
    Function.Injective k →
    (∃ (tube : Tube) (g : Torus ≃ₜ Torus) (p : ℕ),
      IsOpenEmbedding tube ∧
      (∀ t, tube (t, 0) = k t) ∧
      ChangesMeridian g ∧
      3 ≤ p ∧
      Nonempty (Quot (fillingRelation tube g) ≃ₜ LensSpace p 1)) →
    IsBergeKnot k

/-- Higher lens space surgeries `L(p, q)` normalized to `5 ≤ p`, `2 ≤ q ≤ p / 2`, `p.Coprime q`. -/
def H2 : Prop :=
  ∀ k : C(Circle, Sphere3),
    Function.Injective k →
    (∃ (tube : Tube) (g : Torus ≃ₜ Torus) (p q : ℕ),
      IsOpenEmbedding tube ∧
      (∀ t, tube (t, 0) = k t) ∧
      ChangesMeridian g ∧
      5 ≤ p ∧
      2 ≤ q ∧
      q ≤ p / 2 ∧
      p.Coprime q ∧
      Nonempty (Quot (fillingRelation tube g) ≃ₜ LensSpace p q)) →
    IsBergeKnot k

theorem main : H1 → H2 → OMA.R_wp_berge_conjecture_R1.H2 := by
  intro h1 h2 k hinj ⟨tube, g, p, q, htube, hcore, hmer, hp3, hq1, hqlt, hcop, ⟨heq⟩⟩
  have hnorm : ∃ q' : ℕ, 1 ≤ q' ∧ q' ≤ p / 2 ∧ p.Coprime q' ∧
      Nonempty (Quot (fillingRelation tube g) ≃ₜ LensSpace p q') := by
    by_cases hhalf : q ≤ p / 2
    · exact ⟨q, hq1, hhalf, hcop, ⟨heq⟩⟩
    · obtain ⟨hconj⟩ := lensSpace_conj_homeo p q (le_of_lt hqlt)
      exact ⟨p - q, by omega, by omega, coprime_sub_right (le_of_lt hqlt) hcop, ⟨heq.trans hconj⟩⟩
  obtain ⟨q', hq'1, hq'half, hcop', hhomeo'⟩ := hnorm
  by_cases hq'eq : q' = 1
  · subst hq'eq
    exact h1 k hinj ⟨tube, g, p, htube, hcore, hmer, hp3, hhomeo'⟩
  · have hq'2 : 2 ≤ q' := by omega
    have hp5 : 5 ≤ p := by
      by_contra hlt
      interval_cases p
      · omega
      · have hq2 : q' = 2 := by omega
        subst hq2
        exact absurd hcop' (by decide)
    exact h2 k hinj ⟨tube, g, p, q', htube, hcore, hmer, hp5, hq'2, hq'half, hcop', hhomeo'⟩

end OMA.R_wp_berge_conjecture_R1_H2_R1
