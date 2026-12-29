import OMAReductions.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Expand each matrix entry as 1 plus an even correction.
A subset of columns contributing corrections supplies one factor of two
per column. The permutations of the remaining columns supply a factorial:
on each coset the weight is constant or its sum vanishes. -/

open Finset Equiv

private lemma even_terms (r : ℕ) :
    2^r * r.factorial ∣ (2*r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.factorial_succ, Nat.mul_succ 2 r, Nat.factorial_succ,
      Nat.factorial_succ]
    obtain ⟨z,hz⟩ := ih
    refine ⟨(2*r+1)*z, ?_⟩
    rw [hz]
    ring

private lemma factorial_bound (m : ℕ) :
    2^(m - Nat.log 2 (m+1)) ∣ m.factorial := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · simp [hm]
    let r := m/2
    have rlt : r < m := by unfold r; omega
    have e : m - Nat.log 2 (m+1) ≤ r + (r - Nat.log 2 (r+1)) := by
      by_cases he : m = 2*r
      · have h := Nat.log_mono_right (b := 2) (show r+1 ≤ m+1 by omega)
        omega
      · have h : m+1 = (r+1)*2 := by unfold r at *; omega
        rw [h, Nat.log_mul_base (by decide : 1 < 2) (by omega)]
        omega
    refine dvd_trans (pow_dvd_pow 2 e) ?_
    rw [pow_add]
    exact dvd_trans (Nat.mul_dvd_mul (dvd_refl _) (ih r rlt))
      ((even_terms r).trans (Nat.factorial_dvd_factorial (by unfold r; omega)))

private lemma weight_sum {G : Type} [Group G] [Fintype G] (χ : G →* ℤ) :
    (Fintype.card G : ℤ) ∣ ∑ g, χ g := by
  by_cases h : ∀ g, χ g = 1
  · simp [h]
  push Not at h
  obtain ⟨a, ha⟩ := h
  have z : (χ a - 1) * (∑ g, χ g) = 0 := by
    rw [sub_mul, one_mul, mul_sum]
    simp only [← map_mul]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.mulLeft a) χ)
  rw [(mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ha)]
  exact dvd_zero _

private lemma coset_sum {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (χ : G →* ℤ) (f : G → ℤ)
    (hf : ∀ g (h : H), f (g * h.val) = f g) :
    (Nat.card H : ℤ) ∣ ∑ g, χ g * f g := by
  classical
  let := Fintype.ofFinite H
  let := Fintype.ofFinite (G ⧸ H)
  let p : (G ⧸ H) × H → G := fun a => a.1.out * a.2.val
  have hp (a : G ⧸ H) (h : H) : (p (a,h) : G ⧸ H) = a := by
    dsimp only [p]
    rw [QuotientGroup.mk_mul_of_mem _ h.property]
    exact a.out_eq'
  have bij : Function.Bijective p := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, Fintype.card_congr Subgroup.groupEquivQuotientProdSubgroup.symm⟩
    rintro ⟨a,h⟩ ⟨b,k⟩ eq
    have he : a = b := by rw [← hp a h, eq, hp]
    subst b
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))
  rw [← (Equiv.ofBijective p bij).sum_comp (fun g => χ g * f g), Fintype.sum_prod_type]
  apply dvd_sum
  intro a _
  change (Nat.card H : ℤ) ∣ ∑ h : H, χ (a.out * h.val) * f (a.out * h.val)
  simp only [hf, map_mul, ← sum_mul, ← mul_sum]
  rw [Nat.card_eq_fintype_card]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (weight_sum (χ.comp H.subtype)) _) _

private lemma divisor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (ha : ∀ i j, A i j = 1 ∨ A i j = -1) (χ : Perm (Fin n) →* ℤ) :
    (2 : ℤ)^(n-Nat.log 2 (n+1)) ∣ ∑ σ, χ σ * ∏ i, A (σ i) i := by
  classical
  let D (i j : Fin n) : ℤ := if A i j = 1 then 0 else -1
  have entry (i j : Fin n) : A i j = 2 * D i j + 1 := by
    rcases ha i j with h|h <;> norm_num [D,h]
  simp only [entry, prod_add_one, mul_sum]
  rw [sum_comm]
  apply dvd_sum
  intro s _
  let f (σ : Perm (Fin n)) := ∏ i ∈ s, D (σ i) i
  let φ : Perm ↥(sᶜ : Finset (Fin n)) →* Perm (Fin n) :=
    Perm.ofSubtype (p := fun i => i ∈ (sᶜ : Finset (Fin n)))
  have fixed (σ : Perm (Fin n)) (h : φ.range) : f (σ * h.val) = f σ := by
    obtain ⟨τ,hτ⟩ := h.property
    rw [← hτ]
    apply prod_congr rfl
    intro i hi
    have e : φ τ i = i := Perm.ofSubtype_apply_of_not_mem τ (by simpa using hi)
    rw [Perm.mul_apply,e]
  have fac := coset_sum φ.range χ f fixed
  have card : Nat.card φ.range = (n-s.card).factorial := by
    have inj : Function.Injective φ := Perm.ofSubtype_injective
    rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, Nat.card_perm,
      Nat.card_eq_fintype_card, Fintype.card_coe, card_compl, Fintype.card_fin]
  rw [card] at fac
  let m := n - s.card
  have bound : (2 : ℤ)^(m-Nat.log 2 (m+1)) ∣ (m.factorial : ℤ) := by
    exact_mod_cast factorial_bound m
  have le : n - Nat.log 2 (n+1) ≤ s.card + (m-Nat.log 2 (m+1)) := by
    have h := Nat.log_mono_right (b := 2) (show m+1 ≤ n+1 by unfold m; omega)
    unfold m at *
    omega
  simp only [prod_mul_distrib, prod_const, mul_left_comm (χ _) ((2 : ℤ) ^ _), ← mul_sum]
  refine dvd_trans (pow_dvd_pow (2 : ℤ) le) ?_
  rw [pow_add]
  exact mul_dvd_mul (dvd_refl _) (bound.trans fac)

theorem OMA.solution : OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2_H2_R1.H1 := by
  intro n A ha
  constructor
  · simpa [Matrix.permanent] using divisor A ha 1
  · rw [Matrix.det_apply']
    exact divisor A ha ((Units.coeHom ℤ).comp Perm.sign)
