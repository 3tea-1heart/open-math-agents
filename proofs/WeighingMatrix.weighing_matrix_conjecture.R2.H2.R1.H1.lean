import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R2_H2_R1

/-
Copyright 2026 ordinarybob.

Licensed under the Apache License, Version 2.0 (the 'License');
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an 'AS IS' BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Proof of WeighingMatrix.weighing_matrix_conjecture.R2.H2.R1.H1

Credit: @ordinarybob

Constructs a weighing matrix `W(4q, 4q - 1)` for every `q ≡ 3 (mod 4)` such that
`r = 2q - 1` is a prime power (Szekeres family `2(r + 1)` with `r ≡ 5 (mod 8)`).
Over the finite field `K = GaloisField p k` of cardinality `r`, we use a quartic
character `φ : Kˣ → ZMod 4` (for which `φ(-1) = 2` since `(r - 1)/4` is odd) to build
two odd functions `a₁ = c + s` and `a₂ = c - s` on `K` whose bordered skew-symmetric
matrices `S₁, S₂` of order `r + 1` commute and satisfy `S₁ S₁ᵀ + S₂ S₂ᵀ = 2r I`.
Setting `M₁ = S₁` and `M₂ = I + S₂`, the block matrix `[[M₁, M₂], [-M₂ᵀ, M₁ᵀ]]` of
order `2(r + 1) = 4q` has entries in `{-1, 0, 1}` and satisfies `W Wᵀ = (4q - 1) I`.
-/

-- Credit: @ordinarybob

open Matrix WeighingMatrix Finset

namespace SzekeresWeighing

private def cos4 (z : ZMod 4) : ℤ :=
  if z = 0 then 1 else if z = 2 then -1 else 0

private def sin4 (z : ZMod 4) : ℤ :=
  if z = 1 then 1 else if z = 3 then -1 else 0

private lemma cos4_add_two (z : ZMod 4) : cos4 (z + 2) = -cos4 z := by
  decide +revert

private lemma sin4_add_two (z : ZMod 4) : sin4 (z + 2) = -sin4 z := by
  decide +revert

private lemma cos4_sin4_sub (a b : ZMod 4) :
    cos4 a * cos4 b + sin4 a * sin4 b = cos4 (a - b) := by
  decide +revert

private lemma cos4_sin4_pm1 (z : ZMod 4) :
    (cos4 z + sin4 z = 1 ∨ cos4 z + sin4 z = -1) ∧
    (cos4 z - sin4 z = 1 ∨ cos4 z - sin4 z = -1) := by
  decide +revert

private lemma cos4_sin4_sq (z : ZMod 4) :
    (cos4 z + sin4 z) * (cos4 z + sin4 z) + (cos4 z - sin4 z) * (cos4 z - sin4 z) = 2 := by
  decide +revert

private lemma exists_quartic_char (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hK : Fintype.card K % 8 = 5) :
    ∃ φ : Kˣ → ZMod 4,
      φ 1 = 0 ∧
      (∀ u v : Kˣ, φ (u * v) = φ u + φ v) ∧
      (∀ u : Kˣ, φ (-u) = φ u + 2) ∧
      (∀ u : Kˣ, φ u⁻¹ = -φ u) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hord_pos : 0 < orderOf g := by omega
  have h4dvd : 4 ∣ orderOf g := by omega
  have hgen_nat : ∀ u : Kˣ, ∃ m : ℕ, g ^ m = u := by
    intro u
    have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
    exact hfin.mem_powers_iff_mem_zpowers.mpr (hg u)
  let φ : Kˣ → ZMod 4 := fun u => ((Classical.choose (hgen_nat u) : ℕ) : ZMod 4)
  have hφ_pow : ∀ m : ℕ, φ (g ^ m) = (m : ZMod 4) := by
    intro m
    dsimp only [φ]
    have heq : g ^ (Classical.choose (hgen_nat (g ^ m))) = g ^ m :=
      Classical.choose_spec (hgen_nat (g ^ m))
    have hmod : Classical.choose (hgen_nat (g ^ m)) ≡ m [MOD orderOf g] :=
      pow_eq_pow_iff_modEq.mp heq
    have hmod4 : Classical.choose (hgen_nat (g ^ m)) ≡ m [MOD 4] :=
      Nat.ModEq.of_dvd h4dvd hmod
    exact (ZMod.natCast_eq_natCast_iff _ _ 4).mpr hmod4
  have hφ_one : φ 1 = 0 := by
    have := hφ_pow 0
    simpa only [pow_zero, Nat.cast_zero] using this
  have hφ_mul : ∀ u v : Kˣ, φ (u * v) = φ u + φ v := by
    intro u v
    obtain ⟨m₁, hm₁⟩ := hgen_nat u
    obtain ⟨m₂, hm₂⟩ := hgen_nat v
    rw [← hm₁, ← hm₂, ← pow_add, hφ_pow, hφ_pow, hφ_pow, Nat.cast_add]
  have hφ_neg_one : φ (-1) = 2 := by
    let t : ℕ := (Fintype.card K - 1) / 4
    have ht_eq : 4 * t = orderOf g := by omega
    have ht_odd : t % 2 = 1 := by omega
    let w : Kˣ := g ^ (2 * t)
    have hw_sq : w * w = 1 := by
      dsimp only [w]
      rw [← pow_add, show 2 * t + 2 * t = orderOf g by omega, pow_orderOf_eq_one]
    have hw_ne_one : w ≠ 1 := by
      dsimp only [w]
      exact pow_ne_one_of_lt_orderOf (by omega) (by omega)
    have hw_val : (w : K) = -1 := by
      have hmul : ((w : K) - 1) * ((w : K) + 1) = 0 := by
        have hsq : (w : K) * (w : K) = 1 := by
          have := congrArg Units.val hw_sq
          simpa only [Units.val_mul, Units.val_one] using this
        linear_combination hsq
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exfalso
        apply hw_ne_one
        exact Units.ext (sub_eq_zero.mp h1)
      · exact eq_neg_of_add_eq_zero_left h2
    have hneg_eq : (-1 : Kˣ) = w := by
      apply Units.ext
      simpa only [Units.val_neg, Units.val_one] using hw_val.symm
    rw [hneg_eq]
    dsimp only [w]
    rw [hφ_pow]
    have h2t : 2 * t ≡ 2 [MOD 4] := by
      change (2 * t) % 4 = 2 % 4
      omega
    exact (ZMod.natCast_eq_natCast_iff (2 * t) 2 4).mpr h2t
  have hφ_neg : ∀ u : Kˣ, φ (-u) = φ u + 2 := by
    intro u
    rw [show -u = u * (-1) by simp, hφ_mul, hφ_neg_one]
  have hφ_inv : ∀ u : Kˣ, φ u⁻¹ = -φ u := by
    intro u
    have h := hφ_mul u u⁻¹
    rw [mul_inv_cancel, hφ_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  exact ⟨φ, hφ_one, hφ_mul, hφ_neg, hφ_inv⟩

private lemma sum_odd_eq_zero {K : Type*} [AddCommGroup K] [Fintype K]
    (f : K → ℤ) (hf : ∀ x : K, f (-x) = -f x) :
    ∑ x : K, f x = 0 := by
  have h : ∑ x : K, f (-x) = ∑ x : K, f x :=
    Fintype.sum_equiv (Equiv.neg K) _ _ (fun _ => rfl)
  simp only [hf, Finset.sum_neg_distrib] at h
  omega

private def border {K : Type*} [AddCommGroup K] (a : K → ℤ) :
    Matrix (Option K) (Option K) ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => -1
  | some x, some y => a (y - x)

private lemma border_transpose {K : Type*} [AddCommGroup K] (a : K → ℤ)
    (hodd : ∀ z : K, a (-z) = -a z) :
    (border a).transpose = -border a := by
  ext i j
  cases i with
  | none => cases j <;> simp [border]
  | some x =>
    cases j with
    | none => simp [border]
    | some y =>
      simp only [Matrix.transpose_apply, Matrix.neg_apply, border]
      rw [show x - y = -(y - x) by abel, hodd]

private lemma border_comm {K : Type*} [AddCommGroup K] [Fintype K]
    (a₁ a₂ : K → ℤ)
    (hsum₁ : ∑ z : K, a₁ z = 0) (hsum₂ : ∑ z : K, a₂ z = 0) :
    border a₁ * border a₂ = border a₂ * border a₁ := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_option]
  cases i with
  | none =>
    cases j with
    | none => simp [border]
    | some y =>
      simp only [border, zero_mul, one_mul, zero_add]
      have h2 : ∑ z : K, a₂ (y - z) = ∑ z : K, a₂ z :=
        Fintype.sum_equiv (Equiv.subLeft y) _ _ (fun _ => rfl)
      have h1 : ∑ z : K, a₁ (y - z) = ∑ z : K, a₁ z :=
        Fintype.sum_equiv (Equiv.subLeft y) _ _ (fun _ => rfl)
      rw [h2, h1, hsum₂, hsum₁]
  | some x =>
    cases j with
    | none =>
      simp only [border, mul_zero, mul_neg, mul_one, zero_add, Finset.sum_neg_distrib]
      have h1 : ∑ z : K, a₁ (z - x) = ∑ z : K, a₁ z :=
        Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
      have h2 : ∑ z : K, a₂ (z - x) = ∑ z : K, a₂ z :=
        Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
      rw [h1, h2, hsum₁, hsum₂]
    | some y =>
      simp only [border, neg_mul, one_mul]
      congr 1
      refine Fintype.sum_equiv (Equiv.subLeft (x + y)) _ _ (fun z => ?_)
      simp only [Equiv.subLeft_apply]
      rw [show x + y - z - x = y - z by abel, show y - (x + y - z) = z - x by abel]
      ring

private lemma border_gram_sum {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (a₁ a₂ : K → ℤ)
    (hsum₁ : ∑ z : K, a₁ z = 0) (hsum₂ : ∑ z : K, a₂ z = 0)
    (hcorr : ∀ x y : K,
      ∑ z : K, (a₁ (z - x) * a₁ (z - y) + a₂ (z - x) * a₂ (z - y)) =
        if x = y then 2 * ((Fintype.card K : ℤ) - 1) else -2) :
    border a₁ * (border a₁).transpose + border a₂ * (border a₂).transpose =
      (2 * (Fintype.card K : ℤ)) • (1 : Matrix (Option K) (Option K) ℤ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fintype.sum_option]
  cases i with
  | none =>
    cases j with
    | none =>
      simp only [border, zero_mul, zero_add, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, ↓reduceIte]
      ring
    | some y =>
      simp only [border, zero_mul, one_mul, zero_add, reduceCtorEq, ↓reduceIte, mul_zero]
      have h1 : ∑ z : K, a₁ (z - y) = ∑ z : K, a₁ z :=
        Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
      have h2 : ∑ z : K, a₂ (z - y) = ∑ z : K, a₂ z :=
        Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
      rw [h1, h2, hsum₁, hsum₂]
      ring
  | some x =>
    cases j with
    | none =>
      simp only [border, mul_zero, mul_one, zero_add, reduceCtorEq, ↓reduceIte, mul_zero]
      have h1 : ∑ z : K, a₁ (z - x) = ∑ z : K, a₁ z :=
        Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
      have h2 : ∑ z : K, a₂ (z - x) = ∑ z : K, a₂ z :=
        Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
      rw [h1, h2, hsum₁, hsum₂]
      ring
    | some y =>
      simp only [border, neg_mul, one_mul, neg_neg, Option.some.injEq]
      have hre :
          (1 + ∑ z : K, a₁ (z - x) * a₁ (z - y)) + (1 + ∑ z : K, a₂ (z - x) * a₂ (z - y)) =
            2 + ∑ z : K, (a₁ (z - x) * a₁ (z - y) + a₂ (z - x) * a₂ (z - y)) := by
        rw [Finset.sum_add_distrib]
        ring
      rw [hre, hcorr x y]
      by_cases hxy : x = y <;> simp only [hxy, ↓reduceIte, mul_one, mul_zero] <;> ring

private lemma szekeres_exists_field (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hK : Fintype.card K % 8 = 5) :
    ∃ W : Matrix (Option K ⊕ Option K) (Option K ⊕ Option K) ℤ,
      (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
      W * W.transpose = (2 * (Fintype.card K : ℤ) + 1) • 1 := by
  obtain ⟨φ, hφ_one, hφ_mul, hφ_neg, hφ_inv⟩ := exists_quartic_char K hK
  let c : K → ℤ := fun x => if hx : x = 0 then 0 else cos4 (φ (Units.mk0 x hx))
  let s : K → ℤ := fun x => if hx : x = 0 then 0 else sin4 (φ (Units.mk0 x hx))
  let a₁ : K → ℤ := fun x => c x + s x
  let a₂ : K → ℤ := fun x => c x - s x
  have hc0 : c 0 = 0 := by simp [c]
  have hs0 : s 0 = 0 := by simp [s]
  have hc1 : c 1 = 1 := by
    have h10 : (1 : K) ≠ 0 := one_ne_zero
    simp only [c, h10, ↓reduceDIte]
    have hu : Units.mk0 (1 : K) h10 = 1 := Units.ext rfl
    rw [hu, hφ_one]
    rfl
  have hc_neg : ∀ x : K, c (-x) = -c x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [hc0]
    · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
      simp only [c, hx, hnx, ↓reduceDIte]
      have hu : Units.mk0 (-x) hnx = -Units.mk0 x hx := Units.ext rfl
      rw [hu, hφ_neg, cos4_add_two]
  have hs_neg : ∀ x : K, s (-x) = -s x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [hs0]
    · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
      simp only [s, hx, hnx, ↓reduceDIte]
      have hu : Units.mk0 (-x) hnx = -Units.mk0 x hx := Units.ext rfl
      rw [hu, hφ_neg, sin4_add_two]
  have ha₁_neg : ∀ x : K, a₁ (-x) = -a₁ x := fun x => by
    dsimp only [a₁]; rw [hc_neg, hs_neg]; ring
  have ha₂_neg : ∀ x : K, a₂ (-x) = -a₂ x := fun x => by
    dsimp only [a₂]; rw [hc_neg, hs_neg]; ring
  have ha₁_zero : a₁ 0 = 0 := by simp [a₁, hc0, hs0]
  have ha₂_zero : a₂ 0 = 0 := by simp [a₂, hc0, hs0]
  have ha_pm1 : ∀ x : K, x ≠ 0 → (a₁ x = 1 ∨ a₁ x = -1) ∧ (a₂ x = 1 ∨ a₂ x = -1) := by
    intro x hx
    simp only [a₁, a₂, c, s, hx, ↓reduceDIte]
    exact cos4_sin4_pm1 _
  have hsum_c : ∑ x : K, c x = 0 := sum_odd_eq_zero c hc_neg
  have hsum_a₁ : ∑ x : K, a₁ x = 0 := sum_odd_eq_zero a₁ ha₁_neg
  have hsum_a₂ : ∑ x : K, a₂ x = 0 := sum_odd_eq_zero a₂ ha₂_neg
  have hcs_div : ∀ u v : K, u ≠ 0 → v ≠ 0 → c u * c v + s u * s v = c (u / v) := by
    intro u v hu hv
    have huv : u / v ≠ 0 := div_ne_zero hu hv
    simp only [c, s, hu, hv, huv, ↓reduceDIte]
    have hunit : Units.mk0 (u / v) huv = Units.mk0 u hu * (Units.mk0 v hv)⁻¹ := by
      apply Units.ext
      simp [div_eq_mul_inv]
    rw [hunit, hφ_mul, hφ_inv, ← sub_eq_add_neg, cos4_sin4_sub]
  have hcorr : ∀ x y : K,
      ∑ z : K, (a₁ (z - x) * a₁ (z - y) + a₂ (z - x) * a₂ (z - y)) =
        if x = y then 2 * ((Fintype.card K : ℤ) - 1) else -2 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have hterm : ∀ z : K,
          a₁ (z - x) * a₁ (z - x) + a₂ (z - x) * a₂ (z - x) = if z = x then 0 else 2 := by
        intro z
        by_cases hzx : z = x
        · subst hzx; simp [ha₁_zero, ha₂_zero]
        · have hsub : z - x ≠ 0 := sub_ne_zero.mpr hzx
          simp only [hzx, ↓reduceIte, a₁, a₂, c, s, hsub, ↓reduceDIte]
          exact cos4_sin4_sq _
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun z : K => ¬z = x)).card = Fintype.card K - 1 := by
        have heq : Finset.univ.filter (fun z : K => ¬z = x) = Finset.univ.erase x := by
          ext z; simp [eq_comm]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      have hpos : 1 ≤ Fintype.card K := by omega
      rw [hcard, Nat.cast_sub hpos, Nat.cast_one]
      ring
    · simp only [hxy, ↓reduceIte]
      have halg : ∀ z : K,
          a₁ (z - x) * a₁ (z - y) + a₂ (z - x) * a₂ (z - y) =
            2 * (c (z - x) * c (z - y) + s (z - x) * s (z - y)) := fun z => by
        dsimp only [a₁, a₂]; ring
      simp_rw [halg, ← Finset.mul_sum]
      let T : Finset K := (Finset.univ.erase x).erase y
      let U : Finset K := (Finset.univ.erase (0 : K)).erase 1
      have hdrop :
          ∑ z : K, (c (z - x) * c (z - y) + s (z - x) * s (z - y)) =
            ∑ z ∈ T, (c (z - x) * c (z - y) + s (z - x) * s (z - y)) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ T)
        intro z _ hzT
        have hor : z = y ∨ z = x := by
          by_contra h
          push Not at h
          exact hzT (Finset.mem_erase.mpr ⟨h.1, Finset.mem_erase.mpr ⟨h.2, Finset.mem_univ z⟩⟩)
        rcases hor with rfl | rfl <;> simp [hc0, hs0]
      rw [hdrop]
      have hbij :
          ∑ z ∈ T, (c (z - x) * c (z - y) + s (z - x) * s (z - y)) = ∑ u ∈ U, c u := by
        refine Finset.sum_bij (fun z _ => (z - x) / (z - y)) ?_ ?_ ?_ ?_
        · intro z hz
          have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
          have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          have h1 : (z - x) / (z - y) ≠ 1 := by
            intro h
            have hzy0 : z - y ≠ 0 := sub_ne_zero.mpr hzy
            have := (div_eq_one_iff_eq hzy0).mp h
            exact hxy (by linear_combination -this)
          have h0 : (z - x) / (z - y) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hzx) (sub_ne_zero.mpr hzy)
          exact Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩⟩
        · intro z₁ hz₁ z₂ hz₂ heq
          have hzy₁ : z₁ - y ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hz₁).1
          have hzy₂ : z₂ - y ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hz₂).1
          have hcross : (z₁ - x) * (z₂ - y) = (z₂ - x) * (z₁ - y) :=
            (div_eq_div_iff hzy₁ hzy₂).mp heq
          have hdiff : (z₁ - z₂) * (x - y) = 0 := by linear_combination hcross
          have hsub0 : z₁ - z₂ = 0 := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hxy)
          exact sub_eq_zero.mp hsub0
        · intro u hu
          have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
          have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
          have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
          let z : K := (u * y - x) / (u - 1)
          have hzy : z - y = (y - x) / (u - 1) := by
            dsimp only [z]; field_simp [hu1']; ring
          have hzx : z - x = (u * (y - x)) / (u - 1) := by
            dsimp only [z]; field_simp [hu1']; ring
          have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
          have hzy_ne : z ≠ y := sub_ne_zero.mp (hzy ▸ div_ne_zero hyx hu1')
          have hzx_ne : z ≠ x := sub_ne_zero.mp (hzx ▸ div_ne_zero (mul_ne_zero hu0 hyx) hu1')
          refine ⟨z, Finset.mem_erase.mpr ⟨hzy_ne, Finset.mem_erase.mpr ⟨hzx_ne, Finset.mem_univ _⟩⟩, ?_⟩
          rw [hzx, hzy]
          field_simp [hu1', hyx]
        · intro z hz
          have hzy : z - y ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hz).1
          have hzx : z - x ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          exact hcs_div (z - x) (z - y) hzx hzy
      rw [hbij]
      have hUsum : ∑ u ∈ U, c u = -1 := by
        have h1mem : (1 : K) ∈ Finset.univ.erase (0 : K) :=
          Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
        have h0mem : (0 : K) ∈ (Finset.univ : Finset K) := Finset.mem_univ 0
        have h1 := Finset.add_sum_erase (Finset.univ.erase (0 : K)) c h1mem
        have h0 := Finset.add_sum_erase (Finset.univ : Finset K) c h0mem
        rw [hc1] at h1
        rw [hc0, hsum_c] at h0
        change 1 + ∑ u ∈ U, c u = ∑ u ∈ Finset.univ.erase (0 : K), c u at h1
        omega
      rw [hUsum]
      ring
  let S₁ : Matrix (Option K) (Option K) ℤ := border a₁
  let S₂ : Matrix (Option K) (Option K) ℤ := border a₂
  let M₁ : Matrix (Option K) (Option K) ℤ := S₁
  let M₂ : Matrix (Option K) (Option K) ℤ := 1 + S₂
  have hS₁T : S₁.transpose = -S₁ := border_transpose a₁ ha₁_neg
  have hS₂T : S₂.transpose = -S₂ := border_transpose a₂ ha₂_neg
  have hcomm : S₁ * S₂ = S₂ * S₁ := border_comm a₁ a₂ hsum_a₁ hsum_a₂
  have hgram : S₁ * S₁.transpose + S₂ * S₂.transpose = (2 * (Fintype.card K : ℤ)) • 1 :=
    border_gram_sum a₁ a₂ hsum_a₁ hsum_a₂ hcorr
  have hM₁M₁T : M₁ * M₁.transpose + M₂ * M₂.transpose = (2 * (Fintype.card K : ℤ) + 1) • 1 := by
    have hM₂T : M₂.transpose = 1 - S₂ := by
      dsimp only [M₂]
      rw [Matrix.transpose_add, Matrix.transpose_one, hS₂T, sub_eq_add_neg]
    have hM₂prod : M₂ * M₂.transpose = 1 + S₂ * S₂.transpose := by
      rw [hM₂T, hS₂T]
      dsimp only [M₂]
      noncomm_ring
    rw [hM₂prod]
    dsimp only [M₁]
    calc
      S₁ * S₁.transpose + (1 + S₂ * S₂.transpose)
          = (S₁ * S₁.transpose + S₂ * S₂.transpose) + 1 := by abel
      _ = (2 * (Fintype.card K : ℤ)) • 1 + (1 : ℤ) • 1 := by rw [hgram, one_smul]
      _ = (2 * (Fintype.card K : ℤ) + 1) • 1 := by rw [← add_smul]
  have hM₂TM₂ : M₂.transpose * M₂ + M₁.transpose * M₁ = (2 * (Fintype.card K : ℤ) + 1) • 1 := by
    have hM₂T : M₂.transpose = 1 - S₂ := by
      dsimp only [M₂]
      rw [Matrix.transpose_add, Matrix.transpose_one, hS₂T, sub_eq_add_neg]
    have h1 : M₂.transpose * M₂ = 1 + S₂ * S₂.transpose := by
      rw [hM₂T, hS₂T]
      dsimp only [M₂]
      noncomm_ring
    have h2 : M₁.transpose * M₁ = S₁ * S₁.transpose := by
      dsimp only [M₁]
      rw [hS₁T, neg_mul, mul_neg]
    rw [h1, h2]
    calc
      1 + S₂ * S₂.transpose + S₁ * S₁.transpose
          = (S₁ * S₁.transpose + S₂ * S₂.transpose) + 1 := by abel
      _ = (2 * (Fintype.card K : ℤ)) • 1 + (1 : ℤ) • 1 := by rw [hgram, one_smul]
      _ = (2 * (Fintype.card K : ℤ) + 1) • 1 := by rw [← add_smul]
  have hMcomm : M₁ * M₂ = M₂ * M₁ := by
    dsimp only [M₁, M₂]
    rw [mul_add, add_mul, mul_one, one_mul, hcomm]
  have hMcommT : M₂.transpose * M₁.transpose = M₁.transpose * M₂.transpose := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hMcomm]
  let W : Matrix (Option K ⊕ Option K) (Option K ⊕ Option K) ℤ :=
    Matrix.fromBlocks M₁ M₂ (-M₂.transpose) M₁.transpose
  have hM₁_ent : ∀ i j, M₁ i j = -1 ∨ M₁ i j = 0 ∨ M₁ i j = 1 := by
    intro i j
    cases i with
    | none =>
      cases j with
      | none => right; left; rfl
      | some _ => right; right; rfl
    | some x =>
      cases j with
      | none => left; rfl
      | some y =>
        change a₁ (y - x) = -1 ∨ a₁ (y - x) = 0 ∨ a₁ (y - x) = 1
        by_cases h : y - x = 0
        · right; left; rw [h, ha₁_zero]
        · rcases (ha_pm1 (y - x) h).1 with h1 | h2
          · right; right; exact h1
          · left; exact h2
  have hM₂_ent : ∀ i j, M₂ i j = -1 ∨ M₂ i j = 0 ∨ M₂ i j = 1 := by
    intro i j
    cases i with
    | none =>
      cases j with
      | none =>
        right; right
        simp [M₂, S₂, border]
      | some _ =>
        right; right
        simp [M₂, S₂, border]
    | some x =>
      cases j with
      | none =>
        left
        simp [M₂, S₂, border]
      | some y =>
        by_cases hxy : x = y
        · subst hxy
          right; right
          simp [M₂, S₂, border, ha₂_zero]
        · have hsub : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
          have hval : M₂ (some x) (some y) = a₂ (y - x) := by
            simp [M₂, S₂, border, hxy]
          rw [hval]
          rcases (ha_pm1 (y - x) hsub).2 with h1 | h2
          · right; right; exact h1
          · left; exact h2
  refine ⟨W, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · exact hM₁_ent i j
    · exact hM₂_ent i j
    · simp only [W, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply]
      rcases hM₂_ent j i with h | h | h <;> simp [h]
    · exact hM₁_ent j i
  · dsimp only [W]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_neg, Matrix.transpose_transpose, mul_neg, neg_mul, neg_neg]
    have htr : -(M₁ * M₂) + M₂ * M₁ = 0 := by rw [hMcomm, neg_add_cancel]
    have hbl : -(M₂.transpose * M₁.transpose) + M₁.transpose * M₂.transpose = 0 := by
      rw [hMcommT, neg_add_cancel]
    rw [hM₁M₁T, htr, hbl, hM₂TM₂]
    rw [show (1 : Matrix (Option K ⊕ Option K) (Option K ⊕ Option K) ℤ) =
        Matrix.fromBlocks 1 0 0 1 from Matrix.fromBlocks_one.symm,
      Matrix.fromBlocks_smul, smul_zero]

end SzekeresWeighing

theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2_H2_R1.H1 := by
  classical
  intro q _hodd hlo _hpow4 hq4 hpow2
  obtain ⟨p, k, hp, hk, hpk⟩ := hpow2
  have : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let K := GaloisField p k
  have : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 * q - 1 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k (Nat.ne_of_gt hk), hpk]
  have hK8 : Fintype.card K % 8 = 5 := by omega
  obtain ⟨W₀, hW₀_ent, hW₀_mul⟩ := SzekeresWeighing.szekeres_exists_field K hK8
  have hcard_sum : Fintype.card (Option K ⊕ Option K) = 4 * q := by
    simp only [Fintype.card_sum, Fintype.card_option, hcardK]
    omega
  let e : Fin (4 * q) ≃ Option K ⊕ Option K := (Fintype.equivFinOfCardEq hcard_sum).symm
  let W : Matrix (Fin (4 * q)) (Fin (4 * q)) ℤ := fun i j => W₀ (e i) (e j)
  refine ⟨W, ?_, ?_⟩
  · intro i j
    exact hW₀_ent (e i) (e j)
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    dsimp only [W]
    have hsum : ∑ x : Fin (4 * q), W₀ (e i) (e x) * W₀ (e j) (e x) =
        ∑ y : Option K ⊕ Option K, W₀ (e i) y * W₀ (e j) y :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum]
    have hmul_entry := congrFun (congrFun hW₀_mul (e i)) (e j)
    rw [Matrix.mul_apply] at hmul_entry
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hmul_entry
    rw [hmul_entry]
    have hiff : e i = e j ↔ i = j := e.injective.eq_iff
    have h2r : (2 * (Fintype.card K : ℤ) + 1) = ((4 * q - 1 : ℕ) : ℤ) := by
      have h1 : 1 ≤ 4 * q := by omega
      have h2 : 1 ≤ 2 * q := by omega
      rw [hcardK, Nat.cast_sub h1, Nat.cast_sub h2]
      push_cast
      omega
    simp only [hiff, h2r]
