import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green68_R1_H2_R2_H1

open Finset

private def ev {p : ℕ} (x : Fin 4 → ZMod p) (h : (Fin 4 → ZMod p) × ZMod p) : ZMod p :=
  (∑ i : Fin 4, h.1 i * x i) + h.2

private def I {p : ℕ} (h : (Fin 4 → ZMod p) × ZMod p) (x : Fin 4 → ZMod p) : ℤ :=
  (1 : ℤ) - if ev x h = 0 then (p : ℤ) else 0

private lemma sum_zmod_I (p : ℕ) [Fact p.Prime] :
    (∑ c : ZMod p, ((1 : ℤ) - if c = 0 then (p : ℤ) else 0)) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, ZMod.card]
  have h0 : (∑ c : ZMod p, if c = 0 then (p : ℤ) else 0) = (p : ℤ) := by simp
  rw [h0]; simp

private lemma sum_zmod_I_cube (p : ℕ) [Fact p.Prime] :
    (∑ c : ZMod p, ((1 : ℤ) - if c = 0 then (p : ℤ) else 0) ^ 3) =
      -((p : ℤ) - 1) * ((p : ℤ) - 2) * (p : ℤ) := by
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p))]
  have hrest : (∑ c ∈ univ.erase (0 : ZMod p), ((1 : ℤ) - if c = 0 then (p : ℤ) else 0) ^ 3) =
      (p : ℤ) - 1 := by
    have hpt : ∀ c ∈ univ.erase (0 : ZMod p),
        ((1 : ℤ) - if c = 0 then (p : ℤ) else 0) ^ 3 = 1 := by
      intro c hc
      have hne : c ≠ 0 := (mem_erase.mp hc).1
      simp [hne]
    rw [sum_congr rfl hpt, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have hp : 1 ≤ p := Nat.Prime.one_le Fact.out
    simp only [nsmul_eq_mul, mul_one]
    omega
  rw [hrest]
  simp only [↓reduceIte]
  ring

private lemma sum_triple_diag (p : ℕ) [Fact p.Prime] (x : Fin 4 → ZMod p) :
    (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h x * I h x) =
      -((p : ℤ) - 1) * ((p : ℤ) - 2) * (p : ℤ) ^ 5 := by
  let e : ((Fin 4 → ZMod p) × ZMod p) ≃ ((Fin 4 → ZMod p) × ZMod p) :=
    { toFun := fun h => (h.1, ev x h)
      invFun := fun q => (q.1, q.2 - ∑ i : Fin 4, q.1 i * x i)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp [ev]
      right_inv := fun ⟨a, c⟩ => by ext <;> simp [ev] }
  have hrew : (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h x * I h x) =
      ∑ q : (Fin 4 → ZMod p) × ZMod p, ((1 : ℤ) - if q.2 = 0 then (p : ℤ) else 0) ^ 3 := by
    refine Fintype.sum_equiv e _ _ ?_
    intro h
    simp only [I, e, Equiv.coe_fn_mk]
    ring
  rw [hrew, Fintype.sum_prod_type]
  dsimp only
  simp_rw [sum_zmod_I_cube]
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [nsmul_eq_mul, Nat.cast_pow]
  ring

private lemma sum_two_distinct (p : ℕ) [Fact p.Prime] (x y : Fin 4 → ZMod p) (hxy : x ≠ y) :
    (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h x * I h y) = 0 := by
  have hex : ∃ i₀ : Fin 4, x i₀ ≠ y i₀ := by
    by_contra h; push Not at h; exact hxy (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let d : ZMod p := x i₀ - y i₀
  have hd : d ≠ 0 := sub_ne_zero.mpr hi₀
  let Sx (a : Fin 4 → ZMod p) : ZMod p := ∑ i ∈ univ.erase i₀, a i * x i
  let Sy (a : Fin 4 → ZMod p) : ZMod p := ∑ i ∈ univ.erase i₀, a i * y i
  have hev_x : ∀ (a : Fin 4 → ZMod p) (b : ZMod p),
      ev x (a, b) = a i₀ * x i₀ + Sx a + b := by
    intro a b; unfold ev; rw [← add_sum_erase _ _ (mem_univ i₀)]
  have hev_y : ∀ (a : Fin 4 → ZMod p) (b : ZMod p),
      ev y (a, b) = a i₀ * y i₀ + Sy a + b := by
    intro a b; unfold ev; rw [← add_sum_erase _ _ (mem_univ i₀)]
  have hSx_upd : ∀ (a : Fin 4 → ZMod p) (t : ZMod p), Sx (Function.update a i₀ t) = Sx a := by
    intro a t; apply sum_congr rfl; intro i hi; rw [Function.update_of_ne (mem_erase.mp hi).1]
  have hSy_upd : ∀ (a : Fin 4 → ZMod p) (t : ZMod p), Sy (Function.update a i₀ t) = Sy a := by
    intro a t; apply sum_congr rfl; intro i hi; rw [Function.update_of_ne (mem_erase.mp hi).1]
  let e : ((Fin 4 → ZMod p) × ZMod p) ≃ ((Fin 4 → ZMod p) × ZMod p) :=
    { toFun := fun h => (Function.update h.1 i₀ (ev x h), ev y h)
      invFun := fun q =>
        let t := d⁻¹ * ((q.1 i₀ - Sx q.1) - (q.2 - Sy q.1))
        (Function.update q.1 i₀ t, q.2 - Sy q.1 - t * y i₀)
      left_inv := fun ⟨a, b⟩ => by
        let a' := Function.update a i₀ (ev x (a, b))
        have h1 : Sx a' = Sx a := hSx_upd a _
        have h2 : Sy a' = Sy a := hSy_upd a _
        have ht : d⁻¹ * ((a' i₀ - Sx a') - (ev y (a, b) - Sy a')) = a i₀ := by
          have ha' : a' i₀ = ev x (a, b) := Function.update_self i₀ _ a
          rw [ha', h1, h2, hev_x a b, hev_y a b]
          have hsub : (a i₀ * x i₀ + Sx a + b - Sx a) - (a i₀ * y i₀ + Sy a + b - Sy a) =
              d * a i₀ := by dsimp only [d]; ring
          rw [hsub, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
        refine Prod.ext ?_ ?_
        · funext i
          by_cases hi : i = i₀
          · subst hi; simp only [Function.update_self]; dsimp only [a'] at ht
            simpa only [Function.update_self] using ht
          · simp [Function.update_of_ne hi]
        · change ev y (a, b) - Sy a' -
              d⁻¹ * ((a' i₀ - Sx a') - (ev y (a, b) - Sy a')) * y i₀ = b
          rw [ht, h2, hev_y a b]; ring
      right_inv := fun ⟨a', v⟩ => by
        let t := d⁻¹ * ((a' i₀ - Sx a') - (v - Sy a'))
        let a := Function.update a' i₀ t
        let b := v - Sy a' - t * y i₀
        have h1 : Sx a = Sx a' := hSx_upd a' t
        have h2 : Sy a = Sy a' := hSy_upd a' t
        have ha : a i₀ = t := Function.update_self i₀ t a'
        have hv : ev y (a, b) = v := by
          rw [hev_y a b, ha, h2]; dsimp only [b]; ring
        have hu : ev x (a, b) = a' i₀ := by
          rw [hev_x a b, ha, h1]
          have hmul : t * d = (a' i₀ - Sx a') - (v - Sy a') := by
            dsimp only [t]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
          dsimp only [b, d] at hmul ⊢; linear_combination hmul
        refine Prod.ext ?_ hv
        funext i
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self]; exact hu
        · simp [Function.update_of_ne hi] }
  have hrew : (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h x * I h y) =
      ∑ q : (Fin 4 → ZMod p) × ZMod p,
        (((1 : ℤ) - if q.1 i₀ = 0 then (p : ℤ) else 0) ^ 2) *
          ((1 : ℤ) - if q.2 = 0 then (p : ℤ) else 0) := by
    refine Fintype.sum_equiv e _ _ ?_
    intro h
    simp only [I, e, Equiv.coe_fn_mk, Function.update_self, sq]
  rw [hrew, Fintype.sum_prod_type]
  apply sum_eq_zero
  intro a' _
  dsimp only
  trans ((((1 : ℤ) - if a' i₀ = 0 then (p : ℤ) else 0) ^ 2) *
      ∑ y : ZMod p, ((1 : ℤ) - if y = 0 then (p : ℤ) else 0))
  · symm; rw [Finset.mul_sum]
  · rw [sum_zmod_I, mul_zero]

private lemma exists_nondeg_pair (p : ℕ) [Fact p.Prime]
    (x y z : Fin 4 → ZMod p) (_hxy : x ≠ y) (hxz : x ≠ z) (_hyz : y ≠ z)
    (hnc : ¬ Collinear (ZMod p) (({x, y, z} : Finset (Fin 4 → ZMod p)) : Set (Fin 4 → ZMod p))) :
    ∃ i₁ i₂ : Fin 4, i₁ ≠ i₂ ∧
      (x i₁ - z i₁) * (y i₂ - z i₂) - (x i₂ - z i₂) * (y i₁ - z i₁) ≠ 0 := by
  have hv1 : ∃ i₁ : Fin 4, x i₁ - z i₁ ≠ 0 := by
    by_contra h
    push Not at h
    exact hxz (funext fun i => sub_eq_zero.mp (h i))
  obtain ⟨i₁, hi₁⟩ := hv1
  let lam : ZMod p := (y i₁ - z i₁) * (x i₁ - z i₁)⁻¹
  have hw : ∃ i₂ : Fin 4, (y i₂ - z i₂) - lam * (x i₂ - z i₂) ≠ 0 := by
    by_contra h
    push Not at h
    apply hnc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨z, x - z, ?_⟩
    intro q hq
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨1, ?_⟩; funext i; simp
    · refine ⟨lam, ?_⟩
      funext i
      have hi := sub_eq_zero.mp (h i)
      simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination hi
    · refine ⟨0, ?_⟩; funext i; simp
  obtain ⟨i₂, hi₂⟩ := hw
  have hne : i₁ ≠ i₂ := by
    intro heq
    subst heq
    apply hi₂
    dsimp only [lam]
    rw [mul_assoc, inv_mul_cancel₀ hi₁, mul_one, sub_self]
  refine ⟨i₁, i₂, hne, ?_⟩
  have hfac : (x i₁ - z i₁) * (y i₂ - z i₂) - (x i₂ - z i₂) * (y i₁ - z i₁) =
      (x i₁ - z i₁) * ((y i₂ - z i₂) - lam * (x i₂ - z i₂)) := by
    dsimp only [lam]
    have hmul : (x i₁ - z i₁) * ((y i₁ - z i₁) * (x i₁ - z i₁)⁻¹) = y i₁ - z i₁ := by
      rw [mul_left_comm, mul_inv_cancel₀ hi₁, mul_one]
    linear_combination (x i₂ - z i₂) * hmul
  rw [hfac]
  exact mul_ne_zero hi₁ hi₂

private lemma sum_three_noncollinear (p : ℕ) [Fact p.Prime]
    (x y z : Fin 4 → ZMod p) (i₁ i₂ : Fin 4) (hne : i₁ ≠ i₂)
    (hdet : (x i₁ - z i₁) * (y i₂ - z i₂) - (x i₂ - z i₂) * (y i₁ - z i₁) ≠ 0) :
    (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h y * I h z) = 0 := by
  let v11 : ZMod p := x i₁ - z i₁
  let v12 : ZMod p := x i₂ - z i₂
  let v21 : ZMod p := y i₁ - z i₁
  let v22 : ZMod p := y i₂ - z i₂
  let Δ : ZMod p := v11 * v22 - v12 * v21
  have hΔ : Δ ≠ 0 := hdet
  let rest : Finset (Fin 4) := (univ.erase i₁).erase i₂
  have hi₂_mem : i₂ ∈ univ.erase i₁ := mem_erase.mpr ⟨hne.symm, mem_univ i₂⟩
  let R (w : Fin 4 → ZMod p) (a : Fin 4 → ZMod p) : ZMod p := ∑ i ∈ rest, a i * w i
  have hev_split : ∀ (w : Fin 4 → ZMod p) (a : Fin 4 → ZMod p) (b : ZMod p),
      ev w (a, b) = a i₁ * w i₁ + a i₂ * w i₂ + R w a + b := by
    intro w a b
    unfold ev
    rw [← add_sum_erase _ _ (mem_univ i₁), ← add_sum_erase _ _ hi₂_mem]
    dsimp only [R, rest]
    ring
  have hR_upd : ∀ (w : Fin 4 → ZMod p) (a : Fin 4 → ZMod p) (t₁ t₂ : ZMod p),
      R w (Function.update (Function.update a i₁ t₁) i₂ t₂) = R w a := by
    intro w a t₁ t₂
    apply sum_congr rfl
    intro i hi
    have h2 : i ≠ i₂ := (mem_erase.mp hi).1
    have h1 : i ≠ i₁ := (mem_erase.mp (mem_erase.mp hi).2).1
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  let e : ((Fin 4 → ZMod p) × ZMod p) ≃ ((Fin 4 → ZMod p) × ZMod p) :=
    { toFun := fun h =>
        (Function.update (Function.update h.1 i₁ (ev x h)) i₂ (ev y h), ev z h)
      invFun := fun q =>
        let d1 := (q.1 i₁ - R x q.1) - (q.2 - R z q.1)
        let d2 := (q.1 i₂ - R y q.1) - (q.2 - R z q.1)
        let t1 := Δ⁻¹ * (d1 * v22 - d2 * v12)
        let t2 := Δ⁻¹ * (v11 * d2 - v21 * d1)
        (Function.update (Function.update q.1 i₁ t1) i₂ t2,
          q.2 - R z q.1 - t1 * z i₁ - t2 * z i₂)
      left_inv := fun ⟨a, b⟩ => by
        let a' := Function.update (Function.update a i₁ (ev x (a, b))) i₂ (ev y (a, b))
        have hRx : R x a' = R x a := hR_upd x a _ _
        have hRy : R y a' = R y a := hR_upd y a _ _
        have hRz : R z a' = R z a := hR_upd z a _ _
        have ha'1 : a' i₁ = ev x (a, b) := by
          dsimp only [a']; rw [Function.update_of_ne hne, Function.update_self]
        have ha'2 : a' i₂ = ev y (a, b) := by
          dsimp only [a']; rw [Function.update_self]
        let d1 := (a' i₁ - R x a') - (ev z (a, b) - R z a')
        let d2 := (a' i₂ - R y a') - (ev z (a, b) - R z a')
        have hd1 : d1 = a i₁ * v11 + a i₂ * v12 := by
          dsimp only [d1]; rw [ha'1, hRx, hRz, hev_split x a b, hev_split z a b]
          dsimp only [R, v11, v12]; ring
        have hd2 : d2 = a i₁ * v21 + a i₂ * v22 := by
          dsimp only [d2]; rw [ha'2, hRy, hRz, hev_split y a b, hev_split z a b]
          dsimp only [R, v21, v22]; ring
        have ht1 : Δ⁻¹ * (d1 * v22 - d2 * v12) = a i₁ := by
          rw [hd1, hd2]
          have hnum : (a i₁ * v11 + a i₂ * v12) * v22 - (a i₁ * v21 + a i₂ * v22) * v12 =
              Δ * a i₁ := by dsimp only [Δ]; ring
          rw [hnum, ← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
        have ht2 : Δ⁻¹ * (v11 * d2 - v21 * d1) = a i₂ := by
          rw [hd1, hd2]
          have hnum : v11 * (a i₁ * v21 + a i₂ * v22) - v21 * (a i₁ * v11 + a i₂ * v12) =
              Δ * a i₂ := by dsimp only [Δ]; ring
          rw [hnum, ← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
        refine Prod.ext ?_ ?_
        · funext i
          by_cases h2 : i = i₂
          · subst h2
            simp only [Function.update_self]
            dsimp only [a', d1, d2] at ht2
            simpa only [Function.update_self] using ht2
          · by_cases h1 : i = i₁
            · subst h1
              simp only [Function.update_of_ne h2, Function.update_self]
              dsimp only [a', d1, d2] at ht1
              simpa only [Function.update_of_ne h2, Function.update_self] using ht1
            · simp only [Function.update_of_ne h2, Function.update_of_ne h1]
        · change ev z (a, b) - R z a' -
              Δ⁻¹ * (d1 * v22 - d2 * v12) * z i₁ -
              Δ⁻¹ * (v11 * d2 - v21 * d1) * z i₂ = b
          rw [ht1, ht2, hRz, hev_split z a b]
          dsimp only [R]; ring
      right_inv := fun ⟨a', r3⟩ => by
        let d1 := (a' i₁ - R x a') - (r3 - R z a')
        let d2 := (a' i₂ - R y a') - (r3 - R z a')
        let t1 := Δ⁻¹ * (d1 * v22 - d2 * v12)
        let t2 := Δ⁻¹ * (v11 * d2 - v21 * d1)
        let a := Function.update (Function.update a' i₁ t1) i₂ t2
        let b := r3 - R z a' - t1 * z i₁ - t2 * z i₂
        have hRx : R x a = R x a' := hR_upd x a' t1 t2
        have hRy : R y a = R y a' := hR_upd y a' t1 t2
        have hRz : R z a = R z a' := hR_upd z a' t1 t2
        have ha1 : a i₁ = t1 := by
          dsimp only [a]; rw [Function.update_of_ne hne, Function.update_self]
        have ha2 : a i₂ = t2 := by
          dsimp only [a]; rw [Function.update_self]
        have heq1 : t1 * v11 + t2 * v12 = d1 := by
          have hmul : Δ * (t1 * v11 + t2 * v12) = Δ * d1 := by
            have h1 : Δ * t1 = d1 * v22 - d2 * v12 := by
              dsimp only [t1]; rw [← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]
            have h2 : Δ * t2 = v11 * d2 - v21 * d1 := by
              dsimp only [t2]; rw [← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]
            dsimp only [Δ]
            linear_combination v11 * h1 + v12 * h2
          exact mul_left_cancel₀ hΔ hmul
        have heq2 : t1 * v21 + t2 * v22 = d2 := by
          have hmul : Δ * (t1 * v21 + t2 * v22) = Δ * d2 := by
            have h1 : Δ * t1 = d1 * v22 - d2 * v12 := by
              dsimp only [t1]; rw [← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]
            have h2 : Δ * t2 = v11 * d2 - v21 * d1 := by
              dsimp only [t2]; rw [← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]
            dsimp only [Δ]
            linear_combination v21 * h1 + v22 * h2
          exact mul_left_cancel₀ hΔ hmul
        have hz : ev z (a, b) = r3 := by
          rw [hev_split z a b, ha1, ha2, hRz]; dsimp only [b, R]; ring
        have hx : ev x (a, b) = a' i₁ := by
          rw [hev_split x a b, ha1, ha2, hRx]
          dsimp only [b, d1, R, v11, v12] at heq1 ⊢
          linear_combination heq1
        have hy : ev y (a, b) = a' i₂ := by
          rw [hev_split y a b, ha1, ha2, hRy]
          dsimp only [b, d2, R, v21, v22] at heq2 ⊢
          linear_combination heq2
        refine Prod.ext ?_ hz
        funext i
        by_cases h2 : i = i₂
        · subst h2; simp only [Function.update_self]; exact hy
        · by_cases h1 : i = i₁
          · subst h1
            simp only [Function.update_of_ne h2, Function.update_self]
            exact hx
          · simp only [Function.update_of_ne h2, Function.update_of_ne h1] }
  have hrew : (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h y * I h z) =
      ∑ q : (Fin 4 → ZMod p) × ZMod p,
        ((1 : ℤ) - if q.1 i₁ = 0 then (p : ℤ) else 0) *
          ((1 : ℤ) - if q.1 i₂ = 0 then (p : ℤ) else 0) *
          ((1 : ℤ) - if q.2 = 0 then (p : ℤ) else 0) := by
    refine Fintype.sum_equiv e _ _ ?_
    intro h
    simp only [I, e, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hne]
  rw [hrew, Fintype.sum_prod_type]
  apply sum_eq_zero
  intro a' _
  dsimp only
  trans (((1 : ℤ) - if a' i₁ = 0 then (p : ℤ) else 0) *
      ((1 : ℤ) - if a' i₂ = 0 then (p : ℤ) else 0) *
      ∑ y : ZMod p, ((1 : ℤ) - if y = 0 then (p : ℤ) else 0))
  · symm; rw [Finset.mul_sum]
  · rw [sum_zmod_I, mul_zero]

private lemma solve_H1 :
    ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 4 → ZMod p)),
      Green68.MeetsLinesInAtMost 2 A →
      let D := fun h : (Fin 4 → ZMod p) × ZMod p =>
        ∑ x ∈ A, ((1 : ℤ) - if (∑ i : Fin 4, h.1 i * x i) + h.2 = 0 then (p : ℤ) else 0)
      (∑ h, D h ^ 3) = -((p : ℤ) - 1) * ((p : ℤ) - 2) * (p : ℤ) ^ 5 * (A.card : ℤ) := by
  intro p _ A hcap D
  have hexp : ∀ h : (Fin 4 → ZMod p) × ZMod p,
      D h ^ 3 = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, I h x * I h y * I h z := by
    intro h
    dsimp only [D, I, ev]
    rw [pow_three, ← mul_assoc, sum_mul_sum, sum_mul]
    apply sum_congr rfl; intro x _
    rw [sum_mul]
    apply sum_congr rfl; intro y _
    rw [mul_sum]
    rfl
  simp_rw [hexp]
  rw [sum_comm]
  have hinner : ∀ x ∈ A,
      (∑ h : (Fin 4 → ZMod p) × ZMod p, ∑ y ∈ A, ∑ z ∈ A, I h x * I h y * I h z) =
        -((p : ℤ) - 1) * ((p : ℤ) - 2) * (p : ℤ) ^ 5 := by
    intro x hx
    rw [sum_comm]
    have hstep : ∀ y ∈ A,
        (∑ h : (Fin 4 → ZMod p) × ZMod p, ∑ z ∈ A, I h x * I h y * I h z) =
          if y = x then -((p : ℤ) - 1) * ((p : ℤ) - 2) * (p : ℤ) ^ 5 else 0 := by
      intro y hy
      rw [sum_comm]
      by_cases hyx : y = x
      · rw [hyx, if_pos rfl, ← add_sum_erase _ _ hx]
        have hrest : (∑ z ∈ A.erase x, ∑ h : (Fin 4 → ZMod p) × ZMod p,
            I h x * I h x * I h z) = 0 := by
          apply sum_eq_zero
          intro z hz
          exact sum_two_distinct p x z (mem_erase.mp hz).1.symm
        rw [hrest, add_zero, sum_triple_diag p x]
      · rw [if_neg hyx]
        apply sum_eq_zero
        intro z hz
        by_cases hzx : z = x
        · rw [hzx]
          have hcomm : (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h y * I h x) =
              ∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h x * I h y := by
            apply sum_congr rfl; intro h _; ring
          rw [hcomm]
          exact sum_two_distinct p x y (Ne.symm hyx)
        · by_cases hzy : z = y
          · rw [hzy]
            have hcomm : (∑ h : (Fin 4 → ZMod p) × ZMod p, I h x * I h y * I h y) =
                ∑ h : (Fin 4 → ZMod p) × ZMod p, I h y * I h y * I h x := by
              apply sum_congr rfl; intro h _; ring
            rw [hcomm]
            exact sum_two_distinct p y x hyx
          · have hsub : ({x, y, z} : Finset (Fin 4 → ZMod p)) ⊆ A := by
              intro w hw
              simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;> assumption
            have hcard : ({x, y, z} : Finset (Fin 4 → ZMod p)).card = 3 := by
              rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
              · simp [Ne.symm hzy]
              · simp [Ne.symm hyx, Ne.symm hzx]
            have hnc := hcap {x, y, z} hsub hcard
            obtain ⟨i₁, i₂, hne, hdet⟩ :=
              exists_nondeg_pair p x y z (Ne.symm hyx) (Ne.symm hzx) (Ne.symm hzy) hnc
            exact sum_three_noncollinear p x y z i₁ i₂ hne hdet
    rw [sum_congr rfl hstep]
    simp [hx]
  rw [sum_congr rfl hinner, sum_const, nsmul_eq_mul, mul_comm]

end OMA.P_Green68_R1_H2_R2_H1

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R1_H2_R2.H1 :=
  OMA.P_Green68_R1_H2_R2_H1.solve_H1
