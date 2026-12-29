import OMAStatements.S_mo_84165_c2

namespace OMA.P_mo_84165_c2

open MvPolynomial OMA.S_mo_84165_c2
open scoped LinearAlgebra.Projectivization LaurentPolynomial

/-! ### Points -/

lemma eval_F (z : Fin 5 → ℂ) (l : ℂˣ) : eval z (fibre F l) =
    z 0 ^ 5 + z 1 ^ 5 + z 2 ^ 5 + z 3 ^ 5 + z 4 ^ 5 - 5 * l * (z 0 * z 1 * z 2 * z 3 * z 4) := by
  have h : LaurentPolynomial.eval₂ (RingHom.id ℂ) l (LaurentPolynomial.T 1) = (l : ℂ) := by
    rw [LaurentPolynomial.eval₂_T]; simp
  simp [fibre, F, Fin.sum_univ_five, Fin.prod_univ_five, h]

lemma F_eq : F = X 0 ^ 5 + X 1 ^ 5 + X 2 ^ 5 + X 3 ^ 5 + X 4 ^ 5 -
    5 * C (LaurentPolynomial.T 1) * (X 0 * X 1 * X 2 * X 3 * X 4) := by
  have h1 : (∑ i, X i ^ 5 : P) = _ := Fin.sum_univ_five _
  have h2 : (∏ i, X i : P) = _ := Fin.prod_univ_five _
  rw [F, h1, h2]

lemma G_eq : G = C (LaurentPolynomial.T (-1)) * X 0 ^ 5 +
    (X 1 ^ 5 + X 2 ^ 5 + X 3 ^ 5 + X 4 ^ 5) - 5 * (X 0 * X 1 * X 2 * X 3 * X 4) := by
  have h1 : (∑ i : Fin 4, X i.succ ^ 5 : P) = _ := Fin.sum_univ_four _
  have h2 : (∏ i, X i : P) = _ := Fin.prod_univ_five _
  rw [G, h1, h2]
  rfl

lemma fibre_G (l : ℂˣ) : fibre G l =
    C ((l : ℂ)⁻¹) * X 0 ^ 5 + (X 1 ^ 5 + X 2 ^ 5 + X 3 ^ 5 + X 4 ^ 5) -
      C 5 * (X 0 * X 1 * X 2 * X 3 * X 4) := by
  have h : LaurentPolynomial.eval₂ (RingHom.id ℂ) l (LaurentPolynomial.T (-1)) = (l : ℂ)⁻¹ := by
    rw [LaurentPolynomial.eval₂_T]; simp
  have h5 : (C 5 : MvPolynomial (Fin 5) ℂ) = 5 := map_ofNat C 5
  simp only [fibre, G_eq, map_add, map_sub, map_mul, map_pow, map_C, map_X, h, h5, map_ofNat]

lemma eval_G (z : Fin 5 → ℂ) (l : ℂˣ) : eval z (fibre G l) =
    (l : ℂ)⁻¹ * z 0 ^ 5 + (z 1 ^ 5 + z 2 ^ 5 + z 3 ^ 5 + z 4 ^ 5)
      - 5 * (z 0 * z 1 * z 2 * z 3 * z 4) := by
  simp [fibre_G]

lemma mem_F (z : Fin 5 → ℂ) (hz : z ≠ 0) (l : ℂˣ) :
    (Projectivization.mk ℂ z hz, l) ∈ points F ↔ eval z (fibre F l) = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz
  have h : ∀ i, (Projectivization.mk ℂ z hz).rep i = a * z i := fun i => by rw [← ha]; rfl
  have e : eval (Projectivization.mk ℂ z hz).rep (fibre F l) = a ^ 5 * eval z (fibre F l) := by
    simp only [eval_F, h]; ring
  change eval (Projectivization.mk ℂ z hz).rep (fibre F l) = 0 ↔ _
  rw [e]; simp

lemma mem_G (z : Fin 5 → ℂ) (hz : z ≠ 0) (l : ℂˣ) :
    (Projectivization.mk ℂ z hz, l) ∈ points G ↔ eval z (fibre G l) = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz
  have h : ∀ i, (Projectivization.mk ℂ z hz).rep i = a * z i := fun i => by rw [← ha]; rfl
  have e : eval (Projectivization.mk ℂ z hz).rep (fibre G l) = a ^ 5 * eval z (fibre G l) := by
    simp only [eval_G, h]; ring
  change eval (Projectivization.mk ℂ z hz).rep (fibre G l) = 0 ↔ _
  rw [e]; simp

lemma scale_apply (u : ℂˣ) (z : Fin 5 → ℂ) (i : Fin 5) :
    scale u z i = (if i = 0 then (u : ℂ) else 1) * z i := by
  by_cases h : i = 0
  · subst h; simp [scale, LinearEquiv.smulOfUnit, Units.smul_def]
  · simp [scale, LinearEquiv.smulOfUnit, h]

lemma scaleP_mk (u : ℂˣ) (z : Fin 5 → ℂ) (hz : z ≠ 0) :
    scaleP u (Projectivization.mk ℂ z hz) =
      Projectivization.mk ℂ (scale u z) (by simpa using hz) := rfl

lemma scaleP_mul (u v : ℂˣ) (x : ℙ ℂ (Fin 5 → ℂ)) : scaleP u (scaleP v x) = scaleP (u * v) x := by
  induction x using Projectivization.ind with
  | h z hz =>
    simp only [scaleP_mk]
    congr 1
    funext i
    simp only [scale_apply]
    split_ifs <;> simp [mul_assoc]

lemma scaleP_one (x : ℙ ℂ (Fin 5 → ℂ)) : scaleP 1 x = x := by
  induction x using Projectivization.ind with
  | h z hz =>
    simp only [scaleP_mk]
    congr 1
    funext i
    simp [scale_apply]

lemma mem_quot (x : ℙ ℂ (Fin 5 → ℂ)) (s : ℂˣ) :
    (scaleP s x, s ^ 5) ∈ points G ↔ (x, s) ∈ points F := by
  induction x using Projectivization.ind with
  | h z hz =>
    rw [scaleP_mk, mem_G, mem_F, eval_G, eval_F]
    have hs : (s : ℂ) ≠ 0 := s.ne_zero
    have : ((s ^ 5 : ℂˣ) : ℂ)⁻¹ * (s * z 0) ^ 5 = z 0 ^ 5 := by
      push_cast; field_simp
    simp only [scale_apply]
    simp only [if_true, one_mul, show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide, if_false]
    rw [this]
    constructor <;> intro h <;> linear_combination h

lemma mem_act (α : ℂˣ) (hα : α ^ 5 = 1) (x : ℙ ℂ (Fin 5 → ℂ)) (s : ℂˣ) :
    (scaleP α⁻¹ x, α * s) ∈ points F ↔ (x, s) ∈ points F := by
  rw [← mem_quot, ← mem_quot x s, scaleP_mul, mul_pow, hα, one_mul]
  simp [mul_comm α s]

/-! ### Smoothness -/

lemma pderiv_G (z : Fin 5 → ℂ) (l : ℂˣ) (i : Fin 5) :
    z i * eval z (pderiv i (fibre G l)) =
      5 * ((if i = 0 then (l : ℂ)⁻¹ else 1) * z i ^ 5 - z 0 * z 1 * z 2 * z 3 * z 4) := by
  rw [fibre_G]
  fin_cases i <;> simp [pderiv_X] <;> ring

lemma smooth (l : ℂˣ) : (∀ z : Fin 5 → ℂ, z ≠ 0 → eval z (fibre G l) = 0 →
      ∃ i, eval z (pderiv i (fibre G l)) ≠ 0) ↔ l ≠ 1 := by
  constructor
  · rintro h rfl
    obtain ⟨i, hi⟩ := h (fun _ => 1) (fun h => one_ne_zero (congrFun h 0)) (by
      rw [eval_G]; norm_num)
    apply hi
    have := pderiv_G (fun _ => 1) 1 i
    simpa using this
  · intro hl z hz _
    by_contra hcon
    push Not at hcon
    have h := fun i => pderiv_G z l i
    simp only [hcon, mul_zero] at h
    have hl0 : (l : ℂ) ≠ 0 := l.ne_zero
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    simp only [if_true, one_mul, show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide, if_false] at h0 h1 h2 h3 h4
    generalize hq : z 0 * z 1 * z 2 * z 3 * z 4 = q at h0 h1 h2 h3 h4
    have e0 : z 0 ^ 5 = l * q := by
      field_simp at h0; linear_combination -h0 / 5
    have e1 : z 1 ^ 5 = q := by linear_combination -h1 / 5
    have e2 : z 2 ^ 5 = q := by linear_combination -h2 / 5
    have e3 : z 3 ^ 5 = q := by linear_combination -h3 / 5
    have e4 : z 4 ^ 5 = q := by linear_combination -h4 / 5
    have hprod : q ^ 5 = l * q ^ 5 := by
      calc q ^ 5 = z 0 ^ 5 * z 1 ^ 5 * z 2 ^ 5 * z 3 ^ 5 * z 4 ^ 5 := by rw [← hq]; ring
        _ = l * q ^ 5 := by rw [e0, e1, e2, e3, e4]; ring
    by_cases hq0 : q = 0
    · apply hz
      funext i
      rw [hq0] at e0 e1 e2 e3 e4
      fin_cases i
      · exact pow_eq_zero_iff (n := 5) (by norm_num) |>.1 (by simpa using e0)
      · exact pow_eq_zero_iff (n := 5) (by norm_num) |>.1 e1
      · exact pow_eq_zero_iff (n := 5) (by norm_num) |>.1 e2
      · exact pow_eq_zero_iff (n := 5) (by norm_num) |>.1 e3
      · exact pow_eq_zero_iff (n := 5) (by norm_num) |>.1 e4
    · apply hl
      apply Units.ext
      have : q ^ 5 ≠ 0 := pow_ne_zero _ hq0
      apply mul_right_cancel₀ this
      rw [← hprod]; simp

/-! ### Coordinate rings -/

lemma Tu_zpow (n : ℤ) : ((Tu ^ n : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = LaurentPolynomial.T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, LaurentPolynomial.T_add]; rfl
  | pred n ih => rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, LaurentPolynomial.T_add]; rfl

lemma subst_C (u : ℂ[T;T⁻¹]ˣ) (v r : ℂ[T;T⁻¹]) :
    subst u v (C r) = C (LaurentPolynomial.eval₂ LaurentPolynomial.C u r) := by
  simp [subst]

lemma subst_CC (u : ℂ[T;T⁻¹]ˣ) (v : ℂ[T;T⁻¹]) (c : ℂ) :
    subst u v (C (LaurentPolynomial.C c)) = C (LaurentPolynomial.C c) := by
  rw [subst_C, LaurentPolynomial.eval₂_C]

lemma subst_T (u : ℂ[T;T⁻¹]ˣ) (v : ℂ[T;T⁻¹]) (n : ℤ) :
    subst u v (C (LaurentPolynomial.T n)) = C ((u ^ n : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) := by
  rw [subst_C, LaurentPolynomial.eval₂_T]

lemma subst_X (u : ℂ[T;T⁻¹]ˣ) (v : ℂ[T;T⁻¹]) (i : Fin 5) :
    subst u v (X i) = (if i = 0 then C v else 1) * X i := by
  by_cases h : i = 0
  · subst h; simp [subst]
  · simp [subst, h]

/-- The monomial `c T^n X^m`. -/
noncomputable def mon (c : ℂ) (n : ℤ) (m : Fin 5 → ℕ) : P :=
  C (LaurentPolynomial.C c) * C (LaurentPolynomial.T n) *
    (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 * X 3 ^ m 3 * X 4 ^ m 4)

lemma mon_induction {M : P → Prop} (h : ∀ c n m, M (mon c n m))
    (hadd : ∀ p q, M p → M q → M (p + q)) (p : P) : M p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => exact hadd p q hp hq
  | monomial m r =>
    induction r using LaurentPolynomial.induction_on' with
    | add r s hr hs => rw [map_add]; exact hadd _ _ hr hs
    | C_mul_T n c =>
      convert h c n m using 1
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_five, map_mul, mon]

lemma subst_mon (u : ℂ[T;T⁻¹]ˣ) (v : ℂ[T;T⁻¹]) (c : ℂ) (n : ℤ) (m : Fin 5 → ℕ) :
    subst u v (mon c n m) = C (LaurentPolynomial.C c) * C ((u ^ n : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) *
      C v ^ m 0 * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 * X 3 ^ m 3 * X 4 ^ m 4) := by
  simp only [mon, map_mul, map_pow, subst_CC, subst_T, subst_X]
  simp only [if_true, one_mul, show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      show (3 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide, if_false]
  ring

lemma act_mon (α : ℂˣ) (c : ℂ) (n : ℤ) (m : Fin 5 → ℕ) :
    actRing α (mon c n m) =
      C (LaurentPolynomial.C ((α ^ (n - m 0) : ℂˣ) : ℂ)) * mon c n m := by
  rw [actRing, subst_mon, mul_zpow, Units.val_mul, Tu_zpow, ← map_zpow, zpow_sub, mon]
  simp only [Units.coe_map, Units.val_mul, map_mul, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
    map_pow]
  change _ * (C (LaurentPolynomial.C _) * _) * _ * _ = _
  ring

lemma quot_mon (c : ℂ) (k : ℤ) (m : Fin 5 → ℕ) :
    quotRing (mon c k m) = mon c (5 * k + m 0) m := by
  have : (Tu ^ 5) ^ k = Tu ^ (5 * k) := by rw [zpow_mul]; rfl
  rw [quotRing, subst_mon, this, Tu_zpow, mon, LaurentPolynomial.T_add, map_mul, ← map_pow,
    LaurentPolynomial.T_pow]
  simp only [mul_one]
  ring

lemma act_quot (α : ℂˣ) (hα : α ^ 5 = 1) (p : P) : actRing α (quotRing p) = quotRing p := by
  induction p using mon_induction with
  | h c n m =>
    rw [quot_mon, act_mon, add_sub_cancel_right, zpow_mul]
    have : α ^ (5 : ℤ) = 1 := by exact_mod_cast hα
    simp [this]
  | hadd p q hp hq => simp only [map_add, hp, hq]

lemma quot_G : quotRing G = F := by
  have h0 : (C (LaurentPolynomial.T (-1)) : P) * X 0 ^ 5 = mon 1 (-1) ![5, 0, 0, 0, 0] := by
    simp [mon]
  have h1 : quotRing (C (LaurentPolynomial.T (-1)) * X 0 ^ 5) = X 0 ^ 5 := by
    rw [h0, quot_mon]; simp [mon]
  have hX : ∀ i : Fin 5, i ≠ 0 → quotRing (X i) = X i := fun i hi => by
    rw [quotRing, subst_X, if_neg hi, one_mul]
  have hX0 : quotRing (X 0) = C (LaurentPolynomial.T 1) * X 0 := by
    rw [quotRing, subst_X, if_pos rfl]
  rw [G_eq, map_sub, map_add, h1, F_eq]
  simp only [map_add, map_pow, map_mul, map_ofNat, hX0, hX 1 (by decide), hX 2 (by decide),
    hX 3 (by decide), hX 4 (by decide)]
  ring

lemma act_F (α : ℂˣ) (hα : α ^ 5 = 1) : actRing α F = F := by
  rw [← quot_G, act_quot α hα]

lemma eval₂_injective :
    Function.Injective (LaurentPolynomial.eval₂ (LaurentPolynomial.C : ℂ →+* ℂ[T;T⁻¹]) (Tu ^ 5)) := by
  let g : ℤ →+ ℤ := AddMonoidHom.mulLeft 5
  have hg : Function.Injective g := fun a b h => by
    have : (5 : ℤ) * a = 5 * b := h
    omega
  have key : ∀ r, LaurentPolynomial.eval₂ (LaurentPolynomial.C : ℂ →+* ℂ[T;T⁻¹]) (Tu ^ 5) r =
      AddMonoidAlgebra.mapDomain g r := by
    intro r
    induction r using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq, AddMonoidAlgebra.mapDomain_add]
    | C_mul_T n a =>
      have : (Tu ^ 5) ^ n = Tu ^ (5 * n) := by rw [zpow_mul]; rfl
      rw [LaurentPolynomial.eval₂_C_mul_T, this, Tu_zpow, ← LaurentPolynomial.single_eq_C_mul_T,
        ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapDomain_single]
      rfl
  intro a b h
  rw [key, key] at h
  exact AddMonoidAlgebra.mapDomain_injective hg h

lemma quot_injective : Function.Injective quotRing := by
  have key : ∀ p, subst Tu (LaurentPolynomial.T (-1)) (quotRing p) =
      map (LaurentPolynomial.eval₂ LaurentPolynomial.C (Tu ^ 5)) p := by
    intro p
    induction p using mon_induction with
    | hadd p q hp hq => simp only [map_add, hp, hq]
    | h c n m =>
      have : (Tu ^ 5) ^ n = Tu ^ (5 * n) := by rw [zpow_mul]; rfl
      rw [quot_mon, subst_mon, Tu_zpow, mon]
      simp only [map_mul, map_pow, map_C, map_X, LaurentPolynomial.eval₂_C,
        LaurentPolynomial.eval₂_T, this, Tu_zpow]
      rw [mul_assoc (C (LaurentPolynomial.C c)), ← map_pow, ← map_mul, LaurentPolynomial.T_pow,
        ← LaurentPolynomial.T_add]
      congr 4
      ring
  intro a b h
  apply map_injective _ eval₂_injective
  rw [← key, ← key, h]

lemma exists_root : ∃ ζ : ℂˣ, IsPrimitiveRoot ζ 5 := by
  have h := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  exact ⟨(h.isUnit (by norm_num)).unit, h.isUnit_unit (by norm_num)⟩

lemma average (ζ : ℂˣ) (hζ : IsPrimitiveRoot ζ 5) (p : P) :
    ∃ q, ∑ j ∈ Finset.range 5, actRing (ζ ^ j) p = quotRing q := by
  induction p using mon_induction with
  | hadd p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by simp only [map_add, Finset.sum_add_distrib, ha, hb]⟩
  | h c n m =>
    simp only [act_mon, ← Finset.sum_mul, ← map_sum]
    by_cases hd : (5 : ℤ) ∣ n - m 0
    · obtain ⟨k, hk⟩ := hd
      refine ⟨C (LaurentPolynomial.C 5) * mon c k m, ?_⟩
      have h5 : ζ ^ (5 : ℤ) = 1 := by exact_mod_cast hζ.pow_eq_one
      have e : ∀ j ∈ Finset.range 5, (((ζ ^ j) ^ (n - m 0) : ℂˣ) : ℂ) = 1 := fun j _ => by
        
        have : (ζ ^ j) ^ (5 : ℤ) = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, h5, one_zpow]
        rw [hk, zpow_mul, this]; simp
      rw [Finset.sum_congr rfl e, map_mul, quot_mon, ← hk, sub_add_cancel, quotRing, subst_CC]
      simp
    · refine ⟨0, ?_⟩
      have hne : ((ζ ^ (n - m 0) : ℂˣ) : ℂ) ≠ 1 := fun h =>
        hd (by exact_mod_cast (hζ.zpow_eq_one_iff_dvd _).1 (Units.ext h))
      have e : ∀ j ∈ Finset.range 5, (((ζ ^ j) ^ (n - m 0) : ℂˣ) : ℂ) =
          ((ζ ^ (n - m 0) : ℂˣ) : ℂ) ^ j := fun j _ => by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
          mul_comm]
      have h1 : ((ζ ^ (n - m 0) : ℂˣ) : ℂ) ^ 5 = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
        have h5 : ζ ^ ((5 : ℕ) : ℤ) = 1 := by exact_mod_cast hζ.pow_eq_one
        rw [h5]; simp
      rw [Finset.sum_congr rfl e, geom_sum_eq hne, h1]
      simp

lemma fifth (p : P) : C (LaurentPolynomial.C (5⁻¹ : ℂ)) * (5 * p) = p := by
  have : (5 : P) = C (LaurentPolynomial.C 5) := (map_ofNat C 5).symm.trans (congrArg C (map_ofNat LaurentPolynomial.C 5).symm)
  rw [this, ← mul_assoc, ← map_mul, ← map_mul]
  norm_num

lemma quot_mem (a : P) : quotRing a ∈ Ideal.span {F} ↔ a ∈ Ideal.span {G} := by
  simp only [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨h, hh⟩
    obtain ⟨ζ, hζ⟩ := exists_root
    obtain ⟨q, hq⟩ := average ζ hζ h
    have e : ∀ j ∈ Finset.range 5, actRing (ζ ^ j) (quotRing a) = F * actRing (ζ ^ j) h := by
      intro j _
      have hj : (ζ ^ j) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      rw [hh, map_mul, act_F _ hj]
    have e' : ∀ j ∈ Finset.range 5, actRing (ζ ^ j) (quotRing a) = quotRing a := by
      intro j _
      have hj : (ζ ^ j) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      exact act_quot _ hj a
    have s := Finset.sum_congr rfl e
    rw [Finset.sum_congr rfl e', ← Finset.mul_sum, hq, ← quot_G, ← map_mul] at s
    have s' : quotRing (5 * a) = quotRing (G * q) := by
      rw [← s, map_mul, map_ofNat]; simp
    have := quot_injective s'
    refine ⟨C (LaurentPolynomial.C (5⁻¹ : ℂ)) * q, ?_⟩
    rw [← fifth a, this]; ring
  · rintro ⟨h, rfl⟩
    exact ⟨quotRing h, by rw [map_mul, quot_G]⟩

lemma act_ideal (α : ℂˣ) (hα : α ^ 5 = 1) (p : P) (hp : p ∈ Ideal.span {F}) :
    actRing α p ∈ Ideal.span {F} := by
  rw [Ideal.mem_span_singleton] at *
  obtain ⟨h, rfl⟩ := hp
  exact ⟨actRing α h, by rw [map_mul, act_F α hα]⟩

lemma invariants (b : P) : (∀ α ∈ rootsOfUnity 5 ℂ, actRing α b - b ∈ Ideal.span {F}) ↔
      ∃ a : P, b - quotRing a ∈ Ideal.span {F} := by
  constructor
  · intro h
    obtain ⟨ζ, hζ⟩ := exists_root
    obtain ⟨q, hq⟩ := average ζ hζ b
    have s : ∑ j ∈ Finset.range 5, (actRing (ζ ^ j) b - b) ∈ Ideal.span {F} := by
      refine Ideal.sum_mem _ fun j _ => h _ ?_
      rw [mem_rootsOfUnity, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [Finset.sum_sub_distrib, hq] at s
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] at s
    refine ⟨C (LaurentPolynomial.C (5⁻¹ : ℂ)) * q, ?_⟩
    have := Ideal.mul_mem_left (Ideal.span {F}) (-C (LaurentPolynomial.C (5⁻¹ : ℂ))) s
    convert this using 1
    rw [map_mul, quotRing, subst_CC]
    linear_combination -fifth b
  · rintro ⟨a, ha⟩ α hα
    rw [mem_rootsOfUnity] at hα
    have := Ideal.sub_mem _ (act_ideal α hα _ ha) ha
    rw [map_sub, act_quot α hα] at this
    convert this using 1
    ring

end OMA.P_mo_84165_c2

open OMA.S_mo_84165_c2 OMA.P_mo_84165_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_84165_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, quot_mem, invariants, smooth⟩
  · rintro α hα ⟨x, s⟩ hp
    rw [mem_rootsOfUnity] at hα
    refine ⟨(mem_act α hα x s).2 hp, fun h => ?_⟩
    have := congrArg Prod.snd h
    simpa [act] using this
  · ext ⟨y, l⟩
    constructor
    · rintro ⟨⟨x, s⟩, hp, h⟩
      rw [← h]
      exact (mem_quot x s).2 hp
    · intro hy
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (l : ℂ) (show 0 < 5 by norm_num)
      have hs0 : s ≠ 0 := by
        rintro rfl
        exact l.ne_zero (by rw [← hs]; norm_num)
      have hl : (Units.mk0 s hs0) ^ 5 = l := Units.ext (by simpa using hs)
      refine ⟨(scaleP (Units.mk0 s hs0)⁻¹ y, Units.mk0 s hs0), ?_, ?_⟩
      · rw [← mem_quot, scaleP_mul, mul_inv_cancel, scaleP_one, hl]
        exact hy
      · rw [quot, scaleP_mul, mul_inv_cancel, scaleP_one, hl]
  · rintro ⟨x, s⟩ _ ⟨y, t⟩ _
    constructor
    · intro h
      have h1 : scaleP s x = scaleP t y := congrArg Prod.fst h
      have h2 : s ^ 5 = t ^ 5 := congrArg Prod.snd h
      refine ⟨t * s⁻¹, ?_, ?_⟩
      · rw [mem_rootsOfUnity, mul_pow, inv_pow, h2, mul_inv_cancel]
      · refine Prod.ext ?_ (by simp [act])
        change scaleP (t * s⁻¹)⁻¹ x = y
        rw [mul_inv_rev, inv_inv, mul_comm, ← scaleP_mul, h1, scaleP_mul, inv_mul_cancel, scaleP_one]
    · rintro ⟨α, hα, h⟩
      rw [mem_rootsOfUnity] at hα
      rw [← h]
      refine Prod.ext ?_ ?_
      · change scaleP s x = scaleP (α * s) (scaleP α⁻¹ x)
        rw [scaleP_mul]; congr 1; simp [mul_comm α s]
      · change s ^ 5 = (α * s) ^ 5
        rw [mul_pow, hα, one_mul]
  · intro α hα
    exact act_F α ((mem_rootsOfUnity _ _).1 hα)
