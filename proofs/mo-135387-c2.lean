import OMAStatements.S_mo_135387_c2

open scoped ComplexOrder
open OMA.S_mo_135387_c2

namespace OMA.P_mo_135387_c2

/-! ### The universal covering -/

theorem exp_preimage {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Complex.exp ⁻¹' annulus a b = strip a b := by
  ext w
  simp only [annulus, strip, Set.mem_preimage, Set.mem_ofPred_eq, Complex.norm_exp]
  rw [Real.log_lt_iff_lt_exp ha, Real.lt_log_iff_exp_lt (ha.trans hab)]

theorem strip_convex (a b : ℝ) : Convex ℝ (strip a b) := by
  have : strip a b = Complex.reLm ⁻¹' (Set.Ioo (Real.log a) (Real.log b)) := by
    ext w; simp [strip]
  rw [this]
  exact (convex_Ioo _ _).linear_preimage _

theorem strip_open (a b : ℝ) : IsOpen (strip a b) := by
  have : strip a b = Complex.re ⁻¹' (Set.Ioo (Real.log a) (Real.log b)) := by
    ext w; simp [strip]
  rw [this]
  exact isOpen_Ioo.preimage Complex.continuous_re

theorem strip_sc {a b : ℝ} (ha : 0 < a) (hab : a < b) : SimplyConnectedSpace (strip a b) := by
  have hl := Real.log_lt_log ha hab
  have hne : (strip a b).Nonempty :=
    ⟨(((Real.log a + Real.log b) / 2 : ℝ) : ℂ), by
      simp only [strip, Set.mem_ofPred_eq, Complex.ofReal_re]; constructor <;> linarith⟩
  have := (strip_convex a b).contractibleSpace hne
  exact SimplyConnectedSpace.ofContractible _

theorem half_plane {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {z | 0 < z.im} ∧
        Set.BijOn f {z | 0 < z.im} (strip a b) := by
  have hl := Real.log_lt_log ha hab
  have hpi := Real.pi_pos
  set A := Real.log a with hA
  set B := Real.log b with hB
  set r : ℝ := (B - A) / Real.pi with hr
  have hr0 : 0 < r := div_pos (by linarith) hpi
  have hrpi : r * Real.pi = B - A := by rw [hr]; field_simp
  refine ⟨fun z => A + r * (-Complex.I * Complex.log z), ?_, ?_, ?_, ?_⟩
  · intro z hz
    have : z ∈ Complex.slitPlane := Or.inr (ne_of_gt hz)
    exact (((Complex.differentiableAt_log this).const_mul _).const_mul _ |>.const_add _)
      |>.differentiableWithinAt
  · intro z hz
    have hz' : 0 < z.im := hz
    have h1 : 0 < z.arg := by
      rcases (Complex.arg_nonneg_iff.2 hz'.le).lt_or_eq with h | h
      · exact h
      · exact absurd (Complex.arg_eq_zero_iff.1 h.symm).2 hz'.ne'
    have h2 : z.arg < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr hz'.ne')
    have h3 : ((A : ℂ) + r * (-Complex.I * Complex.log z)).re = A + r * z.arg := by
      simp [Complex.log_im]
    show A < _ ∧ _ < B
    rw [h3]
    constructor
    · nlinarith
    · nlinarith
  · intro z hz z' hz' h
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have hz0' : z' ≠ 0 := by rintro rfl; simp at hz'
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have h1 : Complex.log z = Complex.log z' := by
      have h2 := mul_left_cancel₀ hrc (add_left_cancel h)
      exact mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h2
    rw [← Complex.exp_log hz0, h1, Complex.exp_log hz0']
  · intro w hw
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    obtain ⟨h1, h2⟩ : A < w.re ∧ w.re < B := hw
    set u : ℂ := Complex.I * ((w - A) / r) with hu
    have him : u.im = (w.re - A) / r := by
      have : u = Complex.I * ((w - A) * ((r⁻¹ : ℝ) : ℂ)) := by
        rw [hu]; push_cast; rw [div_eq_mul_inv]
      rw [this, Complex.I_mul_im, Complex.re_mul_ofReal]; simp [div_eq_mul_inv]
    have hi0 : 0 < u.im := by rw [him]; exact div_pos (by linarith) hr0
    have hi1 : u.im < Real.pi := by
      rw [him, div_lt_iff₀ hr0]; nlinarith
    refine ⟨Complex.exp u, ?_, ?_⟩
    · show 0 < (Complex.exp u).im
      rw [Complex.exp_im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hi0 hi1)
    · show (A : ℂ) + r * (-Complex.I * Complex.log (Complex.exp u)) = w
      rw [Complex.log_exp (by linarith) hi1.le, hu]
      have : -Complex.I * (Complex.I * ((w - A) / r)) = (w - A) / r := by
        rw [← mul_assoc]; simp
      rw [this]; field_simp; ring

theorem covering {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Complex.exp ⁻¹' annulus a b = strip a b ∧
      IsCoveringMapOn Complex.exp (annulus a b) ∧
      (∀ w w' : ℂ, Complex.exp w' = Complex.exp w ↔
        ∃ n : ℤ, w' = w + n * (2 * Real.pi * Complex.I)) ∧
      SimplyConnectedSpace (strip a b) ∧
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {z | 0 < z.im} ∧
        Set.BijOn f {z | 0 < z.im} (strip a b) := by
  refine ⟨exp_preimage ha hab, ?_, fun w w' => Complex.exp_eq_exp_iff_exists_int,
    strip_sc ha hab, half_plane ha hab⟩
  intro z hz
  refine Complex.isCoveringMapOn_exp z ?_
  rintro rfl
  have : a < ‖(0 : ℂ)‖ := hz.1
  simp at this
  linarith

/-! ### The period map -/

/-- golden ratio -/
noncomputable def φ : ℝ := (1 + √5) / 2

theorem φ_sq : φ ^ 2 = φ + 1 := by
  have : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold φ; nlinarith

theorem φ_gt : 1 < φ := by
  have : (1 : ℝ) < √5 := by rw [Real.lt_sqrt] <;> norm_num
  unfold φ; linarith

theorem φ_lt : φ < 2 := by
  have : √5 < (3 : ℝ) := by rw [Real.sqrt_lt'] <;> norm_num
  unfold φ; linarith

/-- the speed of the geodesic -/
noncomputable def c : ℝ := Real.log (φ ^ 4) / (2 * Real.pi)

theorem c_pos : 0 < c :=
  div_pos (Real.log_pos (one_lt_pow₀ φ_gt (by norm_num))) (by positivity)

theorem c_lt : c < 1 := by
  unfold c
  rw [div_lt_one (by positivity)]
  have h1 : Real.log (φ ^ 4) = 4 * Real.log φ := by rw [Real.log_pow]; norm_num
  have h2 : Real.log φ ≤ φ - 1 := Real.log_le_sub_one_of_pos (by linarith [φ_gt])
  have := φ_lt
  have := Real.pi_gt_three
  linarith

noncomputable def τ (u : ℂ) : ℂ := Complex.I * Complex.exp (-Complex.I * c * u)

theorem τ_im {u : ℂ} (h0 : 0 < u.re) (h1 : u.re < 1) : 0 < (τ u).im := by
  have h : (τ u).im = Real.exp (c * u.im) * Real.cos (c * u.re) := by
    unfold τ
    simp [Complex.exp_re, Complex.exp_im, Complex.mul_im, Complex.mul_re]
  rw [h]
  have hc := c_pos
  have hc1 := c_lt
  have := Real.pi_gt_three
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · have := mul_pos hc h0; linarith
  · nlinarith

theorem τ_shift (u : ℂ) : τ (u + 2 * Real.pi * Complex.I) = (φ : ℂ) ^ 4 * τ u := by
  unfold τ
  have h1 : -Complex.I * c * (u + 2 * Real.pi * Complex.I)
      = -Complex.I * c * u + ((Real.log (φ ^ 4) : ℝ) : ℂ) := by
    have : (c : ℂ) * (2 * Real.pi) = ((Real.log (φ ^ 4) : ℝ) : ℂ) := by
      have hp := Real.pi_pos.ne'
      have : c * (2 * Real.pi) = Real.log (φ ^ 4) := by unfold c; field_simp
      exact_mod_cast this
    rw [← this]
    linear_combination (-(c : ℂ) * 2 * Real.pi) * Complex.I_mul_I
  have hpos : (0 : ℝ) < φ ^ 4 := by have := φ_gt; positivity
  rw [h1, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hpos]
  push_cast; ring

/-- the period, as a point of the upper half-plane -/
noncomputable def g (u : ℂ) : ℂ := (φ * τ u + (1 - φ)) / (τ u + 1)

theorem ne_of_im {z : ℂ} (h : 0 < z.im) (r : ℝ) : z + r ≠ 0 := by
  intro h0
  have := congrArg Complex.im h0
  simp at this
  linarith

theorem g_im {u : ℂ} (h0 : 0 < u.re) (h1 : u.re < 1) : 0 < (g u).im := by
  have h := τ_im h0 h1
  have hn : τ u + 1 ≠ 0 := by simpa using ne_of_im h 1
  have hN : 0 < Complex.normSq (τ u + 1) := Complex.normSq_pos.2 hn
  have : (g u).im = (2 * φ - 1) * (τ u).im / Complex.normSq (τ u + 1) := by
    unfold g
    rw [Complex.div_im]
    simp
    field_simp
    ring
  rw [this]
  have := φ_gt
  exact div_pos (mul_pos (by linarith) h) hN

theorem g_diff {u : ℂ} (h0 : 0 < u.re) (h1 : u.re < 1) : DifferentiableAt ℂ g u := by
  have h := τ_im h0 h1
  have hn : τ u + 1 ≠ 0 := by simpa using ne_of_im h 1
  have : DifferentiableAt ℂ τ u := by unfold τ; fun_prop
  unfold g
  exact ((this.const_mul _).add_const _).div (this.add_const _) hn

theorem g_shift {u : ℂ} (h0 : 0 < u.re) (h1 : u.re < 1) :
    g (u + 2 * Real.pi * Complex.I) * (g u + 1) = 2 * g u + 1 := by
  have h := τ_im h0 h1
  have hn : τ u + 1 ≠ 0 := by simpa using ne_of_im h 1
  have h' : 0 < (τ (u + 2 * Real.pi * Complex.I)).im := τ_im (by simpa using h0) (by simpa using h1)
  have hn' : τ (u + 2 * Real.pi * Complex.I) + 1 ≠ 0 := by simpa using ne_of_im h' 1
  rw [τ_shift] at hn'
  have hφ : (φ : ℂ) ^ 2 = φ + 1 := by exact_mod_cast φ_sq
  have hφ4 : (φ : ℂ) ^ 4 = 3 * φ + 2 := by linear_combination ((φ : ℂ) ^ 2 + φ + 2) * hφ
  unfold g
  rw [τ_shift]
  rw [hφ4] at hn' ⊢
  field_simp
  grind

/-! ### The lattice, the polarization and the monodromy -/

section matrices
variable {m : ℕ}

abbrev Ix (m : ℕ) := Fin (m + 1) × Fin 2

/-- the polarization matrix -/
def QQ (m : ℕ) : Matrix (Ix m) (Ix m) ℤ :=
  Matrix.of fun p q => if p.1 = q.1 then (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) p.2 q.2 else 0

/-- the monodromy matrix -/
def TT (m : ℕ) : Matrix (Ix m) (Ix m) ℤ :=
  Matrix.of fun p q => Fin.lastCases (motive := fun _ => ℤ)
    (if 0 = q.1 then (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) p.2 q.2 else 0)
    (fun k => if k.succ = q.1 then (1 : Matrix (Fin 2) (Fin 2) ℤ) p.2 q.2 else 0) p.1

variable {R : Type*} [CommRing R]

theorem QQ_form (x y : Ix m → R) :
    x ⬝ᵥ ((QQ m).map (Int.cast : ℤ → R)).mulVec y
      = ∑ j, (x (j, 1) * y (j, 0) - x (j, 0) * y (j, 1)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, QQ, Matrix.map_apply, Matrix.of_apply,
    Fin.sum_univ_two]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Finset.sum_add_distrib, apply_ite (Int.cast : ℤ → R), ite_mul]
  ring

theorem TT_castSucc (x : Ix m → R) (k : Fin m) (i : Fin 2) :
    ((TT m).map (Int.cast : ℤ → R)).mulVec x (k.castSucc, i) = x (k.succ, i) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, TT, Matrix.map_apply, Matrix.of_apply,
    Fin.sum_univ_two, Fin.lastCases_castSucc]
  fin_cases i <;> simp [Matrix.one_apply, apply_ite (Int.cast : ℤ → R), ite_mul]

theorem TT_last0 (x : Ix m → R) :
    ((TT m).map (Int.cast : ℤ → R)).mulVec x (Fin.last m, 0) = 2 * x (0, 0) + x (0, 1) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, TT, Matrix.map_apply, Matrix.of_apply,
    Fin.sum_univ_two, Fin.lastCases_last]
  simp [Finset.sum_add_distrib, apply_ite (Int.cast : ℤ → R), ite_mul]

theorem TT_last1 (x : Ix m → R) :
    ((TT m).map (Int.cast : ℤ → R)).mulVec x (Fin.last m, 1) = x (0, 0) + x (0, 1) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, TT, Matrix.map_apply, Matrix.of_apply,
    Fin.sum_univ_two, Fin.lastCases_last]
  simp [Finset.sum_add_distrib, apply_ite (Int.cast : ℤ → R), ite_mul]

theorem map_id_int (M : Matrix (Ix m) (Ix m) ℤ) : M.map (Int.cast : ℤ → ℤ) = M := by
  ext; simp

theorem QQ_TT : (TT m).transpose * QQ m * TT m = QQ m := by
  have key : ∀ x y : Ix m → ℤ, x ⬝ᵥ ((TT m).transpose * QQ m * TT m).mulVec y
      = x ⬝ᵥ (QQ m).mulVec y := by
    intro x y
    have h1 : x ⬝ᵥ ((TT m).transpose * QQ m * TT m).mulVec y
        = ((TT m).mulVec x) ⬝ᵥ (QQ m).mulVec ((TT m).mulVec y) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [h1]
    have hQ := fun x y : Ix m → ℤ => QQ_form (R := ℤ) x y
    have hc := fun (x : Ix m → ℤ) k i => TT_castSucc (R := ℤ) x k i
    have h0 := fun (x : Ix m → ℤ) => TT_last0 (R := ℤ) x
    have h1 := fun (x : Ix m → ℤ) => TT_last1 (R := ℤ) x
    simp only [map_id_int] at hQ hc h0 h1
    rw [hQ, hQ, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [hc, h0, h1]
    ring
  ext p q
  have := key (Pi.single p 1) (Pi.single q 1)
  simpa using this

theorem QQ_sq : (-(QQ m)) * QQ m = 1 := by
  ext ⟨j, i⟩ ⟨j', i'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, QQ, Matrix.neg_apply, Matrix.of_apply,
    Fin.sum_univ_two, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : j = j'
  · subst h
    fin_cases i <;> fin_cases i' <;> simp [Finset.sum_add_distrib]
  · fin_cases i <;> fin_cases i' <;> simp [Finset.sum_add_distrib, h]

theorem QQ_det : (QQ m).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one_right _ QQ_sq)).ne_zero

theorem TT_inv : (-(QQ m) * (TT m).transpose * QQ m) * TT m = 1 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (TT m).transpose, QQ_TT, QQ_sq]

theorem TT_det : IsUnit (TT m).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one_right _ TT_inv)

theorem QQ_symm : (QQ m).transpose = ((1 : ℤ).negOnePow : ℤ) • QQ m := by
  ext ⟨j, i⟩ ⟨j', i'⟩
  by_cases h : j = j'
  · subst h
    fin_cases i <;> fin_cases i' <;> simp [QQ]
  · have h' : ¬ j' = j := fun e => h e.symm
    simp [QQ, h, h']

/-- the monodromy has the eigenvalue `ρ > 1` with `ρ ^ (m + 1) = φ ^ 2` -/
theorem TT_not_qu : ¬ QuasiUnipotent (TT m) := by
  rintro ⟨M, hM, N, hN⟩
  have hφ := φ_gt
  have hφ2 := φ_sq
  obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ : ℝ, 1 < ρ ∧ ρ ^ (m + 1) = φ ^ 2 := by
    refine ⟨(φ ^ 2) ^ (((m + 1 : ℕ) : ℝ)⁻¹), ?_, ?_⟩
    · exact Real.one_lt_rpow (by nlinarith) (by positivity)
    · exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
  let S : Matrix (Ix m) (Ix m) ℝ := (TT m).map (Int.cast : ℤ → ℝ)
  let x : Ix m → ℝ := fun p => ρ ^ (p.1 : ℕ) * ![φ, 1] p.2
  have hx : S.mulVec x = ρ • x := by
    ext ⟨j, i⟩
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have e : ρ * (ρ ^ m * φ) = φ ^ 2 * φ := by rw [← hρ]; ring
      have e' : ρ * ρ ^ m = φ ^ 2 := by rw [← hρ]; ring
      fin_cases i
      · refine (TT_last0 x).trans ?_
        simp [x, e]; nlinarith
      · refine (TT_last1 x).trans ?_
        simp [x, e', hφ2]
    · refine (TT_castSucc x k i).trans ?_
      simp [x]; ring
  have hpow : ∀ k : ℕ, (S ^ k).mulVec x = ρ ^ k • x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul, ih, smul_smul]; ring_nf
  have h1 : (S ^ M - 1).mulVec x = (ρ ^ M - 1) • x := by
    rw [Matrix.sub_mulVec, hpow, Matrix.one_mulVec, sub_smul, one_smul]
  have h2 : ∀ k : ℕ, ((S ^ M - 1) ^ k).mulVec x = (ρ ^ M - 1) ^ k • x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, ih, smul_smul]; ring_nf
  have h3 : (S ^ M - 1) ^ N = 0 := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix hN
    simp only [map_pow, map_sub, map_one, map_zero] at this
    exact this
  have h4 := h2 N
  rw [h3, Matrix.zero_mulVec] at h4
  have h5 := congrFun h4 (0, 1)
  simp [x] at h5
  have h6 : 1 < ρ ^ M := one_lt_pow₀ hρ1 hM.ne'
  have := pow_pos (sub_pos.2 h6) N
  linarith

end matrices

/-! ### The variation of Hodge structure -/

section vhs
variable {m : ℕ}

/-- the subspace `x (j, 0) = t j * x (j, 1)` -/
def F1 (t : Fin (m + 1) → ℂ) : Submodule ℂ (Ix m → ℂ) where
  carrier := {x | ∀ j, x (j, 0) = t j * x (j, 1)}
  add_mem' {x y} hx hy := fun j => by
    simp only [Pi.add_apply]; rw [hx j, hy j]; ring
  zero_mem' := fun j => by simp
  smul_mem' r x hx := fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hx j]; ring

theorem mem_F1 {t : Fin (m + 1) → ℂ} {x : Ix m → ℂ} :
    x ∈ F1 t ↔ ∀ j, x (j, 0) = t j * x (j, 1) := Iff.rfl

theorem mem_conj {ι : Type} {W : Submodule ℂ (ι → ℂ)} {x : ι → ℂ} : x ∈ conj W ↔ star x ∈ W :=
  Iff.rfl

theorem conj_bot {ι : Type} : conj (⊥ : Submodule ℂ (ι → ℂ)) = ⊥ := by
  ext x; simp [mem_conj]

theorem conj_top {ι : Type} : conj (⊤ : Submodule ℂ (ι → ℂ)) = ⊤ := by
  ext x; simp [mem_conj]

/-- the Hodge filtration -/
noncomputable def FF (t : Fin (m + 1) → ℂ → ℂ) (p : ℤ) (w : ℂ) : Submodule ℂ (Ix m → ℂ) :=
  if p ≤ 0 then ⊤ else if p = 1 then F1 (fun j => t j w) else ⊥

theorem FF_le {t : Fin (m + 1) → ℂ → ℂ} {p : ℤ} (h : p ≤ 0) (w : ℂ) : FF t p w = ⊤ := by
  simp [FF, h]

theorem FF_one {t : Fin (m + 1) → ℂ → ℂ} (w : ℂ) : FF t 1 w = F1 (fun j => t j w) := by
  simp [FF]

theorem FF_ge {t : Fin (m + 1) → ℂ → ℂ} {p : ℤ} (h : 2 ≤ p) (w : ℂ) : FF t p w = ⊥ := by
  have h1 : ¬ p ≤ 0 := by omega
  have h2 : ¬ p = 1 := by omega
  simp [FF, h1, h2]

theorem cases_p (p : ℤ) : p ≤ 0 ∨ p = 1 ∨ 2 ≤ p := by omega

theorem F1_isCompl {t : Fin (m + 1) → ℂ} (ht : ∀ j, 0 < (t j).im) :
    IsCompl (F1 t) (conj (F1 t)) := by
  have hne : ∀ j, t j - star (t j) ≠ 0 := by
    intro j h
    have := congrArg Complex.im h
    simp at this
    linarith [ht j]
  have hmem : ∀ x : Ix m → ℂ, x ∈ conj (F1 t) ↔ ∀ j, x (j, 0) = star (t j) * x (j, 1) := by
    intro x
    rw [mem_conj, mem_F1]
    refine forall_congr' fun j => ?_
    constructor
    · intro h
      have := congrArg star h
      simpa [mul_comm] using this
    · intro h
      have := congrArg star h
      simpa [mul_comm] using this
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    rw [hmem] at hx'
    have h1 : ∀ j, x (j, 1) = 0 := by
      intro j
      have h : (t j - star (t j)) * x (j, 1) = 0 := by
        linear_combination hx' j - hx j
      exact (mul_eq_zero.1 h).resolve_left (hne j)
    ext ⟨j, i⟩
    fin_cases i
    · simpa [h1 j] using hx j
    · exact h1 j
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    rw [Submodule.mem_sup]
    let α : Fin (m + 1) → ℂ := fun j => (x (j, 0) - star (t j) * x (j, 1)) / (t j - star (t j))
    let β : Fin (m + 1) → ℂ := fun j => (t j * x (j, 1) - x (j, 0)) / (t j - star (t j))
    refine ⟨fun p => ![t p.1 * α p.1, α p.1] p.2, fun j => by simp,
      fun p => ![star (t p.1) * β p.1, β p.1] p.2, (hmem _).2 fun j => by simp, ?_⟩
    ext ⟨j, i⟩
    have := hne j
    fin_cases i
    · simp only [Pi.add_apply, α, β]
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Pi.add_apply, α, β]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring

theorem F1_orth {t : Fin (m + 1) → ℂ} {x y : Ix m → ℂ} (hx : x ∈ F1 t) (hy : y ∈ F1 t) :
    form (QQ m) x y = 0 := by
  unfold form
  rw [QQ_form]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hx j, hy j]; ring

/-- the second bilinear relation in explicit form -/
theorem F1_pos {t : Fin (m + 1) → ℂ} (ht : ∀ j, 0 < (t j).im) {x : Ix m → ℂ} (hx : x ∈ F1 t)
    (h0 : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ form (QQ m) x (star x) = -Complex.I * r := by
  refine ⟨∑ j, 2 * (t j).im * Complex.normSq (x (j, 1)), ?_, ?_⟩
  · have hnn : ∀ j ∈ Finset.univ, 0 ≤ 2 * (t j).im * Complex.normSq (x (j, 1)) := fun j _ =>
      mul_nonneg (by linarith [ht j]) (Complex.normSq_nonneg _)
    refine (Finset.sum_nonneg hnn).lt_of_ne fun h => h0 ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h.symm
    have h2 : ∀ j, x (j, 1) = 0 := by
      intro j
      have h3 := (mul_eq_zero.1 (h1 j (Finset.mem_univ _))).resolve_left (by linarith [ht j])
      exact Complex.normSq_eq_zero.1 h3
    ext ⟨j, i⟩
    fin_cases i
    · simpa [h2 j] using hx j
    · exact h2 j
  · unfold form
    rw [QQ_form]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : t j - star (t j) = 2 * (t j).im * Complex.I := by
      have := Complex.sub_conj (t j)
      simpa using this
    have h2 : x (j, 1) * star (x (j, 1)) = Complex.normSq (x (j, 1)) := Complex.mul_conj _
    simp only [Pi.star_apply]
    rw [hx j, star_mul', ← h2]
    linear_combination (-(x (j, 1) * star (x (j, 1)))) * h1

theorem star_ne {ι : Type} {x : ι → ℂ} (h : x ≠ 0) : star x ≠ 0 := by simpa using h

theorem form_star (x : Ix m → ℂ) : form (QQ m) (star x) x = - form (QQ m) x (star x) := by
  unfold form
  rw [QQ_form, QQ_form, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply]; ring

/-- equivariance of `F1` -/
theorem F1_map {t t' : Fin (m + 1) → ℂ} (ht : ∀ j, 0 < (t j).im)
    (h1 : ∀ k : Fin m, t' k.castSucc = t k.succ)
    (h2 : t' (Fin.last m) * (t 0 + 1) = 2 * t 0 + 1) :
    F1 t' = (F1 t).map (Matrix.toLin' ((TT m).map (Int.cast : ℤ → ℂ))) := by
  have h0 : t 0 + 1 ≠ 0 := by simpa using ne_of_im (ht 0) 1
  have key : ∀ x : Ix m → ℂ, ((TT m).map (Int.cast : ℤ → ℂ)).mulVec x ∈ F1 t' ↔ x ∈ F1 t := by
    intro x
    rw [mem_F1, mem_F1, Fin.forall_fin_succ']
    conv_rhs => rw [Fin.forall_fin_succ]
    rw [and_comm]
    refine and_congr ?_ (forall_congr' fun k => ?_)
    · rw [TT_last0, TT_last1]
      constructor
      · intro h
        linear_combination (t 0 + 1) * h + (x (0, 0) + x (0, 1)) * h2
      · intro h
        refine mul_left_cancel₀ h0 ?_
        linear_combination h - (x (0, 0) + x (0, 1)) * h2
    · rw [TT_castSucc, TT_castSucc, h1]
  have hu : IsUnit ((TT m).map (Int.cast : ℤ → ℂ)) := by
    have := ((Matrix.isUnit_iff_isUnit_det _).2 (TT_det (m := m))).map
      (Int.castRingHom ℂ).mapMatrix
    exact this
  ext y
  rw [Submodule.mem_map]
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu y
    exact ⟨x, (key x).1 hy, by rw [Matrix.toLin'_apply]⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Matrix.toLin'_apply]
    exact (key x).2 hx

theorem top_map : (⊤ : Submodule ℂ (Ix m → ℂ)) =
    (⊤ : Submodule ℂ (Ix m → ℂ)).map (Matrix.toLin' ((TT m).map (Int.cast : ℤ → ℂ))) := by
  have hu : IsUnit ((TT m).map (Int.cast : ℤ → ℂ)) := by
    have := ((Matrix.isUnit_iff_isUnit_det _).2 (TT_det (m := m))).map
      (Int.castRingHom ℂ).mapMatrix
    exact this
  symm
  rw [Submodule.map_top, LinearMap.range_eq_top]
  intro y
  obtain ⟨x, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu y
  exact ⟨x, by rw [Matrix.toLin'_apply]⟩

/-- the frame of `F1` -/
def fr (t : Fin (m + 1) → ℂ) (j : Fin (m + 1)) : Ix m → ℂ :=
  fun p => if p.1 = j then ![t j, 1] p.2 else 0

theorem fr_sum (t : Fin (m + 1) → ℂ) (l : Fin (m + 1) → ℂ) (j : Fin (m + 1)) (i : Fin 2) :
    (∑ k, l k • fr t k) (j, i) = l j * ![t j, 1] i := by
  simp [fr, Finset.sum_apply]

theorem fr_li (t : Fin (m + 1) → ℂ) : LinearIndependent ℂ (fr t) := by
  rw [Fintype.linearIndependent_iff]
  intro l hl j
  have := congrFun hl (j, 1)
  rw [fr_sum] at this
  simpa using this

theorem fr_span (t : Fin (m + 1) → ℂ) : Submodule.span ℂ (Set.range (fr t)) = F1 t := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩ k
    by_cases h : k = j
    · subst h; simp [fr]
    · simp [fr, h]
  · intro x hx
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun j => x (j, 1), ?_⟩
    ext ⟨j, i⟩
    rw [fr_sum]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; rw [hx j]; ring
    · simp

/-- the abstract construction -/
noncomputable def mk (a b : ℝ) (t : Fin (m + 1) → ℂ → ℂ)
    (hd : ∀ j, DifferentiableOn ℂ (t j) (strip a b))
    (hi : ∀ j, ∀ w ∈ strip a b, 0 < (t j w).im)
    (h1 : ∀ k : Fin m, ∀ w ∈ strip a b, t k.castSucc (w + 2 * Real.pi * Complex.I) = t k.succ w)
    (h2 : ∀ w ∈ strip a b,
      t (Fin.last m) (w + 2 * Real.pi * Complex.I) * (t 0 w + 1) = 2 * t 0 w + 1) :
    PVHS a b 1 (Ix m) where
  Q := QQ m
  T := TT m
  F := FF t
  det_T := TT_det
  det_Q := QQ_det
  Q_symm := QQ_symm
  Q_T := QQ_TT
  anti := by
    intro w _ p q hpq
    show FF t q w ≤ FF t p w
    rcases cases_p p with h | h | h
    · rw [FF_le h]; exact le_top
    · rcases cases_p q with h' | h' | h'
      · omega
      · rw [h, h']
      · rw [FF_ge h']; exact bot_le
    · rw [FF_ge (by omega)]; exact bot_le
  bot := ⟨2, fun w _ => FF_ge le_rfl w⟩
  top := ⟨0, fun w _ => FF_le le_rfl w⟩
  hol := by
    intro p w₀ hw₀
    refine ⟨strip a b, subset_rfl, strip_open a b, hw₀, ?_⟩
    rcases cases_p p with h | h | h
    · let e := Fintype.equivFin (Ix m)
      let B := (Pi.basisFun ℂ (Ix m)).reindex e
      refine ⟨_, fun i _ => B i, fun i => differentiableOn_const _, fun w _ => ⟨B.linearIndependent, ?_⟩⟩
      rw [FF_le h]; exact B.span_eq
    · subst h
      refine ⟨_, fun i w => fr (fun j => t j w) i, fun i => ?_, fun w _ => ⟨fr_li _, ?_⟩⟩
      · rw [differentiableOn_pi]
        rintro ⟨j, i'⟩
        by_cases h : j = i
        · subst h
          fin_cases i'
          · simpa [fr] using hd j
          · simp [fr]
        · simp [fr, h]
      · rw [FF_one]; exact fr_span _
    · refine ⟨0, fun i _ => 0, fun i => differentiableOn_const _,
        fun w _ => ⟨linearIndependent_empty_type, ?_⟩⟩
      rw [FF_ge h]; simp
  transversal := by
    intro p U _ hU v _ hv w hw
    rcases cases_p p with h | h | h
    · rw [FF_le (by omega)]; trivial
    · rw [FF_le (by omega)]; trivial
    · have h0 : v =ᶠ[nhds w] fun _ => 0 := by
        filter_upwards [hU.mem_nhds hw] with z hz
        have := hv z hz
        rw [FF_ge h] at this
        exact (Submodule.mem_bot ℂ).1 this
      rw [h0.deriv_eq, deriv_const]
      exact Submodule.zero_mem _
  monodromy := by
    intro p w hw
    rcases cases_p p with h | h | h
    · rw [FF_le h, FF_le h]; exact top_map
    · subst h
      rw [FF_one, FF_one]
      exact F1_map (fun j => hi j w hw) (fun k => h1 k w hw) (h2 w hw)
    · rw [FF_ge h, FF_ge h, Submodule.map_bot]
  hodge := by
    intro p w hw
    rcases cases_p p with h | h | h
    · rw [FF_le h, FF_ge (by omega), conj_bot]; exact isCompl_top_bot
    · subst h
      rw [show (1 : ℤ) + 1 - 1 = 1 by norm_num, FF_one]
      exact F1_isCompl fun j => hi j w hw
    · rw [FF_ge h, FF_le (by omega), conj_top]; exact isCompl_bot_top
  orth := by
    intro p w hw x hx y hy
    rcases cases_p p with h | h | h
    · rw [FF_ge (by omega)] at hy
      rw [(Submodule.mem_bot ℂ).1 hy]; simp [form]
    · subst h
      rw [show (1 : ℤ) + 1 - 1 = 1 by norm_num, FF_one] at hy
      rw [FF_one] at hx
      exact F1_orth hx hy
    · rw [FF_ge h] at hx
      rw [(Submodule.mem_bot ℂ).1 hx]; simp [form]
  pos := by
    intro p w hw x hx hx' h0
    rcases lt_or_ge p 0 with h | h
    · rw [FF_ge (by omega), conj_bot] at hx'
      exact absurd ((Submodule.mem_bot ℂ).1 hx') h0
    rcases cases_p p with h | h | h
    · obtain rfl : p = 0 := by omega
      rw [sub_zero, FF_one, mem_conj] at hx'
      obtain ⟨r, hr, e⟩ := F1_pos (fun j => hi j w hw) hx' (star_ne h0)
      rw [star_star, form_star] at e
      have e' : form (QQ m) x (star x) = Complex.I * r := by linear_combination -e
      rw [e', show (2 : ℤ) * 0 - 1 = -1 by norm_num, zpow_neg_one, ← mul_assoc,
        inv_mul_cancel₀ Complex.I_ne_zero, one_mul]
      exact_mod_cast hr
    · subst h
      rw [FF_one] at hx
      obtain ⟨r, hr, e⟩ := F1_pos (fun j => hi j w hw) hx h0
      rw [e, show (2 : ℤ) * 1 - 1 = 1 by norm_num, zpow_one, ← mul_assoc, mul_neg,
        Complex.I_mul_I, neg_neg, one_mul]
      exact_mod_cast hr
    · rw [FF_ge h] at hx
      exact absurd ((Submodule.mem_bot ℂ).1 hx) h0

theorem exists_vhs {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (H : PVHS a b 1 ι),
      (∀ w ∈ strip a b, H.F 0 w = ⊤ ∧ H.F 2 w = ⊥) ∧ ¬ QuasiUnipotent H.T := by
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.log b - Real.log a)
  have hn : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hn' : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let s : Fin (m + 1) → ℂ → ℂ := fun j w =>
    (w + (j : ℕ) * (2 * Real.pi * Complex.I) - Real.log a) / (m + 1 : ℕ)
  have hs : ∀ j w, (s j w).re = (w.re - Real.log a) / (m + 1 : ℕ) := by
    intro j w
    show ((w + (j : ℕ) * (2 * Real.pi * Complex.I) - Real.log a) / (m + 1 : ℕ)).re = _
    rw [Complex.div_natCast_re]
    simp
  have hs0 : ∀ j, ∀ w ∈ strip a b, 0 < (s j w).re := by
    intro j w hw
    rw [hs]; exact div_pos (by linarith [hw.1]) hn
  have hs1 : ∀ j, ∀ w ∈ strip a b, (s j w).re < 1 := by
    intro j w hw
    rw [hs, div_lt_one hn]
    push_cast
    linarith [hw.2]
  have hsd : ∀ j, Differentiable ℂ (s j) := by
    intro j
    show Differentiable ℂ fun w => (w + (j : ℕ) * (2 * Real.pi * Complex.I) - Real.log a) / (m + 1 : ℕ)
    fun_prop
  refine ⟨Ix m, inferInstance, inferInstance, mk a b (fun j w => g (s j w)) ?_ ?_ ?_ ?_, ?_, ?_⟩
  · intro j w hw
    exact ((g_diff (hs0 j w hw) (hs1 j w hw)).comp w (hsd j w)).differentiableWithinAt
  · intro j w hw
    exact g_im (hs0 j w hw) (hs1 j w hw)
  · intro k w hw
    show g _ = g _
    congr 1
    show (w + 2 * Real.pi * Complex.I + ((k.castSucc : Fin (m+1)) : ℕ) * (2 * Real.pi * Complex.I)
      - Real.log a) / (m + 1 : ℕ) = (w + ((k.succ : Fin (m+1)) : ℕ) * (2 * Real.pi * Complex.I)
      - Real.log a) / (m + 1 : ℕ)
    congr 1
    simp only [Fin.val_castSucc, Fin.val_succ]
    push_cast; ring
  · intro w hw
    have e : s (Fin.last m) (w + 2 * Real.pi * Complex.I) = s 0 w + 2 * Real.pi * Complex.I := by
      show (w + 2 * Real.pi * Complex.I + ((Fin.last m : Fin (m+1)) : ℕ) * (2 * Real.pi * Complex.I)
        - Real.log a) / (m + 1 : ℕ) = (w + ((0 : Fin (m+1)) : ℕ) * (2 * Real.pi * Complex.I)
        - Real.log a) / (m + 1 : ℕ) + 2 * Real.pi * Complex.I
      field_simp
      simp only [Fin.val_last, Fin.val_zero]
      push_cast; ring
    show g (s (Fin.last m) (w + 2 * Real.pi * Complex.I)) * (g (s 0 w) + 1) = 2 * g (s 0 w) + 1
    rw [e]
    exact g_shift (hs0 0 w hw) (hs1 0 w hw)
  · intro w _
    exact ⟨FF_le (t := fun j w => g (s j w)) le_rfl w, FF_ge (t := fun j w => g (s j w)) le_rfl w⟩
  · exact TT_not_qu

end vhs

end OMA.P_mo_135387_c2

theorem OMA.solution : type_of% @OMA.S_mo_135387_c2.main := by
  intro a b ha hab
  exact ⟨OMA.P_mo_135387_c2.exists_vhs ha hab, OMA.P_mo_135387_c2.covering ha hab⟩
