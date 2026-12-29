import OMAStatements.S_mo_144496


namespace OMA.X_mo_144496

open Matrix

abbrev G2 := Matrix.GeneralLinearGroup (Fin 2) ℤ
abbrev G4 := Matrix.GeneralLinearGroup (Fin 4) ℤ
abbrev F2 := FreeGroup (Fin 2)
abbrev Q2 := Matrix.GeneralLinearGroup (Fin 2) ℚ

/-- shear by `2n` in row `i` -/
def tau (i : Fin 2) : Multiplicative ℤ →* G2 :=
  MonoidHom.toHomUnits
    { toFun := fun n => transvection i (i + 1) (2 * n.toAdd)
      map_one' := by simp
      map_mul' := fun a b => by
        rw [transvection_mul_transvection_same _ _ (by simp), ← mul_add]; rfl }

theorem key_ineq (a b n : ℤ) (hn : n ≠ 0) (h : |a| < |b|) : |b| < |a + 2 * n * b| := by
  have := abs_sub_abs_le_abs_add (2 * n * b) a
  rw [add_comm, abs_mul, abs_mul, abs_two] at this
  nlinarith [Int.one_le_abs hn, abs_nonneg b]

def sigma : F2 →* G2 :=
  (Monoid.CoprodI.lift fun i => (tau i).comp FreeGroup.mulEquivIntOfUnique.toMonoidHom).comp
    freeGroupEquivCoprodI.toMonoidHom

theorem sigma_inj : Function.Injective sigma := by
  rw [sigma, MonoidHom.coe_comp]
  refine (Monoid.CoprodI.lift_injective_of_ping_pong _
    (Or.inr ⟨0, Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk _)⟩)
    (fun i => {v : Fin 2 → ℤ | |v (i + 1)| < |v i|})
    (fun i => ⟨Pi.single i 1, by simp⟩) ?_ ?_).comp freeGroupEquivCoprodI.injective
  · intro i j hij
    obtain rfl : j = i + 1 := by omega
    exact Set.disjoint_left.2 fun v h h' => lt_asymm h (by simpa [add_assoc] using h')
  · intro i j hij h hh
    obtain rfl : j = i + 1 := by omega
    rintro _ ⟨v, hv, rfl⟩
    have := key_ineq (v i) (v (i + 1)) (FreeGroup.mulEquivIntOfUnique h).toAdd (by simpa using hh)
      (by simpa [add_assoc] using hv)
    simpa [tau, Units.smul_def, transvection, add_mulVec, single_mulVec, add_assoc] using this

def rho : F2 × F2 →* G4 :=
  MonoidHom.toHomUnits
    { toFun := fun p => reindexAlgEquiv ℤ ℤ finSumFinEquiv
        (fromBlocks (sigma p.1).val 0 0 (sigma p.2).val)
      map_one' := by simp
      map_mul' := fun p q => by simp [fromBlocks_multiply] }

theorem rho_inj : Function.Injective rho := fun p q h => by
  have := fromBlocks_inj.1 ((reindexAlgEquiv ℤ ℤ _).injective (congrArg Units.val h))
  exact Prod.ext (sigma_inj (Units.ext this.1)) (sigma_inj (Units.ext this.2.2.2))

def D2 : Q2 := ⟨diagonal ![1, 2], diagonal ![1, 1 / 2],
  by simp [← diagonal_one, Fin.forall_fin_two], by simp [← diagonal_one, Fin.forall_fin_two]⟩

def theta : F2 →* Q2 := FreeGroup.lift ![GeneralLinearGroup.upperRightHom 1, D2]

theorem aff_theta (w : F2) : (theta w).val 0 0 = 1 ∧ (theta w).val 1 0 = 0 := by
  have : theta.range ≤ MulAction.stabilizer Q2 (Pi.single 0 1 : Fin 2 → ℚ) := by
    rw [theta, FreeGroup.range_lift_eq_closure, Subgroup.closure_le, Set.range_subset_iff,
      Fin.forall_fin_two]
    constructor <;> ext i <;> fin_cases i <;> simp [Units.smul_def, D2]
  simpa [Units.smul_def, funext_iff] using this ⟨w, rfl⟩

def xg : F2 := FreeGroup.of 0
def yg : F2 := FreeGroup.of 1

def P : Subgroup (F2 × F2) := Subgroup.closure {(xg, 1), (1, xg), (yg, yg)}

theorem theta_x : theta xg = GeneralLinearGroup.upperRightHom 1 := FreeGroup.lift_apply_of

theorem unip (w : F2 × F2) (hw : w ∈ P) (hc : w * (xg, 1) = (xg, 1) * w) :
    (theta w.2).val 1 1 = 1 := by
  have h := congrArg (fun g => (theta g.1).val 0 1) hc
  have hd : (GeneralLinearGroup.det.comp theta) w.1 = (GeneralLinearGroup.det.comp theta) w.2 :=
    MonoidHom.eqOn_closure (f := (GeneralLinearGroup.det.comp theta).comp (.fst F2 F2))
      (g := (GeneralLinearGroup.det.comp theta).comp (.snd F2 F2))
      (by rintro _ (rfl | rfl | rfl) <;> ext <;> simp [theta_x, det_fin_two]) hw
  replace hd := congrArg Units.val hd
  simp [det_fin_two, aff_theta, mul_apply, theta_x] at h hd
  linarith

theorem main_neg : ¬ (∀ (n : ℕ) (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)), H.FG →
    ∀ M ∈ H, (Subgroup.centralizer {M} ⊓ H).FG) := by
  intro hmain
  obtain ⟨S, hS⟩ := hmain 4 (P.map rho)
    ((Subgroup.fg_iff _).2 ⟨_, (rho.map_closure _).symm, Set.toFinite _⟩)
    (rho (xg, 1)) (Subgroup.mem_map_of_mem rho (Subgroup.subset_closure (by simp)))
  have hU := S.finite_toSet.preimage rho_inj.injOn
  have hUS : (Subgroup.closure (rho ⁻¹' S)).map rho = Subgroup.closure S := by
    rw [rho.map_closure, Set.image_preimage_eq_of_subset]
    exact fun s hs => Subgroup.map_le_range rho P (hS.le (Subgroup.subset_closure hs)).2
  obtain ⟨N, hN, hdvd⟩ : ∃ N : ℕ, 0 < N ∧ ∀ u ∈ rho ⁻¹' S, ((theta u.2).val 0 1).den ∣ N :=
    ⟨∏ u ∈ hU.toFinset, ((theta u.2).val 0 1).den, Finset.prod_pos fun _ _ => Rat.den_pos _,
      fun u hu => Finset.dvd_prod_of_mem _ (hU.mem_toFinset.2 hu)⟩
  have hle : Subgroup.closure (rho ⁻¹' S) ≤
      (Subgroup.zpowers (GeneralLinearGroup.upperRightHom (N : ℚ)⁻¹)).comap
        (theta.comp (MonoidHom.snd F2 F2)) := by
    rw [Subgroup.closure_le]
    intro u hu
    obtain ⟨hc, hm⟩ := hS.le (Subgroup.subset_closure hu)
    have h := unip u ((Subgroup.mem_map_iff_mem rho_inj).1 hm) (rho_inj (by
      simpa only [map_mul] using Subgroup.mem_centralizer_singleton_iff.1 hc))
    obtain ⟨k, hk⟩ := hdvd u hu
    refine ⟨((theta u.2).val 0 1).num * k, ?_⟩
    have : theta u.2 = GeneralLinearGroup.upperRightHom ((theta u.2).val 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [aff_theta, h]
    refine Eq.trans ?_ this.symm
    have : (k : ℚ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      rintro rfl
      omega
    dsimp only
    rw [← AddChar.map_zsmul_eq_zpow, hk]
    congr 1
    push_cast
    rw [zsmul_eq_mul, ← div_eq_mul_inv, Int.cast_mul, Int.cast_natCast, mul_div_mul_right _ _ this,
      Rat.num_div_den]
  have h1 : (yg, yg) ∈ P := Subgroup.subset_closure (by simp)
  have heP : (1, yg ^ N * xg * (yg ^ N)⁻¹) ∈ P := by
    have h2 : (1, xg) ∈ P := Subgroup.subset_closure (by simp)
    simpa using mul_mem (mul_mem (pow_mem h1 N) h2) (inv_mem (pow_mem h1 N))
  have hec : rho (1, yg ^ N * xg * (yg ^ N)⁻¹) ∈ Subgroup.closure (S : Set G4) := by
    rw [hS]
    refine ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_, Subgroup.mem_map_of_mem _ heP⟩
    rw [← map_mul, ← map_mul]
    congr 1
    ext <;> simp
  rw [← hUS, Subgroup.mem_map_iff_mem rho_inj] at hec
  obtain ⟨m, hm⟩ := hle hec
  have hc : (theta (yg ^ N * xg * (yg ^ N)⁻¹)).val 0 1 = (1 / 2) ^ N := by
    have hy : theta yg = D2 := FreeGroup.lift_apply_of
    simp [theta_x, hy, D2, ← inv_pow, diagonal_pow]
  have h01 : m • (N : ℚ)⁻¹ = (1 / 2) ^ N :=
    (congrArg (fun g : Q2 => g.val 0 1) ((AddChar.map_zsmul_eq_zpow _ _ _).trans hm)).trans hc
  have := Rat.den_dvd m N
  rw [Rat.divInt_eq_div, Int.cast_natCast, div_eq_mul_inv, ← zsmul_eq_mul, h01, Rat.den_pow] at this
  norm_num at this
  exact (Nat.le_of_dvd hN (by exact_mod_cast this)).not_gt Nat.lt_two_pow_self

end OMA.X_mo_144496

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144496.main) := OMA.X_mo_144496.main_neg
