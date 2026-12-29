import OMAStatements.S_mo_263027

namespace OMA.P_mo_263027

open MvPolynomial OMA.S_mo_263027

/-! Counterexample: `A/(x, y^2) ⊕ A/(y, x^2)`, realised on `D × D` with `D = ℂ[ε]`,
`x ↦ (0, ε)`, `y ↦ (ε, 0)`. -/

abbrev D : Type := TrivSqZeroExt ℂ ℂ

noncomputable abbrev eps : D := TrivSqZeroExt.inr 1

noncomputable def phi : A →ₐ[ℂ] D × D := aeval ![((0 : D), eps), (eps, (0 : D))]

noncomputable instance instM : Module A (D × D) := Module.compHom (D × D) (phi : A →+* D × D)

theorem smul_def (a : A) (r : D × D) : a • r = phi a * r := rfl

theorem phi_fst (a : A) : (phi a).1.fst = (phi a).2.fst := by
  have : ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp (AlgHom.fst ℂ D D)).comp phi =
      ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp (AlgHom.snd ℂ D D)).comp phi := by
    ext i; fin_cases i <;> simp [phi]
  exact DFunLike.congr_fun this a

theorem X0_smul (r : D × D) : (X 0 : A) • r = (0, eps * r.2) := by
  ext <;> simp [smul_def, phi]

theorem X1_smul (r : D × D) : (X 1 : A) • r = (eps * r.1, 0) := by
  ext <;> simp [smul_def, phi]

theorem C_smul (c : ℂ) (r : D × D) : (C c : A) • r = c • r := by
  rw [smul_def, Algebra.smul_def]
  simp only [phi, aeval_C]

instance : IsScalarTower ℂ A (D × D) := .of_algebraMap_smul C_smul

theorem sq0 (i j : Fin 2) (r : D × D) : (X i : A) • (X j : A) • r = 0 := by
  fin_cases i <;> fin_cases j <;> ext <;> simp [X0_smul, X1_smul]

theorem n0 : (X 0 : A) • ((0, 1) : D × D) ≠ 0 := by simp [X0_smul, TrivSqZeroExt.ext_iff]

theorem n1 : (X 1 : A) • ((1, 0) : D × D) ≠ 0 := by simp [X1_smul, TrivSqZeroExt.ext_iff]

/-! The ideal `𝔪`. -/

theorem ev (a : A) : a - C (eval 0 a) ∈ maxIdeal := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa [add_sub_add_comm] using add_mem hp hq
  | mul_X p i _ =>
    simpa using Ideal.mul_mem_left _ p (Ideal.subset_span (by fin_cases i <;> simp) : X i ∈ maxIdeal)

theorem hm : maxIdeal = RingHom.ker (eval (0 : Fin 2 → ℂ)) :=
  le_antisymm (Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> simp)) fun a h => by
    have := ev a
    rwa [RingHom.mem_ker.mp h, C_0, sub_zero] at this

theorem hmax : maxIdeal.IsMaximal :=
  hm ▸ RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c, eval_C c⟩

theorem kz {I : Ideal A} {a : A} (ha : a ∈ I) (w : A ⧸ I) : a • w = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ ha)

theorem ms (a : A) (ha : a ∈ maxIdeal) (j : Fin 2) (r : D × D) : a • (X j : A) • r = 0 := by
  obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp ha
  rw [add_smul, mul_smul, mul_smul, sq0, sq0, smul_zero, smul_zero, add_zero]

theorem mq {I : Ideal A} {a : A} (h : a • (1 : A ⧸ I) = 0) : a ∈ I :=
  mul_one a ▸ Ideal.Quotient.eq_zero_iff_mem.mp h

/-! The change of coordinates preserves `𝔪`. -/

theorem sig {N : Type} [AddCommGroup N] [Module A N] (σ : A ≃ₐ[ℂ] A) (f : D × D ≃+ N)
    (hf : ∀ (a : A) (m : D × D), f (a • m) = σ a • f m)
    (h0 : ∀ a : A, (∀ n : N, a • n = 0) → a ∈ maxIdeal) (a : A) :
    σ a ∈ maxIdeal ↔ a ∈ maxIdeal := by
  have : (aeval 0).comp σ.toAlgHom = aeval (0 : Fin 2 → ℂ) := by
    ext i
    have := h0 (σ (X i) * σ (X i)) fun n => by
      rw [mul_smul, ← f.apply_symm_apply n, ← hf, ← hf, sq0, map_zero]
    simpa [hm] using this
  have := DFunLike.congr_fun this a
  simp [hm] at this ⊢
  rw [this]

theorem sigC (σ : A ≃ₐ[ℂ] A) (c : ℂ) : σ (C c) = C c := σ.commutes c

/-! The cyclic modules. -/

theorem cyc {I : Ideal A} (h : IsoUpToCoord (D × D) (A ⧸ I)) : False := by
  obtain ⟨σ, f, hf⟩ := h
  have H (w : D × D) : ∃ a : A, a • f.symm 1 = w := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (f w)
    refine ⟨σ.symm b, f.injective ?_⟩
    rw [hf, σ.apply_symm_apply, f.apply_symm_apply, ← hb]
    exact congrArg (Ideal.Quotient.mk I) (mul_one b)
  obtain ⟨a, ha⟩ := H (1, 0)
  obtain ⟨b, hb⟩ := H (0, 1)
  have h1 := congrArg (fun r : D × D => r.1.fst) ha
  have h2 := congrArg (fun r : D × D => r.2.fst) ha
  have h3 := congrArg (fun r : D × D => r.2.fst) hb
  simp [smul_def, phi_fst] at h1 h2 h3
  rcases h2 with h | h <;> simp [h] at h1 h3

/-! Modules with a direct summand `k`. -/

theorem qp {N : Type} [AddCommGroup N] [Module A N] (π : N →ₗ[A] k) (v : N) (hπ : π v = 1)
    (hv : ∀ a ∈ maxIdeal, a • v = 0) (h : IsoUpToCoord (D × D) N) : False := by
  obtain ⟨σ, f, hf⟩ := h
  have s := sig σ f hf fun a h => mq (by rw [← hπ, ← map_smul, h, map_zero])
  have t (i : Fin 2) : σ (X i) ∈ maxIdeal := (s _).2 (by simp [hm])
  have z (i : Fin 2) : (X i : A) • f.symm v = 0 :=
    f.injective (by rw [hf, f.apply_symm_apply, hv _ (t i), map_zero])
  have z0 := z 0
  have z1 := z 1
  rw [X0_smul] at z0
  rw [X1_smul] at z1
  have e : f.symm v = (X 1 : A) • ((TrivSqZeroExt.inl (f.symm v).1.snd, 0) : D × D) +
      (X 0 : A) • ((0, TrivSqZeroExt.inl (f.symm v).2.snd) : D × D) := by
    have a0 := congrArg (fun r : D × D => r.2.snd) z0
    have a1 := congrArg (fun r : D × D => r.1.snd) z1
    simp at a0 a1
    rw [X0_smul, X1_smul]
    ext <;> simp [a0, a1]
  have : π v = 0 := by
    rw [← f.apply_symm_apply v, e, map_add, hf, hf, map_add, map_smul, map_smul, kz (t 1),
      kz (t 0), add_zero]
  exact hmax.ne_top ((Ideal.eq_top_iff_one _).mpr
    (Ideal.Quotient.eq_zero_iff_mem.mp (hπ.symm.trans this)))

/-! `A/(x, y^2) ⊕ A/(x, y^2)`. -/

noncomputable abbrev I9 : Ideal A := Ideal.span {x, y ^ 2}

theorem nf (a : A) (ha : a ∈ maxIdeal) : ∃ q : ℂ, a - C q * X 1 ∈ I9 := by
  obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp ha
  obtain ⟨s, t, h⟩ := Ideal.mem_span_pair.mp (ev v)
  refine ⟨eval 0 v, Ideal.mem_span_pair.mpr ⟨u + s * X 1, t, ?_⟩⟩
  linear_combination X 1 * h

theorem c9 (h : IsoUpToCoord (D × D) ((A ⧸ I9) × (A ⧸ I9))) : False := by
  obtain ⟨σ, f, hf⟩ := h
  have K (c : A) (hc : σ c ∈ I9) (r : D × D) : c • r = 0 :=
    f.injective (by rw [hf, map_zero]; exact Prod.ext (kz hc _) (kz hc _))
  have s := sig σ f hf fun a h => by
    refine (Ideal.span_le.mpr ?_ : I9 ≤ maxIdeal) (mq (congrArg Prod.fst (h (1, 0))))
    rintro _ (rfl | rfl) <;> simp [hm]
  obtain ⟨q, hq⟩ := nf _ ((s (X 0)).2 (by simp [hm]))
  obtain ⟨p, hp⟩ := nf _ ((s (X 1)).2 (by simp [hm]))
  have hq0 : q = 0 := by
    have := K (C p * X 0 - C q * X 1) ?_ (1, 0)
    · simpa [sub_smul, mul_smul, X0_smul, X1_smul, C_smul, TrivSqZeroExt.ext_iff] using this
    · rw [map_sub, map_mul, map_mul, sigC, sigC]
      convert sub_mem (I9.mul_mem_left (C p) hq) (I9.mul_mem_left (C q) hp) using 1
      ring
  exact n0 (K (X 0) (by simpa [hq0] using hq) _)

/-! The dual modules. -/

theorem fn_C {J : Ideal A} (c : ℂ) (g : KDual J) (w : A ⧸ J) :
    ((C c : A) • g).fn w = c * g.fn w := by
  show g.fn (algebraMap ℂ (A ⧸ J) c * w) = _
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem cD {J : Ideal A} (hJ : J ≤ maxIdeal) (h : IsoUpToCoord (D × D) (KDual J)) : False := by
  obtain ⟨σ, f, hf⟩ := h
  have s := sig σ f hf fun a h => hJ (Ideal.Quotient.eq_zero_iff_mem.mp
    ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun g => by
      have := congrArg (fun e : KDual J => e.fn 1) (h g)
      change g (Ideal.Quotient.mk J a * 1) = 0 at this
      rwa [mul_one] at this))
  have V (j : Fin 2) (e : D × D) (b : A) : (f ((X j : A) • e)).fn (Ideal.Quotient.mk J b) =
      eval 0 b * (f ((X j : A) • e)).fn 1 := by
    have : (b - C (eval 0 b)) • f ((X j : A) • e) = 0 := by
      rw [← σ.apply_symm_apply (b - C _), ← hf, ms _ _, map_zero]
      rw [← s, σ.apply_symm_apply]
      exact ev b
    rw [sub_smul, sub_eq_zero] at this
    have := congrArg (fun e : KDual J => e.fn 1) this
    change (f _).fn (Ideal.Quotient.mk J b * 1) = _ at this
    rwa [mul_one, fn_C] at this
  have key : (C ((f ((X 0 : A) • (0, 1))).fn 1) : A) • (X 1 : A) • ((1, 0) : D × D) =
      (C ((f ((X 1 : A) • (1, 0))).fn 1) : A) • (X 0 : A) • ((0, 1) : D × D) :=
    f.injective (by
      rw [hf (C _), hf (C _), sigC, sigC]
      refine LinearMap.ext fun w => ?_
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
      change ((C _ : A) • f _).fn _ = ((C _ : A) • f _).fn _
      rw [fn_C, fn_C, V, V 0]
      ring)
  have h1 : (f ((X 1 : A) • (1, 0))).fn 1 = 0 := by
    simpa [C_smul, X0_smul, X1_smul] using (congrArg (fun r : D × D => r.2.snd) key).symm
  refine n1 ((map_eq_zero_iff f f.injective).mp (LinearMap.ext fun w => ?_))
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
  change (f _).fn _ = 0
  rw [V]
  exact mul_eq_zero_of_right _ h1

/-! Length and support of the counterexample. -/

theorem len_eq : Module.length A (D × D) = 4 := by
  apply le_antisymm
  · have h := Submodule.length_le_length_restrictScalars ℂ (⊤ : Submodule A (D × D))
    rw [Submodule.restrictScalars_top, Module.length_top, Module.length_top] at h
    refine h.trans_eq ?_
    change Module.length ℂ ((ℂ × ℂ) × ℂ × ℂ) = 4
    simp [Module.length_eq_finrank]
  · let p := LinearMap.range (LinearMap.lsmul A (D × D) (X 0))
    let q := Submodule.torsionBy A (D × D) (X 1)
    let r := Submodule.torsionBy A (D × D) (X 0) ⊓ q
    have h1 : ⊥ < p :=
      bot_lt_iff_ne_bot.mpr ((Submodule.ne_bot_iff _).mpr ⟨_, ⟨(0, 1), rfl⟩, n0⟩)
    have h2 : p < r := by
      refine SetLike.lt_iff_le_and_exists.mpr
        ⟨?_, (X 1 : A) • (1, 0), ⟨sq0 0 1 _, sq0 1 1 _⟩, fun ⟨u, hu⟩ => ?_⟩
      · rintro _ ⟨u, rfl⟩
        exact ⟨sq0 0 0 u, sq0 1 0 u⟩
      · change (X 0 : A) • u = (X 1 : A) • (1, 0) at hu
        rw [X0_smul, X1_smul] at hu
        have := congrArg (fun r : D × D => r.1.snd) hu
        simp at this
    have h3 : r < q :=
      SetLike.lt_iff_le_and_exists.mpr ⟨inf_le_right, (0, 1),
        show (X 1 : A) • ((0, 1) : D × D) = 0 by simp [X1_smul], fun h => n0 h.1⟩
    have h4 : q < ⊤ := SetLike.lt_iff_le_and_exists.mpr ⟨le_top, (1, 0), trivial, n1⟩
    rw [Module.length_eq_height]
    exact Order.length_le_height (p := LTSeries.mk 4 ![⊥, p, r, q, ⊤]
      (Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; exacts [h1, h2, h3, h4])) le_top

theorem supp : ∀ p ∈ Module.support A (D × D), p.asIdeal = maxIdeal := fun p hp =>
  (hmax.eq_of_le p.isPrime.ne_top (Ideal.span_le.mpr (by
    rintro _ (rfl | rfl) <;>
      exact p.isPrime.mem_of_pow_mem 2 (Module.annihilator_le_of_mem_support hp
        (Module.mem_annihilator.mpr fun r => by rw [sq, mul_smul, sq0]))))).symm

theorem qk (N : Type) [AddCommGroup N] [Module A N] (h : IsoUpToCoord (D × D) (k × N)) : False :=
  qp (LinearMap.fst A k N) (1, 0) rfl (fun _ ha => Prod.ext (kz ha _) (smul_zero _)) h

end OMA.P_mo_263027

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263027.main) := by
  intro h
  rcases h (OMA.P_mo_263027.D × OMA.P_mo_263027.D) OMA.P_mo_263027.len_eq
    OMA.P_mo_263027.supp with h | h | h | h | h | h | h | h | h | h
  · exact OMA.P_mo_263027.cyc h
  · exact OMA.P_mo_263027.cyc h
  · exact OMA.P_mo_263027.cyc h
  · exact OMA.P_mo_263027.qk _ h
  · exact OMA.P_mo_263027.qk _ h
  · exact OMA.P_mo_263027.qk _ h
  · exact OMA.P_mo_263027.qk _ h
  · exact OMA.P_mo_263027.qp ((LinearMap.fst _ _ _).comp (LinearMap.fst _ _ _)) ((1, 0), 0) rfl
      (fun _ ha => Prod.ext (Prod.ext (OMA.P_mo_263027.kz ha _) (smul_zero _)) (smul_zero _)) h
  · exact OMA.P_mo_263027.c9 h
  · exact OMA.P_mo_263027.cD (Ideal.span_le.mpr (by
      rintro _ (rfl | rfl | rfl) <;> simp [OMA.P_mo_263027.hm])) h
