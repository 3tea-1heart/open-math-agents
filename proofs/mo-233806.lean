import OMAStatements.S_mo_233806

section

open OMA.S_mo_233806 ContinuousLinearMap

theorem e_apply (i j : Bool × ℕ) : (e i : Bool × ℕ → ℂ) j = if j = i then 1 else 0 :=
  Pi.single_apply i 1 j

theorem inner_e (i : Bool × ℕ) (f : H) : inner ℂ (e i) f = f i := by
  simp [e, lp.inner_single_left]

theorem ext_e {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (S T : H →L[ℂ] F)
    (h : ∀ i, S (e i) = T (e i)) : S = T :=
  lp.ext_continuousLinearMap (by norm_num) fun i => ext_ring (h i)

theorem exD (d : Bool × ℕ → ℂ) (M : ℝ) (hM : ∀ i, ‖d i‖ ≤ M) :
    ∃ T : H →L[ℂ] H, (∀ (f : H) i, (T f : Bool × ℕ → ℂ) i = d i * f i) ∧
      ∀ i, T (e i) = d i • e i := by
  refine ⟨lp.mapCLM 2 (fun i => mul ℂ ℂ (d i)) ((norm_nonneg _).trans (hM (true, 0)))
    fun i => (opNorm_mul_apply_le ℂ ℂ _).trans (hM i), fun _ _ => rfl,
    fun i => lp.ext (funext fun j => ?_)⟩
  change d j * (e i : Bool × ℕ → ℂ) j = d i * (e i : Bool × ℕ → ℂ) j
  rcases eq_or_ne j i with rfl | h <;> simp [e_apply, *]

theorem exOp (d : Bool × ℕ → ℂ) (M : ℝ) (hM : ∀ i, ‖d i‖ ≤ M) :
    ∃ B : H →L[ℂ] H, ∀ (f : H) i, (B f : Bool × ℕ → ℂ) i = d i * f (i.1, i.2+1) := by
  obtain ⟨D, hD, -⟩ := exD d M hM
  have hg : Function.Injective fun i : Bool × ℕ => (i.1, i.2+1) := fun i j h => by
    simpa [Prod.ext_iff] using h
  have hs : ∀ f : H, Summable fun i => ‖f i‖ ^ (2 : ENNReal).toReal := fun f =>
    (lp.memℓp f).summable (by norm_num)
  let S : H →ₗ[ℂ] H :=
    { toFun := fun f => ⟨fun i => f (i.1, i.2+1), memℓp_gen ((hs f).comp_injective hg)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨D.comp (S.mkContinuous 1 fun f => ?_), fun _ _ => hD _ _⟩
  rw [one_mul]
  refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _) ?_
  rw [lp.norm_rpow_eq_tsum (by norm_num)]
  exact tsum_comp_le_tsum_of_inj (hs f) (fun _ => by positivity) hg

theorem OMA.solution : type_of% @OMA.S_mo_233806.main := by
  intro q c hq hq1 hc
  have hr : 1/2 < Real.sqrt (c + 1/4) := (Real.lt_sqrt (by norm_num)).2 (by linarith)
  have hpos : 0 < lam c true := show 0 < 1/2 + Real.sqrt (c + 1/4) by positivity
  have hneg : lam c false < 0 := sub_neg.2 hr
  have hid : ∀ s n, a q c (s, n) - a q c (s, n) ^ 2 + c
      = (1 - q ^ (2 * n)) * (c + lam c s ^ 2 * q ^ (2 * n)) := fun s n => by
    have : lam c s ^ 2 - lam c s - c = 0 := by
      have := Real.sq_sqrt (show 0 ≤ c + 1/4 by linarith)
      cases s <;> simp [lam] <;> nlinarith
    unfold a
    linear_combination (-q ^ (2 * n)) * this
  have hnn : ∀ s n, 0 ≤ a q c (s, n) - a q c (s, n) ^ 2 + c := fun s n => by
    rw [hid]
    exact mul_nonneg (sub_nonneg.2 (pow_le_one₀ hq.le hq1.le)) (by positivity)
  have hwsq : ∀ s n, (w q c (s, n) : ℂ) * w q c (s, n)
      = a q c (s, n) - a q c (s, n) * a q c (s, n) + c := fun s n => by
    simp only [← sq]
    exact_mod_cast Real.sq_sqrt (hnn s n)
  have hw0 : ∀ s, w q c (s, 0) = 0 := fun s => by simp [w, hid]
  have hwne : ∀ s n, w q c (s, n+1) ≠ 0 := fun s n => by
    refine (Real.sqrt_pos.2 ?_).ne'
    rw [hid]
    exact mul_pos (sub_pos.2 (pow_lt_one₀ hq.le hq1 (by omega))) (by positivity)
  have haq : ∀ s n, (a q c (s, n+1) : ℂ) = q^2 * a q c (s, n) := fun s n => by
    simp [a]; ring
  have ha_inj : Function.Injective (a q c) := by
    rintro ⟨s, n⟩ ⟨t, m⟩ h
    simp only [a] at h
    have hp := fun k => mul_pos hpos (pow_pos hq (2 * k))
    have hn := fun k => mul_neg_of_neg_of_pos hneg (pow_pos hq (2 * k))
    obtain rfl : s = t := by
      cases s <;> cases t <;> first | rfl | linarith [hp n, hp m, hn n, hn m]
    have hs : lam c s ≠ 0 := by cases s; exacts [hneg.ne, hpos.ne']
    rw [show n = m by
      have := pow_right_injective₀ hq hq1.ne (mul_left_cancel₀ hs h)
      omega]
  obtain ⟨A, hA, Ae⟩ := exD (fun i => a q c i) (1 + c) fun ⟨s, n⟩ => by
    simp only [Complex.norm_real]
    exact abs_le.2 ⟨by nlinarith [hnn s n], by nlinarith [hnn s n]⟩
  obtain ⟨B, hB⟩ := exOp (fun i => w q c (i.1, i.2+1)) (1 + c) fun i => by
    simp only [Complex.norm_real]
    refine (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le
      (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    nlinarith [sq_nonneg (a q c (i.1, i.2+1) - 1/2)]
  have Be0 : ∀ s, B (e (s, 0)) = 0 := fun s => lp.ext (funext fun j => by
    simp [hB, e_apply, Prod.ext_iff])
  have Be : ∀ s n, B (e (s, n + 1)) = (w q c (s, n + 1) : ℂ) • e (s, n) := fun s n =>
    lp.ext (funext fun ⟨t, m⟩ => by
      simp [hB, e_apply, -Complex.coe_smul]
      split_ifs with h <;> simp [h])
  have Aadj : adjoint A = A := Eq.symm <| (eq_adjoint_iff _ _).2 fun x y => tsum_congr fun i => by
    simp [hA]; ring
  have Ce : ∀ s n, adjoint B (e (s, n)) = (w q c (s, n+1) : ℂ) • e (s, n+1) := fun s n =>
    lp.ext (funext fun j => by
      rw [← inner_e j (adjoint B _), adjoint_inner_right, ← inner_conj_symm, inner_e, hB]
      rcases eq_or_ne j (s, n+1) with rfl | h
      · simp [e_apply, -Complex.coe_smul]
      · simp [e_apply, h, h.symm, -Complex.coe_smul])
  have comm : ∀ T : H →L[ℂ] H, (T * A = A * T ∧ T * B = B * T ∧ T * adjoint B = adjoint B * T) ↔
      ∃ z : Bool → ℂ, ∀ i, T (e i) = z i.1 • e i := by
    intro T
    constructor
    · rintro ⟨hTA, hTB, -⟩
      have hd : ∀ i, T (e i) = T (e i) i • e i := fun i => lp.ext (funext fun j => by
        rcases eq_or_ne j i with rfl | h
        · simp [e_apply]
        have := congrArg (fun x : H => x j) (DFunLike.congr_fun hTA (e i))
        simp [Ae, hA, ha_inj.eq_iff, h.symm] at this
        simp [this, e_apply, h])
      refine ⟨fun s => T (e (s, 0)) (s, 0), ?_⟩
      rintro ⟨s, n⟩
      dsimp only
      induction n with
      | zero => exact hd _
      | succ n ih =>
        have this : T (B (e (s, n+1))) = B (T (e (s, n+1))) := DFunLike.congr_fun hTB _
        rw [Be, hd (s, n+1), map_smul, map_smul, Be, ih] at this
        replace this := congrArg (fun x : H => x (s, n)) this
        simp [e_apply, hwne, mul_comm, -Complex.coe_smul] at this
        rw [hd (s, n+1), this]
    · rintro ⟨z, hz⟩
      refine ⟨?_, ?_, ?_⟩ <;> refine ext_e _ _ fun ⟨s, n⟩ => ?_ <;> cases n <;>
        simp [Ae, Be0, Be, Ce, hz, smul_smul, mul_comm, -Complex.coe_smul]
  have BA : B * A = ((q : ℂ) ^ 2) • (A * B) := by
    refine ext_e _ _ fun ⟨s, n⟩ => ?_
    cases n with
    | zero => simp [Ae, Be0, -Complex.coe_smul]
    | succ n =>
      simp [Ae, Be, smul_smul, haq, -Complex.coe_smul]
      ring_nf
  have CB : adjoint B * B = A - A * A + (c : ℂ) • 1 := by
    refine ext_e _ _ fun ⟨s, n⟩ => ?_
    have h := hwsq s n
    cases n <;> simp [Ae, Be0, Be, Ce, smul_smul, ← sub_smul, ← add_smul, ← h, hw0, -Complex.coe_smul]
  have BC : B * adjoint B = ((q : ℂ) ^ 2) • A - ((q : ℂ) ^ 4) • (A * A) + (c : ℂ) • 1 := by
    refine ext_e _ _ fun ⟨s, n⟩ => ?_
    have h := hwsq s (n+1)
    rw [haq] at h
    simp [Ae, Be, Ce, smul_smul, ← sub_smul, ← add_smul, h, -Complex.coe_smul]
    ring_nf
  refine ⟨A, B, Ae, Be0, Be, Aadj, BA, CB, BC, comm,
    fun S => ⟨fun h i j hij => ?_, fun h T hT => ?_⟩⟩
  · obtain ⟨P, hP, Pe⟩ := exD (fun k => if k.1 = i.1 then 1 else 0) 1 fun k => by split_ifs <;> simp
    have := congrArg (fun x : H => x i)
      (DFunLike.congr_fun (h P ((comm P).2 ⟨fun s => if s = i.1 then 1 else 0, Pe⟩)) (e j))
    simpa [Pe, hP, Ne.symm hij] using this.symm
  · obtain ⟨z, hz⟩ := (comm T).1 hT
    refine ext_e _ _ fun j => lp.ext (funext fun i => ?_)
    have key := DFunLike.congr_fun (ext_e ((innerSL ℂ (e i)).comp T) (z i.1 • innerSL ℂ (e i))
      fun k => by rcases eq_or_ne i k with rfl | hik <;> simp [inner_e, e_apply, *]) (S (e j))
    simp [inner_e] at key
    rcases eq_or_ne i.1 j.1 with hij | hij
    · simp [hz, key, hij]
    · simp [hz, key, h i j hij]

end
