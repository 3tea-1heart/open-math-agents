import OMAStatements.S_mo_364374_c2

namespace OMA.P_mo_364374_c2

open OMA.S_mo_364374_c2 Matrix

section general

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

/-- A Cartan element on which every simple root takes the value 1. -/
lemma exists_height (H : LieSubalgebra ℂ L) (Δ : Finset (Module.Dual ℂ H))
    (hΔ : IsSimpleRoots H Δ) : ∃ h : H, ∀ α ∈ Δ, α h = 1 := by
  classical
  let b := Module.Basis.extend hΔ.linearIndependent
  let f : Module.Dual ℂ (Module.Dual ℂ H) := b.constr ℂ (fun _ => (1 : ℂ))
  refine ⟨(Module.evalEquiv ℂ H).symm f, fun α hα => ?_⟩
  rw [Module.apply_evalEquiv_symm_apply]
  have hm : α ∈ hΔ.linearIndependent.extend (Set.subset_univ _) :=
    hΔ.linearIndependent.subset_extend _ hα
  have hb : b ⟨α, hm⟩ = α := Module.Basis.extend_apply_self _ _
  conv_lhs => rw [← hb]
  exact Module.Basis.constr_basis _ _ _ _

omit [FiniteDimensional ℂ L] in
lemma root_ne_zero (H : LieSubalgebra ℂ L) (Δ : Finset (Module.Dual ℂ H))
    (hΔ : IsSimpleRoots H Δ) (h : H) (hh : ∀ α ∈ Δ, α h = 1) (β : Module.Dual ℂ H)
    (hβ : IsRoot H β) : β h ≠ 0 := by
  obtain ⟨c, hc⟩ := hΔ.sameSign β hβ
  have key : (∑ α ∈ Δ, c α • α : Module.Dual ℂ H) h = ((∑ α ∈ Δ, c α : ℕ) : ℂ) := by
    rw [LinearMap.sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun α hα => ?_
    simp [hh α hα]
  intro h0
  have hz : ((∑ α ∈ Δ, c α : ℕ) : ℂ) = 0 := by
    rw [← key]
    rcases hc with hc | hc
    · rw [← hc]; exact h0
    · have : (∑ α ∈ Δ, c α • α : Module.Dual ℂ H) = -β := by rw [hc, neg_neg]
      rw [this, LinearMap.neg_apply, h0, neg_zero]
  have hz' := Nat.cast_eq_zero.mp hz
  rw [Finset.sum_eq_zero_iff] at hz'
  have hs : (∑ α ∈ Δ, c α • α : Module.Dual ℂ H) = 0 :=
    Finset.sum_eq_zero fun α hα => by rw [hz' α hα, zero_smul]
  apply hβ.1
  rcases hc with hc | hc
  · rw [hc, hs]
  · rw [hc, hs, neg_zero]

/-- The centraliser of an element on which no root vanishes is the Cartan subalgebra. -/
lemma mem_cartan (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (h : H)
    (hh : ∀ β : Module.Dual ℂ H, IsRoot H β → β h ≠ 0) (x : L) (hx : ⁅(h : L), x⁆ = 0) :
    x ∈ H := by
  classical
  have htop : (⨆ χ : LieModule.Weight ℂ H L,
      (LieModule.genWeightSpace L χ).toSubmodule) = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' ℂ H L]
    rfl
  have hind : iSupIndep fun χ : LieModule.Weight ℂ H L =>
      (LieModule.genWeightSpace L χ).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace' ℂ H L)
  have hxt : x ∈ (⨆ χ : LieModule.Weight ℂ H L,
      (LieModule.genWeightSpace L χ).toSubmodule) := by rw [htop]; trivial
  obtain ⟨f, hf, hfx⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hxt
  have hsum : ∑ χ ∈ f.support, ⁅h, f χ⁆ = 0 := by
    rw [← lie_sum]
    have : ∑ χ ∈ f.support, f χ = x := hfx
    rw [this]; exact hx
  have hall := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind f.support
    (fun χ => ⁅h, f χ⁆) (fun χ _ => (LieModule.genWeightSpace L χ).lie_mem (hf χ)) hsum
  rw [← hfx]
  refine Submodule.sum_mem H.toSubmodule fun χ hχ => ?_
  have h1 : ⁅h, f χ⁆ = 0 := hall χ hχ
  by_cases h0 : χ.toLinear = 0
  · have h2 : (χ : H → ℂ) = 0 := by
      ext y; exact LinearMap.congr_fun h0 y
    have h3 : f χ ∈ LieModule.genWeightSpace L (χ : H → ℂ) := hf χ
    rw [h2] at h3
    have h4 := LieAlgebra.rootSpace_zero_eq ℂ L H
    have h5 : f χ ∈ H.toLieSubmodule := by rw [← h4]; exact h3
    exact h5
  · have hr : IsRoot H χ.toLinear := by
      obtain ⟨m, hm, hm'⟩ := LieModule.exists_forall_lie_eq_smul ℂ H L χ
      exact ⟨h0, m, hm, fun y => hm' y⟩
    have h2 : χ h ≠ 0 := hh _ hr
    obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace L (χ : H → ℂ) (f χ)).mp (hf χ) h
    have h3 : ∀ k : ℕ, ((LieModule.toEnd ℂ H L h - χ h • (1 : Module.End ℂ L)) ^ k) (f χ)
        = (-χ h) ^ k • f χ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul]
        simp [h1, pow_succ, mul_smul]
    rw [h3 k] at hk
    have h4 : f χ = 0 := (smul_eq_zero.mp hk).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr h2))
    rw [h4]; exact zero_mem _

/-- The obstruction: if `n` has the wanted form, some `h` with `[h, n] = n` has a nilpotent
centraliser. -/
lemma obstruction (n : L)
    (hn : ∀ h : L, ⁅h, n⁆ = n → ∃ a c : L, ⁅h, a⁆ = 0 ∧ ⁅h, c⁆ = 0 ∧ ⁅a, c⁆ = (2 : ℂ) • c ∧ c ≠ 0) :
    ¬ ∃ H : LieSubalgebra ℂ L, H.IsCartanSubalgebra ∧
      ∃ Δ : Finset (Module.Dual ℂ H), IsSimpleRoots H Δ ∧
      ∃ (e : Module.Dual ℂ H → L) (ε : Module.Dual ℂ H → ℂ),
        (∀ α ∈ Δ, IsRootVector H α (e α)) ∧ (∀ α ∈ Δ, ε α = 0 ∨ ε α = 1) ∧
        n = ∑ α ∈ Δ, ε α • e α := by
  rintro ⟨H, hH, Δ, hΔ, e, ε, he, -, hsum⟩
  obtain ⟨h, hh⟩ := exists_height H Δ hΔ
  have h1 : ⁅(h : L), n⁆ = n := by
    rw [hsum, lie_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [lie_smul, (he α hα).2 h, hh α hα, one_smul]
  obtain ⟨a, c, ha, hc, hac, hc0⟩ := hn h h1
  have hmem := mem_cartan H h (root_ne_zero H Δ hΔ h hh)
  have ha' := hmem a ha
  have hc' := hmem c hc
  obtain ⟨k, hk⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent ℂ H H ⟨a, ha'⟩
  have h2 : ∀ k : ℕ, ((LieModule.toEnd ℂ H H ⟨a, ha'⟩) ^ k) ⟨c, hc'⟩
      = (2 : ℂ) ^ k • (⟨c, hc'⟩ : H) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 : ⁅(⟨a, ha'⟩ : H), (⟨c, hc'⟩ : H)⁆ = (2 : ℂ) • (⟨c, hc'⟩ : H) :=
        Subtype.ext hac
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, LieModule.toEnd_apply_apply, h3,
        smul_smul, pow_succ]
  have h4 := h2 k
  rw [hk, LinearMap.zero_apply] at h4
  have h5 := (smul_eq_zero.mp h4.symm).resolve_left (pow_ne_zero _ two_ne_zero)
  exact hc0 (congrArg Subtype.val h5)

end general

/-! ### The example in `sp 6` -/

section ops

variable (a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 k : ℂ)

lemma tr3 : (!![a1, a2, a3; a4, a5, a6; a7, a8, a9] : Matrix (Fin 3) (Fin 3) ℂ)ᵀ = !![a1, a4, a7; a2, a5, a8; a3, a6, a9] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma neg3 : -(!![a1, a2, a3; a4, a5, a6; a7, a8, a9] : Matrix (Fin 3) (Fin 3) ℂ) = !![-a1, -a2, -a3; -a4, -a5, -a6; -a7, -a8, -a9] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma smul3 : k • (!![a1, a2, a3; a4, a5, a6; a7, a8, a9] : Matrix (Fin 3) (Fin 3) ℂ) = !![k * a1, k * a2, k * a3; k * a4, k * a5, k * a6; k * a7, k * a8, k * a9] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma add3 : (!![a1, a2, a3; a4, a5, a6; a7, a8, a9] : Matrix (Fin 3) (Fin 3) ℂ) + !![b1, b2, b3; b4, b5, b6; b7, b8, b9] =
    !![a1 + b1, a2 + b2, a3 + b3; a4 + b4, a5 + b5, a6 + b6; a7 + b7, a8 + b8, a9 + b9] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma sub3 : (!![a1, a2, a3; a4, a5, a6; a7, a8, a9] : Matrix (Fin 3) (Fin 3) ℂ) - !![b1, b2, b3; b4, b5, b6; b7, b8, b9] =
    !![a1 - b1, a2 - b2, a3 - b3; a4 - b4, a5 - b5, a6 - b6; a7 - b7, a8 - b8, a9 - b9] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma zero3 : (0 : Matrix (Fin 3) (Fin 3) ℂ) = !![0, 0, 0; 0, 0, 0; 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma eq3 : (!![a1, a2, a3; a4, a5, a6; a7, a8, a9] : Matrix (Fin 3) (Fin 3) ℂ) = !![b1, b2, b3; b4, b5, b6; b7, b8, b9] ↔
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 ∧ a8 = b8 ∧ a9 = b9 := by
  constructor
  · intro h
    exact ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1, congrFun (congrFun h 0) 2, congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 1, congrFun (congrFun h 1) 2, congrFun (congrFun h 2) 0, congrFun (congrFun h 2) 1, congrFun (congrFun h 2) 2⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

end ops

abbrev G := LieAlgebra.Symplectic.sp (Fin 3) ℂ

lemma mem_G (A B C D : Matrix (Fin 3) (Fin 3) ℂ) :
    fromBlocks A B C D ∈ LieAlgebra.Symplectic.sp (Fin 3) ℂ ↔ Bᵀ = B ∧ Cᵀ = C ∧ D = -Aᵀ := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.J,
    fromBlocks_transpose, fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨neg_injective h4, h1, h2.symm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h3.symm, by rw [h3]; simp, by rw [h1]⟩

/-- The matrix with blocks `A`, `B`, `C`, `-Aᵀ`, as an element of `sp 6`. -/
def mk (A B C : Matrix (Fin 3) (Fin 3) ℂ) (hB : Bᵀ = B) (hC : Cᵀ = C) : G :=
  ⟨fromBlocks A B C (-Aᵀ), (mem_G _ _ _ _).mpr ⟨hB, hC, rfl⟩⟩

lemma exists_mk (x : G) : ∃ A B C hB hC, x = mk A B C hB hC := by
  obtain ⟨x, hx⟩ := x
  have h := hx
  rw [← fromBlocks_toBlocks x, mem_G] at h
  refine ⟨x.toBlocks₁₁, x.toBlocks₁₂, x.toBlocks₂₁, h.1, h.2.1, Subtype.ext ?_⟩
  change x = fromBlocks _ _ _ _
  rw [← h.2.2, fromBlocks_toBlocks]

lemma lie_val (x y : G) : ((⁅x, y⁆ : G) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) =
    x.1 * y.1 - y.1 * x.1 := rfl

lemma lie_mk (A B C A' B' C' : Matrix (Fin 3) (Fin 3) ℂ) (hB hC hB' hC') :
    ((⁅mk A B C hB hC, mk A' B' C' hB' hC'⁆ : G) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) =
      fromBlocks (A * A' + B * C' - (A' * A + B' * C)) (A * B' - B * A'ᵀ - (A' * B - B' * Aᵀ))
        (C * A' - Aᵀ * C' - (C' * A - A'ᵀ * C))
        (C * B' + Aᵀ * A'ᵀ - (C' * B + A'ᵀ * Aᵀ)) := by
  rw [lie_val]
  simp only [mk, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg]

lemma sym3 (a b c d e f : ℂ) :
    (!![a, b, c; b, d, e; c, e, f] : Matrix (Fin 3) (Fin 3) ℂ)ᵀ = !![a, b, c; b, d, e; c, e, f] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma tz : (0 : Matrix (Fin 3) (Fin 3) ℂ)ᵀ = 0 := Matrix.transpose_zero

/-- The nilpotent element of Jordan type (4, 2). -/
def n0 : G := mk !![0, 1, 0; 0, 0, 0; 0, 0, 0] !![0, 0, 0; 0, 1, 0; 0, 0, 1] 0
  (sym3 _ _ _ _ _ _) tz

lemma h_form (A B C : Matrix (Fin 3) (Fin 3) ℂ) (hB : Bᵀ = B) (hC : Cᵀ = C)
    (hh : ⁅mk A B C hB hC, n0⁆ = n0) :
    A = !![3/2, A 0 1, A 0 2; 0, 1/2, 0; 0, 0, 1/2] ∧
    B = !![B 0 0, 0, B 0 2; 0, A 0 1, A 0 2; B 0 2, A 0 2, B 2 2] ∧ C = 0 := by
  have e := congrArg Subtype.val hh
  rw [n0, lie_mk, mk, fromBlocks_inj] at e
  rw [Matrix.eta_fin_three A, Matrix.eta_fin_three B, Matrix.eta_fin_three C] at e
  rw [Matrix.eta_fin_three B] at hB
  rw [Matrix.eta_fin_three C] at hC
  simp only [zero3, tr3, Matrix.mul_fin_three, neg3, add3, sub3, eq3, mul_zero, mul_one, zero_mul,
    one_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_neg, neg_mul, neg_neg] at e hB hC
  obtain ⟨e1, e2, e3, e4⟩ := e
  have hA' : A = !![3/2, A 0 1, A 0 2; 0, 1/2, 0; 0, 0, 1/2] := by
    conv_lhs => rw [Matrix.eta_fin_three A]
    rw [eq3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  have hB' : B = !![B 0 0, 0, B 0 2; 0, A 0 1, A 0 2; B 0 2, A 0 2, B 2 2] := by
    conv_lhs => rw [Matrix.eta_fin_three B]
    rw [eq3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  have hC' : C = 0 := by
    rw [Matrix.eta_fin_three C, zero3, eq3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  exact ⟨hA', hB', hC'⟩

lemma smul_val (k : ℂ) (x : G) : ((k • x : G) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) =
    k • x.1 := rfl

lemma n0_centraliser (h : G) (hh : ⁅h, n0⁆ = n0) :
    ∃ a c : G, ⁅h, a⁆ = 0 ∧ ⁅h, c⁆ = 0 ∧ ⁅a, c⁆ = (2 : ℂ) • c ∧ c ≠ 0 := by
  obtain ⟨A, B, C, hB, hC, rfl⟩ := exists_mk h
  obtain ⟨hA', hB', hC'⟩ := h_form A B C hB hC hh
  clear hh
  generalize A 0 1 = t3 at *
  generalize A 0 2 = t4 at *
  generalize B 0 0 = t1 at *
  generalize B 0 2 = t2 at *
  generalize B 2 2 = t5 at *
  subst hA' hB' hC'
  refine ⟨mk !![0, -t3, t4; 0, 1, 0; 0, 0, -1]
      !![-t4^2*t5 + t3^3 + t2*t4, 1/2*t4^2 - 3/2*t3^2, 3/2*t4*t5 - 1/2*t3*t4 - 1/2*t2;
         1/2*t4^2 - 3/2*t3^2, 2*t3, 0; 3/2*t4*t5 - 1/2*t3*t4 - 1/2*t2, 0, -2*t5] 0
      (sym3 _ _ _ _ _ _) tz,
    mk !![0, 0, -t3; 0, 0, 1; 0, 0, 0]
      !![t3*t4*t5 + t3^2*t4 - t2*t3, -1/2*t4*t5 - 3/2*t3*t4 + 1/2*t2, -t3*t5;
         -1/2*t4*t5 - 3/2*t3*t4 + 1/2*t2, 2*t4, t5; -t3*t5, t5, 0] 0
      (sym3 _ _ _ _ _ _) tz, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    rw [lie_mk, ZeroMemClass.coe_zero, ← fromBlocks_zero, fromBlocks_inj]
    simp only [zero3, tr3, Matrix.mul_fin_three, neg3, add3, sub3, eq3]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> ring
  · apply Subtype.ext
    rw [lie_mk, ZeroMemClass.coe_zero, ← fromBlocks_zero, fromBlocks_inj]
    simp only [zero3, tr3, Matrix.mul_fin_three, neg3, add3, sub3, eq3]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> ring
  · apply Subtype.ext
    rw [lie_mk, smul_val, mk, fromBlocks_smul, fromBlocks_inj]
    simp only [zero3, tr3, Matrix.mul_fin_three, neg3, add3, sub3, smul3, eq3]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> ring
  · intro h0
    have h1 : (1 : ℂ) = 0 :=
      congrFun (congrFun (congrArg Subtype.val h0) (Sum.inl 1)) (Sum.inl 2)
    exact one_ne_zero h1

lemma n0_mem : n0 ∈ ⁅(⊤ : LieIdeal ℂ G), (⊤ : LieIdeal ℂ G)⁆ := by
  have h : ⁅mk !![3/2, 0, 0; 0, 1/2, 0; 0, 0, 1/2] 0 0 tz tz, n0⁆ = n0 := by
    apply Subtype.ext
    rw [n0, lie_mk, mk, fromBlocks_inj]
    simp only [zero3, tr3, Matrix.mul_fin_three, neg3, add3, sub3, eq3]
    norm_num
  rw [← h]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

lemma n0_nilp : IsNilpotent (LieAlgebra.ad ℂ G n0) := by
  have h : IsNilpotent (n0 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) := by
    refine ⟨4, ?_⟩
    have h2 : (n0 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) ^ 2 =
        fromBlocks 0 !![0, 1, 0; -1, 0, 0; 0, 0, 0] 0 0 := by
      rw [pow_two, n0, mk, fromBlocks_multiply, fromBlocks_inj]
      simp only [zero3, tr3, Matrix.mul_fin_three, neg3, add3, sub3, eq3]
      norm_num
    rw [show 4 = 2 * 2 from rfl, pow_mul, h2, pow_two, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_zero]
  exact LieAlgebra.isNilpotent_ad_of_isNilpotent (x := n0) h

lemma act (x : G) (v : Fin 3 ⊕ Fin 3 → ℂ) : ⁅x, v⁆ = x.1 *ᵥ v := rfl

lemma act_inl (A B C : Matrix (Fin 3) (Fin 3) ℂ) (hB hC) (v : Fin 3 ⊕ Fin 3 → ℂ) (i : Fin 3) :
    (⁅mk A B C hB hC, v⁆ : Fin 3 ⊕ Fin 3 → ℂ) (Sum.inl i) =
      ∑ j, A i j * v (Sum.inl j) + ∑ j, B i j * v (Sum.inr j) := by
  rw [act, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; rfl

lemma act_inr (A B C : Matrix (Fin 3) (Fin 3) ℂ) (hB hC) (v : Fin 3 ⊕ Fin 3 → ℂ) (i : Fin 3) :
    (⁅mk A B C hB hC, v⁆ : Fin 3 ⊕ Fin 3 → ℂ) (Sum.inr i) =
      ∑ j, C i j * v (Sum.inl j) + ∑ j, -A j i * v (Sum.inr j) := by
  rw [act, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; rfl

instance : LieModule.IsFaithful ℂ G (Fin 3 ⊕ Fin 3 → ℂ) := by
  rw [LieModule.isFaithful_iff']
  intro x hx
  apply Subtype.ext
  ext i j
  have h := congrFun (hx (Pi.single j 1)) i
  rw [act, Matrix.mulVec_single_one] at h
  exact h

lemma single_symm (i : Fin 3) : (Matrix.single i i (1 : ℂ))ᵀ = Matrix.single i i 1 :=
  Matrix.transpose_single _ _ _

lemma single_sum (i j k : Fin 3) (v : Fin 3 → ℂ) :
    ∑ l, Matrix.single i j (1 : ℂ) k l * v l = if i = k then v j else 0 := by
  by_cases h : i = k
  · simp [Matrix.single_apply, h]
  · simp [h]

lemma mem_of_eq {N : LieSubmodule ℂ G (Fin 3 ⊕ Fin 3 → ℂ)} {a b : Fin 3 ⊕ Fin 3 → ℂ}
    (h : b ∈ N) (e : a = b) : a ∈ N := e ▸ h

instance : LieModule.IsIrreducible ℂ G (Fin 3 ⊕ Fin 3 → ℂ) := by
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := N.toSubmodule)
    fun h => hN ((LieSubmodule.toSubmodule_eq_bot N).mp h)
  have down : ∀ (w : Fin 3 ⊕ Fin 3 → ℂ) (i : Fin 3), w ∈ N → w (Sum.inl i) ≠ 0 →
      (Pi.single (Sum.inr i) 1 : Fin 3 ⊕ Fin 3 → ℂ) ∈ N := by
    intro w i hw hi
    have h := N.smul_mem (w (Sum.inl i))⁻¹
      (N.lie_mem (x := mk 0 0 (Matrix.single i i 1) tz (single_symm i)) hw)
    refine mem_of_eq h ?_
    funext j
    rcases j with j | j
    · rw [Pi.smul_apply, act_inl]; simp
    · rw [Pi.smul_apply, act_inr, single_sum i i j (fun l => w (Sum.inl l))]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hij, Pi.single_apply, Ne.symm hij]
  have up : ∀ (w : Fin 3 ⊕ Fin 3 → ℂ) (i : Fin 3), w ∈ N → w (Sum.inr i) ≠ 0 →
      (Pi.single (Sum.inl i) 1 : Fin 3 ⊕ Fin 3 → ℂ) ∈ N := by
    intro w i hw hi
    have h := N.smul_mem (w (Sum.inr i))⁻¹
      (N.lie_mem (x := mk 0 (Matrix.single i i 1) 0 (single_symm i) tz) hw)
    refine mem_of_eq h ?_
    funext j
    rcases j with j | j
    · rw [Pi.smul_apply, act_inl, single_sum i i j (fun l => w (Sum.inr l))]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hij, Pi.single_apply, Ne.symm hij]
    · rw [Pi.smul_apply, act_inr]; simp
  have ex : ∃ i, (Pi.single (Sum.inl i) 1 : Fin 3 ⊕ Fin 3 → ℂ) ∈ N := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
    rcases j with j | j
    · exact ⟨j, up _ j (down v j hv hj) (by simp)⟩
    · exact ⟨j, up v j hv hj⟩
  obtain ⟨i, hi⟩ := ex
  have hl : ∀ j, (Pi.single (Sum.inl j) 1 : Fin 3 ⊕ Fin 3 → ℂ) ∈ N := by
    intro j
    have h := N.lie_mem (x := mk (Matrix.single j i 1) 0 0 tz tz) hi
    refine mem_of_eq h ?_
    funext k
    rcases k with k | k
    · rw [act_inl, single_sum j i k (fun l => (Pi.single (Sum.inl i) 1 : Fin 3 ⊕ Fin 3 → ℂ) (Sum.inl l))]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Pi.single_apply, Ne.symm hjk]
    · rw [act_inr]; simp
  have hr : ∀ j, (Pi.single (Sum.inr j) 1 : Fin 3 ⊕ Fin 3 → ℂ) ∈ N :=
    fun j => down _ j (hl j) (by simp)
  refine eq_top_iff.mpr ?_
  intro w _
  rw [pi_eq_sum_univ' w]
  refine sum_mem fun j _ => N.smul_mem _ ?_
  have hs : ∀ j : Fin 3 ⊕ Fin 3, (Pi.single j 1 : Fin 3 ⊕ Fin 3 → ℂ) ∈ N := by
    rintro (j | j)
    · exact hl j
    · exact hr j
  refine mem_of_eq (hs j) ?_
  funext k
  simp [Pi.single_apply, eq_comm]

instance : LieAlgebra.HasCentralRadical ℂ G :=
  (LieAlgebra.hasCentralRadical_and_of_isIrreducible_of_isFaithful ℂ G (Fin 3 ⊕ Fin 3 → ℂ)).1

end OMA.P_mo_364374_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364374_c2.main) := by
  intro h
  exact OMA.P_mo_364374_c2.obstruction OMA.P_mo_364374_c2.n0
    OMA.P_mo_364374_c2.n0_centraliser
    (h OMA.P_mo_364374_c2.G OMA.P_mo_364374_c2.n0 OMA.P_mo_364374_c2.n0_mem
      OMA.P_mo_364374_c2.n0_nilp)
