import OMAStatements.S_mo_124856

namespace OMA.P_mo_124856

open OMA.S_mo_124856

abbrev K := ZMod 2
abbrev B := MonoidAlgebra K (FreeMonoid (Fin 3))
abbrev V := ℕ →₀ K
abbrev M := ∀ b : B, B ⧸ Ideal.span {b}

lemma eq_one_of_mul_eq_one {x b : B} (h : x * b = 1) : b = 1 := by
  have key : ∀ p ∈ x.coeff.support ×ˢ b.coeff.support,
      UniqueMul x.coeff.support b.coeff.support p.1 p.2 → p.1 * p.2 = 1 := fun p hp hu => by
    rw [Finset.mem_product, Finsupp.mem_support_iff, Finsupp.mem_support_iff] at hp
    by_contra h1
    have := MonoidAlgebra.coeff_mul_mul_of_uniqueMul hu
    rw [h, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h1] at this
    exact mul_ne_zero hp.1 hp.2 this.symm
  have hc : x.coeff.support.card * b.coeff.support.card ≤ 1 := by
    by_contra hc
    obtain ⟨p, hp, q, hq, hne, up, uq⟩ := TwoUniqueProds.uniqueMul_of_one_lt_card (not_le.1 hc)
    have := (key p hp up).trans (key q hq uq).symm
    rw [Finset.mem_product] at hp
    exact hne (Prod.ext_iff.2 (uq hp.1 hp.2 this))
  obtain ⟨a, ha⟩ : x.coeff.support.Nonempty := by simpa using left_ne_zero_of_mul_eq_one h
  have hb : b.coeff.support ⊆ {1} := fun c hc' => by
    have h1 := (Nat.le_mul_of_pos_right _ (Finset.card_pos.2 ⟨c, hc'⟩)).trans hc
    have h2 := (Nat.le_mul_of_pos_left _ (Finset.card_pos.2 ⟨a, ha⟩)).trans hc
    exact Finset.mem_singleton.2 (List.append_eq_nil_iff.1 (congrArg FreeMonoid.toList
      (key (a, c) (Finset.mk_mem_product ha hc') fun _ _ h3 h4 _ =>
        ⟨Finset.card_le_one.1 h1 _ h3 _ ha, Finset.card_le_one.1 h2 _ h4 _ hc'⟩))).2
  have h0 : b = .single 1 (b.coeff 1) :=
    MonoidAlgebra.coeff_injective (Finsupp.support_subset_singleton.1 hb)
  obtain e | e := (by decide : ∀ k : K, k = 0 ∨ k = 1) (b.coeff 1) <;> rw [e] at h0
  · simp [h0] at h
  · exact h0

noncomputable def g (m : ℕ) : V := if _ : m % 2 = 1 then -(g (m / 2) + .single m 1) else 0

noncomputable def ρ : B →ₐ[K] Module.End K V :=
  MonoidAlgebra.lift K _ _ (FreeMonoid.lift ![Finsupp.linearCombination K fun k => g (k / 2),
    Finsupp.lmapDomain K K (2 * ·), Finsupp.lmapDomain K K (· + 1)])

noncomputable def W : Submodule K V := .span K (.range fun n => .single (2 * n) 1)

lemma mem_W (n : ℕ) : .single (2 * n) 1 ∈ W := Submodule.subset_span ⟨n, rfl⟩

noncomputable def A : Subring B where
  carrier := {b | ∀ v ∈ W, ρ b v ∈ W}
  mul_mem' ha hb v hv := by simpa using ha _ (hb v hv)
  one_mem' v hv := by simpa
  add_mem' ha hb v hv := by simpa using add_mem (ha v hv) (hb v hv)
  zero_mem' v _ := by simp
  neg_mem' ha v hv := by simpa using ha v hv

noncomputable def t (i : Fin 3) : B := .of K _ (.of i)

noncomputable def XU : (Matrix (Fin 2) (Fin 2) B)ˣ := by
  refine ⟨!![1 + t 0 * t 1, t 0 + t 2 + t 0 * t 1 * t 2; t 1, 1 + t 1 * t 2],
    !![1 + t 2 * t 1, -(t 0 + t 2 + t 2 * t 1 * t 0); -t 1, 1 + t 1 * t 0], ?_, ?_⟩ <;>
  funext i j <;> fin_cases i <;> fin_cases j <;> simp <;> noncomm_ring

lemma XU_mem (i j : Fin 2) : XU.1 i j ∈ A := fun v hv => by
  refine (Submodule.span_le (p := W.comap (ρ (XU.1 i j)))).2 (Set.range_subset_iff.2 fun n => ?_) hv
  have g_odd : g (2 * n + 1) = -(g n + .single (2 * n + 1) 1) := by
    rw [g, dif_pos (by omega), show (2 * n + 1) / 2 = n by omega]
  have g_even : g (2 * n) = 0 := by rw [g, dif_neg (by omega)]
  fin_cases i <;> fin_cases j <;> simp [XU, t, ρ, g_odd, g_even, mem_W, add_mem, -neg_add_rev]

lemma not_mem_A : 1 + t 2 * t 1 ∉ A := fun h => by
  have : W ≤ LinearMap.ker (Finsupp.lapply 1) := Submodule.span_le.2 (Set.range_subset_iff.2
    fun n => Finsupp.single_eq_of_ne (show 1 ≠ 2 * n by omega))
  simpa [ρ, t] using this (h _ (mem_W 0))

noncomputable instance : Module Bᵐᵒᵖ M :=
  .compHom M ((MonoidAlgebra.lift K K _ 1).toRingHom.fromOpposite fun _ _ => .all _ _)

instance : SMulCommClass B Bᵐᵒᵖ M := ⟨fun _ _ _ => smul_comm _ (_ : K) _⟩

noncomputable def R : Subring (TrivSqZeroExt B M) :=
  A.comap (TrivSqZeroExt.fstHom ℕ B M).toRingHom

lemma isClassical_R : IsClassical R := fun r hr => by
  have h1 : r.1.fst = 1 := by
    classical
    let m : M := Pi.single r.1.fst (Submodule.Quotient.mk 1)
    have := hr.2 ⟨.inr m, zero_mem A⟩ (Subtype.ext (TrivSqZeroExt.ext (by simp) (by
      simp [m, ← Pi.single_smul, ← Submodule.Quotient.mk_smul,
        (Submodule.Quotient.mk_eq_zero _).2])))
    have h := congrFun (congrArg (fun z : R => z.1.snd) this) r.1.fst
    simp [m, Ideal.mem_span_singleton'] at h
    obtain ⟨x, hx⟩ := h
    exact eq_one_of_mul_eq_one hx
  have e : r = 1 + ⟨.inr r.1.snd, zero_mem A⟩ :=
    Subtype.ext (TrivSqZeroExt.ext (by simp [h1]) (by simp))
  rw [e]
  exact IsNilpotent.isUnit_one_add ⟨2, Subtype.ext (by simp [pow_two])⟩

lemma not_isClassical_matR : ¬ IsClassical (Matrix (Fin 2) (Fin 2) R) := fun h => by
  let X : Matrix (Fin 2) (Fin 2) R := .of fun i j => ⟨.inl (XU.1 i j), XU_mem i j⟩
  let f : _ →+* Matrix (Fin 2) (Fin 2) (TrivSqZeroExt B M) := R.subtype.mapMatrix
  let U := Units.map (TrivSqZeroExt.inlHom B M).mapMatrix.toMonoidHom XU
  have hX : f X = U := rfl
  have hf : Function.Injective f := Matrix.map_injective Subtype.val_injective
  obtain ⟨V, hV⟩ := h X ⟨fun z hz => hf (by
      rw [map_zero, ← U.mul_left_eq_zero, ← hX, ← map_mul, hz, map_zero]),
    fun z hz => hf (by rw [map_zero, ← U.mul_right_eq_zero, ← hX, ← map_mul, hz, map_zero])⟩
  have h2 : f ↑V⁻¹ = ↑U⁻¹ :=
    U.eq_inv_of_mul_eq_one_left (by rw [← hX, ← hV, ← map_mul, V.mul_inv, map_one])
  have := (V.inv 0 0).2
  change (f ↑V⁻¹ 0 0).fst ∈ A at this
  rw [h2] at this
  exact not_mem_A this

end OMA.P_mo_124856

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124856.main) := by
  intro h
  exact OMA.P_mo_124856.not_isClassical_matR
    ((h _ _ ⟨ModuleCat.matrixEquivalence _ (0 : Fin 2)⟩).1 OMA.P_mo_124856.isClassical_R)
