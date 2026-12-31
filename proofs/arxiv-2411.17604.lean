import OMAStatements.S_arxiv_2411_17604

open OMA.S_arxiv_2411_17604

-- Duality: if K pairs to zero with A modulo N, then the pairing of A with B gives characters of B / K, and there are [B : K] of them.
lemma dual {g N : ℕ} [NeZero N] (om : Lat g →ₗ[ℤ] Lat g →ₗ[ℤ] ℤ) (A B K S : AddSubgroup (Lat g))
    (h : ∀ a ∈ A, ∀ k ∈ K, (N : ℤ) ∣ om a k) (hS : ∀ a ∈ A, (∀ b ∈ B, (N : ℤ) ∣ om a b) → a ∈ S) :
    S.relIndex A ∣ K.relIndex B := by
  by_cases h0 : K.relIndex B = 0
  · simp [h0]
  have : (K.addSubgroupOf B).FiniteIndex := ⟨h0⟩
  have := Fintype.ofFinite (B ⧸ K.addSubgroupOf B)
  obtain ⟨ψ, e⟩ : ∃ ψ : A →+ AddChar (B ⧸ K.addSubgroupOf B) ℂ, ∀ a (b : B), ψ a b = ZMod.stdAddChar (om a b : ZMod N) :=
    ⟨.mk' (fun a => ZMod.stdAddChar.compAddMonoidHom
      (QuotientAddGroup.lift _ ((Int.castAddHom (ZMod N)).comp ((om a).toAddMonoidHom.comp B.subtype))
        fun k hk => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h a a.2 k hk))) fun a b => by
          ext ⟨x⟩
          exact (congrArg ZMod.stdAddChar (show ((om (a + b) x : ℤ) : ZMod N) = om a x + om b x by simp)).trans (AddChar.map_add_eq_mul _ _ _), fun _ _ => rfl⟩
  refine (AddSubgroup.index_dvd_of_le (H := ψ.ker) fun a ha => hS a a.2 fun b hb => ?_).trans ?_
  · have := e a ⟨b, hb⟩
    rw [ha] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (ZMod.injective_stdAddChar (this.symm.trans (AddChar.map_zero_eq_one _).symm))
  · rw [AddSubgroup.index_ker]
    refine (AddSubgroup.card_addSubgroup_dvd_card _).trans (dvd_of_eq ?_)
    rw [Nat.card_eq_fintype_card, AddChar.card_eq, ← Nat.card_eq_fintype_card]
    rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17604.main := by
  intro g N hN
  have := NeZero.of_pos hN
  let F : Lat g →ₗ[ℤ] (Fin g ⊕ Fin g → ZMod N) := (Int.castAddHom (ZMod N)).toIntLinearMap.compLeft _
  let M := LinearMap.ker F
  have hM x : x ∈ M ↔ ∀ i, (N : ℤ) ∣ x i := by simp [M, F, funext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hi : M.toAddSubgroup.index = (N ^ g) ^ 2 := by
    refine (AddSubgroup.index_ker F.toAddMonoidHom).trans ?_
    rw [AddMonoidHom.range_eq_top.2 (ZMod.intCast_surjective.comp_left)]
    simp [← pow_mul, mul_two]
  have hd (om : Lat g →ₗ[ℤ] Lat g →ₗ[ℤ] ℤ) x k (hk : k ∈ M) : (N : ℤ) ∣ om x k := by
    choose z hz using (hM k).1 hk
    rw [show k = (N : ℤ) • z from funext hz, map_smul]
    exact ⟨_, rfl⟩
  refine ⟨fun om h => ?_, ?_⟩
  · have ha x y : om x y = -om y x := by
      have := h (x + y)
      simp [h] at this
      linarith
    obtain ⟨H, ⟨h1, h2⟩, h3⟩ := (wellFounded_gt (α := Submodule ℤ (Lat g))).has_min
      {H | M ≤ H ∧ Splits om N H.toAddSubgroup} ⟨M, le_rfl, fun x _ y => hd om x y⟩
    refine ⟨H.toAddSubgroup, ?_, h2⟩
    have := dual om ⊤ H.toAddSubgroup M.toAddSubgroup H.toAddSubgroup (fun x _ => hd om x) fun x _ hx => by
      by_contra c
      refine h3 (H ⊔ Submodule.span ℤ {x}) ⟨h1.trans le_sup_left, ?_⟩ (by simpa [Submodule.span_le] using c)
      simp only [Splits, Submodule.mem_toAddSubgroup, Submodule.mem_sup, Submodule.mem_span_singleton]
      rintro _ ⟨a, u, _, ⟨r, rfl⟩, rfl⟩ _ ⟨b, v, _, ⟨t, rfl⟩, rfl⟩
      obtain ⟨p, hp⟩ := h2 a u b v
      obtain ⟨q, hq⟩ := hx a u
      obtain ⟨w, hw⟩ := hx b v
      exact ⟨p - t * q + r * w, by simp [h, ha a x, hp, hq, hw, -zsmul_eq_mul]; ring⟩
    rw [AddSubgroup.relIndex_top_right] at this
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hi, ← AddSubgroup.relIndex_mul_index (show M.toAddSubgroup ≤ H.toAddSubgroup from h1), sq]
    exact mul_dvd_mul_right this _
  · obtain ⟨om, h⟩ : ∃ om : Lat g →ₗ[ℤ] Lat g →ₗ[ℤ] ℤ, ∀ x y, om x y = ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i)) :=
      ⟨∑ i, ((LinearMap.proj (.inl i)).smulRight (LinearMap.proj (.inr i)) - (LinearMap.proj (.inr i)).smulRight (LinearMap.proj (.inl i))),
        by simp⟩
    refine ⟨om, h, by simp [h, mul_comm], fun H hH => ?_⟩
    have := dual om H ⊤ H M.toAddSubgroup hH fun a _ k => (hM a).2 (by
      rintro (i | i)
      · simpa [h, Pi.single_apply] using k (Pi.single (.inr i) 1) trivial
      · simpa [h, Pi.single_apply] using k (Pi.single (.inl i) 1) trivial)
    rw [AddSubgroup.relIndex_top_right, ← AddSubgroup.inf_relIndex_right] at this
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, ← hi, sq]
    refine (AddSubgroup.index_dvd_of_le (inf_le_left (b := H))).trans ?_
    rw [← AddSubgroup.relIndex_mul_index (inf_le_right (b := H))]
    exact mul_dvd_mul_right this _
