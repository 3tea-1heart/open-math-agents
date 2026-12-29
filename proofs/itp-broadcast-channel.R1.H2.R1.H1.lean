import OMAReductions.R_itp_broadcast_channel_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `itp-broadcast-channel.R1.H2.R1.H1`

1. Empty alphabets: a code at a positive blocklength supplies an input letter `x`, and the
   stochastic row `W x` then forces all three alphabets to be nonempty.
2. Zero-rate feasibility: take `kQ = kU = kV = 1` and a point mass on the input. A pmf on a
   one-point set has zero entropy, so all five (conditional) mutual informations vanish.
3. Single-input converse: the encoder is constant, so for each output word exactly
   `M₁ M₂ - 1` message pairs are decoded wrongly and the error is `1 - 1 / (M₁ M₂) > 1 / 4`.
-/

section

open OMA.S_itp_broadcast_channel Classical

variable {α β : Type*} [Fintype α] [Fintype β]

instance : Unique (Fin 1 × Fin 1) := Unique.mk' _

lemma sum_push (f : α → β) (p : α → ℝ) : ∑ b, push f p b = ∑ a, p a := by
  unfold push
  rw [Finset.sum_comm]
  simp

lemma ent_push [Unique β] (f : α → β) (p : α → ℝ) (h : ∑ a, p a = 1) :
    ent (push f p) = 0 := by
  rw [← sum_push f] at h
  simp_all [ent]

lemma ent_snd [Unique α] (p : α × β → ℝ) : ent (push Prod.snd p) = ent p := by
  simp [ent, push, Fintype.sum_prod_type]

lemma mi_zero [Unique α] (p : α × β → ℝ) (h : ∑ a, p a = 1) : mi p = 0 := by
  simp [mi, ent_snd, ent_push, h]

lemma cmi_zero (p : Fin 1 × β × Fin 1 → ℝ) (h : ∑ a, p a = 1) : cmi p = 0 := by
  simp [cmi, ent_snd, ent_push, h]

theorem OMA.solution : OMA.R_itp_broadcast_channel_R1_H2_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro kX kY₁ kY₂ W hW h0 R₁ R₂ hach
    obtain ⟨N, hN⟩ := hach.2.2 1 one_pos
    obtain ⟨enc, -⟩ := hN (N + 1) N.le_succ
    have x := enc ⟨0, Nat.le_max_left _ _⟩ ⟨0, Nat.le_max_left _ _⟩ 0
    have h1 := hW.2 x
    simp [x.pos.ne'] at h0
    rcases h0 with rfl | rfl <;> simp at h1
  · intro kX kY₁ kY₂ W hW hkX
    let P : Fin 1 × Fin 1 × Fin 1 × Fin kX → ℝ := Pi.single (0, 0, 0, ⟨0, hkX⟩) 1
    have hP : ∑ t, P t = 1 := Fintype.sum_pi_single' _ _
    have hj : ∑ z : _ × (Fin kY₁ × Fin kY₂), P z.1 * W z.1.2.2.2 z.2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp [← Finset.mul_sum, hW.2, hP]
    refine subset_closure
      ⟨le_rfl, le_rfl, 1, 1, 1, P, (Pi.single_nonneg.2 zero_le_one : 0 ≤ P), hP, ?_⟩
    simp [mi_zero, cmi_zero, sum_push, hj, hP]
  · intro kY₁ kY₂ W hW R₁ R₂ hach
    by_contra hne
    obtain ⟨R, hR, h⟩ : ∃ R, 0 < R ∧ (R = R₁ ∨ R = R₂) := by
      rcases not_and_or.1 hne with h | h
      exacts [⟨R₁, hach.1.lt_of_ne' h, .inl rfl⟩, ⟨R₂, hach.2.1.lt_of_ne' h, .inr rfl⟩]
    obtain ⟨N, hN⟩ := hach.2.2 4⁻¹ (by norm_num)
    obtain ⟨k, hk⟩ := exists_nat_ge (1 / R)
    let n := N + k
    obtain ⟨enc, dec₁, dec₂, herr⟩ := hN n (N.le_add_right k)
    let M := fun R : ℝ => Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊
    have h2 : 2 ≤ M R := le_max_of_le_right <| Nat.le_floor <| mod_cast
      Real.self_le_rpow_of_one_le one_le_two
        ((div_le_iff₀ hR).1 (hk.trans (Nat.cast_le.2 (k.le_add_left N))))
    have hM : 2 ≤ M R₁ * M R₂ := by
      rcases h with rfl | rfl
      exacts [Nat.mul_le_mul h2 (Nat.le_max_left 1 _), Nat.mul_le_mul (Nat.le_max_left 1 _) h2]
    have h3 : (2 : ℝ) ≤ _ := Nat.ofNat_le_cast.2 hM
    simp only [Subsingleton.elim (enc _ _ _) 0] at herr
    rw [← Fintype.sum_prod_type', Finset.sum_comm] at herr
    simp [← not_and_or, ← Prod.mk.injEq, Finset.sum_ite, Finset.filter_ne,
      -Finset.card_erase_of_mem, Finset.cast_card_erase_of_mem, ← Finset.mul_sum, ← Fintype.sum_pow,
      hW.2 0, -Nat.cast_mul] at herr
    rw [inv_mul_le_iff₀] at herr <;> linarith

end
