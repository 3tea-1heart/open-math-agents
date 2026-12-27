import OMAStatements.S_mo_97974

section
open OMA.S_mo_97974 Module

namespace Sol97974

variable {k g : ℕ} [NeZero k] {ω : ℂ} (hω : IsPrimitiveRoot ω k)

noncomputable def χ : AddChar (ZMod k) ℂ := AddChar.zmodChar k hω.pow_eq_one

lemma χ_val (t : ZMod k) : χ hω t = ω ^ t.val := AddChar.zmodChar_apply _ _

lemma orth (c : Flux k g) :
    ∑ a : Flux k g, χ hω (a ⬝ᵥ c) = if c = 0 then (Fintype.card (Flux k g) : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact (AddChar.sum_eq_zero_iff_ne_zero (ψ := ⟨fun a => χ hω (a ⬝ᵥ c), by simp,
      by simp [AddChar.map_add_eq_mul]⟩)).2 fun h0 => h <| funext fun i =>
      ((AddChar.zmodChar_primitive_of_primitive_root k hω).zmod_char_eq_one_iff k _).1 <| by
        simpa [χ] using DFunLike.congr_fun h0 (Pi.single i 1)

variable {V : Type} [AddCommGroup V] [Module ℂ V] (R : Rep k g ω V)

noncomputable def P (c : Flux k g) : V →ₗ[ℂ] V :=
  (Fintype.card (Flux k g) : ℂ)⁻¹ • ∑ a, χ hω (-(a ⬝ᵥ c)) • R.U a

lemma P_apply (c : Flux k g) (v : V) :
    P hω R c v = (Fintype.card (Flux k g) : ℂ)⁻¹ • ∑ a, χ hω (-(a ⬝ᵥ c)) • R.U a v := by
  simp [P, LinearMap.sum_apply]

lemma UU (x y : Flux k g) (v : V) : R.U x (R.U y v) = R.U (x + y) v := by rw [R.U_add]; rfl

lemma WW (x y : Flux k g) (v : V) : R.W x (R.W y v) = R.W (x + y) v := by rw [R.W_add]; rfl

lemma U_P (a c : Flux k g) (v : V) : R.U a (P hω R c v) = χ hω (a ⬝ᵥ c) • P hω R c v := by
  rw [P_apply, map_smul, map_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun b => ?_
  rw [map_smul, UU, smul_smul, Equiv.coe_addLeft, ← AddChar.map_add_eq_mul, add_dotProduct]
  congr 2
  ring

lemma P_U (a c : Flux k g) (v : V) : P hω R c (R.U a v) = χ hω (a ⬝ᵥ c) • P hω R c v := by
  rw [← U_P]
  simp only [P_apply, map_smul, map_sum, UU, add_comm]

lemma sum_P (v : V) : ∑ c, P hω R c v = v := by
  simp only [P_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, fun a c : Flux k g => (by simp [dotProduct_comm] : -(a ⬝ᵥ c) = c ⬝ᵥ -a),
    orth hω, neg_eq_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, R.U_zero,
    LinearMap.id_apply]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) v

lemma weyl' (a b : Flux k g) (v : V) : R.U a (R.W b v) = χ hω (a ⬝ᵥ b) • R.W b (R.U a v) := by
  rw [χ_val]; exact R.weyl a b v

lemma P_eigen (d c : Flux k g) (m : fixed R) :
    P hω R d (R.W c m) = if c = d then R.W c m else 0 := by
  have h : ∀ a, χ hω (-(a ⬝ᵥ d)) • R.U a (R.W c m) = χ hω (a ⬝ᵥ (c - d)) • R.W c m := fun a => by
    rw [weyl' hω, m.2 a, smul_smul, ← AddChar.map_add_eq_mul, dotProduct_sub, neg_add_eq_sub]
  simp only [P_apply, h, ← Finset.sum_smul, orth hω, sub_eq_zero]
  split_ifs
  · exact inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) _
  · simp

lemma P_W (b c : Flux k g) (v : V) : P hω R c (R.W b v) = R.W b (P hω R (c - b) v) := by
  simp only [P_apply, map_smul, map_sum, weyl' hω, smul_smul, ← AddChar.map_add_eq_mul,
    dotProduct_sub, neg_sub, neg_add_eq_sub]

noncomputable def coord (c : Flux k g) : V →ₗ[ℂ] fixed R :=
  LinearMap.codRestrict (fixed R) (R.W (-c) ∘ₗ P hω R c) fun v => show _ ∈ fixed R by
    intro a; simp [weyl' hω, U_P, smul_smul, ← AddChar.map_add_eq_mul]

noncomputable def E : V ≃ₗ[ℂ] (Flux k g → fixed R) :=
  { LinearMap.pi (coord hω R) with
    invFun := fun f => ∑ c, R.W c (f c)
    left_inv := fun v => by simp [coord, WW, R.W_zero, sum_P]
    right_inv := fun f => funext fun d => Subtype.ext <| by
      simp [coord, P_eigen, apply_ite (R.W (-d)), WW, R.W_zero] }

lemma E_apply (v : V) (c : Flux k g) : ((E hω R v c : fixed R) : V) = R.W (-c) (P hω R c v) := rfl

lemma E_U (a : Flux k g) (v : V) (c : Flux k g) :
    E hω R (R.U a v) c = χ hω (a ⬝ᵥ c) • E hω R v c :=
  Subtype.ext <| by simp [E_apply, P_U]

lemma E_W (b : Flux k g) (v : V) (c : Flux k g) : E hω R (R.W b v) c = E hω R v (c - b) :=
  Subtype.ext <| by rw [E_apply, E_apply, P_W, WW, neg_add_eq_sub, neg_sub]

lemma nat {V' : Type} [AddCommGroup V'] [Module ℂ V'] (R' : Rep k g ω V') (T : V ≃ₗ[ℂ] V')
    (hU : ∀ a v, T (R.U a v) = R'.U a (T v)) (hW : ∀ b v, T (R.W b v) = R'.W b (T v))
    (v : V) (c : Flux k g) : (E hω R' (T v) c : V') = T (E hω R v c) := by
  simp [E_apply, P_apply, hU, hW]

include hω in
lemma dim [FiniteDimensional ℂ V] : finrank ℂ V = k ^ g * finrank ℂ (fixed R) := by
  rw [(E hω R).finrank_eq, finrank_pi_fintype]
  simp

include hω in
lemma fixed_one [FiniteDimensional ℂ V] (h : finrank ℂ V = k ^ g) : finrank ℂ (fixed R) = 1 :=
  Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero (NeZero.ne k)) _)
    (by rw [mul_one, ← dim hω R, h])

noncomputable def model : Rep k g ω (Flux k g → ℂ) where
  U a := LinearMap.mulLeft ℂ fun c => χ hω (a ⬝ᵥ c)
  W b := LinearMap.funLeft ℂ ℂ (· - b)
  U_zero := LinearMap.ext fun f => funext fun c => by simp
  U_add a b := LinearMap.ext fun f => funext fun c => by simp [AddChar.map_add_eq_mul, mul_assoc]
  W_zero := LinearMap.ext fun f => funext fun c => by simp
  W_add a b := LinearMap.ext fun f => funext fun c => by simp [sub_sub]
  weyl a b f := funext fun c => by
    show χ hω (a ⬝ᵥ c) * f (c - b) = ω ^ (a ⬝ᵥ b).val * (χ hω (a ⬝ᵥ (c - b)) * f (c - b))
    rw [← χ_val hω, ← mul_assoc, ← AddChar.map_add_eq_mul, dotProduct_sub, add_sub_cancel]

end Sol97974

theorem OMA.solution : type_of% @OMA.S_mo_97974.main := by
  refine ⟨fun k g _ ω hω V _ _ _ R => ⟨⟨Sol97974.E hω R, fun a v c => by
    rw [Sol97974.E_U, Sol97974.χ_val]; rfl, Sol97974.E_W hω R⟩, Sol97974.dim hω R⟩, ?_,
    fun k g _ ω hω => ⟨Sol97974.model hω, by simp,
      fun a f c => congrArg (· * f c) (Sol97974.χ_val hω _)⟩⟩
  intro k g _ ω hω V V' _ _ _ _ _ _ R R' hV hV'
  have h1 := Sol97974.fixed_one hω R hV
  have h1' := Sol97974.fixed_one hω R' hV'
  let τ : fixed R ≃ₗ[ℂ] fixed R' := LinearEquiv.ofFinrankEq _ _ (by rw [h1, h1'])
  let T : V ≃ₗ[ℂ] V' :=
    (Sol97974.E hω R).trans ((LinearEquiv.piCongrRight fun _ => τ).trans (Sol97974.E hω R').symm)
  have ET : ∀ v c, Sol97974.E hω R' (T v) c = τ (Sol97974.E hω R v c) := by simp [T]
  refine ⟨T, fun a v => ?_, fun b v => ?_, fun T' hU hW => ?_⟩ <;>
    try exact (Sol97974.E hω R').injective (funext fun c => by simp [ET, Sol97974.E_U, Sol97974.E_W])
  obtain ⟨m, hm, hspan⟩ := finrank_eq_one_iff'.1 h1
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' _ (τ.map_ne_zero_iff.2 hm)).1 h1'
    ⟨T' m, fun a => by rw [← hU, m.2 a]⟩
  have hz' : T' m = z • (τ m : V') := (congrArg Subtype.val hz).symm
  have key : ∀ x : fixed R, T' x = z • (τ x : V') := fun x => by
    obtain ⟨t, rfl⟩ := hspan x
    simp [hz', smul_smul, mul_comm]
  refine ⟨z, fun h0 => hm (by simpa [h0] using key m), fun v =>
    (Sol97974.E hω R').injective (funext fun c => Subtype.ext ?_)⟩
  simp [Sol97974.nat hω R R' T' hU hW, ET, key]

end
