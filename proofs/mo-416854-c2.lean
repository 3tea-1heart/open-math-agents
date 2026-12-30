import OMAStatements.S_mo_416854_c2

namespace OMA.P_mo_416854_c2

open OMA.S_mo_416854_c2 TensorProduct Coalgebra

universe u v

section general
variable {k : Type u} {A : Type v} [Field k] [Ring A]

theorem contract_repr [Bialgebra k A] (f : A →ₗ[k] k) (T : A →ₗ[k] A) {a : A} {ι : Type*}
    (r : Repr k a ι) : contract f T a = ∑ i ∈ r.index, f (r.left i) • T (r.right i) := by
  simp [contract, ← r.eq]

theorem conv_repr [Bialgebra k A] {f : A →ₗ[k] k} (h : IsConvIdempotent f) {a : A} {ι : Type*}
    (r : Repr k a ι) : ∑ i ∈ r.index, f (r.left i) * f (r.right i) = f a := by
  have := LinearMap.congr_fun h a
  simpa [← r.eq] using this

theorem counit_right [Bialgebra k A] {a : A} {ι : Type*} (r : Repr k a ι) :
    ∑ i ∈ r.index, counit (R := k) (r.right i) • r.left i = a := by
  have := congrArg (TensorProduct.rid k A) (sum_tmul_counit_eq r)
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using this

theorem contract_mul [Bialgebra k A] (f : A →ₗ[k] k) (x b : A) :
    contract f LinearMap.id (x * b) = ∑ i ∈ (ℛ k x).index, ∑ j ∈ (ℛ k b).index,
      f ((ℛ k x).left i * (ℛ k b).left j) • ((ℛ k x).right i * (ℛ k b).right j) := by
  simp [contract, ← (ℛ k x).eq, ← (ℛ k b).eq, Finset.sum_mul_sum]

theorem inv_antipode [HopfAlgebra k A]
    (hS : Function.Bijective (HopfAlgebra.antipode k (A := A))) :
    ∃ y : A →ₗ[k] A, ∀ (a : A) {ι : Type v} (r : Repr k a ι),
      ∑ i ∈ r.index, y (r.right i) * r.left i = counit (R := k) a • (1 : A) := by
  let e := LinearEquiv.ofBijective (HopfAlgebra.antipode k (A := A)) hS
  have he : ∀ x, HopfAlgebra.antipode k (e.symm x) = x := fun x => e.apply_symm_apply x
  refine ⟨e.symm.toLinearMap, fun a ι r => hS.1 ?_⟩
  rw [map_sum, map_smul, HopfAlgebra.antipode_one, ← HopfAlgebra.sum_antipode_mul_eq_smul r]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HopfAlgebra.antipode_mul_antidistrib]
  simp [he]

theorem cancel [HopfAlgebra k A]
    (hS : Function.Bijective (HopfAlgebra.antipode k (A := A))) (G : A →ₗ[k] A)
    (h : ∀ a : A, ∑ i ∈ (ℛ k a).index, (ℛ k a).right i * G ((ℛ k a).left i) = 0) (a : A) :
    G a = 0 := by
  obtain ⟨y, hy⟩ := inv_antipode (k := k) hS
  let r := ℛ k a
  have key := sum_tmul_tmul_eq r (fun i => ℛ k (r.left i)) (fun i => ℛ k (r.right i))
  let Ψ : A ⊗[k] (A ⊗[k] A) →ₗ[k] A :=
    LinearMap.mul' k A ∘ₗ TensorProduct.map (LinearMap.mul' k A ∘ₗ TensorProduct.map y LinearMap.id ∘ₗ
      (TensorProduct.comm k A A).toLinearMap) G ∘ₗ (TensorProduct.comm k A (A ⊗[k] A)).toLinearMap
  have hΨ : ∀ p q s : A, Ψ (p ⊗ₜ (q ⊗ₜ s)) = y s * q * G p := fun p q s => by simp [Ψ]
  have key2 := congrArg Ψ key
  simp only [map_sum, hΨ] at key2
  have h1 : ∀ i ∈ r.index, ∑ j ∈ (ℛ k (r.left i)).index,
      y (r.right i) * (ℛ k (r.left i)).right j * G ((ℛ k (r.left i)).left j) = 0 := by
    intro i _
    simp only [mul_assoc]
    rw [← Finset.mul_sum, h, mul_zero]
  rw [Finset.sum_eq_zero h1] at key2
  have h2 : ∀ i ∈ r.index, ∑ j ∈ (ℛ k (r.right i)).index,
      y ((ℛ k (r.right i)).right j) * (ℛ k (r.right i)).left j * G (r.left i)
        = G (counit (R := k) (r.right i) • r.left i) := by
    intro i _
    rw [← Finset.sum_mul, hy _ (ℛ k (r.right i))]
    simp
  rw [Finset.sum_congr rfl h2, ← map_sum, counit_right r] at key2
  exact key2.symm

theorem mult_of_ne [HopfAlgebra k A]
    (hS : Function.Bijective (HopfAlgebra.antipode k (A := A))) (γ : A →ₗ[k] k)
    (δ : Module.End k A) (hδ : IsDerivationUpTo γ δ) (c : A) (hc : δ c ≠ 0) (a b : A) :
    γ (a * b) = γ a * γ b := by
  have h0 : ∀ a b : A, contract γ LinearMap.id (a * b) * δ c
      = contract γ LinearMap.id a * contract γ LinearMap.id b * δ c := by
    intro a b
    have e1 := hδ (a * b) c
    have e2 := hδ a (b * c)
    rw [hδ a b] at e1
    rw [hδ b c, ← mul_assoc, e1] at e2
    simp only [mul_add, add_mul, mul_assoc] at e2 ⊢
    rw [add_assoc] at e2
    exact add_left_cancel (add_left_cancel e2)
  let ψ : A →ₗ[k] A →ₗ[k] k := (LinearMap.mul k A).compr₂ γ - (LinearMap.mul k k).compl₁₂ γ γ
  have hψ : ∀ x y, ψ x y = γ (x * y) - γ x * γ y := fun x y => by simp [ψ]
  have h1 : ∀ a b : A, ∑ j ∈ (ℛ k b).index,
      ψ a ((ℛ k b).left j) • ((ℛ k b).right j * δ c) = 0 := by
    intro a b
    let G : A →ₗ[k] A := ∑ j ∈ (ℛ k b).index,
      (ψ.flip ((ℛ k b).left j)).smulRight ((ℛ k b).right j * δ c)
    have hG : ∀ x, G x = ∑ j ∈ (ℛ k b).index,
      ψ x ((ℛ k b).left j) • ((ℛ k b).right j * δ c) := fun x => by simp [G]
    rw [← hG]
    refine cancel hS G (fun x => ?_) a
    have e := h0 x b
    rw [contract_mul, contract_repr γ _ (ℛ k x), contract_repr γ _ (ℛ k b), ← sub_eq_zero] at e
    rw [← e, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hG, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hψ, sub_smul, mul_sub, mul_assoc, smul_smul, mul_comm (γ ((ℛ k x).left i))]
  have h2 := cancel hS ((ψ a).smulRight (δ c)) (fun x => by simpa using h1 a x) b
  rw [LinearMap.smulRight_apply, smul_eq_zero, hψ] at h2
  exact sub_eq_zero.1 (h2.resolve_right hc)

theorem eq_counit [HopfAlgebra k A] (γ : A →ₗ[k] k) (hm : ∀ a b, γ (a * b) = γ a * γ b)
    (hi : IsConvIdempotent γ) (h0 : γ ≠ 0) : γ = counit := by
  have h1 : γ 1 = 1 := by
    by_contra h
    have e : γ 1 = γ 1 * γ 1 := by simpa using hm 1 1
    have e0 : γ 1 = 0 := by
      by_contra h'
      exact h (mul_left_cancel₀ h' (by rw [← e, mul_one]))
    exact h0 (LinearMap.ext fun a => by simpa [e0] using hm a 1)
  ext a
  let r := ℛ k a
  have key := sum_tmul_tmul_eq r (fun i => ℛ k (r.left i)) (fun i => ℛ k (r.right i))
  let Ψ : A ⊗[k] (A ⊗[k] A) →ₗ[k] k :=
    LinearMap.mul' k k ∘ₗ TensorProduct.map (γ ∘ₗ HopfAlgebra.antipode k)
      (LinearMap.mul' k k ∘ₗ TensorProduct.map γ γ)
  have hΨ : ∀ p q s : A, Ψ (p ⊗ₜ (q ⊗ₜ s)) = γ (HopfAlgebra.antipode k p) * (γ q * γ s) :=
    fun p q s => by simp [Ψ]
  have key2 := congrArg Ψ key
  simp only [map_sum, hΨ] at key2
  have e1 : ∀ i ∈ r.index, ∑ j ∈ (ℛ k (r.left i)).index,
      γ (HopfAlgebra.antipode k ((ℛ k (r.left i)).left j)) *
        (γ ((ℛ k (r.left i)).right j) * γ (r.right i)) =
      γ (counit (R := k) (r.left i) • r.right i) := by
    intro i _
    simp only [← mul_assoc, ← hm]
    simp only [hm _ (r.right i), ← Finset.sum_mul]
    rw [← map_sum, HopfAlgebra.sum_antipode_mul_eq_smul]
    simp [h1]
  have e2 : ∀ i ∈ r.index, ∑ j ∈ (ℛ k (r.right i)).index,
      γ (HopfAlgebra.antipode k (r.left i)) *
        (γ ((ℛ k (r.right i)).left j) * γ ((ℛ k (r.right i)).right j)) =
      γ (HopfAlgebra.antipode k (r.left i) * r.right i) := by
    intro i _
    rw [← Finset.mul_sum, conv_repr hi, hm]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← map_sum, ← map_sum,
    sum_counit_smul r, HopfAlgebra.sum_antipode_mul_eq_smul r] at key2
  simpa [h1] using key2

end general

/-- The monoid `{1, a, b}` with `x y = x` for `x` in `{a, b}`. -/
inductive M | e | a | b
  deriving DecidableEq

instance : Mul M := ⟨fun x y => match x with | .e => y | .a => .a | .b => .b⟩
instance : One M := ⟨.e⟩
instance : Monoid M where
  mul_assoc x y z := by cases x <;> rfl
  one_mul x := rfl
  mul_one x := by cases x <;> rfl

section ex
variable (k : Type u) [Field k]

noncomputable def s (m : M) : MonoidAlgebra k M := MonoidAlgebra.single m 1
noncomputable def co (m : M) : MonoidAlgebra k M →ₗ[k] k :=
  Finsupp.lapply m ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

variable {k}
theorem co_s (m n : M) : co k m (s k n) = if n = m then 1 else 0 := by
  simp [co, s, MonoidAlgebra.coeffLinearEquiv, Finsupp.single_apply]
theorem s_one : s k .e = 1 := rfl
theorem co_one : co k .e (1 : MonoidAlgebra k M) = 1 := by rw [← s_one, co_s]; rfl
theorem s_mul (m n : M) : s k m * s k n = s k (m * n) := by
  simp [s, MonoidAlgebra.single_mul_single]
theorem counit_s (m : M) : counit (R := k) (s k m) = 1 := by
  simp [s]
theorem comul_s (m : M) : comul (R := k) (s k m) = s k m ⊗ₜ s k m := by
  simp [s]
theorem ext_s {N : Type*} [AddCommGroup N] [Module k N] {f g : MonoidAlgebra k M →ₗ[k] N}
    (h : ∀ m, f (s k m) = g (s k m)) : f = g :=
  MonoidAlgebra.lhom_ext' fun m => LinearMap.ext_ring (h m)

theorem contract_s (f : MonoidAlgebra k M →ₗ[k] k) (T : Module.End k (MonoidAlgebra k M)) (m : M) :
    contract f T (s k m) = f (s k m) • T (s k m) := by
  simp [contract, comul_s]

theorem mul_formula (x y : MonoidAlgebra k M) :
    x * y = co k .e x • y + counit (R := k) y • (x - co k .e x • 1) := by
  have : LinearMap.mul k (MonoidAlgebra k M) =
      (LinearMap.lsmul k _).comp (co k .e) + ((LinearMap.lsmul k (MonoidAlgebra k M)).flip.comp
        (LinearMap.id - (co k .e).smulRight 1)).compl₂ counit := by
    refine ext_s fun m => ext_s fun n => ?_
    cases m <;> simp [s_mul, co_s, co_one, counit_s, s_one] <;> rfl
  simpa using LinearMap.congr_fun₂ this x y

theorem T_formula (x : MonoidAlgebra k M) :
    contract (co k .e) LinearMap.id x = co k .e x • 1 := by
  have : contract (co k .e) LinearMap.id = (co k .e).smulRight 1 := by
    refine ext_s fun m => ?_
    rw [contract_s]
    cases m <;> simp [co_s, s_one]
  simpa using LinearMap.congr_fun this x

theorem der_iff (δ : Module.End k (MonoidAlgebra k M)) (h1 : δ 1 = 0) (h2 : co k .e ∘ₗ δ = 0) :
    IsDerivationUpTo (co k .e) δ := by
  intro x y
  have h3 : co k .e (δ x) = 0 := LinearMap.congr_fun h2 x
  rw [T_formula, mul_formula x y, mul_formula (δ x) y, h3]
  simp [h1, add_comm]

theorem der_one (δ : Module.End k (MonoidAlgebra k M)) (h : IsDerivationUpTo (co k .e) δ) :
    δ 1 = 0 := by
  have := h 1 1
  rw [T_formula, co_one] at this
  simpa using this

theorem P_iff (δ : Module.End k (MonoidAlgebra k M)) (h1 : δ 1 = 0) :
    CondP (co k .e) δ ↔ co k .e ∘ₗ δ = 0 := by
  constructor
  · intro h
    refine ext_s fun m => ?_
    have e := h (s k m)
    rw [contract_s, contract_s, co_s] at e
    by_cases hm : m = .e
    · subst hm; simp [s_one, h1]
    · have e2 := congrArg (co k .e) e
      simpa [hm] using e2
  · intro h x
    have : contract (co k .e) δ = contract (co k .e ∘ₗ δ) δ := by
      refine ext_s fun m => ?_
      rw [contract_s, contract_s, h, co_s]
      by_cases hm : m = .e
      · subst hm; simp [s_one, h1]
      · simp [hm]
    rw [this]

theorem PL_iff (δ : Module.End k (MonoidAlgebra k M)) (h1 : δ 1 = 0) :
    CondPLinear (co k .e) δ ↔ co k .e ∘ₗ δ = 0 := by
  have h0 : contract (co k .e) δ = 0 := by
    refine ext_s fun m => ?_
    rw [contract_s, co_s]
    by_cases hm : m = .e
    · subst hm; simp [s_one, h1]
    · simp [hm]
  constructor
  · intro h
    refine LinearMap.ext fun x => ?_
    have e := congrArg (co k .e) (h x)
    rw [h0, T_formula] at e
    simpa [co_one] using e.symm
  · intro h x
    have h3 : co k .e (δ x) = 0 := LinearMap.congr_fun h x
    rw [h0, T_formula, h3]; simp

variable (k) in
/-- The solution space: `δ 1 = 0` and `γ ∘ δ = 0`. -/
noncomputable def L : Submodule k (Module.End k (MonoidAlgebra k M)) where
  carrier := {δ | δ 1 = 0 ∧ co k .e ∘ₗ δ = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], by rw [LinearMap.comp_add, h2, h4, add_zero]⟩
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    exact ⟨by simp [h1], by rw [LinearMap.comp_smul, h2, smul_zero]⟩

theorem mem_L (δ : Module.End k (MonoidAlgebra k M)) :
    δ ∈ L k ↔ δ 1 = 0 ∧ co k .e ∘ₗ δ = 0 := Iff.rfl

theorem mul_mem (δ δ' : Module.End k (MonoidAlgebra k M)) (h : δ ∈ L k) (h' : δ' ∈ L k) :
    δ * δ' ∈ L k :=
  ⟨by simp [h'.1], by
    rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h.2, LinearMap.zero_comp]⟩

theorem unit_mem (m n : M) (hm : m ≠ .e) (hn : n ≠ .e) : (co k m).smulRight (s k n) ∈ L k := by
  refine ⟨?_, ?_⟩
  · rw [LinearMap.smulRight_apply, ← s_one, co_s, if_neg (Ne.symm hm), zero_smul]
  · refine LinearMap.ext fun x => ?_
    simp [co_s, hn]

theorem example_part : ∃ (A : Type u) (_ : Ring A) (_ : Bialgebra k A)
      (γ : A →ₗ[k] k) (L : Submodule k (Module.End k A)),
        IsConvIdempotent γ ∧ γ ≠ 0 ∧ γ ≠ Coalgebra.counit ∧
        (∀ δ : Module.End k A, δ ∈ L ↔ IsDerivationUpTo γ δ ∧ CondP γ δ) ∧
        (∀ δ : Module.End k A, δ ∈ L ↔ IsDerivationUpTo γ δ ∧ CondPLinear γ δ) ∧
        (∀ δ ∈ L, ∀ δ' ∈ L, δ * δ' - δ' * δ ∈ L) ∧
        (∃ δ ∈ L, ∃ δ' ∈ L, δ * δ' - δ' * δ ≠ 0) := by
  refine ⟨MonoidAlgebra k M, inferInstance, inferInstance, co k .e, L k, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ext_s fun m => ?_
    cases m <;> simp [comul_s, co_s]
  · intro h
    have := LinearMap.congr_fun h 1
    simp [co_one] at this
  · intro h
    have := LinearMap.congr_fun h (s k .a)
    simp [co_s, counit_s] at this
  · intro δ
    exact ⟨fun h => ⟨der_iff δ h.1 h.2, (P_iff δ h.1).2 h.2⟩,
      fun h => ⟨der_one δ h.1, (P_iff δ (der_one δ h.1)).1 h.2⟩⟩
  · intro δ
    exact ⟨fun h => ⟨der_iff δ h.1 h.2, (PL_iff δ h.1).2 h.2⟩,
      fun h => ⟨der_one δ h.1, (PL_iff δ (der_one δ h.1)).1 h.2⟩⟩
  · exact fun δ h δ' h' => sub_mem (mul_mem δ δ' h h') (mul_mem δ' δ h' h)
  · refine ⟨_, unit_mem .a .b (by decide) (by decide), _, unit_mem .b .a (by decide) (by decide), ?_⟩
    intro h
    have := congrArg (co k .a) (LinearMap.congr_fun h (s k .a))
    simp [co_s] at this

end ex

end OMA.P_mo_416854_c2

open OMA.P_mo_416854_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_416854_c2.main := by
  refine ⟨fun k _ => example_part, fun k A _ _ _ hS γ hi h0 h1 δ hδ => ?_⟩
  by_contra hne
  obtain ⟨c, hc⟩ : ∃ c, δ c ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (LinearMap.ext h)
  exact h1 (eq_counit γ (mult_of_ne hS γ δ hδ c hc) hi h0)
