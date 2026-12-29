import OMAStatements.S_mo_507795_c2

namespace OMA.P_mo_507795_c2

open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv LinearMap

section Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- first inclusion, as an algebra map -/
noncomputable abbrev i1 : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
/-- second inclusion, as an algebra map -/
noncomputable abbrev i2 : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight

lemma conv_mem {X Y : Type*} [AddCommGroup X] [Module k X] [Coalgebra k X] [Ring Y] [Algebra k Y]
    (P : Submodule k Y) (u v : WithConv (X →ₗ[k] Y))
    (h : ∀ x y, u.ofConv x * v.ofConv y ∈ P) (x : X) : (u * v).ofConv x ∈ P := by
  rw [convMul_apply]
  induction (comul (R := k) x) using TensorProduct.induction_on with
  | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
  | tmul a b => simpa using h a b
  | add a b ha hb => simpa using P.add_mem ha hb

lemma comul_conv : (toConv (comul (R := k) (A := H))) =
    toConv (i1 (k := k) (H := H)).toLinearMap * toConv (i2 (k := k) (H := H)).toLinearMap := by
  ext x
  rw [convMul_apply]
  show comul (R := k) x = _
  induction (comul (R := k) x) using TensorProduct.induction_on with
  | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
  | tmul a b => simp
  | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]

lemma alg_right {Y : Type*} [Ring Y] [Algebra k Y] (g : H →ₐ[k] Y) :
    toConv g.toLinearMap * toConv (g.toLinearMap ∘ₗ antipode k) = 1 := by
  apply WithConv.ext
  have := algHom_comp_convMul_distrib g (toConv LinearMap.id) (toConv (antipode k (A := H)))
  rw [id_mul_antipode] at this
  rw [show toConv g.toLinearMap = toConv (g.toLinearMap ∘ₗ LinearMap.id) from rfl]
  refine Eq.trans this.symm ?_
  ext a; simp

lemma alg_left {Y : Type*} [Ring Y] [Algebra k Y] (g : H →ₐ[k] Y) :
    toConv (g.toLinearMap ∘ₗ antipode k) * toConv g.toLinearMap = 1 := by
  apply WithConv.ext
  have := algHom_comp_convMul_distrib g (toConv (antipode k (A := H))) (toConv LinearMap.id)
  rw [antipode_mul_id] at this
  rw [show toConv g.toLinearMap = toConv (g.toLinearMap ∘ₗ LinearMap.id) from rfl]
  refine Eq.trans this.symm ?_
  ext a; simp

lemma comul_antipode_conv : toConv (comul (R := k) (A := H) ∘ₗ antipode k) =
    toConv ((i2 (k := k) (H := H)).toLinearMap ∘ₗ antipode k) *
      toConv ((i1 (k := k) (H := H)).toLinearMap ∘ₗ antipode k) := by
  symm
  apply left_inv_eq_right_inv (a := toConv (comul (R := k) (A := H)))
  · rw [comul_conv, mul_assoc, ← mul_assoc (toConv ((i1 (k := k) (H := H)).toLinearMap ∘ₗ _)),
      alg_left, one_mul, alg_left]
  · exact alg_right (comulAlgHom k H)

lemma comul_antipode (x : H) : comul (R := k) (antipode k x) =
    TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k H H (comul (R := k) x)) := by
  have h := congrArg (fun f => f.ofConv x) (comul_antipode_conv (k := k) (H := H))
  simp only [convMul_apply] at h
  refine Eq.trans h ?_
  induction (comul (R := k) x) using TensorProduct.induction_on with
  | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
  | tmul a b => simp
  | add a b ha hb => first | (simp only [LinearMap.map_add, LinearEquiv.map_add, ha, hb]; done) | simp only [map_add, ha, hb]

/-- left type: the values of `f` span a left coideal, compatibly with `f` -/
def LT {X : Type*} [AddCommGroup X] [Module k X] (f : X →ₗ[k] H) : Prop :=
  ∀ x, comul (R := k) (f x) ∈ LinearMap.range (TensorProduct.map (LinearMap.id : H →ₗ[k] H) f)
/-- right type -/
def RT {X : Type*} [AddCommGroup X] [Module k X] (f : X →ₗ[k] H) : Prop :=
  ∀ x, comul (R := k) (f x) ∈ LinearMap.range (TensorProduct.map f (LinearMap.id : H →ₗ[k] H))

variable {X : Type*} [AddCommGroup X] [Module k X]

lemma LT.anti {f : X →ₗ[k] H} (h : LT f) : RT (antipode k ∘ₗ f) := by
  intro x
  obtain ⟨t, ht⟩ := h x
  refine ⟨TensorProduct.map LinearMap.id (antipode k) (TensorProduct.comm k H X t), ?_⟩
  rw [comp_apply, comul_antipode, ← ht]
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
  | tmul a b => simp
  | add a b ha hb => first | (simp only [LinearMap.map_add, LinearEquiv.map_add, ha, hb]; done) | simp only [map_add, ha, hb]

lemma RT.anti {f : X →ₗ[k] H} (h : RT f) : LT (antipode k ∘ₗ f) := by
  intro x
  obtain ⟨t, ht⟩ := h x
  refine ⟨TensorProduct.map (antipode k) LinearMap.id (TensorProduct.comm k X H t), ?_⟩
  rw [comp_apply, comul_antipode, ← ht]
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
  | tmul a b => simp
  | add a b ha hb => first | (simp only [LinearMap.map_add, LinearEquiv.map_add, ha, hb]; done) | simp only [map_add, ha, hb]

lemma LT.base {f : X →ₗ[k] H} (h : LT f)
    (hS : ∀ x, antipode k (f x) = algebraMap k H (counit (R := k) (f x))) (x : X) :
    f x = algebraMap k H (counit (R := k) (f x)) := by
  obtain ⟨t, ht⟩ := h x
  have h1 := mul_antipode_lTensor_comul_apply (R := k) (f x)
  have h2 : LinearMap.mul' k H (TensorProduct.map LinearMap.id
      ((Algebra.linearMap k H) ∘ₗ counit) (comul (R := k) (f x))) = f x := by
    have := congrArg (fun z => LinearMap.mul' k H (TensorProduct.map LinearMap.id
      (Algebra.linearMap k H) z)) (lTensor_counit_comul (R := k) (f x))
    simp only [map_tmul, mul'_apply, id_apply, Algebra.linearMap_apply, map_one, mul_one] at this
    refine Eq.trans ?_ this
    congr 1
    generalize (comul (R := k) (f x)) = z
    induction z using TensorProduct.induction_on with
    | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
    | tmul a b => simp
    | add a b ha hb => first | (simp only [LinearMap.map_add, LinearEquiv.map_add, ha, hb]; done) | simp only [map_add, ha, hb]
  rw [← h1]
  nth_rewrite 1 [← h2]
  rw [← ht]
  clear h1 h2 ht
  congr 1
  induction t using TensorProduct.induction_on with
  | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
  | tmul a b => simp [hS]
  | add a b ha hb => first | (simp only [LinearMap.map_add, LinearEquiv.map_add, ha, hb]; done) | simp only [map_add, ha, hb]

lemma RT.base {f : X →ₗ[k] H} (h : RT f)
    (hS : ∀ x, antipode k (f x) = algebraMap k H (counit (R := k) (f x))) (x : X) :
    f x = algebraMap k H (counit (R := k) (f x)) := by
  obtain ⟨t, ht⟩ := h x
  have h1 := mul_antipode_rTensor_comul_apply (R := k) (f x)
  have h2 : LinearMap.mul' k H (TensorProduct.map ((Algebra.linearMap k H) ∘ₗ counit)
      LinearMap.id (comul (R := k) (f x))) = f x := by
    have := congrArg (fun z => LinearMap.mul' k H (TensorProduct.map
      (Algebra.linearMap k H) LinearMap.id z)) (rTensor_counit_comul (R := k) (f x))
    simp only [map_tmul, mul'_apply, id_apply, Algebra.linearMap_apply, map_one, one_mul] at this
    refine Eq.trans ?_ this
    congr 1
    generalize (comul (R := k) (f x)) = z
    induction z using TensorProduct.induction_on with
    | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
    | tmul a b => simp
    | add a b ha hb => first | (simp only [LinearMap.map_add, LinearEquiv.map_add, ha, hb]; done) | simp only [map_add, ha, hb]
  rw [← h1]
  nth_rewrite 1 [← h2]
  rw [← ht]
  clear h1 h2 ht
  congr 1
  induction t using TensorProduct.induction_on with
  | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
  | tmul a b => simp [hS]
  | add a b ha hb => first | (simp only [LinearMap.map_add, LinearEquiv.map_add, ha, hb]; done) | simp only [map_add, ha, hb]

lemma descend (m : ℕ) : ∀ f : X →ₗ[k] H, (LT f ∨ RT f) →
    (∀ x, ((antipode k (A := H)) ^ m) (f x) = algebraMap k H (counit (R := k) (f x))) →
    ∀ x, f x = algebraMap k H (counit (R := k) (f x)) := by
  induction m with
  | zero => intro f _ h x; simpa using h x
  | succ m ih =>
    intro f hf h
    have key : ∀ x, antipode k (f x) = algebraMap k H (counit (R := k) (f x)) := by
      intro x
      have := ih (antipode k ∘ₗ f) (hf.symm.imp RT.anti LT.anti)
        (fun x => by have := h x; rw [pow_succ] at this; simpa using this) x
      simpa using this
    rcases hf with hf | hf
    · exact hf.base key
    · exact hf.base key

/-- the square of the antipode -/
noncomputable def sq : H →ₐc[k] H := BialgHom.ofAlgHom
  (AlgHom.ofLinearMap ((antipode k (A := H)) ^ 2) (by simp [pow_two])
    (by intro x y; simp [pow_two, antipode_mul_antidistrib]))
  (by ext x; simp [pow_two])
  (by
    ext x
    simp only [pow_two, AlgHom.comp_apply, AlgHom.ofLinearMap_apply, Module.End.mul_apply,
      comulAlgHom_apply, comul_antipode]
    induction (comul (R := k) x) using TensorProduct.induction_on with
    | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
    | tmul a b => simp
    | add a b ha hb => first | (simp only [LinearMap.map_add, LinearEquiv.map_add, ha, hb]; done) | simp only [map_add, ha, hb])

lemma exists_even (n : ℕ) : ∃ E : H →ₐc[k] H, ∀ x, E x = ((antipode k (A := H)) ^ (2 * n)) x := by
  induction n with
  | zero => exact ⟨BialgHom.id k H, fun x => by simp⟩
  | succ n ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨E.comp sq, fun x => ?_⟩
    rw [mul_add, pow_add, Module.End.mul_apply, BialgHom.comp_apply, hE]
    rfl

theorem antipode_injective [FiniteDimensional k H] :
    Function.Injective (antipode k (A := H)) := by
  set s := antipode k (A := H) with hs
  obtain ⟨n, hn⟩ : ∃ n, n = Module.finrank k H := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ := exists_even (k := k) (H := H) n
  have hEl : (E : H →ₗ[k] H) = s ^ (2 * n) := LinearMap.ext hE
  have hker : ∀ x, E (E x) = 0 → E x = 0 := by
    intro x hx
    rw [hE, hE, ← Module.End.mul_apply, ← pow_add] at hx
    rw [hE]
    have h1 := Module.End.ker_pow_eq_ker_pow_finrank_of_le (f := s) (m := 2 * n + 2 * n) (by omega)
    have h2 := Module.End.ker_pow_eq_ker_pow_finrank_of_le (f := s) (m := 2 * n) (by omega)
    have : x ∈ LinearMap.ker (s ^ (2 * n)) := by rw [h2, ← h1]; exact hx
    exact this
  -- the projection onto the range of `E`
  let e : H →ₗ[k] H := (E : H →ₗ[k] H)
  have he : ∀ x, e x = E x := fun _ => rfl
  have hkk : LinearMap.ker (e ∘ₗ e) = LinearMap.ker e := by
    apply le_antisymm
    · intro x hx; exact hker x hx
    · intro x hx
      have : e x = 0 := hx
      simp [this]
  have hrr : LinearMap.range (e ∘ₗ e) = LinearMap.range e := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, rfl⟩; exact ⟨e x, rfl⟩
    · have a := LinearMap.finrank_range_add_finrank_ker e
      have b := LinearMap.finrank_range_add_finrank_ker (e ∘ₗ e)
      rw [hkk] at b
      omega
  obtain ⟨χ, hχ⟩ : ∃ χ : H →ₗ[k] H, ∀ x, e (e (χ x)) = e x := by
    obtain ⟨g, hg⟩ := (e ∘ₗ e).rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_rangeRestrict _)
    refine ⟨g ∘ₗ (LinearMap.codRestrict (LinearMap.range (e ∘ₗ e)) e
      (fun x => by rw [hrr]; exact ⟨x, rfl⟩)), fun x => ?_⟩
    have := congrArg Subtype.val (LinearMap.congr_fun hg
      (LinearMap.codRestrict (LinearMap.range (e ∘ₗ e)) e
      (fun x => by rw [hrr]; exact ⟨x, rfl⟩) x))
    exact this
  obtain ⟨ψ, hψ⟩ : ∃ ψ : H →ₗ[k] H, ∀ x, ψ (e (e x)) = e x := by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
      ((LinearMap.ker (e ∘ₗ e)).liftQ (e ∘ₗ e) le_rfl) (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    refine ⟨((LinearMap.ker (e ∘ₗ e)).liftQ e hkk.le) ∘ₗ g, fun x => ?_⟩
    have := LinearMap.congr_fun hg (Submodule.Quotient.mk x)
    have h2 : g (e (e x)) = Submodule.Quotient.mk x := this
    rw [comp_apply, h2]
    rfl
  let π : H →ₗ[k] H := e ∘ₗ χ
  have hEπ : ∀ x, e (π x) = e x := hχ
  have hπψ : ∀ x, π x = ψ (e x) := by
    intro x
    rw [← hχ x, hψ]
    rfl
  have hcomul : ∀ x, comul (R := k) (e x) = TensorProduct.map e e (comul (R := k) x) :=
    fun x => (CoalgHomClass.map_comp_comul_apply E x).symm
  have hcounit : ∀ x, counit (R := k) (e x) = counit (R := k) x :=
    fun x => CoalgHomClass.counit_comp_apply E x
  let p : H →ₗc[k] H :=
    { π with
      counit_comp := by
        ext x
        show counit (R := k) (π x) = counit x
        rw [← hcounit (π x), hEπ, hcounit]
      map_comp_comul := by
        ext x
        show TensorProduct.map π π (comul (R := k) x) = comul (R := k) (π x)
        have h1 : comul (R := k) (π x) = TensorProduct.map e e (comul (R := k) (χ x)) :=
          hcomul (χ x)
        have h2 : ∀ t : H ⊗[k] H, TensorProduct.map e e t =
            TensorProduct.map ψ ψ (TensorProduct.map e e (TensorProduct.map e e t)) := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
          | tmul a b => simp [hψ]
          | add a b ha hb => simp only [map_add]; rw [← ha, ← hb]
        rw [h1, h2, ← hcomul, ← hcomul, hχ, hcomul]
        induction (comul (R := k) x) using TensorProduct.induction_on with
        | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
        | tmul a b => simp [hπψ]
        | add a b ha hb => first | (simp only [LinearMap.map_add, LinearEquiv.map_add, ha, hb]; done) | simp only [map_add, ha, hb] }
  have hp : p.toLinearMap = π := rfl
  let Q : WithConv (H →ₗ[k] H) := toConv LinearMap.id * toConv (s ∘ₗ π)
  -- `Q * π = id`
  have hQπ : Q * toConv π = toConv LinearMap.id := by
    have : toConv (s ∘ₗ π) * toConv π = 1 := by
      apply WithConv.ext
      have := convMul_comp_coalgHom_distrib (toConv s) (toConv LinearMap.id) p
      rw [antipode_mul_id] at this
      refine Eq.trans this.symm ?_
      ext a; simp
    rw [mul_assoc, this, mul_one]
  -- `E ∘ Q` is trivial
  have hEQ : ∀ x, e (Q.ofConv x) = algebraMap k H (counit (R := k) x) := by
    have h1 := algHom_comp_convMul_distrib (E : H →ₐ[k] H) (toConv LinearMap.id) (toConv (s ∘ₗ π))
    have h2 : e ∘ₗ (s ∘ₗ π) = e ∘ₗ s := by
      ext x
      have hc : ∀ y, e (s y) = s (e y) := by
        intro y
        rw [he, he, hE, hE, ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, pow_succ']
      simp only [comp_apply]
      rw [hc, hEπ, hc]
    have h3 := alg_right (k := k) (E : H →ₐ[k] H)
    intro x
    have h4 := LinearMap.congr_fun h1 x
    refine Eq.trans h4 ?_
    have h5 : (toConv ((E : H →ₐ[k] H).toLinearMap ∘ₗ (toConv (s ∘ₗ π)).ofConv)) =
      toConv ((E : H →ₐ[k] H).toLinearMap ∘ₗ antipode k) := congrArg toConv h2
    rw [h5]
    have h6 := congrArg (fun f => f.ofConv x) h3
    refine Eq.trans h6 ?_
    simp
  have hLT : LT Q.ofConv := by
    have h1 : toConv (comul (R := k) (A := H) ∘ₗ Q.ofConv) =
        toConv (i1 (k := k) (H := H)).toLinearMap *
          (toConv ((i2 (k := k) (H := H)).toLinearMap ∘ₗ Q.ofConv) *
          toConv ((i1 (k := k) (H := H)).toLinearMap ∘ₗ (s ∘ₗ π))) := by
      have a1 := congrArg toConv
        (algHom_comp_convMul_distrib (comulAlgHom k H) (toConv LinearMap.id) (toConv (s ∘ₗ π)))
      have a2 := congrArg toConv
        (algHom_comp_convMul_distrib (i2 (k := k) (H := H)) (toConv LinearMap.id)
          (toConv (s ∘ₗ π)))
      have a3 : toConv (comul (R := k) (A := H) ∘ₗ (s ∘ₗ π)) =
          toConv ((i2 (k := k) (H := H)).toLinearMap ∘ₗ (s ∘ₗ π)) *
          toConv ((i1 (k := k) (H := H)).toLinearMap ∘ₗ (s ∘ₗ π)) := by
        have b := congrArg (fun f => toConv (f.ofConv ∘ₗ p.toLinearMap))
          (comul_antipode_conv (k := k) (H := H))
        refine Eq.trans b ?_
        exact congrArg toConv (convMul_comp_coalgHom_distrib _ _ p)
      refine Eq.trans a1 ?_
      refine Eq.trans (congrArg₂ (· * ·) (comul_conv (k := k) (H := H)) a3) ?_
      refine Eq.trans ?_ (congrArg (fun z => toConv (i1 (k := k) (H := H)).toLinearMap *
          (z * toConv ((i1 (k := k) (H := H)).toLinearMap ∘ₗ (s ∘ₗ π)))) a2.symm)
      simp only [toConv_ofConv, ← mul_assoc]
      rfl
    intro x
    have h2 := congrArg (fun f => f.ofConv x) h1
    have h3 : comul (R := k) (Q.ofConv x) = _ := h2
    rw [h3]
    apply conv_mem
    intro a b
    have h4 : ∀ b, (toConv ((i2 (k := k) (H := H)).toLinearMap ∘ₗ Q.ofConv) *
          toConv ((i1 (k := k) (H := H)).toLinearMap ∘ₗ (s ∘ₗ π))).ofConv b ∈
          LinearMap.range (TensorProduct.map (LinearMap.id : H →ₗ[k] H) Q.ofConv) := by
      apply conv_mem
      intro u v
      exact ⟨s (π v) ⊗ₜ u, by simp⟩
    obtain ⟨t, ht⟩ := h4 b
    rw [← ht]
    refine ⟨TensorProduct.map (LinearMap.mulLeft k a) LinearMap.id t, ?_⟩
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
    | tmul u v => simp
    | add u v hu hv => simp only [map_add, mul_add, hu, hv]
  have hcQ : ∀ x, counit (R := k) (Q.ofConv x) = counit (R := k) x := by
    intro x
    rw [← hcounit, hEQ]
    simp
  have hQ : Q = 1 := by
    ext x
    have := descend (2 * n) Q.ofConv (Or.inl hLT) (fun x => by
      rw [hcQ, ← hEQ, he, hE]) x
    rw [this, hcQ]
    simp
  have hπ : ∀ x, π x = x := by
    intro x
    rw [hQ, one_mul] at hQπ
    exact congrArg (fun f => f.ofConv x) hQπ
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have : Subsingleton H := Module.finrank_zero_iff.mp (hn ▸ h0)
    exact Subsingleton.elim _ _
  · rw [← hπ x, hπψ, he, hE, show 2 * n = (2 * n - 1) + 1 by omega, pow_succ,
      Module.End.mul_apply, hx, map_zero, map_zero]

theorem hopf_skew [FiniteDimensional k H] : ∃ T : H →ₗ[k] H, ∀ a : H,
    LinearMap.mul' k H (TensorProduct.map LinearMap.id T
      (TensorProduct.comm k H H (comul (R := k) a))) = algebraMap k H (counit (R := k) a) ∧
    LinearMap.mul' k H (TensorProduct.map T LinearMap.id
      (TensorProduct.comm k H H (comul (R := k) a))) = algebraMap k H (counit (R := k) a) := by
  have hinj := antipode_injective (k := k) (H := H)
  let s := LinearEquiv.ofInjectiveEndo (antipode k (A := H)) hinj
  have hs : ∀ x, antipode k (s.symm x) = x := fun x => s.apply_symm_apply x
  refine ⟨s.symm.toLinearMap, fun a => ⟨hinj ?_, hinj ?_⟩⟩
  · have h := mul_antipode_lTensor_comul_apply (R := k) a
    have e1 : antipode k (algebraMap k H (counit (R := k) a)) =
      algebraMap k H (counit (R := k) a) := by simp [Algebra.algebraMap_eq_smul_one]
    rw [e1, ← h]
    clear h
    induction (comul (R := k) a) using TensorProduct.induction_on with
    | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
    | tmul a b => simp [antipode_mul_antidistrib, hs]
    | add a b ha hb => first | (simp only [LinearMap.map_add, LinearEquiv.map_add, ha, hb]; done) | simp only [map_add, ha, hb]
  · have h := mul_antipode_rTensor_comul_apply (R := k) a
    have e1 : antipode k (algebraMap k H (counit (R := k) a)) =
      algebraMap k H (counit (R := k) a) := by simp [Algebra.algebraMap_eq_smul_one]
    rw [e1, ← h]
    clear h
    induction (comul (R := k) a) using TensorProduct.induction_on with
    | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
    | tmul a b => simp [antipode_mul_antidistrib, hs]
    | add a b ha hb => first | (simp only [LinearMap.map_add, LinearEquiv.map_add, ha, hb]; done) | simp only [map_add, ha, hb]

end Hopf

/-- the case of an arbitrary bialgebra map factored as a surjection followed by an injection -/
theorem factored {k A B C : Type*} [Field k] [Ring A] [Bialgebra k A] [Ring B] [Bialgebra k B]
    [Ring C] [Bialgebra k C] [FiniteDimensional k C]
    (φ : A →ₐc[k] B) (q : A →ₐc[k] C) (j : C →ₐ[k] B) (hq : Function.Surjective q)
    (hj : Function.Injective j) (hjq : ∀ a, j (q a) = φ a)
    (S : A →ₗ[k] B) (hS : OMA.S_mo_507795_c2.IsAntipodeFor φ S) :
    ∃ T : A →ₗ[k] B, OMA.S_mo_507795_c2.IsSkewAntipodeFor φ T := by
  have hS2 : toConv S * toConv (φ : A →ₗ[k] B) = 1 := by
    ext a; rw [convMul_apply]; simpa using (hS a).2
  let L : WithConv (C →ₗ[k] C) → WithConv (A →ₗ[k] B) := fun f =>
    toConv (j.toLinearMap ∘ₗ f.ofConv ∘ₗ (q : A →ₗc[k] C).toLinearMap)
  have hLmul : ∀ f g, L (f * g) = L f * L g := by
    intro f g
    apply WithConv.ext
    show j.toLinearMap ∘ₗ (f * g).ofConv ∘ₗ (q : A →ₗc[k] C).toLinearMap = _
    rw [convMul_comp_coalgHom_distrib, algHom_comp_convMul_distrib]
  have hLid : L (toConv LinearMap.id) = toConv (φ : A →ₗ[k] B) := by
    ext a; exact hjq a
  have hLinj : ∀ f, L f = 0 → f = 0 := by
    intro f hf
    ext c
    obtain ⟨a, rfl⟩ := hq c
    apply hj
    have : j (f.ofConv (q a)) = 0 := congrArg (fun f => f.ofConv a) hf
    rw [this]; simp
  let M : (C →ₗ[k] C) →ₗ[k] (C →ₗ[k] C) :=
    { toFun := fun f => (toConv LinearMap.id * toConv f).ofConv
      map_add' := fun f g => by
        show (toConv LinearMap.id * (toConv f + toConv g)).ofConv = _
        rw [mul_add]; rfl
      map_smul' := fun c f => by
        show (toConv LinearMap.id * (c • toConv f)).ofConv = _
        rw [mul_smul_comm]; rfl }
  have hMinj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h0 : toConv (LinearMap.id : C →ₗ[k] C) * toConv f = 0 := WithConv.ext hf
    have h1 : L (toConv f) = 0 := by
      have h2 := hLmul (toConv LinearMap.id) (toConv f)
      rw [h0, hLid] at h2
      have h3 : L 0 = 0 := by ext a; exact map_zero j
      rw [h3] at h2
      calc L (toConv f) = toConv S * toConv (φ : A →ₗ[k] B) * L (toConv f) := by rw [hS2, one_mul]
        _ = 0 := by rw [mul_assoc, ← h2, mul_zero]
    exact congrArg WithConv.ofConv (hLinj _ h1)
  obtain ⟨s, hs⟩ := (LinearMap.injective_iff_surjective.mp hMinj) (1 : WithConv (C →ₗ[k] C)).ofConv
  have hs1 : toConv (LinearMap.id : C →ₗ[k] C) * toConv s = 1 := WithConv.ext hs
  have hs2 : toConv s * toConv (LinearMap.id : C →ₗ[k] C) = 1 := by
    apply WithConv.ext
    apply hMinj
    have h : toConv LinearMap.id * (toConv s * toConv (LinearMap.id : C →ₗ[k] C)) =
        toConv LinearMap.id * 1 := by
      rw [← mul_assoc, hs1, one_mul, mul_one]
    exact congrArg WithConv.ofConv h
  let _ : HopfAlgebra k C :=
    { antipode := s
      mul_antipode_rTensor_comul := by
        ext c
        have := congrArg (fun f => f.ofConv c) hs2
        simp only [convMul_apply] at this
        exact this
      mul_antipode_lTensor_comul := by
        ext c
        have := congrArg (fun f => f.ofConv c) hs1
        simp only [convMul_apply] at this
        exact this }
  obtain ⟨T, hT⟩ := hopf_skew (k := k) (H := C)
  have hcom : ∀ a, comul (R := k) (q a) =
      TensorProduct.map (q : A →ₗ[k] C) (q : A →ₗ[k] C) (comul (R := k) a) :=
    fun a => (CoalgHomClass.map_comp_comul_apply q a).symm
  have hcou : ∀ a, counit (R := k) (q a) = counit (R := k) a :=
    fun a => CoalgHomClass.counit_comp_apply q a
  refine ⟨j.toLinearMap ∘ₗ T ∘ₗ (q : A →ₗ[k] C), fun a => ⟨?_, ?_⟩⟩
  · have h := congrArg j (hT (q a)).1
    rw [hcou, AlgHom.commutes] at h
    rw [← h, hcom]
    clear h
    induction (comul (R := k) a) using TensorProduct.induction_on with
    | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
    | tmul a b => simp [hjq]
    | add a b ha hb => first | (simp only [LinearMap.map_add, LinearEquiv.map_add, ha, hb]; done) | simp only [map_add, ha, hb]
  · have h := congrArg j (hT (q a)).2
    rw [hcou, AlgHom.commutes] at h
    rw [← h, hcom]
    clear h
    induction (comul (R := k) a) using TensorProduct.induction_on with
    | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
    | tmul a b => simp [hjq]
    | add a b ha hb => first | (simp only [LinearMap.map_add, LinearEquiv.map_add, ha, hb]; done) | simp only [map_add, ha, hb]

end OMA.P_mo_507795_c2

open TensorProduct Coalgebra in
theorem OMA.solution : type_of% @OMA.S_mo_507795_c2.main := by
  intro k A B _ _ _ _ _ _ _ φ ⟨S, hS⟩
  let f : A →ₐ[k] B := (φ : A →ₐ[k] B)
  let I : Ideal A := RingHom.ker f
  let j : (A ⧸ I) →ₐ[k] B := Ideal.kerLiftAlg f
  have hj : Function.Injective j := Ideal.kerLiftAlg_injective f
  have : (I.restrictScalars k).IsCoideal :=
    { counit_eq_zero := fun x hx => by
        have h0 : φ x = 0 := hx
        rw [← CoalgHomClass.counit_comp_apply φ x, h0, map_zero]
      map_mkQ_comul_eq_zero := fun x hx => by
        have h0 : φ x = 0 := hx
        have hinj := TensorProduct.map_injective_of_flat_flat j.toLinearMap j.toLinearMap hj hj
        have h1 := CoalgHomClass.map_comp_comul_apply φ x
        rw [h0, map_zero] at h1
        have key : ∀ t : A ⊗[k] A, TensorProduct.map j.toLinearMap j.toLinearMap
            (TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap
              (Ideal.Quotient.mkₐ k I).toLinearMap t) =
            TensorProduct.map (φ : A →ₗ[k] B) (φ : A →ₗ[k] B) t := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => first | (simp only [LinearMap.map_zero, LinearEquiv.map_zero]; done) | simp
          | tmul a b => rfl
          | add a b ha hb => first | (simp only [LinearMap.map_add, LinearEquiv.map_add, ha, hb]; done) | simp only [map_add, ha, hb]
        exact hinj (((key _).trans h1).trans (map_zero _).symm) }
  exact OMA.P_mo_507795_c2.factored φ (Bialgebra.Quotient.mkBialgHom I) j
    Ideal.Quotient.mk_surjective hj (fun a => rfl) S hS
