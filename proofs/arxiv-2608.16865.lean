import OMAStatements.S_arxiv_2608_16865

/-!
Proof (Doğa Özden and Claude) of Proposition 3.8 (first sentence) of arXiv:2608.16865
(Galindo–Rowell), plus invertibility.

Following the paper's proof: decompose `(V ⊕ W)^{⊗3}` into the eight summands indexed by words of
length three in `V` and `W` and compare both sides of (2.1) on each. On `V^{⊗3}` and `W^{⊗3}` the
operator `R ⊞ S` restricts to `R`, resp. `S`, so the braid relation there is that of `R`, resp. `S`
(`braid_pure`). On each mixed summand both sides move the unique factor `v` of the other type past
the remaining two by flips and apply `R` or `S` once to the two factors of the same type
(`braid_mixed`, used once with `v` in `W` and once with `v` in `V`). Invertibility:
`boxSum R⁻¹ S⁻¹` is a two-sided inverse of `boxSum R S` (`boxSum_leftInverse`).
-/

section

open TensorProduct OMA.S_arxiv_2608_16865

variable {V W U X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup X] [Module ℂ X]
variable (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
variable (B : U ⊗[ℂ] U →ₗ[ℂ] U ⊗[ℂ] U) (i : X →ₗ[ℂ] U)

@[simp] lemma boxSum_inl_inl (a b : V) :
    boxSum R S ((a, 0) ⊗ₜ (b, 0)) = map (.inl ℂ V W) (.inl ℂ V W) (R (a ⊗ₜ b)) := by
  simp [boxSum, Prod.mk_zero_zero]
@[simp] lemma boxSum_inl_inr (a : V) (b : W) : boxSum R S ((a, 0) ⊗ₜ (0, b)) = (0, b) ⊗ₜ (a, 0) := by
  simp [boxSum, Prod.mk_zero_zero]
@[simp] lemma boxSum_inr_inl (a : W) (b : V) : boxSum R S ((0, a) ⊗ₜ (b, 0)) = (b, 0) ⊗ₜ (0, a) := by
  simp [boxSum, Prod.mk_zero_zero]
@[simp] lemma boxSum_inr_inr (a b : W) :
    boxSum R S ((0, a) ⊗ₜ (0, b)) = map (.inr ℂ V W) (.inr ℂ V W) (S (a ⊗ₜ b)) := by
  simp [boxSum, Prod.mk_zero_zero]

@[simp] lemma R12_tmul_tmul (x y z : U) : R12 B (x ⊗ₜ y ⊗ₜ z) = B (x ⊗ₜ y) ⊗ₜ z := rfl
@[simp] lemma R23_tmul_tmul (x y z : U) :
    R23 B (x ⊗ₜ y ⊗ₜ z) = (TensorProduct.assoc ℂ U U U).symm (x ⊗ₜ B (y ⊗ₜ z)) := rfl

lemma braid_pure (Rx : X ⊗[ℂ] X →ₗ[ℂ] X ⊗[ℂ] X) (h : B ∘ₗ map i i = map i i ∘ₗ Rx)
    (hR : IsYB Rx) (a b c : X) :
    (R12 B ∘ₗ R23 B ∘ₗ R12 B) (i a ⊗ₜ i b ⊗ₜ i c) = (R23 B ∘ₗ R12 B ∘ₗ R23 B) (i a ⊗ₜ i b ⊗ₜ i c) := by
  have n : ∀ t, R12 B (map (map i i) i t) = map (map i i) i (R12 Rx t) ∧
      R23 B (map (map i i) i t) = map (map i i) i (R23 Rx t) := fun t => by
    simp [R12, R23, ← map_map_assoc, map_map_assoc_symm, map_map, h]
  have e := congrArg (map (map i i) i) (LinearMap.congr_fun hR (a ⊗ₜ b ⊗ₜ c))
  simpa only [LinearMap.comp_apply, ← (n _).1, ← (n _).2, map_tmul] using e

lemma braid_mixed (v : U) (h1 : ∀ a, B (i a ⊗ₜ v) = v ⊗ₜ i a) (h2 : ∀ a, B (v ⊗ₜ i a) = i a ⊗ₜ v)
    (t : X ⊗[ℂ] X) :
    R12 B (R23 B (map i i t ⊗ₜ v)) = (TensorProduct.assoc ℂ U U U).symm (v ⊗ₜ map i i t) ∧
    R23 B (R23 B (map i i t ⊗ₜ v)) = map i i t ⊗ₜ v ∧
    R12 B ((TensorProduct.assoc ℂ U U U).symm (v ⊗ₜ map i i t)) = R23 B (map i i t ⊗ₜ v) := by
  induction t using TensorProduct.induction_on <;> simp_all [tmul_add, add_tmul]

lemma apply_map_of_tmul (Rx : X ⊗[ℂ] X →ₗ[ℂ] X ⊗[ℂ] X) (h : ∀ a b, B (i a ⊗ₜ i b) = map i i (Rx (a ⊗ₜ b)))
    (t : X ⊗[ℂ] X) : B (map i i t) = map i i (Rx t) := by
  induction t using TensorProduct.induction_on <;> simp [*]

lemma isYB_boxSum (hR : IsYB R) (hS : IsYB S) : IsYB (boxSum R S) := by
  have kv := fun c => braid_mixed (boxSum R S) (.inl ℂ V W) (0, c)
    (boxSum_inl_inr R S · c) (boxSum_inr_inl R S c)
  have kw := fun c => braid_mixed (boxSum R S) (.inr ℂ V W) (c, 0)
    (boxSum_inr_inl R S · c) (boxSum_inl_inr R S c)
  unfold IsYB
  ext a b c <;> first
    | exact braid_pure (boxSum R S) (.inl ℂ V W) R (ext' (boxSum_inl_inl R S)) hR a b c
    | exact braid_pure (boxSum R S) (.inr ℂ V W) S (ext' (boxSum_inr_inr R S)) hS a b c
    | simp [kv, kw]

lemma boxSum_leftInverse (R' : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S' : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (hR : ∀ t, R' (R t) = t) (hS : ∀ t, S' (S t) = t) : boxSum R' S' ∘ₗ boxSum R S = .id := by
  ext a b <;> simp [apply_map_of_tmul (boxSum R' S') (.inl ℂ V W) R' (boxSum_inl_inl R' S'),
    apply_map_of_tmul (boxSum R' S') (.inr ℂ V W) S' (boxSum_inr_inr R' S'), hR, hS]

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16865.main := fun _ _ _ _ _ _ R S hR hS =>
  ⟨isYB_boxSum R S hR hS, fun hRb hSb =>
    let e := LinearEquiv.ofBijective R hRb
    let f := LinearEquiv.ofBijective S hSb
    (.ofLinearMap (boxSum R S) (boxSum e.symm f.symm)
      (boxSum_leftInverse _ _ R S e.apply_symm_apply f.apply_symm_apply)
      (boxSum_leftInverse R S _ _ e.symm_apply_apply f.symm_apply_apply) : _ ≃ₗ[ℂ] _).bijective⟩

end
