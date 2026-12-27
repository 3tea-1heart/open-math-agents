import OMAStatements.S_mo_481291

-- Problem: mo-481291
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Polynomial OMA.S_mo_481291 TensorProduct

-- Taylor expansion with polynomial coefficients
lemma T {k R : Type} [CommRing k] [CommRing R] [Algebra k R] (f : k[X]) (x e : R) :
    eval₂ (aeval x : k[X] →ₐ[k] R) e (taylor X (f.map C)) = aeval (x + e) f := by
  simp [taylor_apply, eval₂_comp, eval₂_map, aeval_def, add_comm]
  congr
  ext
  simp

-- A nonzero polynomial of least degree vanishing on W is invariant: apply linear forms to the coefficients of its increment.
lemma A {k : Type} [Field k] (W : SubGa k) (h : ∀ f ∈ functions W, ∃ a, f = C a) (g : k[X])
    (v : ∀ (R : Type) [CommRing R] [Algebra k R], ∀ e ∈ W.pts R, aeval e g = 0) : g = 0 := by
  induction i : g.natDegree using Nat.strong_induction_on generalizing g with | _ n j
  subst i
  obtain ⟨a, rfl⟩ := h g fun R _ _ x e m => by
    let f := g.map (algebraMap k R)
    have : taylor e f - f = 0 := by
      by_contra c
      have d : (taylor e f - f).natDegree < g.natDegree := ((natDegree_lt_natDegree_iff c).2 (degree_sub_lt_right (degree_taylor f e) (by rintro h; simp [h] at c) (leadingCoeff_taylor e f))).trans_le natDegree_map_le
      refine c (ext fun i => (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_)
      have := congr(coeff $(j _ ?_ (∑ i ∈ Finset.range g.natDegree, monomial i (φ ((taylor e f - f).coeff i))) (fun S _ _ y m' => ?_) rfl) i)
      · by_cases l : i < g.natDegree
        · simpa [coeff_monomial, l] using this
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      · exact Nat.lt_of_le_pred d.pos (natDegree_sum_le_of_forall_le _ _ fun i l => (natDegree_monomial_le _).trans (Nat.le_pred_of_lt (Finset.mem_range.1 l)))
      · let r : S →ₐ[k] R ⊗[k] S := Algebra.TensorProduct.includeRight
        let l : R →ₐ[k] R ⊗[k] S := Algebra.TensorProduct.includeLeft
        have a := W.map S _ r y m'
        have : aeval (r y) (taylor e f - f) = 0 := by
          simpa [f, l, taylor_apply, aeval_comp, v _ _ a] using v _ _ (add_mem a (W.map R _ l e m))
        rw [aeval_eq_sum_range' d] at this
        simpa [r, aeval_monomial, Algebra.smul_def, TensorProduct.smul_tmul', sub_mul] using congr(TensorProduct.lid k S (φ.rTensor S $this))
    simpa [f, taylor_eval, add_comm] using congr(eval x $(sub_eq_zero.1 this))
  simpa using v k 0 (zero_mem _)

lemma J (k : Type) [CommRing k] (n : ℕ) : (AdjoinRoot.root (X ^ n : k[X])) ^ n = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

lemma B {k : Type} [Field k] (f) (h : f ∈ functions (formal k)) : ∃ a : k, f = C a := by
  refine ⟨f.coeff 0, sub_eq_zero.1 (by_contra fun c => ?_)⟩
  let g := f - C (f.coeff 0)
  have := h _ 0 _ (mem_nilradical.2 ⟨_, J k (g.natDegree + 1)⟩)
  have : aeval (AdjoinRoot.root (X ^ (g.natDegree + 1) : k[X])) g = 0 := by simp_all [g, aeval_def]
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at this
  simpa using natDegree_le_of_dvd this c

-- The cocycle minus the coboundary of f has the leading term b n * e ^ n; adding a step to itself gives (2 ^ n - 2) * b n = 0.
theorem OMA.solution : type_of% @OMA.S_mo_481291.main := by
  classical
  refine ⟨fun k _ W => ⟨fun h g => ?_, fun h f i => ⟨f.coeff 0, ?_⟩⟩, fun k _ => ⟨B, fun _ c h => ?_⟩, fun k _ p _ _ => ⟨X ^ p, by simp [derivative_X_pow], fun h => ?_⟩, fun k _ f => ⟨fun h R _ _ I ⟨D⟩ x e i => ?_, fun h => ?_⟩⟩
  · contrapose!
    exact fun i => A W h g fun R _ _ => i R _ _
  · by_contra c
    obtain ⟨R, _, _, e, m, n⟩ := h _ (sub_ne_zero.2 c)
    have := i R 0 e m
    simp_all [aeval_def]
  · obtain ⟨f, d⟩ : ∃ f, derivative f = c 1 := ⟨(c 1).sum fun i a => monomial (i + 1) (a / (i + 1)), by
      simp [Polynomial.sum, Nat.cast_add_one_ne_zero]
      exact (as_sum_support _).symm⟩
    let G := taylor X (f.map C) - C f
    let b n := c n - G.coeff n
    have H n (i : ∀ m < n, b m = 0) (R : Type) [CommRing R] [Algebra k R] (x e : R) (j : e ^ (n + 1) = 0) :
        value c x e = aeval (x + e) f - aeval x f + aeval x (b n) * e ^ n := by
      have : value c x e = ∑ i ∈ Finset.range (n + 1 + G.natDegree), aeval x (c i) * e ^ i :=
        Finset.sum_subset (Finset.range_mono ((Nat.sInf_le j : nilpotencyClass e ≤ _).trans (by simp))) fun i _ l => by
          rw [pow_eq_zero_of_le (by simpa using l) (pow_nilpotencyClass ⟨_, j⟩), mul_zero]
      have g : aeval (x + e) f - aeval x f = eval₂ (aeval x : k[X] →ₐ[k] R) e G := by simp [G, T]
      rw [this, g, eval₂_eq_sum_range' _ (by omega : _ < n + 1 + G.natDegree), ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
        Finset.sum_eq_single n]
      · simp [b, sub_mul]
      · intro m _ l
        obtain l | l := l.lt_or_gt
        · simp [sub_eq_zero.1 (i m l)]
        · simp [pow_eq_zero_of_le l j]
      · exact fun h => by simp at h; omega
    have Z n : b n = 0 := by
      induction n using Nat.strong_induction_on with | _ n i
      match n with
      | 0 =>
        have := h k[X] X 0 0 .zero .zero
        simpa [H 0 (by simp)] using this
      | 1 => simp [b, G, taylor_coeff_one, derivative_map, eval_map, d]
      | n + 2 =>
        let t : AdjoinRoot (X ^ (n + 3) : k[X][X]) := .root _
        let x := AdjoinRoot.of (X ^ (n + 3) : k[X][X]) X
        have j : t ^ (n + 3) = 0 := J _ _
        have l := h _ x t t ⟨_, j⟩ ⟨_, j⟩
        rw [H _ i _ _ _ j, H _ i _ _ _ j, H _ i _ _ _ (by rw [← two_mul, mul_pow, j, mul_zero]), ← add_assoc] at l
        obtain ⟨s, m⟩ := sub_dvd_eval_sub (x + t) x ((b (n + 2)).map (algebraMap k _))
        simp only [eval_map_algebraMap, add_sub_cancel_left] at m
        have o : aeval x (b (n + 2)) = AdjoinRoot.of _ (b (n + 2)) :=
          (aeval_algebraMap_apply _ X _).trans (by rw [aeval_X_left]; rfl)
        have : AdjoinRoot.mk (X ^ (n + 3)) (C (b (n + 2) * (2 ^ (n + 2) - 2)) * X ^ (n + 2)) = 0 := by
          simp [← o, map_ofNat]
          linear_combination l + t ^ (n + 2) * m + s * j
        have := X_pow_dvd_iff.1 (AdjoinRoot.mk_eq_zero.1 this) (n + 2) (by simp)
        simp only [coeff_C_mul_X_pow] at this
        simp [sub_eq_zero] at this
        exact this.resolve_right fun h => by
          have : 2 ^ (n + 2) = 2 := by exact_mod_cast h
          grind [n.two_pow_pos]
    exact ⟨f, fun R _ _ x e ⟨n, i⟩ => by simp [H n (fun m _ => Z m) R x e (by simp [pow_succ, i]), Z]⟩
  · obtain ⟨a, h⟩ := B _ h
    simpa [(Fact.out : p.Prime).ne_zero] using congr(natDegree $h)
  · rw [← T, eval₂_eq_sum_range, Finset.sum_range_succ', Finset.sum_eq_zero fun n _ => ?_]
    · simp [taylor_coeff_zero, eval_map]
    have := congr(aeval x (eval X ($(factorial_smul_hasseDeriv (R := k[X]) (k := n + 1)) (f.map C))))
    simp [h] at this
    rw [← D.factorial_mul_dpow_eq_pow i, taylor_coeff]
    exact (mul_left_comm _ _ _).trans (by rw [← mul_assoc]; simp_all)
  · let e : DualNumber k[X] := .eps
    have i : e ^ 2 = 0 := by simp [e, sq]
    have := h _ (.span {e}) ⟨DividedPowers.OfSquareZero.dividedPowers (by simp [Ideal.span_singleton_pow, i])⟩ (algebraMap k[X] _ X) e (Ideal.mem_span_singleton_self e)
    rw [aeval_add_of_sq_eq_zero _ _ _ i, add_eq_left, aeval_algebraMap_apply, aeval_X_left] at this
    simpa [e, TrivSqZeroExt.algebraMap_eq_inl] using congr(TrivSqZeroExt.snd $this)
