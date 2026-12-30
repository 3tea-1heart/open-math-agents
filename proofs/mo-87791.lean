import OMAStatements.S_mo_87791

namespace OMA.P87791

open OMA.S_mo_87791 MvPolynomial

variable {F ι J : Type} [Field F] (w : ι → ℕ)

/-- The linear part in degree `k`. -/
noncomputable def lin (k : ℕ) : MvPolynomial ι F →ₗ[F] ({v : ι // w v = k} → F) :=
  LinearMap.pi fun v => lcoeff F (Finsupp.single v.1 1)

lemma lin_apply (k : ℕ) (p : MvPolynomial ι F) (v) :
    lin w k p v = coeff (Finsupp.single v.1 1) p := rfl

lemma lin_mul (k : ℕ) (p q : MvPolynomial ι F) :
    lin w k (p * q) = coeff 0 p • lin w k q + coeff 0 q • lin w k p := by
  classical
  ext v
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, lin_apply, lin_apply, lin_apply, coeff_mul,
    Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show (Finset.HasAntidiagonal.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} from rfl, Finset.sum_pair (by simp)]
  simp [mul_comm]

lemma lin_ne {k d : ℕ} {p : MvPolynomial ι F} (hp : IsWeightedHomogeneous w p d) (h : d ≠ k) :
    lin w k p = 0 := by
  ext v
  exact hp.coeff_eq_zero (Finsupp.single v.1 1) (by simpa [Finsupp.weight_single, v.2] using h.symm)

variable (hfin : ∀ k, Finite {v : ι // w v = k})

include hfin in
lemma span_of_adjoin {d : J → ℕ} {y : J → MvPolynomial ι F}
    (hy : ∀ j, IsWeightedHomogeneous w (y j) (d j)) (h : Algebra.adjoin F (Set.range y) = ⊤) (k : ℕ) :
    Submodule.span F (Set.range fun j : {j // d j = k} => lin w k (y j.1)) = ⊤ := by
  classical
  set S := Submodule.span F (Set.range fun j : {j // d j = k} => lin w k (y j.1))
  have key : ∀ p : MvPolynomial ι F, lin w k p ∈ S := by
    intro p
    have hp : p ∈ Algebra.adjoin F (Set.range y) := by rw [h]; trivial
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      by_cases hj : d j = k
      · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      · exact lin_ne w (hy j) hj ▸ S.zero_mem
    | algebraMap r =>
      convert S.zero_mem
      ext v
      rw [lin_apply, algebraMap_eq, coeff_C_of_ne_zero] <;> simp
    | add a b _ _ ha hb => simpa using S.add_mem ha hb
    | mul a b _ _ ha hb =>
      rw [lin_mul]; exact S.add_mem (S.smul_mem _ hb) (S.smul_mem _ ha)
  refine eq_top_iff.2 fun f _ => ?_
  have := hfin k
  have := Fintype.ofFinite {v : ι // w v = k}
  convert key (∑ v, f v • X v.1)
  ext u
  simp [lin_apply, coeff_sum, coeff_X, Finsupp.single_left_inj, Subtype.val_inj]

variable (hw : ∀ i, 1 ≤ w i)

include hw in
lemma lt_of_mem {m : ι →₀ ℕ} {i : ι} (hi : i ∈ m.support)
    (hm : m ≠ Finsupp.single i 1) : w i < Finsupp.weight w m := by
  have h0 := Finsupp.mem_support_iff.1 hi
  obtain ⟨l, hl⟩ := (Finsupp.support_nonempty_iff (f := m - Finsupp.single i 1)).2 fun h =>
    hm (by rw [← Finsupp.sub_add_single_one_cancel h0, h, zero_add])
  have := Finsupp.le_weight_of_ne_zero' w (Finsupp.mem_support_iff.1 hl)
  have := hw l
  rw [← Finsupp.weight_sub_single_add h0]
  omega

include hw in
lemma adjoin_of_span {d : J → ℕ} {y : J → MvPolynomial ι F}
    (hy : ∀ j, IsWeightedHomogeneous w (y j) (d j))
    (h : ∀ k, Submodule.span F (Set.range fun j : {j // d j = k} => lin w k (y j.1)) = ⊤) :
    Algebra.adjoin F (Set.range y) = ⊤ := by
  classical
  have key : ∀ k, ∀ i, w i = k → (X i : MvPolynomial ι F) ∈ Algebra.adjoin F (Set.range y) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      obtain ⟨q, ⟨hqA, hqH⟩, hql⟩ : lin w k (X i) ∈ (Subalgebra.toSubmodule
          (Algebra.adjoin F (Set.range y)) ⊓ weightedHomogeneousSubmodule F w k).map (lin w k) :=
        (h k).ge.trans (Submodule.span_le.2 (by
          rintro _ ⟨⟨j, rfl⟩, rfl⟩
          exact ⟨y j, ⟨Algebra.subset_adjoin ⟨j, rfl⟩, hy j⟩, rfl⟩)) Submodule.mem_top
      have hH := (hi ▸ isWeightedHomogeneous_X F w i).sub hqH
      have hr : X i - q ∈ Algebra.adjoin F (Set.range y) := by
        rw [as_sum (X i - q)]
        refine Subalgebra.sum_mem _ fun m hm => ?_
        have hm0 : coeff m (X i - q) ≠ 0 := mem_support_iff.1 hm
        rw [monomial_eq]
        refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.prod_mem _ fun j hj => Subalgebra.pow_mem _ ?_ _)
        by_cases hs : m = Finsupp.single j 1
        · subst hs
          refine absurd ?_ hm0
          show lin w k (X i - q) ⟨j, by simpa [Finsupp.weight_single] using hH hm0⟩ = 0
          rw [map_sub, hql, sub_self]
          rfl
        · exact ih _ (hH hm0 ▸ lt_of_mem w hw hj hs) j rfl
      simpa using Subalgebra.add_mem _ hr hqA
  rw [eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact key _ i rfl

include hw hfin in
lemma finite_weight (k : ℕ) : {m : ι →₀ ℕ | Finsupp.weight w m = k}.Finite := by
  classical
  have hS := (Set.finite_Iic k).preimage' (f := w) fun j _ => @Set.toFinite _ _ (hfin j)
  refine (Set.finite_Iic (∑ i ∈ hS.toFinset, Finsupp.single i k)).subset
    fun m (hm : _ = k) i => ?_
  by_cases hi : m i = 0
  · simp [hi]
  · have h1 : w i ≤ k := hm ▸ Finsupp.le_weight_of_ne_zero' w hi
    have h2 : m i ≤ k := hm ▸ Finsupp.le_weight w (by have := hw i; omega) m
    simpa [Finsupp.single_apply, h1] using h2

lemma aeval_homog {y : ι → MvPolynomial ι F} (hy : ∀ j, IsWeightedHomogeneous w (y j) (w j))
    {p : MvPolynomial ι F} {k : ℕ} (hp : IsWeightedHomogeneous w p k) :
    IsWeightedHomogeneous w (aeval y p) k := by
  classical
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  refine .sum _ _ _ fun m hm => ?_
  rw [← hp (mem_support_iff.1 hm)]
  exact (IsWeightedHomogeneous.prod _ _ _ fun i _ => (hy i).pow (m i)).C_mul _

include hw hfin in
lemma endo_inj {φ : MvPolynomial ι F →ₐ[F] MvPolynomial ι F}
    (hy : ∀ {p k}, IsWeightedHomogeneous w p k → IsWeightedHomogeneous w (φ p) k)
    (hs : Function.Surjective φ) : Function.Injective φ := by
  classical
  have hcomp : ∀ k p, weightedHomogeneousComponent w k (φ p) =
      φ (weightedHomogeneousComponent w k p) := by
    intro k p
    induction p using MvPolynomial.induction_on' with
    | monomial m a =>
      have h1 := isWeightedHomogeneous_monomial w m a rfl
      rw [weightedHomogeneousComponent_of_mem h1, weightedHomogeneousComponent_of_mem (hy h1),
        apply_ite φ, map_zero]
    | add p q hp hq => simp [hp, hq]
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hk : ∀ k, weightedHomogeneousComponent w k p = 0 := by
    intro k
    have := (finite_weight w hfin hw k).to_subtype
    have : FiniteDimensional F (weightedHomogeneousSubmodule F w k) := by
      rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
      exact Module.Finite.of_basis (basisRestrictSupport F _)
    refine (LinearMap.injOn_iff_surjOn (p := weightedHomogeneousSubmodule F w k)
      (f := φ.toLinearMap) fun _ => hy).2 (fun q hq => ?_)
      (weightedHomogeneousComponent_mem w p k) (Submodule.zero_mem _) ?_
    · obtain ⟨r, rfl⟩ := hs q
      exact ⟨_, weightedHomogeneousComponent_mem w r k,
        (hcomp k r).symm.trans (weightedHomogeneousComponent_eq_self hq)⟩
    · show φ _ = φ 0
      rw [← hcomp, hp, map_zero, map_zero]
  rw [← sum_weightedHomogeneousComponent w p, finsum_eq_zero_of_forall_eq_zero hk]

include hw hfin in
/-- The criterion for homogeneous generators. -/
theorem criterion {κ : Type} {d : κ → ℕ} (e : κ ≃ ι) (he : ∀ n, w (e n) = d n)
    {y : κ → MvPolynomial ι F} (hy : ∀ n, IsWeightedHomogeneous w (y n) (d n)) :
    Function.Bijective (aeval y : MvPolynomial κ F →ₐ[F] MvPolynomial ι F) ↔
      ∀ k, LinearIndependent F fun n : {n // d n = k} => lin w k (y n.1) := by
  classical
  have hsurj : Function.Surjective (aeval y : MvPolynomial κ F →ₐ[F] MvPolynomial ι F) ↔
      ∀ k, LinearIndependent F fun n : {n // d n = k} => lin w k (y n.1) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
    refine Iff.trans ⟨span_of_adjoin w hfin hy, adjoin_of_span w hw hy⟩
      (forall_congr' fun k => ?_)
    have := hfin k
    have := Fintype.ofFinite {v : ι // w v = k}
    let ek : {n // d n = k} ≃ {v : ι // w v = k} := e.subtypeEquiv fun n => by rw [he]
    have := Fintype.ofEquiv _ ek.symm
    have hc := (Fintype.card_congr ek).trans (Module.finrank_fintype_fun_eq_card F).symm
    exact ⟨fun h => linearIndependent_of_top_le_span_of_card_eq_finrank h.ge hc,
      (·.span_eq_top_of_card_eq_finrank' hc)⟩
  rw [← hsurj]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hc : ⇑(aeval y : MvPolynomial κ F →ₐ[F] _) = aeval (y ∘ e.symm) ∘ rename e :=
    funext fun p => by simp [bind₁_rename, Function.comp_def]
  rw [hc] at h ⊢
  exact (endo_inj w hfin hw (aeval_homog w fun i => by simpa [← he] using hy (e.symm i))
    h.of_comp).comp (rename_injective e e.injective)

include hfin in
theorem minimal {d : J → ℕ} {y : J → MvPolynomial ι F}
    (hy : ∀ j, IsWeightedHomogeneous w (y j) (d j)) (h : Algebra.adjoin F (Set.range y) = ⊤) :
    ∃ g : ι → J, Function.Injective g ∧ ∀ i, d (g i) = w i := by
  have key (k) : ∃ g : {v : ι // w v = k} → {j // d j = k}, Function.Injective g := by
    have := hfin k
    have := Fintype.ofFinite {v : ι // w v = k}
    have := (rank_span_le (R := F)
      (Set.range fun j : {j // d j = k} => lin w k (y j.1))).trans Cardinal.mk_range_le
    rw [span_of_adjoin w hfin hy h k, rank_top, rank_fun', ← Cardinal.mk_fintype] at this
    obtain ⟨g⟩ := this
    exact ⟨_, g.2⟩
  choose g hg using key
  exact ⟨_, (Equiv.sigmaFiberEquiv d).injective.comp ((Function.injective_id.sigma_map
    (β₂ := fun k => {j // d j = k}) hg).comp (Equiv.sigmaFiberEquiv w).symm.injective),
    fun i => (g (w i) ⟨i, rfl⟩).2⟩

/-! ### The numbers `2^s - 1` -/

lemma I_even (k : ℕ) (hk : 1 ≤ k) (s : ℕ) : 2 * k ≠ 2 ^ s - 1 := by
  cases s <;> simp [pow_succ] <;> omega

lemma I_odd (k : ℕ) (h : ∀ s : ℕ, k ≠ 2 ^ s - 1) (s : ℕ) : 2 * k + 1 ≠ 2 ^ s - 1 :=
  fun e => h (s - 1) (by cases s <;> simp [pow_succ] at e ⊢ <;> omega)

lemma I_pos (n : I) : 2 ≤ n.1 := by
  have h0 := n.2 0
  have h1 := n.2 1
  norm_num at h0 h1
  omega

def fwd (n : I) : P ⊕ I :=
  if h : n.1 % 2 = 0 then .inl ⟨n.1 / 2, by have := I_pos n; omega⟩
  else .inr ⟨n.1 / 2, fun s e => n.2 (s + 1)
    (by have := Nat.one_le_two_pow (n := s); rw [pow_succ]; omega)⟩

def bwd : P ⊕ I → I
  | .inl k => ⟨2 * k.1, I_even k.1 k.2⟩
  | .inr k => ⟨2 * k.1 + 1, I_odd k.1 k.2⟩

def eqv : I ≃ P ⊕ I :=
  ⟨fwd, bwd, fun n => by unfold fwd; split <;> exact Subtype.ext (by dsimp [bwd]; omega),
    by rintro (k | k) <;> simp only [fwd, bwd] <;> split_ifs <;> simp [Subtype.ext_iff] <;> omega⟩

lemma wt_eqv (n : I) : wt (eqv n) = n.1 / 2 := by
  show wt (fwd n) = _
  unfold fwd
  split <;> rfl

lemma wt_pos (v : P ⊕ I) : 1 ≤ wt v := by
  rcases v with k | k
  · exact k.2
  · have := I_pos k; show 1 ≤ k.1; omega

lemma wt_fin (k : ℕ) : Finite {v : P ⊕ I // wt v = k} :=
  Finite.of_injective (fun v => v.1.isLeft) (by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ h <;> simp_all [wt, Subtype.ext_iff] <;> simp_all [wt])

end OMA.P87791

open OMA.P87791 OMA.S_mo_87791 in
theorem OMA.solution : type_of% @OMA.S_mo_87791.main := by
  exact ⟨⟨eqv, wt_eqv, fun n k => eqv.eq_symm_apply.symm.trans Subtype.ext_iff,
      fun n k => eqv.eq_symm_apply.symm.trans Subtype.ext_iff⟩,
    fun y hy => criterion wt wt_fin wt_pos eqv wt_eqv hy,
    fun J d y hy h => let ⟨g, hg, hd⟩ := minimal wt wt_fin hy h
      ⟨_, hg.comp eqv.injective, fun n => (hd _).trans (wt_eqv n)⟩,
    fun n => by have := I_pos n; have := n.2 2; simp at this; omega⟩
