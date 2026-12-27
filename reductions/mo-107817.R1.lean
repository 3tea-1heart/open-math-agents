import OMAStatements.S_mo_107817

-- Problem: Could unramified Galois groups satisfy a version of property tau?
-- Source: https://mathoverflow.net/questions/107817
-- Credit: @Aranduil

/-!
Use the fixed-S formulation of Ellenberg, Question 15, first part,
https://library.slmath.org/books/Book61/files/20elle.pdf#page=18 .
This is the tame question. The constant may depend on both S and k.

H1 is a boundedness statement with a classical proof. Jordan's theorem
gives an abelian normal subgroup of uniformly bounded index in each such
linear group (see Collins, https://doi.org/10.1016/j.jalgebra.2005.11.042).
Its inverse image in the maximal tame Galois group is open of bounded index.
There are only finitely many possible inverse images by Hermite–Minkowski
(https://www.math.columbia.edu/~rafahajjar/notes/intro.pdf#page=2,
Theorem 1.2). Each has finite abelianization by the FAb property recalled
by Ellenberg on the same page as Question 15. This bounds the orders.

The remaining uniform estimate H2 tests faithful irreducible orthogonal
representations above a dimension threshold. To prove sufficiency we
decompose invariant subspaces orthogonally with no loss in the gap.
For each irreducible piece we pass to the fixed field of its kernel and
verify the ramification conditions there. Small pieces are controlled
by H1 and a general finite group estimate. The right regular action on
the mean-zero subspace then yields precisely the requested Rayleigh bound.
-/

namespace OMA.R_mo_107817_R1
open OMA.S_mo_107817 IntermediateField NumberField Set
open scoped NumberField RealInnerProductSpace

/-- Uniform boundedness in each fixed representation dimension. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∀ d : ℕ, ∃ N : ℕ,
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      IsUnramifiedOutside S K → IsTamelyRamifiedAt S K →
      ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        [FiniteDimensional ℝ V], Module.finrank ℝ V ≤ d →
        ∀ ρ : Gal(K/ℚ) →* (V ≃ₗᵢ[ℝ] V), Function.Injective ρ → Nat.card Gal(K/ℚ) ≤ N

/-- Only faithful irreducible orthogonal representations of sufficiently
large dimension need be tested. The threshold may depend on S and k. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∀ k : ℕ, ∃ (d : ℕ) (c : ℝ), 0 < c ∧
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
      IsUnramifiedOutside S K → IsTamelyRamifiedAt S K →
      ∀ g : Fin k → Gal(K/ℚ), Subgroup.closure (range g) = ⊤ →
      ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        [FiniteDimensional ℝ V], d < Module.finrank ℝ V →
        ∀ ρ : Gal(K/ℚ) →* (V ≃ₗᵢ[ℝ] V), Function.Injective ρ →
          (∀ W : Submodule ℝ V, (∀ a, ∀ w ∈ W, ρ a w ∈ W) → W = ⊥ ∨ W = ⊤) →
          ∀ v : V, c * ‖v‖^2 ≤ ∑ i, ‖ρ (g i) v - v‖^2


variable {G J V : Type} [Group G] [Group J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma descend_ramification {K : Type} [Field K] [NumberField K]
    (L : IntermediateField ℚ K) (P : Ideal (𝓞 L)) [P.IsPrime]
    (I : Ideal ℤ) [P.LiesOver I] :
    ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q.LiesOver I ∧
      P.ramificationIdx ℤ ∣ Q.ramificationIdx ℤ := by
  obtain ⟨Q,hQ,eQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    P (S := 𝓞 K) (by simp)
  have : Q.LiesOver P := (Ideal.liesOver_iff _ _).mpr eQ.symm
  exact ⟨Q,hQ,Ideal.LiesOver.trans Q P I,Ideal.ramificationIdx_below_dvd P Q⟩

lemma descend_tame {S : Finset ℕ} {K : Type} [Field K] [NumberField K]
    (L : IntermediateField ℚ K)
    (hu : IsUnramifiedOutside S K) (ht : IsTamelyRamifiedAt S K) :
    IsUnramifiedOutside S L ∧ IsTamelyRamifiedAt S L := by
  constructor
  · intro p hp hs P hP hl
    obtain ⟨Q,hQ,lQ,hd⟩ := descend_ramification L P (Ideal.span {(p : ℤ)})
    rw [hu p hp hs Q hQ lQ] at hd
    exact Nat.eq_one_of_dvd_one hd
  · intro p hp hs P hP hl hd
    obtain ⟨Q,hQ,lQ,h⟩ := descend_ramification L P (Ideal.span {(p : ℤ)})
    exact ht p hp hs Q hQ lQ (hd.trans h)

lemma factor_hom {D : Type*} [Group D] (q : G →* J)
    (hq : Function.Surjective q) (ρ : G →* D) (hk : q.ker = ρ.ker) :
    ∃ σ : J →* D, Function.Injective σ ∧ ∀ g, σ (q g) = ρ g := by
  choose s hs using hq
  have eq (x y : G) : q x = q y ↔ ρ x = ρ y := by
    rw [← inv_mul_eq_one, ← inv_mul_eq_one (a := ρ x), ← map_inv, ← map_mul,
      ← map_inv, ← map_mul, ← MonoidHom.mem_ker, hk, MonoidHom.mem_ker]
  let σ : J →* D := {
    toFun := fun j => ρ (s j)
    map_one' := by rw [← map_one ρ]; exact (eq _ _).mp (by simp [hs])
    map_mul' := fun a b => by rw [← map_mul]; exact (eq _ _).mp (by simp [hs]) }
  refine ⟨σ,?_,fun g => (eq _ _).mp (hs _)⟩
  intro a b h
  simpa only [hs] using (eq (s a) (s b)).mpr h

lemma faithful_quotient {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (ρ : Gal(K/ℚ) →* (V ≃ₗᵢ[ℝ] V)) :
    ∃ (L : IntermediateField ℚ K) (_ : IsGalois ℚ L) (q : Gal(K/ℚ) →* Gal(L/ℚ))
      (σ : Gal(L/ℚ) →* (V ≃ₗᵢ[ℝ] V)),
      Function.Surjective q ∧ Function.Injective σ ∧ ∀ g, σ (q g) = ρ g := by
  let L := fixedField ρ.ker
  let : IsGalois ℚ L := IsGalois.of_fixedField_normal_subgroup ρ.ker
  let q : Gal(K/ℚ) →* Gal(L/ℚ) := AlgEquiv.restrictNormalHom L
  have hq : Function.Surjective q := AlgEquiv.restrictNormalHom_surjective (K₁ := L) K
  have hk : q.ker = ρ.ker := by
    exact L.restrictNormalHom_ker.trans (IntermediateField.fixingSubgroup_fixedField _)
  obtain ⟨σ,hσ,eq⟩ := factor_hom q hq ρ hk
  exact ⟨L,inferInstance,q,σ,hq,hσ,eq⟩


section SmallGroups
variable {k : ℕ}

/-- A length changing by at most B at each generator is bounded by the
order of the group times B. Count the distinct drops before reaching zero. -/
lemma length_le [Fintype G] (g : Fin k → G) (hg : Subgroup.closure (range g) = ⊤)
    (d : G → ℝ) (hd : d 1 = 0) {B : ℝ} (hb : 0 ≤ B)
    (step : ∀ x i, d (x * g i) ≤ d x + B ∧ d x ≤ d (x * g i) + B) (x : G) :
    d x ≤ (Fintype.card G : ℝ) * B := by
  classical
  have drop (a : G) (ha : 0 < d a) : ∃ b, d b < d a ∧ d a ≤ d b + B := by
    by_contra! h
    have low (z : G) (hz : z ∈ Subgroup.closure (range g)) : d z < d a := by
      induction hz using Subgroup.closure_induction_right with
      | one => rwa [hd]
      | mul_right u _ v hv ih =>
        obtain ⟨i,rfl⟩ := hv
        exact (step u i).1.trans_lt (h u ih)
      | mul_inv_cancel u _ v hv ih =>
        obtain ⟨i,rfl⟩ := hv
        have h' := (step (u*(g i)⁻¹) i).2
        rw [inv_mul_cancel_right] at h'
        exact h'.trans_lt (h u ih)
    exact (lt_irrefl _) (low a (by simp [hg]))
  let D := fun z => Finset.univ.filter fun y => d y ≤ d z
  have bound : ∀ n : ℕ, ∀ a, (D a).card = n → d a ≤ (n : ℝ)*B := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a hn
      by_cases ha : 0 < d a
      · obtain ⟨b,hb',hs⟩ := drop a ha
        have lt : (D b).card < n := by
          rw [← hn]
          apply Finset.card_lt_card
          constructor
          · intro u hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2.trans hb'.le⟩
          · intro hh
            exact hb'.not_ge (Finset.mem_filter.mp (hh (show a ∈ D a by simp [D]))).2
        have hi := ih _ lt b rfl
        have hn' : ((D b).card : ℝ) + 1 ≤ n := by exact_mod_cast lt
        nlinarith
      · exact (le_of_not_gt ha).trans (by positivity)
  exact (bound _ x rfl).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_univ _)) hb)

lemma act_mul (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (x y : G) (v : V) :
    ρ (x*y) v = ρ x (ρ y v) := by rw [map_mul]; rfl

lemma act_one (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (v : V) : ρ 1 v = v := by rw [map_one]; rfl

lemma distance_le [Fintype G] (g : Fin k → G) (hg : Subgroup.closure (range g) = ⊤)
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (v : V) (x : G) :
    ‖ρ x v - v‖ ≤ (Fintype.card G : ℝ) * Real.sqrt (∑ i, ‖ρ (g i) v - v‖^2) := by
  refine length_le g hg (fun a => ‖ρ a v - v‖) (by simp) (Real.sqrt_nonneg _) ?_ x
  intro a i
  have h : ‖ρ (a*g i) v - ρ a v‖ ≤ Real.sqrt (∑ j, ‖ρ (g j) v - v‖^2) := by
    rw [act_mul, ← map_sub, LinearIsometryEquiv.norm_map, Real.le_sqrt (by positivity)
      (by positivity)]
    exact Finset.single_le_sum (f := fun j => ‖ρ (g j) v - v‖^2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  have h' := dist_triangle (ρ (a*g i) v) (ρ a v) v
  have h'' := dist_triangle (ρ a v) (ρ (a*g i) v) v
  simp only [dist_eq_norm] at h' h''
  rw [norm_sub_rev (ρ a v) (ρ (a*g i) v)] at h''
  constructor <;> linarith

lemma small_gap [Finite G] (g : Fin k → G) (hg : Subgroup.closure (range g) = ⊤)
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (nf : ∀ v, (∀ a, ρ a v = v) → v = 0)
    {N : ℕ} (size : Nat.card G ≤ N) (v : V) :
    (1 / ((N : ℝ)+1)^2) * ‖v‖^2 ≤ ∑ i, ‖ρ (g i) v - v‖^2 := by
  let : Fintype G := Fintype.ofFinite G
  let E := ∑ i, ‖ρ (g i) v - v‖^2
  have he : 0 ≤ E := by unfold E; positivity
  have avg : ∑ x, ρ x v = 0 := by
    apply nf
    intro a
    rw [map_sum]
    simp only [← act_mul]
    exact Equiv.sum_comp (Equiv.mulLeft a) (fun x => ρ x v)
  have h : ‖∑ x, (ρ x v - v)‖ ≤
      ∑ _x : G, (Fintype.card G : ℝ) * Real.sqrt E :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => distance_le g hg ρ v x))
  rw [Finset.sum_sub_distrib, avg, zero_sub, norm_neg, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast, nsmul_eq_mul] at h
  have hp : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h' : ‖v‖ ≤ ((N : ℝ)+1) * Real.sqrt E := by
    apply (le_of_mul_le_mul_left h hp).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [Nat.card_eq_fintype_card] at size
    exact (Nat.cast_le.mpr size).trans (by linarith)
  have h'' := pow_le_pow_left₀ (norm_nonneg v) h' 2
  rw [mul_pow, Real.sq_sqrt he] at h''
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact h''

end SmallGroups

section Orthogonal

lemma restrict_action (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (W : Submodule ℝ V)
    (inv : ∀ a, ∀ w ∈ W, ρ a w ∈ W) :
    ∃ σ : G →* (W ≃ₗᵢ[ℝ] W), ∀ a (w : W), (σ a w : V) = ρ a w := by
  let e (a : G) : W ≃ₗᵢ[ℝ] W := {
    toFun := fun w => ⟨ρ a w,inv a _ w.2⟩
    invFun := fun w => ⟨ρ a⁻¹ w,inv a⁻¹ _ w.2⟩
    map_add' := fun x y => Subtype.ext (map_add (ρ a) (x : V) (y : V))
    map_smul' := fun r x => Subtype.ext (map_smul (ρ a) r (x : V))
    left_inv := fun w => Subtype.ext (show ρ a⁻¹ (ρ a w) = w by
      rw [← act_mul, inv_mul_cancel, act_one])
    right_inv := fun w => Subtype.ext (show ρ a (ρ a⁻¹ w) = w by
      rw [← act_mul, mul_inv_cancel, act_one])
    norm_map' := fun w => (ρ a).norm_map (w : V) }
  exact ⟨⟨⟨e,LinearIsometryEquiv.ext fun w => Subtype.ext (act_one ρ (w : V))⟩,
    fun a b => LinearIsometryEquiv.ext fun w => Subtype.ext (act_mul ρ a b (w : V))⟩,
    fun _ _ => rfl⟩

lemma orthogonal_stable (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (W : Submodule ℝ V)
    (inv : ∀ a, ∀ w ∈ W, ρ a w ∈ W) : ∀ a, ∀ v ∈ Wᗮ, ρ a v ∈ Wᗮ := by
  intro a v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro w hw
  have h := (ρ a).inner_map_map (ρ a⁻¹ w) v
  rwa [← act_mul,mul_inv_cancel,act_one,hv _ (inv _ _ hw)] at h

lemma sq_components {W : Submodule ℝ V} {x y : V} (hx : x ∈ W) (hy : y ∈ Wᗮ) :
    ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simp only [pow_two]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y
    ((W.mem_orthogonal y).mp hy x hx)

lemma unrestricted_gap {k : ℕ} (g : Fin k → G) (c : ℝ)
    (h : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (ρ : G →* (E ≃ₗᵢ[ℝ] E)),
      (∀ v, (∀ a, ρ a v = v) → v = 0) →
      (∀ U : Submodule ℝ E, (∀ a, ∀ u ∈ U, ρ a u ∈ U) → U = ⊥ ∨ U = ⊤) →
      ∀ v, c * ‖v‖^2 ≤ ∑ i, ‖ρ (g i) v - v‖^2)
    (n : ℕ) :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
      ∀ ρ : G →* (E ≃ₗᵢ[ℝ] E), (∀ v, (∀ a, ρ a v = v) → v = 0) →
      ∀ v, c * ‖v‖^2 ≤ ∑ i, ‖ρ (g i) v - v‖^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ _ hn ρ nf v
    have piece (W : Submodule ℝ E) (hw : W ≠ ⊤) (inv : ∀ a, ∀ w ∈ W, ρ a w ∈ W)
        (w : E) (mw : w ∈ W) : c * ‖w‖^2 ≤ ∑ i, ‖ρ (g i) w - w‖^2 := by
      obtain ⟨σ,he⟩ := restrict_action ρ W inv
      have nf' : ∀ u, (∀ a, σ a u = u) → u = 0 := by
        intro u hu
        apply Subtype.ext
        exact nf u (fun a => (he a u).symm.trans (congrArg Subtype.val (hu a)))
      have hi := ih _ ((Submodule.finrank_lt hw).trans_eq hn) W rfl σ nf' ⟨w,mw⟩
      simp only [Submodule.coe_norm, Submodule.coe_sub, he] at hi
      exact hi
    by_cases irr : ∀ W : Submodule ℝ E,
      (∀ a, ∀ w ∈ W, ρ a w ∈ W) → W = ⊥ ∨ W = ⊤
    · exact h E ρ nf irr v
    push Not at irr
    obtain ⟨W,inv,hb,ht⟩ := irr
    have inv' := orthogonal_stable ρ W inv
    let x := W.starProjection v
    let y := v - x
    have hx : x ∈ W := W.starProjection_apply_mem _
    have hy : y ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal _
    have h₁ := piece W ht inv x hx
    have h₂ := piece Wᗮ (mt W.orthogonal_eq_top_iff.mp hb) inv' y hy
    have add : x+y = v := add_sub_cancel _ _
    have step (i : Fin k) : ‖ρ (g i) v - v‖^2 =
        ‖ρ (g i) x - x‖^2 + ‖ρ (g i) y - y‖^2 := by
      rw [← sq_components (W.sub_mem (inv _ _ hx) hx) (Wᗮ.sub_mem (inv' _ _ hy) hy),
        sub_add_sub_comm, ← map_add, add]
    simp_rw [step]
    rw [Finset.sum_add_distrib, ← add, sq_components hx hy, mul_add]
    exact add_le_add h₁ h₂

end Orthogonal

section Regular
variable [Fintype G]

lemma regular_action :
    ∃ ρ : G →* (EuclideanSpace ℝ G ≃ₗᵢ[ℝ] EuclideanSpace ℝ G),
      ∀ a f x, ρ a f x = f (x*a) := by
  let E := EuclideanSpace ℝ G
  let t (a : G) (f : E) : E := WithLp.toLp 2 (fun x => f (x*a))
  have app (a : G) (f : E) (x : G) : t a f x = f (x*a) := rfl
  have act (a b : G) (f : E) : t a (t b f) = t (a*b) f :=
    PiLp.ext (fun x => by simp only [app, mul_assoc])
  have id' (f : E) : t 1 f = f := PiLp.ext (fun x => by simp [app])
  let e (a : G) : E ≃ₗᵢ[ℝ] E := {
    toFun := t a
    invFun := t a⁻¹
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun f => by rw [act, inv_mul_cancel, id']
    right_inv := fun f => by rw [act, mul_inv_cancel, id']
    norm_map' := fun f => by
      have h : ‖t a f‖^2 = ‖f‖^2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp (Equiv.mulRight a) (fun x => ‖f x‖^2)
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h }
  exact ⟨⟨⟨e,LinearIsometryEquiv.ext id'⟩,
    fun a b => LinearIsometryEquiv.ext fun f => (act a b f).symm⟩,app⟩

lemma regular_gap {k : ℕ} (g : Fin k → G) (c : ℝ)
    (h : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (ρ : G →* (E ≃ₗᵢ[ℝ] E)),
      (∀ v, (∀ a, ρ a v = v) → v = 0) →
      ∀ v, c * ‖v‖^2 ≤ ∑ i, ‖ρ (g i) v - v‖^2) :
    HasSpectralGap g c := by
  obtain ⟨ρ,act⟩ := regular_action (G := G)
  let W : Submodule ℝ (EuclideanSpace ℝ G) := {
    carrier := {f | ∑ x, f x = 0}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      change ∑ x, (a+b) x = 0
      simp only [PiLp.add_apply, Finset.sum_add_distrib]
      rw [show ∑ x, a x = 0 from ha, show ∑ x, b x = 0 from hb, add_zero]
    smul_mem' := by
      intro r a ha
      change ∑ x, (r • a) x = 0
      simp only [PiLp.smul_apply, ← Finset.smul_sum, show ∑ x, a x = 0 from ha, smul_zero] }
  have inv : ∀ a, ∀ w ∈ W, ρ a w ∈ W := by
    intro a w hw
    change ∑ x, ρ a w x = 0
    simp_rw [act]
    exact (Equiv.sum_comp (Equiv.mulRight a) (fun x => w x)).trans hw
  obtain ⟨σ,he⟩ := restrict_action ρ W inv
  have nf : ∀ v, (∀ a, σ a v = v) → v = 0 := by
    intro v hv
    have eq (a : G) : (v : EuclideanSpace ℝ G) a = (v : EuclideanSpace ℝ G) 1 := by
      have u := he a v
      rw [hv] at u
      simpa only [act, one_mul] using
        congrArg (fun f : EuclideanSpace ℝ G => f 1) u.symm
    have hz : ∑ x, (v : EuclideanSpace ℝ G) x = 0 := v.property
    simp_rw [eq] at hz
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hz
    have h₁ := (mul_eq_zero.mp hz).resolve_left (by positivity)
    exact Subtype.ext (PiLp.ext fun x => (eq x).trans h₁)
  unfold HasSpectralGap
  rw [Subsingleton.elim (Fintype.ofFinite G) (inferInstance : Fintype G)]
  intro f hf
  let x : W := ⟨WithLp.toLp 2 f,hf⟩
  have bound := h W σ nf x
  simp only [Submodule.coe_norm, Submodule.coe_sub, he,
    EuclideanSpace.norm_sq_eq, PiLp.sub_apply, act,Real.norm_eq_abs,sq_abs] at bound
  exact bound
end Regular

lemma generated_quotient {k : ℕ} (g : Fin k → G) (hg : Subgroup.closure (range g) = ⊤)
    (q : G →* J) (hq : Function.Surjective q) : Subgroup.closure (range (q ∘ g)) = ⊤ := by
  let U := Subgroup.closure (range (q ∘ g))
  have sub : Subgroup.closure (range g) ≤ U.comap q := by
    refine (Subgroup.closure_le (U.comap q)).mpr ?_
    rintro _ ⟨i,rfl⟩
    exact Subgroup.subset_closure (show q (g i) ∈ range (q ∘ g) from ⟨i,rfl⟩)
  apply top_unique
  intro x _
  obtain ⟨a,rfl⟩ := hq x
  exact sub (show a ∈ Subgroup.closure (range g) by simp [hg])

theorem main : H1 → H2 → type_of% @OMA.S_mo_107817.main := by
  intro small large S hS k
  obtain ⟨d,c,hc,hlarge⟩ := large S hS k
  obtain ⟨N,hsmall⟩ := small S hS d
  let b := 1 / ((N : ℝ)+1)^2
  refine ⟨min b c,lt_min (by unfold b; positivity) hc,?_⟩
  intro K _ _ _ hu ht g hg
  let G := Gal(K/ℚ)
  let : Fintype G := Fintype.ofFinite G
  apply regular_gap
  suffices hi : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (ρ : G →* (E ≃ₗᵢ[ℝ] E)),
      (∀ v, (∀ a, ρ a v = v) → v = 0) →
      (∀ U : Submodule ℝ E, (∀ a, ∀ u ∈ U, ρ a u ∈ U) → U = ⊥ ∨ U = ⊤) →
      ∀ v, min b c * ‖v‖^2 ≤ ∑ i, ‖ρ (g i) v - v‖^2 by
    intro E _ _ _ ρ nf v
    exact unrestricted_gap g _ hi _ E rfl ρ nf v
  intro E _ _ _ ρ nf irr v
  obtain ⟨L,hL,q,σ,hq,hσ,he⟩ := faithful_quotient ρ
  obtain ⟨hu',ht'⟩ := descend_tame L hu ht
  have gen := generated_quotient g hg q hq
  have nf' : ∀ w, (∀ a, σ a w = w) → w = 0 := by
    intro w hw
    exact nf w (fun a => by rw [← he]; exact hw _)
  have irr' : ∀ W : Submodule ℝ E,
      (∀ a, ∀ w ∈ W, σ a w ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hw
    apply irr W
    intro a w h
    rw [← he]
    exact hw _ _ h
  rcases le_or_gt (Module.finrank ℝ E) d with low | high
  · have hh := small_gap _ gen σ nf' (hsmall L hu' ht' E low σ hσ) v
    simp only [Function.comp_apply,he] at hh
    exact (mul_le_mul_of_nonneg_right (min_le_left b c) (sq_nonneg _)).trans hh
  · have hh := hlarge L hu' ht' _ gen E high σ hσ irr' v
    simp only [Function.comp_apply,he] at hh
    exact (mul_le_mul_of_nonneg_right (min_le_right b c) (sq_nonneg _)).trans hh

end OMA.R_mo_107817_R1
