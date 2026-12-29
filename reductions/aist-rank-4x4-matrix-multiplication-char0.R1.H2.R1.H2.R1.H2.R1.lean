import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1

/-!
# A single affine chart and a dual linear test for the rational 47-product search

Credit: @iKzN
The source is the section condition in the parent reduction. Rescaling
factors and changing input bases are classical symmetries. Here one
rational parameter suffices for all 78 factors simultaneously. The
weights on the two sides are 4a+b and 4d+3-c. When b=c they add to a
constant on each target slice. Every nonzero factor therefore admits
normalization to sum one, with no choice of pivot cases. A zero factor
is replaced by a fixed vector. This can enlarge the retained span.

H2 uses 78 times 15 rational entries. For fixed entries all remaining
checks are linear. A failure is a functional w with local witnesses d
that does not kill some target slice (one can set that value to one).
The equivalence below also proves necessity of the normalized test.
-/

namespace OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1_H2_R1
open Finset

/-- Extending from a section modulo the candidate subspace. -/
def H1 : Prop :=
  ∀ (V U : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
    (M : Submodule ℚ V) (L : U →ₗ[ℚ] V) (w : V →ₗ[ℚ] ℚ),
    (∀ y, L y ∈ M → w (L y) = 0) ↔
      ∃ d : V →ₗ[ℚ] ℚ, (∀ x ∈ M, d x = 0) ∧ ∀ y, w (L y) = d (L y)

/-- One affine search, with a linear dual test on the 16 output slices. -/
def H2 : Prop :=
  let I := Fin 4 × Fin 4
  let J := {p : I // p ≠ (0,0)}
  let lift := fun (x : J → ℚ) (p : I) =>
    if h : p = (0,0) then 1 - ∑ q, x q else x ⟨p,h⟩
  let t := fun k : I => Matrix.of fun p q : I =>
    if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1 : ℚ) else 0
  ∃ a b : Fin 31 → J → ℚ, ∃ l : Fin 16 → J → ℚ,
    let g := fun i => Matrix.vecMulVec (lift (a i)) (lift (b i))
    ∀ w : Matrix I I ℚ →ₗ[ℚ] ℚ, (∀ i, w (g i) = 0) →
      (∀ j, ∃ d : Matrix I I ℚ →ₗ[ℚ] ℚ,
        (∀ i, d (g i) = 0) ∧ (∀ k, d (t k) = 0) ∧
        ∀ v, w (Matrix.vecMulVec (lift (l j)) v) = d (Matrix.vecMulVec (lift (l j)) v)) →
      ∀ k, w (t k) = 0

theorem dual_test (extn : H1) {V U I J K : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup U] [Module ℚ U] (g : I → V) (t : K → V) (L : J → U →ₗ[ℚ] V) :
    let M := Submodule.span ℚ (Set.range g) ⊔ Submodule.span ℚ (Set.range t)
    (M ≤ Submodule.span ℚ (Set.range g ∪ {x | x ∈ M ∧ ∃ j y, x = L j y})) ↔
    (∀ w : V →ₗ[ℚ] ℚ, (∀ i, w (g i) = 0) →
      (∀ j, ∃ d : V →ₗ[ℚ] ℚ, (∀ i, d (g i) = 0) ∧ (∀ k, d (t k) = 0) ∧
        ∀ y, w (L j y) = d (L j y)) → ∀ k, w (t k) = 0) := by
  intro M
  let B := Set.range g ∪ {x | x ∈ M ∧ ∃ j y, x = L j y}
  have kill (d : V →ₗ[ℚ] ℚ) (hg : ∀ i, d (g i) = 0) (ht : ∀ k, d (t k) = 0) :
      M ≤ LinearMap.ker d := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (hg i)
    · rintro _ ⟨k,rfl⟩
      exact LinearMap.mem_ker.mpr (ht k)
  have gen (i : I) : g i ∈ M := Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))
  have tgt (k : K) : t k ∈ M := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self k))
  constructor
  · intro cover w hw loc k
    have ann : Submodule.span ℚ B ≤ LinearMap.ker w := by
      apply Submodule.span_le.mpr
      rintro x (⟨i,rfl⟩ | ⟨hm,j,y,rfl⟩)
      · exact LinearMap.mem_ker.mpr (hw i)
      · obtain ⟨d,hg,ht,eq⟩ := loc j
        exact LinearMap.mem_ker.mpr ((eq y).trans (LinearMap.mem_ker.mp (kill d hg ht hm)))
    exact LinearMap.mem_ker.mp (ann (cover (tgt k)))
  · intro test x hx
    by_contra miss
    obtain ⟨w,nz,van⟩ := Submodule.exists_le_ker_of_notMem miss
    have hg (i : I) : w (g i) = 0 :=
      LinearMap.mem_ker.mp (van (Submodule.subset_span (Or.inl (Set.mem_range_self i))))
    apply nz
    refine LinearMap.mem_ker.mp (kill w hg (test w hg ?_) hx)
    intro j
    have localZero (y : U) (hy : L j y ∈ M) : w (L j y) = 0 :=
      LinearMap.mem_ker.mp (van (Submodule.subset_span (Or.inr ⟨hy,j,y,rfl⟩)))
    obtain ⟨d,hd,eq⟩ := (extn V U M (L j) w).mp localZero
    exact ⟨d,fun i => hd _ (gen i),fun k => hd _ (tgt k),eq⟩

theorem transport {V U I J K : Type} [AddCommGroup V] [Module ℚ V]
    (D : V →ₗ[ℚ] V) (t : K → V) (g g' : I → V) (L L' : J → U → V)
    (ht : ∀ k, ∃ r : ℚ, r ≠ 0 ∧ D (t k) = r • t k)
    (hg : ∀ i, ∃ c : ℚ, D (g i) = c • g' i)
    (hl : ∀ j y, ∃ z, D (L j y) = L' j z) :
    let M := Submodule.span ℚ (Set.range g) ⊔ Submodule.span ℚ (Set.range t)
    let N := Submodule.span ℚ (Set.range g') ⊔ Submodule.span ℚ (Set.range t)
    M ≤ Submodule.span ℚ (Set.range g ∪ {x | x ∈ M ∧ ∃ j y, x = L j y}) →
    N ≤ Submodule.span ℚ (Set.range g' ∪ {x | x ∈ N ∧ ∃ j y, x = L' j y}) := by
  intro M N cover
  let S := Submodule.span ℚ (Set.range g' ∪ {x | x ∈ N ∧ ∃ j y, x = L' j y})
  have keep (i : I) : g' i ∈ S := Submodule.subset_span (Or.inl (Set.mem_range_self i))
  have sub : M ≤ N.comap D := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i,rfl⟩
      obtain ⟨c,e⟩ := hg i
      exact Submodule.mem_comap.mpr (e.symm ▸ N.smul_mem c
        (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))))
    · rintro _ ⟨k,rfl⟩
      obtain ⟨c,_,e⟩ := ht k
      exact Submodule.mem_comap.mpr (e.symm ▸ N.smul_mem c
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self k))))
  have image : M ≤ S.comap D := by
    apply le_trans cover
    apply Submodule.span_le.mpr
    rintro x (⟨i,rfl⟩ | ⟨hm,j,y,rfl⟩)
    · obtain ⟨c,e⟩ := hg i
      exact Submodule.mem_comap.mpr (e.symm ▸ S.smul_mem c (keep i))
    · obtain ⟨z,e⟩ := hl j y
      exact Submodule.mem_comap.mpr (Submodule.subset_span (Or.inr
        ⟨Submodule.mem_comap.mp (sub hm),j,z,e⟩))
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    exact keep i
  · rintro _ ⟨k,rfl⟩
    obtain ⟨c,nz,e⟩ := ht k
    have h : D (t k) ∈ S := image (Submodule.mem_sup_right
      (Submodule.subset_span (Set.mem_range_self k)))
    exact (S.smul_mem_iff nz).mp (e ▸ h)

open Polynomial in
theorem bad_finite {I J : Type} [Fintype I] [Finite J] (e : I → ℕ)
    (inj : Function.Injective e) (a : J → I → ℚ) :
    {z : ℚ | ∃ j, a j ≠ 0 ∧ ∑ p, z ^ e p * a j p = 0}.Finite := by
  classical
  let f (j : J) : ℚ[X] := ∑ p, C (a j p) * X ^ e p
  have nz (j : J) (hj : a j ≠ 0) : f j ≠ 0 := by
    intro eq
    apply hj
    funext p
    have co := congrArg (fun r : ℚ[X] => r.coeff (e p)) eq
    simpa [f,finsetSum_coeff,coeff_C_mul_X_pow,inj.eq_iff] using co
  have small := Set.finite_iUnion (fun j : {i // a i ≠ 0} =>
    finite_setOfPred_isRoot (nz j.val j.property))
  apply small.subset
  rintro z ⟨j,hj,hz⟩
  apply Set.mem_iUnion.mpr
  refine ⟨⟨j,hj⟩,?_⟩
  change (f j).eval z = 0
  unfold f
  rw [eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans hz

theorem affine_rep {I : Type} [Fintype I] [DecidableEq I] (p₀ : I) (x : I → ℚ)
    (hx : x = 0 ∨ ∑ p, x p ≠ 0) :
    ∃ (y : {p : I // p ≠ p₀} → ℚ) (c : ℚ),
      x = c • fun p => if h : p = p₀ then 1 - ∑ q, y q else y ⟨p,h⟩ := by
  rcases hx with rfl | ne
  · exact ⟨0,0,(zero_smul _ _).symm⟩
  let s := ∑ p, x p
  let y := fun q : {p : I // p ≠ p₀} => x q.val / s
  refine ⟨y,s,?_⟩
  have sum : ∑ q, y q = (s - x p₀) / s := by
    unfold y
    rw [← sum_div, ← sum_subtype (univ.erase p₀) (p := fun p => p ≠ p₀)
      (by intro p; simp) x, sum_erase_eq_sub (mem_univ p₀)]
  have hs : s ≠ 0 := ne
  funext p
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases h : p = p₀
  · subst p
    rw [dif_pos rfl, sum]
    field_simp
    ring
  · rw [dif_neg h]
    exact (mul_div_cancel₀ _ hs).symm

theorem common_scale {I A B C : Type} [Fintype I] [Finite A] [Finite B] [Finite C]
    (e f : I → ℕ) (he : Function.Injective e) (hf : Function.Injective f)
    (a : A → I → ℚ) (b : B → I → ℚ) (l : C → I → ℚ) :
    ∃ z : ℚ, z ≠ 0 ∧
      (∀ i, a i = 0 ∨ ∑ p, z ^ e p * a i p ≠ 0) ∧
      (∀ i, b i = 0 ∨ ∑ p, z ^ f p * b i p ≠ 0) ∧
      (∀ j, l j = 0 ∨ ∑ p, z ^ e p * l j p ≠ 0) := by
  obtain ⟨z,hz⟩ := (((bad_finite e he a).union
    (bad_finite f hf b)).union (bad_finite e he l) |>.insert 0).exists_notMem
  refine ⟨z,fun h => hz (Or.inl h),?_,?_,?_⟩
  · intro i
    exact or_iff_not_imp_left.mpr fun hn eq =>
      hz (Or.inr (Or.inl (Or.inl ⟨i,hn,eq⟩)))
  · intro i
    exact or_iff_not_imp_left.mpr fun hn eq =>
      hz (Or.inr (Or.inl (Or.inr ⟨i,hn,eq⟩)))
  · intro j
    exact or_iff_not_imp_left.mpr fun hn eq =>
      hz (Or.inr (Or.inr ⟨j,hn,eq⟩))

theorem rescale_family {I A : Type} [Fintype I] [DecidableEq I] (p₀ : I) (e : I → ℕ)
    (z : ℚ) (a : A → I → ℚ) (ok : ∀ i, a i = 0 ∨ ∑ p, z ^ e p * a i p ≠ 0) :
    let lift := fun (x : {p : I // p ≠ p₀} → ℚ) (p : I) =>
      if h : p = p₀ then 1 - ∑ q, x q else x ⟨p,h⟩
    ∃ (u : A → {p : I // p ≠ p₀} → ℚ) (c : A → ℚ),
      ∀ i, (fun p => z ^ e p * a i p) = c i • lift (u i) := by
  intro lift
  have rep (i : A) := affine_rep p₀ (fun p => z ^ e p * a i p)
    ((ok i).imp_left (fun h => by funext p; simp [h]))
  choose u c eq using rep
  exact ⟨u,c,eq⟩

theorem normalized_iff (extn : H1) :
    H2 ↔ OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1.H2 := by
  let I := Fin 4 × Fin 4
  let J := {p : I // p ≠ (0,0)}
  let lift := fun (x : J → ℚ) (p : I) =>
    if h : p = (0,0) then 1 - ∑ q, x q else x ⟨p,h⟩
  let t := fun k : I => Matrix.of fun p q : I =>
    if p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1 then (1 : ℚ) else 0
  let L : (I → ℚ) → (I → ℚ) →ₗ[ℚ] Matrix I I ℚ := fun x =>
    { toFun := Matrix.vecMulVec x
      map_add' := Matrix.vecMulVec_add x
      map_smul' := fun r y => Matrix.vecMulVec_smul r x y }
  constructor
  · rintro ⟨a,b,l,h⟩
    exact ⟨lift ∘ a,lift ∘ b,lift ∘ l,
      (dual_test extn (fun i => Matrix.vecMulVec (lift (a i)) (lift (b i)))
        t (fun j => L (lift (l j)))).mpr h⟩
  · rintro ⟨a,b,l,h⟩
    let e := fun p : I => 4 * p.1.val + p.2.val
    let f := fun p : I => 4 * p.2.val + (3 - p.1.val)
    have he : Function.Injective e := by
      intro p q eq
      unfold e at eq
      apply Prod.ext <;> apply Fin.ext <;> omega
    have hf : Function.Injective f := by
      intro p q eq
      unfold f at eq
      apply Prod.ext <;> apply Fin.ext <;> omega
    obtain ⟨z,hz,ha,hb,hl⟩ := common_scale e f he hf a b l
    obtain ⟨u,c,hu⟩ := rescale_family (0,0) e z a ha
    obtain ⟨v,d,hv⟩ := rescale_family (0,0) f z b hb
    obtain ⟨r,s,hr⟩ := rescale_family (0,0) e z l hl
    let D : Matrix I I ℚ →ₗ[ℚ] Matrix I I ℚ :=
      { toFun := fun x => Matrix.of fun p q => z ^ (e p + f q) * x p q
        map_add' := by intro x y; ext; simp [mul_add]
        map_smul' := by intro a x; ext; simp [mul_left_comm] }
    have prod (x y : I → ℚ) : D (Matrix.vecMulVec x y) =
        Matrix.vecMulVec (fun p => z ^ e p * x p) (fun q => z ^ f q * y q) := by
      ext p q
      simp only [D,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
        Matrix.vecMulVec_apply,pow_add]
      ring
    have target (k : I) : ∃ c : ℚ, c ≠ 0 ∧ D (t k) = c • t k := by
      refine ⟨z ^ (4*k.2.val + 4*k.1.val + 3),pow_ne_zero _ hz,?_⟩
      ext p q
      change z ^ (e p + f q) * t k p q = z ^ (4*k.2.val + 4*k.1.val + 3) * t k p q
      by_cases good : p.2 = q.1 ∧ q.2 = k.1 ∧ k.2 = p.1
      · have idx : e p + f q = 4*k.2.val + 4*k.1.val + 3 := by
          unfold e f
          rw [good.1,good.2.1,good.2.2]
          omega
        rw [idx]
      · simp [t,good]
    refine ⟨u,v,r,?_⟩
    apply (dual_test extn (fun i => Matrix.vecMulVec (lift (u i)) (lift (v i)))
      t (fun j => L (lift (r j)))).mp
    refine transport D t (fun i => Matrix.vecMulVec (a i) (b i)) _
      (fun j => Matrix.vecMulVec (l j)) _ target ?_ ?_ h
    · intro i
      refine ⟨c i * d i,?_⟩
      rw [prod,hu i,hv i,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,mul_smul]
    · intro j y
      refine ⟨s j • (fun q => z ^ f q * y q),?_⟩
      change D (Matrix.vecMulVec (l j) y) = Matrix.vecMulVec (lift (r j)) _
      rw [prod,hr j,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul]

theorem main : H1 → H2 → OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1.H2 :=
  fun extn => (normalized_iff extn).mp

end OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1_H2_R1
