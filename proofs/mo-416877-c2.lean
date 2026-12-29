import OMAStatements.S_mo_416877_c2

namespace OMA.P_mo_416877_c2
open OMA.S_mo_416877_c2 exteriorPower

section ext
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma eq_one_of_smul {w : V} (hw : w ≠ 0) {c : K} (h : c • w = w) : c = 1 := by
  have h3 : (c - 1) • w = 0 := by rw [sub_smul, one_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hw)

lemma wedge_ne_zero {p : ℕ} {v : Fin p → V} (hv : LinearIndependent K v) :
    ιMulti K p v ≠ 0 := by
  have h := (ιMulti_family_linearIndependent_field p hv).ne_zero
    (Set.powersetCard.ofFinEmbEquiv (RelEmbedding.refl _))
  simpa [ιMulti_family] using h

lemma extend_li [FiniteDimensional K V] {m : ℕ} {v : Fin m → V} (hv : LinearIndependent K v)
    (k : ℕ) (hmk : m ≤ k) : k ≤ Module.finrank K V →
    ∃ u : Fin k → V, LinearIndependent K u ∧ ∀ i : Fin m, u (Fin.castLE hmk i) = v i := by
  induction k, hmk using Nat.le_induction with
  | base => intro _; exact ⟨v, hv, fun i => rfl⟩
  | succ k hk ih =>
    intro h
    obtain ⟨u, hu, hu'⟩ := ih (by omega)
    obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hu (by omega)
    refine ⟨_, hx, fun i => ?_⟩
    rw [← hu' i]
    exact Fin.snoc_castSucc (α := fun _ => V) x u (Fin.castLE hk i)

lemma scalar_of_map_eq_id [FiniteDimensional K V] {p : ℕ} (hp : 1 ≤ p)
    (hpn : p < Module.finrank K V) (h : V →ₗ[K] V)
    (hh : ∀ v : Fin p → V, ιMulti K p (h ∘ v) = ιMulti K p v) :
    ∃ z : K, z ^ p = 1 ∧ h = z • 1 := by
  obtain ⟨z, hz⟩ := h.exists_eq_smul_id_of_forall_notLinearIndependent (by
    intro v hv
    have hv2 : LinearIndependent K ![h v, v] := LinearIndependent.pair_symm_iff.mp hv
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    obtain ⟨u, hu, hu'⟩ := extend_li hv2 (q + 1 + 1) (by omega) (by omega)
    have h0 : u 0 = h v := hu' 0
    have h1 : u 1 = v := hu' 1
    rw [← Fin.cons_self_tail u, linearIndependent_finCons] at hu
    obtain ⟨hw, hnot⟩ := hu
    rw [h0] at hnot
    have hne : h v ≠ 0 := by
      intro h; rw [h] at hnot; exact hnot (Submodule.zero_mem _)
    have hq : LinearIndependent K ((K ∙ (h v)).mkQ ∘ Fin.tail u) := by
      apply hw.map
      rw [Submodule.ker_mkQ]
      exact (Submodule.disjoint_span_singleton' hne).mpr hnot
    apply wedge_ne_zero hq
    rw [← map_apply_ιMulti, ← hh, map_apply_ιMulti]
    apply AlternatingMap.map_coord_zero _ (0 : Fin (q + 1))
    have : Fin.tail u 0 = v := h1
    simp [this])
  refine ⟨z, ?_, hz⟩
  obtain ⟨u, hu, -⟩ := extend_li (linearIndependent_empty_type (R := K) (v := (Fin.elim0 : Fin 0 → V)))
    p (by omega) hpn.le
  have h1 := hh u
  have h2 : (h ∘ u) = fun i => (fun _ : Fin p => z) i • u i := by
    ext i; simp [hz]
  rw [h2, AlternatingMap.map_smul_univ] at h1
  exact eq_one_of_smul (wedge_ne_zero hu) (by simpa using h1)

lemma scalar_of_map_eq [FiniteDimensional K V] {p : ℕ} (hp : 1 ≤ p)
    (hpn : p < Module.finrank K V) (f g : V →ₗ[K] V)
    (hinj : Function.Injective (exteriorPower.map p g))
    (hfg : exteriorPower.map p f = exteriorPower.map p g) :
    ∃ z : K, z ^ p = 1 ∧ f = z • g := by
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hli : LinearIndependent K ![v] := by
      rw [linearIndependent_unique_iff]; simpa using hne
    obtain ⟨u, hu, hu'⟩ := extend_li hli p hp hpn.le
    apply wedge_ne_zero hu
    apply hinj
    rw [map_apply_ιMulti, map_zero]
    apply AlternatingMap.map_coord_zero _ (Fin.castLE hp 0)
    simp [hu', hv]
  let e := LinearEquiv.ofInjectiveEndo g hg
  have he : ∀ x, g (e.symm x) = x := fun x => e.apply_symm_apply x
  obtain ⟨z, hz, h⟩ := scalar_of_map_eq_id hp hpn (e.symm.toLinearMap ∘ₗ f) (by
    intro v
    apply hinj
    rw [map_apply_ιMulti, ← hfg, map_apply_ιMulti]
    congr 1
    ext i
    simp [he])
  refine ⟨z, hz, ?_⟩
  ext x
  have := congrArg g (LinearMap.congr_fun h x)
  simpa [he] using this

end ext

variable {K : Type*} [Field K] {n : ℕ}

lemma toMatrix_map (p : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    LinearMap.toMatrix ((Pi.basisFun K (Fin n)).exteriorPower p)
      ((Pi.basisFun K (Fin n)).exteriorPower p) (exteriorPower.map p (Matrix.toLin' A))
      = compound p A := by
  ext s t
  rw [LinearMap.toMatrix_apply, basis_repr_apply, coe_basis, map_apply_ιMulti_family,
    ιMulti_family, ιMultiDual_apply_ιMulti, compound, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Set.powersetCard.ofFinEmbEquiv_symm_apply]

lemma exists_root (p : ℕ) (hp : 1 ≤ p) (hpn : p < n) (A B : Matrix (Fin n) (Fin n) K)
    (hA : (compound p A).det ≠ 0) (hAB : compound p A = compound p B) :
    ∃ z : K, z ^ p = 1 ∧ A = z • B := by
  have hm : exteriorPower.map p (Matrix.toLin' A) = exteriorPower.map p (Matrix.toLin' B) := by
    apply (LinearMap.toMatrix ((Pi.basisFun K (Fin n)).exteriorPower p)
      ((Pi.basisFun K (Fin n)).exteriorPower p)).injective
    rw [toMatrix_map, toMatrix_map, hAB]
  have hinj : Function.Injective (exteriorPower.map p (Matrix.toLin' B)) := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hk
    apply hA
    rw [hAB, ← toMatrix_map, LinearMap.det_toMatrix]
    by_contra hd
    exact hk (LinearMap.equivOfDetNeZero _ hd).ker
  obtain ⟨z, hz, h⟩ := scalar_of_map_eq hp (by simpa using hpn) _ _ hinj hm
  refine ⟨z, hz, ?_⟩
  apply Matrix.toLin'.injective
  rw [h, map_smul]

lemma roots_smul {L : Type*} [Field L] [IsAlgClosed L] (z : L) (hz : z ≠ 0)
    (B : Matrix (Fin n) (Fin n) L) :
    (z • B).charpoly.roots = B.charpoly.roots.map (fun x => z * x) := by
  have : Infinite L := IsAlgClosed.instInfinite
  rw [← Polynomial.roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hz)]
  congr 1
  apply Polynomial.funext
  intro x
  obtain ⟨y, rfl⟩ : ∃ y, x = z * y := ⟨z⁻¹ * x, by field_simp⟩
  rw [Polynomial.scaleRoots_eval_mul, Matrix.charpoly_natDegree_eq_dim,
    Matrix.eval_charpoly, Matrix.eval_charpoly, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

lemma part1 (p : ℕ) (hp : 1 ≤ p) (hpn : p < n) (A B : Matrix (Fin n) (Fin n) K)
    (hA : (compound p A).det ≠ 0) (hAB : compound p A = compound p B) :
    eigenvaluePowers p A = eigenvaluePowers p B := by
  obtain ⟨z, hz, rfl⟩ := exists_root p hp hpn A B hA hAB
  have hz0 : z ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hz; exact zero_ne_one hz
  have hm : (z • B).map (algebraMap K (AlgebraicClosure K)) =
      algebraMap K (AlgebraicClosure K) z • B.map (algebraMap K (AlgebraicClosure K)) := by
    ext i j; simp
  rw [eigenvaluePowers, eigenvaluePowers, hm, roots_smul _ (by simpa using hz0), Multiset.map_map]
  apply Multiset.map_congr rfl
  intro x _
  simp [mul_pow, ← map_pow, hz]

lemma compound_top (A : Matrix (Fin n) (Fin n) K) : compound n A = fun _ _ => A.det := by
  ext s t
  have hs : ∀ s : Set.powersetCard (Fin n) n, s.1 = Finset.univ := fun s =>
    Finset.eq_univ_of_card _ (by simp)
  have hst : s = t := Subtype.ext ((hs s).trans (hs t).symm)
  subst hst
  have hb : Function.Bijective (s.1.orderEmbOfFin s.2) :=
    Finite.injective_iff_bijective.mp (s.1.orderEmbOfFin s.2).injective
  exact Matrix.det_submatrix_equiv_self (Equiv.ofBijective _ hb) A

lemma compound_top_det (A : Matrix (Fin n) (Fin n) K) : (compound n A).det = A.det := by
  have hs : ∀ s : Set.powersetCard (Fin n) n, s.1 = Finset.univ := fun s =>
    Finset.eq_univ_of_card _ (by simp)
  have : Subsingleton (Set.powersetCard (Fin n) n) :=
    ⟨fun s t => Subtype.ext ((hs s).trans (hs t).symm)⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin n) n),
    compound_top]

lemma powers_diag (p : ℕ) (d : Fin n → K) :
    eigenvaluePowers p (Matrix.diagonal d) =
      Finset.univ.val.map (fun i => algebraMap K (AlgebraicClosure K) (d i) ^ p) := by
  have h := Polynomial.roots_multiset_prod_X_sub_C
    (Finset.univ.val.map (fun i => algebraMap K (AlgebraicClosure K) (d i)))
  rw [Multiset.map_map] at h
  rw [eigenvaluePowers, Matrix.diagonal_map (map_zero _), Matrix.charpoly_diagonal]
  refine (congrArg _ h).trans ?_
  rw [Multiset.map_map]
  rfl

lemma part2 (hn : 2 ≤ n) : ∃ A B : Matrix (Fin n) (Fin n) ℚ,
      (compound n A).det ≠ 0 ∧ compound n A = compound n B ∧
        eigenvaluePowers n A ≠ eigenvaluePowers n B := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  let a : Fin (m + 1 + 1) → ℚ := Fin.cons 1 (Fin.cons 4 (fun _ => 1))
  let b : Fin (m + 1 + 1) → ℚ := Fin.cons 2 (Fin.cons 2 (fun _ => 1))
  have ha : (Matrix.diagonal a).det = 4 := by
    simp [a, Matrix.det_diagonal, Fin.prod_univ_succ]
  have hb : (Matrix.diagonal b).det = 4 := by
    simp [b, Matrix.det_diagonal, Fin.prod_univ_succ]; norm_num
  refine ⟨Matrix.diagonal a, Matrix.diagonal b, ?_, ?_, ?_⟩
  · rw [compound_top_det, ha]; norm_num
  · rw [compound_top, compound_top, ha, hb]
  · intro h
    rw [powers_diag, powers_diag] at h
    have h4 : algebraMap ℚ (AlgebraicClosure ℚ) (a 1) ^ (m + 1 + 1) ∈
        Finset.univ.val.map
          (fun i => algebraMap ℚ (AlgebraicClosure ℚ) (a i) ^ (m + 1 + 1)) :=
      Multiset.mem_map_of_mem _ (Finset.mem_univ_val 1)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp (Multiset.mem_of_le h.le h4)
    rw [← map_pow, ← map_pow] at hi
    have hi := (algebraMap ℚ (AlgebraicClosure ℚ)).injective hi
    have ha1 : a 1 = 4 := rfl
    have hbi : 0 ≤ b i ∧ b i < 4 := by
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> simp [b] <;> norm_num
    rw [ha1] at hi
    exact absurd hi (pow_lt_pow_left₀ hbi.2 hbi.1 (by omega)).ne

end OMA.P_mo_416877_c2

theorem OMA.solution : type_of% @OMA.S_mo_416877_c2.main :=
  ⟨fun _ _ _ p hp hpn A B hA hAB => OMA.P_mo_416877_c2.part1 p hp hpn A B hA hAB,
    fun _ hn => OMA.P_mo_416877_c2.part2 hn⟩
