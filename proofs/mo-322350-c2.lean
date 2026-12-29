import OMAStatements.S_mo_322350_c2

namespace OMA.P_mo_322350_c2

open OMA.S_mo_322350_c2

section Bundle

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] {K : Subgroup G}

theorem mk_eq_iff (φ : Representation ℂ K V) (g h : G) (v w : V) :
    Bundle.mk φ g v = Bundle.mk φ h w ↔ ∃ k : K, g = h * k ∧ w = φ k v :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem mk_ne_zero (φ : Representation ℂ K V) (g : G) (v : V) (hv : v ≠ 0) (h : G) :
    Bundle.mk φ g v ≠ Bundle.mk φ h 0 := by
  rw [Ne, mk_eq_iff]
  rintro ⟨k, -, h2⟩
  apply hv
  have : φ k⁻¹ (φ k v) = v := by simp
  rw [← this, ← h2, map_zero]

/-- The point of `ℙ(E)` given by a nonzero vector. -/
def pt (φ : Representation ℂ K V) (g : G) (v : V) (hv : v ≠ 0) : ProjBundle φ :=
  Quotient.mk (projSetoid φ) ⟨Bundle.mk φ g v, mk_ne_zero φ g v hv⟩

theorem act_pt_eq_iff (φ : Representation ℂ K V) (a g h : G) (v w : V) (hv : v ≠ 0) (hw : w ≠ 0) :
    (pt φ g v hv).act a = pt φ h w hw ↔ ∃ (c : ℂˣ) (k : K), a * g = h * k ∧ w = φ k (c • v) := by
  constructor
  · intro H
    obtain ⟨c, hc⟩ := Quotient.exact H
    obtain ⟨k, hk⟩ := (mk_eq_iff φ (a * g) h (c • v) w).1 hc
    exact ⟨c, k, hk⟩
  · rintro ⟨c, k, hk⟩
    exact Quotient.sound ⟨c, (mk_eq_iff φ (a * g) h (c • v) w).2 ⟨k, hk⟩⟩

theorem exists_pt (φ : Representation ℂ K V) (x : ProjBundle φ) :
    ∃ g v hv, x = pt φ g v hv := by
  obtain ⟨⟨⟨g, v⟩, h⟩⟩ := x
  refine ⟨g, v, ?_, rfl⟩
  rintro rfl
  exact h g rfl

theorem homogeneous_iff (φ : Representation ℂ K V) : IsHomogeneous φ ↔ TransitiveOnLines φ := by
  constructor
  · intro H v w hv hw
    obtain ⟨a, ha⟩ := H (pt φ 1 v hv) (pt φ 1 w hw)
    obtain ⟨c, k, -, h⟩ := (act_pt_eq_iff φ a 1 1 v w hv hw).1 ha
    refine ⟨k, c⁻¹, ?_⟩
    rw [h, Units.smul_def c v, map_smul, ← Units.smul_def, inv_smul_smul]
  · intro H x y
    obtain ⟨g, v, hv, rfl⟩ := exists_pt φ x
    obtain ⟨h, w, hw, rfl⟩ := exists_pt φ y
    obtain ⟨k, c, hk⟩ := H v w hv hw
    refine ⟨h * k * g⁻¹, (act_pt_eq_iff φ _ g h v w hv hw).2 ⟨c⁻¹, k, by simp, ?_⟩⟩
    rw [Units.smul_def, map_smul, hk, ← Units.smul_def, inv_smul_smul]

theorem irreducible_of (φ : Representation ℂ K V) [Nontrivial V]
    (H : ∀ W : Submodule ℂ V, (∀ k v, v ∈ W → φ k v ∈ W) → (∃ v ∈ W, v ≠ 0) → W = ⊤) :
    φ.IsIrreducible := by
  have hne : (⊥ : Subrepresentation φ) ≠ ⊤ := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 : v ∈ (⊤ : Subrepresentation φ).toSubmodule := Submodule.mem_top
    rw [← h] at h1
    exact hv ((Submodule.mem_bot ℂ).1 h1)
  have : Nontrivial (Subrepresentation φ) := ⟨⟨_, _, hne⟩⟩
  refine IsSimpleOrder.mk fun W => ?_
  by_cases h : ∃ v ∈ W.toSubmodule, v ≠ 0
  · right
    exact Subrepresentation.ext (H _ (fun k v hv => W.apply_mem_toSubmodule k hv) h)
  · left
    push Not at h
    exact Subrepresentation.ext ((Submodule.eq_bot_iff _).2 h)

theorem irreducible_of_lines (φ : Representation ℂ K V) [Nontrivial V] (H : TransitiveOnLines φ) :
    φ.IsIrreducible := by
  refine irreducible_of φ fun W hW ⟨v, hv, hv0⟩ => ?_
  rw [Submodule.eq_top_iff']
  intro w
  by_cases hw : w = 0
  · rw [hw]; exact W.zero_mem
  obtain ⟨k, c, hk⟩ := H v w hv0 hw
  have : w = ((c⁻¹ : ℂˣ) : ℂ) • φ k v := by
    rw [hk, ← Units.smul_def, inv_smul_smul]
  rw [this]
  exact W.smul_mem _ (hW k v hv)

end Bundle

section Grassmannian

open Matrix

variable {p q : ℕ}

abbrev Dl (p q : ℕ) := Module.Dual ℂ (Matrix (Fin p) (Fin q) ℂ)

theorem tangent_apply (k : blockUnitary p q) (X : Matrix (Fin p) (Fin q) ℂ) :
    tangentRep p q k X = k.1.1.toBlocks₁₁ * X * (k.1.1.toBlocks₂₂)ᴴ := by
  change (k.1.1 * offDiag X * (k.1⁻¹).1).toBlocks₁₂ = _
  obtain ⟨⟨k, hk⟩, h1, h2⟩ := k
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, k = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks k).symm⟩
  simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁] at h1 h2
  subst h1 h2
  simp [offDiag, UnitaryGroup.inv_val, star_eq_conjTranspose, fromBlocks_conjTranspose,
    fromBlocks_multiply]

theorem cot_exists (k : blockUnitary p q) : ∃ A ∈ unitaryGroup (Fin p) ℂ,
    ∃ D ∈ unitaryGroup (Fin q) ℂ, ∀ (f : Dl p q) X, cotangentRep p q k f X = f (A * X * Dᴴ) := by
  refine ⟨(k⁻¹).1.1.toBlocks₁₁, ?_, (k⁻¹).1.1.toBlocks₂₂, ?_, fun f X => ?_⟩
  · obtain ⟨⟨k, hk⟩, h1, h2⟩ := k⁻¹
    obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, k = fromBlocks A B C D :=
      ⟨_, _, _, _, (fromBlocks_toBlocks k).symm⟩
    simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁] at h1 h2
    subst h1 h2
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply,
      ← fromBlocks_one, fromBlocks_inj] at hk
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    simpa using hk.1
  · obtain ⟨⟨k, hk⟩, h1, h2⟩ := k⁻¹
    obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, k = fromBlocks A B C D :=
      ⟨_, _, _, _, (fromBlocks_toBlocks k).symm⟩
    simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁] at h1 h2
    subst h1 h2
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply,
      ← fromBlocks_one, fromBlocks_inj] at hk
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    simpa using hk.2.2.2
  · rw [← tangent_apply]
    rfl

theorem exists_cot {A : Matrix (Fin p) (Fin p) ℂ} (hA : A ∈ unitaryGroup (Fin p) ℂ)
    {D : Matrix (Fin q) (Fin q) ℂ} (hD : D ∈ unitaryGroup (Fin q) ℂ) :
    ∃ k : blockUnitary p q, ∀ (f : Dl p q) X, cotangentRep p q k f X = f (A * X * Dᴴ) := by
  have hk : fromBlocks A 0 0 D ∈ unitaryGroup (Fin p ⊕ Fin q) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hA hD ⊢
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one]
    simp [hA, hD]
  let k : blockUnitary p q := ⟨⟨_, hk⟩, by simp [blockUnitary]⟩
  refine ⟨k⁻¹, fun f X => ?_⟩
  change f (tangentRep p q (k⁻¹)⁻¹ X) = _
  rw [inv_inv, tangent_apply]
  simp [k]

/-- The coordinate functional. -/
def e (i : Fin p) (j : Fin q) : Dl p q := entryLinearMap ℂ ℂ i j

theorem e_apply (i : Fin p) (j : Fin q) (X) : e i j X = X i j := rfl

theorem dual_eq (f : Dl p q) : f = ∑ i, ∑ j, f (single i j 1) • e i j := by
  refine LinearMap.ext fun X => ?_
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, e_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : single i j (X i j) = X i j • single i j (1 : ℂ) := by simp [smul_single]
  rw [this, map_smul, smul_eq_mul, mul_comm]

theorem sgn_mem {n : ℕ} (i : Fin n) :
    diagonal (fun a => if a = i then (1 : ℂ) else -1) ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  ext a
  by_cases h : a = i <;> simp [h]

theorem perm_mem {n : ℕ} (s : Equiv.Perm (Fin n)) :
    (Matrix.of fun a b => if s a = b then (1 : ℂ) else 0 : Matrix (Fin n) (Fin n) ℂ) ∈
      unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext a b
  simp [mul_apply, one_apply, star_apply, eq_comm]

theorem cot_irreducible (hp : 1 ≤ p) (hq : 1 ≤ q) : (cotangentRep p q).IsIrreducible := by
  have he : e (⟨0, hp⟩ : Fin p) (⟨0, hq⟩ : Fin q) ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (single ⟨0, hp⟩ ⟨0, hq⟩ 1)
    simp [e_apply] at this
  have : Nontrivial (Dl p q) := ⟨⟨_, _, he⟩⟩
  refine irreducible_of _ fun W hW ⟨f, hf, hf0⟩ => ?_
  have key : ∀ A ∈ unitaryGroup (Fin p) ℂ, ∀ D ∈ unitaryGroup (Fin q) ℂ, ∀ f ∈ W, ∀ g : Dl p q,
      (∀ X, g X = f (A * X * Dᴴ)) → g ∈ W := by
    intro A hA D hD f hf g hg
    obtain ⟨k, hk⟩ := exists_cot hA hD
    have : g = cotangentRep p q k f := LinearMap.ext fun X => by rw [hg, hk]
    rw [this]
    exact hW k f hf
  obtain ⟨i, j, hij⟩ : ∃ i j, f (single i j 1) ≠ 0 := by
    by_contra! h
    apply hf0
    rw [dual_eq f]
    simp [h]
  -- cut `f` down to the coordinate functional `e i j`
  have h1 : e i j ∈ W := by
    obtain ⟨g1, hg1⟩ := exists_cot (q := q) (sgn_mem i) (one_mem _)
    obtain ⟨g2, hg2⟩ := exists_cot (p := p) (one_mem _) (sgn_mem j)
    have m1 : cotangentRep p q g1 f + f ∈ W := W.add_mem (hW g1 f hf) hf
    have m2 := W.smul_mem (4 * f (single i j 1))⁻¹ (W.add_mem (hW g2 _ m1) m1)
    convert m2 using 1
    refine LinearMap.ext fun X => ?_
    have hX : diagonal (fun a => if a = i then (1 : ℂ) else -1) * X *
          (diagonal (fun a => if a = j then (1 : ℂ) else -1))ᴴ +
        X * (diagonal (fun a => if a = j then (1 : ℂ) else -1))ᴴ +
        (diagonal (fun a => if a = i then (1 : ℂ) else -1) * X + X) =
        (4 * X i j) • single i j (1 : ℂ) := by
      ext a b
      rw [diagonal_conjTranspose]
      simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, single_apply, Pi.star_apply,
        smul_eq_mul]
      by_cases ha : a = i <;> by_cases hb : b = j <;>
        simp [ha, hb, Ne.symm, eq_comm] <;> ring
    have hf' := congrArg f hX
    rw [map_smul, map_add, map_add, map_add, smul_eq_mul] at hf'
    rw [LinearMap.smul_apply, LinearMap.add_apply, hg2, LinearMap.add_apply, LinearMap.add_apply,
      hg1, hg1, e_apply, smul_eq_mul]
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [hf']
    field_simp
  have h2 : ∀ a b, e a b ∈ W := by
    intro a b
    refine key _ (perm_mem (Equiv.swap i a)) _ (perm_mem (Equiv.swap j b)) _ h1 _ fun X => ?_
    simp [e_apply, mul_apply, conjTranspose_apply]
  rw [Submodule.eq_top_iff']
  intro g
  rw [dual_eq g]
  exact W.sum_mem fun a _ => W.sum_mem fun b _ => W.smul_mem _ (h2 a b)

theorem exists_unitary_col {n : ℕ} (i₀ : Fin n) (x : Fin n → ℂ) (hx : x ≠ 0) :
    ∃ A ∈ unitaryGroup (Fin n) ℂ, ∃ c : ℂ, c ≠ 0 ∧ A *ᵥ (Pi.single i₀ 1) = c • x := by
  let y : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
  have hy : y ≠ 0 := fun h => hx (by simpa [y] using h)
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have ho : Orthonormal ℂ (({i₀} : Set (Fin n)).domRestrict
      (fun _ : Fin n => ((‖y‖ : ℂ)⁻¹) • y)) := by
    constructor
    · intro i
      simp [Set.domRestrict, norm_smul, hn]
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨_, (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b,
    (‖y‖ : ℂ)⁻¹, by simpa using hn, ?_⟩
  ext i
  have := hb i₀ rfl
  simp [Module.Basis.toMatrix_apply, this, y]

theorem exists_unitary {n : ℕ} (hn : 1 ≤ n) (x y : Fin n → ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ A ∈ unitaryGroup (Fin n) ℂ, ∃ c : ℂˣ, A *ᵥ x = c • y := by
  obtain ⟨A, hA, a, ha, h1⟩ := exists_unitary_col ⟨0, hn⟩ x hx
  obtain ⟨B, hB, b, hb, h2⟩ := exists_unitary_col ⟨0, hn⟩ y hy
  refine ⟨B * star A, mul_mem hB (Unitary.star_mem hA), Units.mk0 (a⁻¹ * b) (by simp [ha, hb]), ?_⟩
  have h3 : x = a⁻¹ • A *ᵥ (Pi.single ⟨0, hn⟩ 1) := by rw [h1, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [h3, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc, mem_unitaryGroup_iff'.1 hA, Matrix.mul_one, h2]
  simp [Units.smul_def, smul_smul]

theorem lines_q_one (hp : 1 ≤ p) : TransitiveOnLines (cotangentRep p 1) := by
  intro f g hf hg
  have hne : ∀ f : Dl p 1, f ≠ 0 → (fun i => f (single i 0 1)) ≠ 0 := by
    intro f hf h
    apply hf
    rw [dual_eq f]
    simp [fun i => congrFun h i]
  obtain ⟨A, hA, c, h⟩ := exists_unitary hp _ _ (hne f hf) (hne g hg)
  have hA' : Aᵀ ∈ unitaryGroup (Fin p) ℂ := by
    rw [mem_unitaryGroup_iff'] at hA
    rw [mem_unitaryGroup_iff]
    have := congrArg transpose hA
    rwa [transpose_mul, transpose_one] at this
  obtain ⟨k, hk⟩ := exists_cot (q := 1) hA' (one_mem _)
  refine ⟨k, c, LinearMap.ext fun X => ?_⟩
  rw [hk, dual_eq f, LinearMap.smul_apply, dual_eq g]
  have h' : ∀ i, ∑ j, A i j * f (single j 0 1) = c * g (single i 0 1) := fun i => by
    simpa [mulVec, dotProduct, Units.smul_def] using congrFun h i
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    LinearMap.sum_apply, LinearMap.smul_apply, e_apply, conjTranspose_one, Matrix.mul_one, mul_apply,
    transpose_apply, smul_eq_mul, Units.smul_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← h' i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem lines_p_one (hq : 1 ≤ q) : TransitiveOnLines (cotangentRep 1 q) := by
  intro f g hf hg
  have hne : ∀ f : Dl 1 q, f ≠ 0 → (fun i => f (single 0 i 1)) ≠ 0 := by
    intro f hf h
    apply hf
    rw [dual_eq f]
    simp [fun i => congrFun h i]
  obtain ⟨A, hA, c, h⟩ := exists_unitary hq _ _ (hne f hf) (hne g hg)
  obtain ⟨k, hk⟩ := exists_cot (p := 1) (one_mem _) (Unitary.star_mem hA)
  refine ⟨k, c, LinearMap.ext fun X => ?_⟩
  rw [hk, dual_eq f, LinearMap.smul_apply, dual_eq g]
  have h' : ∀ i, ∑ j, A i j * f (single 0 j 1) = c * g (single 0 i 1) := fun i => by
    simpa [mulVec, dotProduct, Units.smul_def] using congrFun h i
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    LinearMap.sum_apply, LinearMap.smul_apply, e_apply, star_eq_conjTranspose,
    conjTranspose_conjTranspose, Matrix.one_mul, mul_apply, smul_eq_mul, Units.smul_def,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← h' i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem e_single (A : Matrix (Fin p) (Fin p) ℂ) (D : Matrix (Fin q) (Fin q) ℂ) (i a : Fin p)
    (j b : Fin q) : e i j (A * single a b (1 : ℂ) * Dᴴ) = A i a * star (D j b) := by
  rw [e_apply, mul_apply, Finset.sum_eq_single b]
  · simp [conjTranspose_apply]
  · intro x _ hx
    simp [mul_single_apply_of_ne, hx]
  · simp

theorem not_lines (hp : 2 ≤ p) (hq : 2 ≤ q) : ¬ TransitiveOnLines (cotangentRep p q) := by
  intro H
  let i : Fin p := ⟨0, by omega⟩
  let i' : Fin p := ⟨1, by omega⟩
  let j : Fin q := ⟨0, by omega⟩
  let j' : Fin q := ⟨1, by omega⟩
  have hi : i ≠ i' := by simp [i, i']
  have hj : j ≠ j' := by simp [j, j']
  have h1 : e i j ≠ 0 := fun h => by
    have := LinearMap.congr_fun h (single i j 1)
    simp [e_apply] at this
  have h2 : e i j + e i' j' ≠ 0 := fun h => by
    have := LinearMap.congr_fun h (single i j 1)
    simp [e_apply, hi] at this
  obtain ⟨k, c, hk⟩ := H _ _ h1 h2
  obtain ⟨A, -, D, -, h⟩ := cot_exists k
  have E : ∀ a b, A i a * star (D j b) = c * ((single a b (1 : ℂ)) i j + (single a b (1 : ℂ)) i' j') := by
    intro a b
    rw [← e_single, ← h, hk]
    simp [Units.smul_def, e_apply, mul_add]
  have e1 : A i i * star (D j j) = c := by rw [E]; simp [hi, hj, hi.symm, hj.symm]
  have e2 : A i i' * star (D j j') = c := by rw [E]; simp [hi, hj, hi.symm, hj.symm]
  have e3 : A i i * star (D j j') = 0 := by rw [E]; simp [hi, hj, hi.symm, hj.symm]
  rcases mul_eq_zero.1 e3 with h | h
  · rw [h, zero_mul] at e1
    exact c.ne_zero e1.symm
  · rw [h, mul_zero] at e2
    exact c.ne_zero e2.symm

theorem not_nonzero (hp : 1 ≤ p) (hq : 1 ≤ q) : ¬ TransitiveOnNonzero (cotangentRep p q) := by
  intro H
  let i : Fin p := ⟨0, hp⟩
  let j : Fin q := ⟨0, hq⟩
  have h1 : e i j ≠ 0 := fun h => by
    have := LinearMap.congr_fun h (single i j 1)
    simp [e_apply] at this
  obtain ⟨k, hk⟩ := H (e i j) ((2 : ℂ) • e i j) h1 (smul_ne_zero two_ne_zero h1)
  obtain ⟨A, hA, D, hD, h⟩ := cot_exists k
  have E : A i i * star (D j j) = 2 := by
    rw [← e_single, ← h, hk]
    simp [e_apply]
  have n1 := entry_norm_bound_of_unitary hA i i
  have n2 := entry_norm_bound_of_unitary hD j j
  have n3 := congrArg norm E
  rw [norm_mul, norm_star] at n3
  norm_num at n3
  nlinarith [norm_nonneg (A i i), norm_nonneg (D j j)]

end Grassmannian

end OMA.P_mo_322350_c2

open OMA.P_mo_322350_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_322350_c2.main := by
  refine ⟨fun G V _ _ _ K φ => ⟨homogeneous_iff φ, fun H => ?_, fun _ H => ?_⟩, fun p q hp hq =>
    ⟨cot_irreducible hp hq, ?_, not_nonzero hp hq⟩⟩
  · rw [homogeneous_iff]
    intro v w hv hw
    obtain ⟨k, hk⟩ := H v w hv hw
    exact ⟨k, 1, by rw [hk, one_smul]⟩
  · exact irreducible_of_lines φ ((homogeneous_iff φ).1 H)
  · rw [homogeneous_iff]
    constructor
    · intro H
      by_contra! h
      exact not_lines (by omega) (by omega) H
    · rintro (rfl | rfl)
      · exact lines_p_one hq
      · exact lines_q_one hp
