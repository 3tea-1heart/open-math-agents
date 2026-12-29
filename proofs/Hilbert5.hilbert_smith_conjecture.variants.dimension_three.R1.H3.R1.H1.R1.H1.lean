import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R1_H1_R1

-- Step Hilbert5.hilbert_smith_conjecture.variants.dimension_three.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction Hilbert5.hilbert_smith_conjecture.variants.dimension_three.R1.H3.R1.H1.R1
-- Credit: @benfavre
-- H1 := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]     [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (p : ℕ) [Fact p.Prime]     [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X], CompactSpace X → (∀ x : X, ∃ V ∈ 𝓝 x, ∃ k : ℕ, ∀ y ∈ V, (p:ℤ_[p])^k +ᵥ y = y) →     ∃ m : ℕ, ∀ y : X, (p:ℤ_[p])^m +ᵥ y = y

private lemma nsmul_vadd_eq_self {G X : Type*} [AddMonoid G] [AddAction G X]
    {g : G} {y : X} (h : g +ᵥ y = y) : ∀ n : ℕ, (n • g) +ᵥ y = y
  | 0 => by simp
  | n + 1 => by rw [add_nsmul, one_nsmul, add_vadd, h, nsmul_vadd_eq_self h n]

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H3_R1_H1_R1.H1 := by
  intro X _ _ _ _ p _ _ _ hcomp hloc
  have hopen : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ k : ℕ, ∀ y ∈ U, (p : ℤ_[p]) ^ k +ᵥ y = y := by
    intro x
    obtain ⟨V, hV, k, hk⟩ := hloc x
    obtain ⟨U, hUV, hUo, hxU⟩ := mem_nhds_iff.mp hV
    exact ⟨U, hUo, hxU, k, fun y hy => hk y (hUV hy)⟩
  choose U hUo hxU k hk using hopen
  obtain ⟨t, ht⟩ := hcomp.isCompact_univ.elim_finite_subcover U hUo
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  refine ⟨t.sup k, fun y => ?_⟩
  rcases Set.mem_iUnion₂.mp (ht (Set.mem_univ y)) with ⟨x, hxt, hyx⟩
  have hle : k x ≤ t.sup k := Finset.le_sup hxt
  have hpow : (p : ℤ_[p]) ^ (t.sup k) = (p ^ (t.sup k - k x) : ℕ) • (p : ℤ_[p]) ^ (k x) := by
    rw [nsmul_eq_mul, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  exact nsmul_vadd_eq_self (hk x y hyx) (p ^ (t.sup k - k x))

