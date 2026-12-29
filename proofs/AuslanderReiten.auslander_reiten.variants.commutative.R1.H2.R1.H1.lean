import OMAReductions.R_AuslanderReiten_auslander_reiten_variants_commutative_R1_H2_R1

-- Step AuslanderReiten.auslander_reiten.variants.commutative.R1.H2.R1.H1
-- A finite local commutative ring has nilpotent maximal ideal m, so there exists
-- a nonzero element x annihilated by m, yielding a nonzero A-linear map
-- ResidueField A -> A and contradicting Subsingleton (Ext^0 (ResidueField A) A).
-- Credit: @benfavre

open CategoryTheory IsLocalRing

theorem OMA.solution : OMA.R_AuslanderReiten_auslander_reiten_variants_commutative_R1_H2_R1.H1 := by
  intro A _ _ _ _ hfin hsub0
  classical
  let m : Ideal A := maximalIdeal A
  have hm_rad : m ≤ (⊥ : Ideal A).radical := by
    intro a ha
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a ^ n)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    refine ⟨i, ?_⟩
    rw [Ideal.mem_bot]
    set d := j - i with hd_def
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
    have had_mem : a ^ d ∈ m := by
      have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
      rw [hd_eq, pow_succ]
      exact m.mul_mem_left (a ^ (d - 1)) ha
    have hunit : IsUnit (1 - a ^ d) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have h1 : (1 : A) ∈ m := by
        have hsum := m.add_mem hmem had_mem
        simpa [sub_add_cancel] using hsum
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
    have hmul : a ^ i * (1 - a ^ d) = 0 := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), heq, sub_self]
    exact hunit.mul_left_eq_zero.mp hmul
  have hm_fg : m.FG := IsNoetherian.noetherian m
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hm_rad hm_fg
  have hN_bot : m ^ N = ⊥ := le_bot_iff.mp hN
  let n₀ : ℕ := Nat.find (⟨N, hN_bot⟩ : ∃ n : ℕ, m ^ n = ⊥)
  have hn₀_spec : m ^ n₀ = ⊥ := Nat.find_spec (⟨N, hN_bot⟩ : ∃ n : ℕ, m ^ n = ⊥)
  have hn₀_ne : n₀ ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Ideal.one_eq_top] at hn₀_spec
    exact top_ne_bot hn₀_spec
  set k := n₀ - 1 with hk_def
  have hk_succ : k + 1 = n₀ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn₀_ne)
  have hk_ne : m ^ k ≠ ⊥ := Nat.find_min (⟨N, hN_bot⟩ : ∃ n : ℕ, m ^ n = ⊥) (by omega)
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.ne_bot_iff (m ^ k) |>.mp hk_ne
  have hx_ann : ∀ r ∈ m, r * x = 0 := by
    intro r hr
    have hrx : r * x ∈ m * m ^ k := Ideal.mul_mem_mul hr hx_mem
    rw [← pow_succ', hk_succ, hn₀_spec, Ideal.mem_bot] at hrx
    exact hrx
  let g : A →ₗ[A] A := LinearMap.mulRight A x
  have hg_ker : m ≤ LinearMap.ker g := by
    intro r hr
    exact hx_ann r hr
  let f : ResidueField A →ₗ[A] A := Submodule.liftQ m g hg_ker
  have hf_ne : f ≠ 0 := by
    intro hf0
    have h1 : f (Submodule.Quotient.mk (1 : A)) = 0 := by rw [hf0]; rfl
    have h2 : f (Submodule.Quotient.mk (1 : A)) = x := by
      change g 1 = x
      simp [g]
    exact hx_ne (h2.symm.trans h1)
  have hmk : Abelian.Ext.mk₀ (ModuleCat.ofHom f) =
      Abelian.Ext.mk₀ (0 : ModuleCat.of A (ResidueField A) ⟶ ModuleCat.of A A) :=
    Subsingleton.elim _ _
  have hhom : ModuleCat.ofHom f = (0 : ModuleCat.of A (ResidueField A) ⟶ ModuleCat.of A A) :=
    Abelian.Ext.addEquiv₀.symm.injective hmk
  have hf0 : f = 0 := congrArg ModuleCat.Hom.hom hhom
  exact False.elim (hf_ne hf0)
