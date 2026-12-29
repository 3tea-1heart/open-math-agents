import OMAStatements.S_mo_472517_c2

namespace OMA.P_mo_472517_c2
open RootPairing Module
open OMA.S_mo_472517_c2

section general
open scoped Classical
variable {ι M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} [P.IsRootSystem] (b : P.Base)

/-- coordinate functional -/
noncomputable def co (k : b.support) : M →ₗ[ℝ] ℝ := b.toWeightBasis.coord k

/-- height functional -/
noncomputable def H : M →ₗ[ℝ] ℝ := ∑ k, co b k

lemma co_root (k j : b.support) : co b k (P.root j) = if j = k then 1 else 0 := by
  simp [co, Finsupp.single_apply]

lemma co_sum (f : ι → ℝ) (k : b.support) :
    co b k (∑ j ∈ b.support, f j • P.root j) = f k := by
  rw [← Finset.sum_coe_sort b.support, map_sum]
  simp only [map_smul, co_root, smul_eq_mul]
  simp

lemma H_simple {j : ι} (hj : j ∈ b.support) : H b (P.root j) = 1 := by
  have := fun k => co_root b k ⟨j, hj⟩
  simp only at this
  simp [H, this]

lemma H_sum (f : ι → ℝ) : H b (∑ j ∈ b.support, f j • P.root j) = ∑ j ∈ b.support, f j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul, H_simple b hj]; simp

lemma H_root (i : ι) : H b (P.root i) = b.height i := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  rw [Base.height_eq_sum hf, hf]
  have := H_sum b (fun j => (f j : ℝ))
  simp only [Int.cast_smul_eq_zsmul] at this
  rw [this]; push_cast; rfl

lemma pos_iff (i : ι) : b.IsPos i ↔ 0 < H b (P.root i) := by
  rw [H_root, Base.isPos_iff]; norm_cast

lemma expand (x : M) : x = ∑ j : b.support, co b j x • P.root j := by
  conv_lhs => rw [← b.toWeightBasis.sum_repr x]
  simp [co]

lemma pos_co {i : ι} (hi : b.IsPos i) : ∃ f : ι → ℕ, (∀ j : b.support, co b j (P.root i) = f j) ∧
    P.root i = ∑ j ∈ b.support, f j • P.root j := by
  obtain ⟨f, -, hf | hf⟩ := b.exists_root_eq_sum_nat_or_neg i
  · refine ⟨f, fun j => ?_, hf⟩
    have := co_sum b (fun j => (f j : ℝ)) j
    simp only [Nat.cast_smul_eq_nsmul] at this
    rw [hf, this]
  · exfalso
    rw [pos_iff, hf, map_neg] at hi
    have := H_sum b (fun j => (f j : ℝ))
    simp only [Nat.cast_smul_eq_nsmul] at this
    rw [this] at hi
    have : (0:ℝ) ≤ ∑ j ∈ b.support, (f j : ℝ) := by positivity
    linarith

lemma co_nonneg_of_mem {s : Set ι} (hs : s ⊆ b.support) {x : M}
    (hx : x ∈ AddSubmonoid.closure (P.root '' s)) (k : b.support) : 0 ≤ co b k x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have := co_root b k ⟨j, hs hj⟩
    simp only at this
    rw [this]; split_ifs <;> norm_num
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add]; positivity

lemma co_eq_zero_of_mem {k : b.support} {x : M}
    (hx : x ∈ AddSubmonoid.closure (P.root '' ((b.support : Set ι) \ {k.1}))) :
    co b k x = 0 := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have := co_root b k ⟨j, hj.1⟩
    simp only at this
    rw [this, if_neg]
    intro h; exact hj.2 (by rw [← h]; rfl)
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add, h1, h2, add_zero]

lemma above_iff (k : b.support) {i : ι} (hi : b.IsPos i) :
    Above b k i ↔ 1 ≤ co b k (P.root i) := by
  have hk := co_root b k k
  rw [if_pos rfl] at hk
  constructor
  · intro h
    have := co_nonneg_of_mem b (subset_refl _) h k
    rw [map_sub, hk] at this; linarith
  · intro h
    obtain ⟨f, hf, hf'⟩ := pos_co b hi
    rw [hf] at h
    have h1 : 1 ≤ f k := by exact_mod_cast h
    unfold Above
    have : P.root i - P.root k = (f k - 1) • P.root k + ∑ j ∈ b.support.erase k, f j • P.root j := by
      rw [hf', ← Finset.add_sum_erase _ _ k.2]
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h1
      rw [hn, add_smul, one_smul]; simp; abel
    rw [this]
    refine add_mem (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ k.2)) _)
      (sum_mem fun j hj => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (Finset.mem_of_mem_erase hj))) _)


section dom
variable [Finite ι] [P.IsCrystallographic]

lemma refl_root (i j : ι) : P.root (P.reflectionPerm j i) =
    P.root i - (P.pairingIn ℤ i j : ℝ) • P.root j := by
  rw [root_reflectionPerm, reflection_apply_root' ℤ, Int.cast_smul_eq_zsmul]

omit [Finite ι] in
lemma pairing_sum (i j : ι) : (P.pairingIn ℤ i j : ℝ) =
    ∑ l : b.support, co b l (P.root i) * (P.pairingIn ℤ l j : ℝ) := by
  have h (a c : ι) : (P.pairingIn ℤ a c : ℝ) = P.toLinearMap (P.root a) (P.coroot c) := by
    rw [root_coroot_eq_pairing]; exact P.algebraMap_pairingIn ℤ a c
  simp only [h]
  conv_lhs => rw [expand b (P.root i)]
  simp

omit [P.IsRootSystem] in
lemma simple_nonpos (i j : b.support) (hij : i ≠ j) : P.pairingIn ℤ i j ≤ 0 :=
  b.pairingIn_le_zero_of_ne (fun h => hij (Subtype.ext h)) i.2 j.2

lemma theta_nonneg {θ : ι} (hθ : IsHighest b θ) (j : b.support) : 0 ≤ P.pairingIn ℤ θ j := by
  have h1 := hθ (P.reflectionPerm j θ)
  have h2 : H b (P.root (P.reflectionPerm j θ)) ≤ H b (P.root θ) := by
    rw [H_root, H_root]; exact_mod_cast h1
  rw [refl_root, map_sub, map_smul, H_simple b j.2] at h2
  have : (0:ℝ) ≤ P.pairingIn ℤ θ j := by simpa using h2
  exact_mod_cast this

lemma theta_pos {θ : ι} (hθ : IsHighest b θ) (k : b.support) : b.IsPos θ := by
  have := hθ k
  rw [Base.height_one_of_mem_support k.2] at this
  rw [Base.isPos_iff]; omega

lemma co_nonneg {i : ι} (hi : b.IsPos i) (k : b.support) : 0 ≤ co b k (P.root i) := by
  obtain ⟨f, hf, -⟩ := pos_co b hi
  rw [hf]; positivity

variable [P.IsReduced] [P.IsIrreducible]

lemma theta_full {θ : ι} (hθ : IsHighest b θ) (k : b.support) : 0 < co b k (P.root θ) := by
  have hp := theta_pos b hθ k
  have hn := co_nonneg b hp
  rcases (hn k).lt_or_eq with h | h
  · exact h
  exfalso
  set q : Submodule ℝ M := Submodule.span ℝ
    ((fun j : b.support => P.root j) '' {j | co b j (P.root θ) ≠ 0}) with hq
  have hqt : q = ⊤ := by
    refine IsIrreducible.eq_top_of_invtSubmodule_reflection (P := P) q ?_ ?_
    · rw [← b.forall_mem_support_invtSubmodule_iff]
      intro i hi
      rw [Module.End.mem_invtSubmodule, hq, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have h1 : P.reflection i (P.root j) = P.root j - (P.pairingIn ℤ j i : ℝ) • P.root i := by
        rw [← refl_root, root_reflectionPerm]
      simp only [Submodule.comap_coe, Set.mem_preimage, SetLike.mem_coe, LinearEquiv.coe_coe]
      rw [h1]
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩) ?_
      by_cases hi0 : co b ⟨i, hi⟩ (P.root θ) = 0
      · have h2 := theta_nonneg b hθ ⟨i, hi⟩
        have h3 := pairing_sum b θ i
        have h4 : ∀ l ∈ (Finset.univ : Finset b.support),
            co b l (P.root θ) * (P.pairingIn ℤ l i : ℝ) ≤ 0 := by
          intro l _
          by_cases hl : l = ⟨i, hi⟩
          · rw [hl, hi0, zero_mul]
          · have : (P.pairingIn ℤ l i : ℝ) ≤ 0 := by
              exact_mod_cast simple_nonpos b l ⟨i, hi⟩ hl
            exact mul_nonpos_of_nonneg_of_nonpos (hn l) this
        have h5 : (0:ℝ) ≤ P.pairingIn ℤ θ i := by exact_mod_cast h2
        have h6 := (Finset.sum_eq_zero_iff_of_nonpos h4).1
          (le_antisymm (Finset.sum_nonpos h4) (h3 ▸ h5)) j (Finset.mem_univ _)
        rcases mul_eq_zero.1 h6 with h7 | h7
        · exact absurd h7 hj
        · rw [h7, zero_smul]; exact zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, hi0, rfl⟩)
    · intro h0
      have h1 : P.root θ ∈ q := by
        rw [expand b (P.root θ)]
        refine Submodule.sum_mem _ fun j _ => ?_
        by_cases hj : co b j (P.root θ) = 0
        · rw [hj, zero_smul]; exact zero_mem _
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      rw [h0, Submodule.mem_bot] at h1
      exact P.ne_zero θ h1
  have h1 : P.root k ∈ q := by rw [hqt]; trivial
  have h2 : q ≤ LinearMap.ker (co b k) := by
    rw [hq, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    rw [co_root, if_neg]
    rintro rfl; exact hj h.symm
  have h3 := h2 h1
  rw [LinearMap.mem_ker, co_root, if_pos rfl] at h3
  exact one_ne_zero h3

lemma dominated {θ β : ι} (hθ : IsHighest b θ) (hβ : b.IsPos β) (k : b.support) :
    co b k (P.root β) ≤ co b k (P.root θ) := by
  obtain ⟨γ, ⟨hγp, hγ⟩, hmax⟩ := Set.exists_max_image
    {i : ι | b.IsPos i ∧ ∀ k, co b k (P.root β) ≤ co b k (P.root i)} (fun i => H b (P.root i))
    (Set.toFinite _) ⟨β, hβ, fun _ => le_rfl⟩
  suffices γ = θ by rw [← this]; exact hγ k
  by_contra hne
  have h1 : 0 < P.pairingIn ℤ θ γ := by
    have h2 : (0:ℝ) < P.pairingIn ℤ θ γ := by
      rw [pairing_sum b]
      obtain ⟨j, hj, hj'⟩ := hγp.exists_mem_support_pos_pairingIn
      refine Finset.sum_pos' (fun l _ => ?_) ⟨⟨j, hj⟩, Finset.mem_univ _, ?_⟩
      · refine mul_nonneg (theta_full b hθ l).le ?_
        suffices 0 ≤ P.pairingIn ℤ l γ by exact_mod_cast this
        by_contra! hl
        have h3 : P.pairingIn ℤ γ l < 0 := by
          by_contra! h4
          rcases h4.lt_or_eq with h5 | h5
          · rw [P.zero_lt_pairingIn_iff'] at h5; omega
          · have := P.pairingIn_eq_zero_iff.1 h5.symm
            omega
        have h3' : (P.pairingIn ℤ γ l : ℝ) < 0 := by exact_mod_cast h3
        have h4 : H b (P.root (P.reflectionPerm l γ)) =
            H b (P.root γ) - P.pairingIn ℤ γ l := by
          rw [refl_root, map_sub, map_smul, H_simple b l.2]; simp
        have := hmax (P.reflectionPerm l γ) ⟨?_, fun m => (hγ m).trans ?_⟩
        · simp only [h4] at this; linarith
        · rw [pos_iff, h4]; rw [pos_iff] at hγp; linarith
        · rw [refl_root, map_sub, map_smul, co_root, smul_eq_mul]
          split_ifs <;> linarith
      · have : (0:ℝ) < P.pairingIn ℤ j γ := by exact_mod_cast hj'
        exact mul_pos (theta_full b hθ ⟨j, hj⟩) this
    exact_mod_cast h2
  obtain ⟨δ, hδ⟩ := P.root_sub_root_mem_of_pairingIn_pos h1 (Ne.symm hne)
  have h2 : H b (P.root δ) = H b (P.root θ) - H b (P.root γ) := by rw [hδ, map_sub]
  have h3 : b.height δ = b.height θ - b.height γ := by
    rw [H_root, H_root, H_root] at h2; exact_mod_cast h2
  have h4 := hθ γ
  have h5 : b.IsPos δ := by rw [Base.isPos_iff']; omega
  have h6 := hmax θ ⟨theta_pos b hθ k, fun m => (hγ m).trans ?_⟩
  · rw [pos_iff] at h5; linarith
  · have := co_nonneg b h5 m
    rw [hδ, map_sub] at this; linarith


omit [P.IsReduced] [P.IsIrreducible] [Finite ι] [P.IsCrystallographic] in
lemma neg_of_not_pos {i : ι} (h : ¬ b.IsPos i) : H b (P.root i) ≤ -1 := by
  rw [Base.isPos_iff'] at h
  rw [H_root]; exact_mod_cast (by omega : b.height i ≤ -1)

omit [P.IsReduced] [P.IsIrreducible] [Finite ι] [P.IsCrystallographic] in
lemma H_comp (g : M →ₗ[ℝ] M) (x : M) :
    H b (g x) = ∑ l : b.support, co b l x * H b (g (P.root l)) := by
  conv_lhs => rw [expand b x]
  simp

omit [P.IsReduced] [P.IsIrreducible] [Finite ι] [P.IsCrystallographic] in
lemma H_eq (x : M) : H b x = ∑ l : b.support, co b l x := by simp [H]

omit [P.IsRootSystem] [P.IsReduced] [P.IsIrreducible] [Finite ι] [P.IsCrystallographic] in
lemma rneg (i : ι) : P.root (P.reflectionPerm i i) = - P.root i := by
  rw [root_reflectionPerm, RootPairing.reflection_apply_self]

omit [P.IsReduced] [P.IsIrreducible] in
lemma pos_of_co {i : ι} {k : b.support} (h : 0 < co b k (P.root i)) : b.IsPos i := by
  by_contra h1
  have h2 := neg_of_not_pos b h1
  have h3 : b.IsPos (P.reflectionPerm i i) := by
    rw [pos_iff, rneg, map_neg]; linarith
  have := co_nonneg b h3 k
  rw [rneg, map_neg] at this
  linarith

def Good (k : b.support) (σ : Equiv.Perm ι) (g : M →ₗ[ℝ] M) : Prop :=
  (∀ i, P.root (σ i) = g (P.root i)) ∧ ∀ x, co b k (g x) = co b k x

omit [P.IsIrreducible] in
lemma exists_longest (k : b.support) : ∃ σ g, Good b k σ g ∧
    ∀ i, b.IsPos i → co b k (P.root i) = 0 → H b (P.root (σ i)) ≤ - H b (P.root i) := by
  let A (σ : Equiv.Perm ι) : Set ι := {i | b.IsPos i ∧ co b k (P.root i) = 0 ∧ b.IsPos (σ i)}
  have hex : ∃ n, ∃ σ g, Good b k σ g ∧ (A σ).ncard = n :=
    ⟨_, 1, LinearMap.id, ⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
  obtain ⟨σ, g, hg, hn⟩ := Nat.find_spec hex
  have hmin := fun n => Nat.find_min' hex (m := n)
  rw [← hn] at hmin
  have hs : ∀ j : b.support, j ≠ k → ¬ b.IsPos (σ j) := by
    intro j hjk hj
    have hnegj : ¬ b.IsPos (P.reflectionPerm j j) := by
      rw [pos_iff, refl_root, map_sub, map_smul, H_simple b j.2]; simp
    have hrr (i : ι) : P.reflectionPerm j (P.reflectionPerm j i) = i := by simp
    have hcj : co b k (P.root j) = 0 := by rw [co_root, if_neg hjk]
    have hgood : Good b k ((P.reflectionPerm j).trans σ) (g ∘ₗ (P.reflection j).toLinearMap) := by
      refine ⟨fun i => ?_, fun x => ?_⟩
      · simp [hg.1, root_reflectionPerm]
      · simp only [LinearMap.comp_apply, hg.2, LinearEquiv.coe_coe, RootPairing.reflection_apply, map_sub,
          map_smul, hcj, smul_zero, sub_zero]
    have h1 := hmin _ ⟨_, _, hgood, rfl⟩
    have h2 : (A ((P.reflectionPerm j).trans σ)).ncard ≤ (A σ \ {j.1}).ncard := by
      refine Set.ncard_le_ncard_of_injOn (P.reflectionPerm j) ?_
        (P.reflectionPerm j).injective.injOn (Set.toFinite _)
      rintro i ⟨h1, h2, h3⟩
      have hij : i ≠ j := by
        rintro rfl
        have h4 : H b (P.root (σ (P.reflectionPerm j j))) = - H b (P.root (σ j)) := by
          rw [hg.1, refl_root, hg.1]; simp; ring
        simp only [Equiv.trans_apply] at h3
        rw [pos_iff] at h3 hj; linarith
      refine ⟨⟨h1.reflectionPerm j.2 hij, ?_, h3⟩, ?_⟩
      · rw [refl_root, map_sub, map_smul, h2, hcj]; simp
      · intro h4
        have h4 : P.reflectionPerm j i = j := h4
        have : i = P.reflectionPerm j j := by rw [← hrr i, h4]
        exact hnegj (this ▸ h1)
    have h3 : (A σ \ {j.1}).ncard < (A σ).ncard :=
      Set.ncard_sdiff_singleton_lt_of_mem
        ⟨Base.isPos_of_mem_support j.2, hcj, hj⟩ (Set.toFinite _)
    omega
  refine ⟨σ, g, hg, fun i hi hi0 => ?_⟩
  rw [hg.1, H_comp, H_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases hl : l = k
  · rw [hl, hi0]; simp
  · have h1 := neg_of_not_pos b (hs l hl)
    rw [hg.1] at h1
    nlinarith [co_nonneg b hi l]

omit [P.IsIrreducible] in
lemma longest_eq (k : b.support) : ∃ σ g, Good b k σ g ∧
    ∀ i, b.IsPos i → co b k (P.root i) = 0 → H b (P.root (σ i)) = - H b (P.root i) := by
  have := Fintype.ofFinite ι
  obtain ⟨σ, g, hg, h⟩ := exists_longest b k
  refine ⟨σ, g, hg, ?_⟩
  let A : Finset ι := {i | b.IsPos i ∧ co b k (P.root i) = 0}
  have hA (i : ι) : i ∈ A ↔ b.IsPos i ∧ co b k (P.root i) = 0 := by simp [A]
  have hmap : ∀ i ∈ A, P.reflectionPerm (σ i) (σ i) ∈ A := by
    intro i hi
    rw [hA] at hi ⊢
    refine ⟨?_, ?_⟩
    · have := h i hi.1 hi.2
      have h1 := hi.1
      rw [pos_iff] at h1 ⊢
      rw [rneg, map_neg]; linarith
    · rw [rneg, map_neg, hg.1, hg.2, hi.2, neg_zero]
  have hinj : Set.InjOn (fun i => P.reflectionPerm (σ i) (σ i)) A := fun x _ y _ hxy => by
    have h1 : P.root (P.reflectionPerm (σ x) (σ x)) = P.root (P.reflectionPerm (σ y) (σ y)) :=
      congrArg P.root hxy
    rw [rneg, rneg, neg_inj] at h1
    exact σ.injective (P.root.injective h1)
  have himg : A.image (fun i => P.reflectionPerm (σ i) (σ i)) = A :=
    Finset.eq_of_subset_of_card_le (by
      intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx; exact hmap i hi)
      (by rw [Finset.card_image_of_injOn hinj])
  have hsum : ∑ i ∈ A, H b (P.root i) = ∑ i ∈ A, - H b (P.root (σ i)) := by
    conv_lhs => rw [← himg]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rneg, map_neg]
  have hle : ∀ i ∈ A, H b (P.root i) ≤ - H b (P.root (σ i)) := fun i hi => by
    have := h i ((hA i).1 hi).1 ((hA i).1 hi).2; linarith
  intro i hi hi0
  have := (Finset.sum_eq_sum_iff_of_le hle).1 hsum i ((hA i).2 ⟨hi, hi0⟩)
  linarith

lemma coeffOne {θ : ι} (hθ : IsHighest b θ) (k : b.support) (h1 : CoeffOne b k θ) (m : ℤ) :
    count b k m = count b k (coxeter b θ - m) := by
  have hk1 : co b k (P.root k) = 1 := by rw [co_root, if_pos rfl]
  have hθ1 : co b k (P.root θ) = 1 := by
    have := co_eq_zero_of_mem b h1
    rw [map_sub, hk1] at this; linarith
  obtain ⟨σ, g, hg, h⟩ := longest_eq b k
  have hset (m : ℤ) : {i : ι | b.IsPos i ∧ Above b k i ∧ b.height i = m} =
      {i | co b k (P.root i) = 1 ∧ H b (P.root i) = m} := by
    ext i
    simp only [Set.mem_ofPred_eq, H_root]
    norm_cast
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [above_iff b k h1] at h2
      exact ⟨le_antisymm (hθ1 ▸ dominated b hθ h1 k) h2, h3⟩
    · rintro ⟨h1, h2⟩
      have h3 : b.IsPos i := pos_of_co b (k := k) (by rw [h1]; norm_num)
      exact ⟨h3, (above_iff b k h3).2 h1.ge, h2⟩
  have hH (i : ι) (hi : co b k (P.root i) = 1) :
      H b (P.root (σ i)) = H b (P.root (σ k)) + 1 - H b (P.root i) := by
    have hp : b.IsPos i := pos_of_co b (k := k) (by rw [hi]; norm_num)
    have h2 : ∀ l : b.support, l ≠ k → H b (g (P.root l)) = -1 := by
      intro l hl
      rw [← hg.1, h l (Base.isPos_of_mem_support l.2) (by rw [co_root, if_neg hl]),
        H_simple b l.2]
    rw [hg.1 i, H_comp, H_eq b (P.root i), hg.1 k,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ (fun l => co b l (P.root i)) (Finset.mem_univ k), hi,
      Finset.sum_congr rfl fun l hl => by rw [h2 l (Finset.ne_of_mem_erase hl)]]
    simp [hi]
    ring
  have hσ1 (i : ι) : co b k (P.root (σ i)) = co b k (P.root i) := by rw [hg.1, hg.2]
  have hle (i : ι) : H b (P.root i) ≤ H b (P.root θ) := by
    rw [H_root, H_root]; exact_mod_cast hθ i
  have hk : H b (P.root (σ k)) = H b (P.root θ) := by
    refine le_antisymm (hle _) ?_
    obtain ⟨i, hi⟩ := σ.surjective θ
    have h2 : co b k (P.root i) = 1 := by rw [← hσ1, hi, hθ1]
    have h3 := hH i h2
    have h4 : (1:ℝ) ≤ H b (P.root i) := by
      have hp : b.IsPos i := pos_of_co b (k := k) (by rw [h2]; norm_num)
      rw [Base.isPos_iff] at hp
      rw [H_root]; exact_mod_cast hp
    rw [hi] at h3; linarith
  have key (m : ℤ) : count b k m ≤ count b k (coxeter b θ - m) := by
    unfold count
    rw [hset, hset]
    refine Set.ncard_le_ncard_of_injOn σ ?_ σ.injective.injOn (Set.toFinite _)
    rintro i ⟨h1, h2⟩
    refine ⟨by rw [hσ1, h1], ?_⟩
    rw [hH i h1, hk, h2, H_root, coxeter]; push_cast; ring
  refine le_antisymm (key m) ?_
  have := key (coxeter b θ - m)
  rwa [sub_sub_cancel] at this

end dom

end general

theorem coeffOneClaim : CoeffOneClaim := by
  intro ι M N _ _ _ _ _ P _ _ _ _ b θ hθ k hk h1 m _ _
  exact coeffOne b hθ ⟨k, hk⟩ h1 m

def pz (x y : Fin 4 → ℤ) : ℤ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

def cnt (R : Fin 32 → Fin 4 → ℤ) (m : ℤ) : ℕ :=
  (Finset.univ.filter fun i => R i 0 + R i 1 + R i 2 + R i 3 = m ∧ 1 ≤ R i 2).card

structure Tab (R C : Fin 32 → Fin 4 → ℤ) (T : Fin 32 → Fin 32 → Fin 32) : Prop where
  R0 : R 0 = ![1, 0, 0, 0]
  R1 : R 1 = ![0, 1, 0, 0]
  R2 : R 2 = ![0, 0, 1, 0]
  R3 : R 3 = ![0, 0, 0, 1]
  C0 : C 0 = ![2, -1, 0, 0]
  C1 : C 1 = ![-1, 2, -1, 0]
  C2 : C 2 = ![0, -1, 2, -2]
  C3 : C 3 = ![0, 0, -1, 2]
  tab_two : ∀ i, pz (R i) (C i) = 2
  tab_inv : ∀ i j, T i (T i j) = j
  tab_root : ∀ i j l, R j l - pz (R j) (C i) * R i l = R (T i j) l
  tab_coroot : ∀ i j l, C j l - pz (R i) (C j) * C i l = C (T i j) l
  tab_Rinj : ∀ i j, (∀ l, R i l = R j l) → i = j
  tab_Cinj : ∀ i j, (∀ l, C i l = C j l) → i = j
  tab_indep : ∀ i j, i ≠ j → (∃ l, R i l ≠ - R j l) →
    ∃ a b, R i a * R j b - R i b * R j a ≠ 0
  tab_sign : ∀ i, (∀ l, 0 ≤ R i l) ∨ (∀ l, 0 ≤ - R i l)
  tab_high : ∀ i, R i 0 + R i 1 + R i 2 + R i 3 ≤ R 15 0 + R 15 1 + R 15 2 + R 15 3
  tab_cox : R 15 0 + R 15 1 + R 15 2 + R 15 3 = 7
  tab_c2 : cnt R 2 = 2
  tab_c3 : cnt R 3 = 3
  tab_c4 : cnt R 4 = 2
  tab_c6 : cnt R 6 = 1

abbrev V := Fin 4 → ℝ
def ve (x : Fin 4 → ℤ) : V := fun l => (x l : ℝ)

noncomputable def pp : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ

lemma pp_apply (x y : V) : pp x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [pp, dotProductBilin, dotProduct, Fin.sum_univ_four]

lemma pp_ve (x y : Fin 4 → ℤ) : pp (ve x) (ve y) = pz x y := by
  rw [pp_apply]; simp [ve, pz]

instance : pp.IsPerfPair := by
  refine LinearMap.IsPerfPair.of_injective ?_ ?_
  · intro x y h
    refine dotProduct_eq _ _ fun u => ?_
    exact congrArg (fun f => f u) h
  · intro x y h
    refine dotProduct_eq _ _ fun u => ?_
    rw [dotProduct_comm x, dotProduct_comm y]
    exact congrArg (fun f => f u) h

lemma ve_inj {x y : Fin 4 → ℤ} (h : ve x = ve y) (l : Fin 4) : x l = y l := by
  have := congrFun h l
  simp only [ve] at this
  exact_mod_cast this

section model
variable {R C : Fin 32 → Fin 4 → ℤ} {T : Fin 32 → Fin 32 → Fin 32} (h : Tab R C T)

noncomputable def PC : RootPairing (Fin 32) ℝ V V where
  toLinearMap := pp
  root := ⟨fun i => ve (R i), fun i j e => h.tab_Rinj i j (ve_inj e)⟩
  coroot := ⟨fun i => ve (C i), fun i j e => h.tab_Cinj i j (ve_inj e)⟩
  root_coroot_two i := by
    change pp (ve (R i)) (ve (C i)) = 2
    rw [pp_ve, h.tab_two]; norm_num
  reflectionPerm i := ⟨T i, T i, h.tab_inv i, h.tab_inv i⟩
  reflectionPerm_root i j := by
    change ve (R j) - pp (ve (R j)) (ve (C i)) • ve (R i) = ve (R (T i j))
    rw [pp_ve]; ext l
    simp only [ve, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast h.tab_root i j l
  reflectionPerm_coroot i j := by
    change ve (C j) - pp (ve (R i)) (ve (C j)) • ve (C i) = ve (C (T i j))
    rw [pp_ve]; ext l
    simp only [ve, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast h.tab_coroot i j l

lemma PC_root (i : Fin 32) : (PC h).root i = ve (R i) := rfl
lemma PC_pairing (i j : Fin 32) : (PC h).pairing i j = pz (R i) (C j) := pp_ve _ _

instance : (PC h).IsCrystallographic := ⟨fun i j => ⟨pz (R i) (C j), by rw [PC_pairing h]; simp⟩⟩

instance : (PC h).IsReduced := by
  constructor
  intro i j hd
  by_contra! h1
  apply hd
  have hij : i ≠ j := fun h2 => h1.1 (by rw [h2])
  obtain ⟨a, b, hab⟩ := h.tab_indep i j hij (by
    by_contra! h2
    apply h1.2
    ext l; simp [PC_root h, ve, h2 l])
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have ha := congrFun hst a
  have hb := congrFun hst b
  simp only [PC_root h, ve, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha hb
  have hab' : (R i a * R j b - R i b * R j a : ℝ) ≠ 0 := by exact_mod_cast hab
  constructor
  · refine (mul_eq_zero.1 (?_ : s * (R i a * R j b - R i b * R j a : ℝ) = 0)).resolve_right hab'
    linear_combination (R j b : ℝ) * ha - (R j a : ℝ) * hb
  · refine (mul_eq_zero.1 (?_ : t * (R i a * R j b - R i b * R j a : ℝ) = 0)).resolve_right hab'
    linear_combination (R i a : ℝ) * hb - (R i b : ℝ) * ha

include h in
lemma ve_expand (x : V) : x = x 0 • ve (R 0) + x 1 • ve (R 1) + x 2 • ve (R 2) + x 3 • ve (R 3) := by
  ext l; fin_cases l <;> simp [ve, h.R0, h.R1, h.R2, h.R3]

instance : (PC h).IsIrreducible := by
  refine IsIrreducible.mk' (PC h) fun q hq h0 => ?_
  have key : ∀ x ∈ q, ∀ i, pp x (ve (C i)) ≠ 0 → ve (R i) ∈ q := by
    intro x hx i hi
    have h1 := hq i
    rw [Module.End.mem_invtSubmodule] at h1
    have h2 : (PC h).reflection i x ∈ q := h1 hx
    have h3 : (PC h).reflection i x = x - pp x (ve (C i)) • ve (R i) :=
      RootPairing.reflection_apply (PC h) i x
    rw [h3] at h2
    have h4 := q.sub_mem hx h2
    rw [sub_sub_cancel] at h4
    exact (q.smul_mem_iff hi).1 h4
  have key2 : ∀ i j, pz (R j) (C i) ≠ 0 → ve (R j) ∈ q → ve (R i) ∈ q := by
    intro i j hz hj
    refine key _ hj i ?_
    rw [pp_ve]; exact_mod_cast hz
  have a01 := key2 0 1 (by simp [pz, h.R1, h.C0])
  have a10 := key2 1 0 (by simp [pz, h.R0, h.C1])
  have a12 := key2 1 2 (by simp [pz, h.R2, h.C1])
  have a21 := key2 2 1 (by simp [pz, h.R1, h.C2])
  have a23 := key2 2 3 (by simp [pz, h.R3, h.C2])
  have a32 := key2 3 2 (by simp [pz, h.R2, h.C3])
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff q).1 h0
  have hall : ve (R 0) ∈ q ∧ ve (R 1) ∈ q ∧ ve (R 2) ∈ q ∧ ve (R 3) ∈ q := by
    by_cases h0 : pp x (ve (C 0)) = 0
    · by_cases h1 : pp x (ve (C 1)) = 0
      · by_cases h2 : pp x (ve (C 2)) = 0
        · by_cases h3 : pp x (ve (C 3)) = 0
          · exfalso; apply hx0
            rw [pp_apply] at h0 h1 h2 h3
            simp [ve, h.C0, h.C1, h.C2, h.C3] at h0 h1 h2 h3
            ext l; fin_cases l <;> simp <;> linarith
          · have := key x hx 3 h3; tauto
        · have := key x hx 2 h2; tauto
      · have := key x hx 1 h1; tauto
    · have := key x hx 0 h0; tauto
  rw [eq_top_iff]
  intro y _
  rw [ve_expand h y]
  exact q.add_mem (q.add_mem (q.add_mem (q.smul_mem _ hall.1) (q.smul_mem _ hall.2.1))
    (q.smul_mem _ hall.2.2.1)) (q.smul_mem _ hall.2.2.2)

lemma ve_mem {x : Fin 4 → ℤ} (hs : ∀ l, 0 ≤ x l) :
    ve x ∈ AddSubmonoid.closure ((PC h).root '' ({0, 1, 2, 3} : Set (Fin 32))) := by
  have h1 : ve x = (x 0).toNat • (PC h).root 0 + (x 1).toNat • (PC h).root 1 + (x 2).toNat • (PC h).root 2
      + (x 3).toNat • (PC h).root 3 := by
    have h2 (l : Fin 4) : (((x l).toNat : ℕ) : ℝ) = x l := by
      exact_mod_cast Int.toNat_of_nonneg (hs l)
    rw [ve_expand h (ve x)]
    simp only [← Nat.cast_smul_eq_nsmul ℝ, h2]; rfl
  rw [h1]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (by simp))) _

noncomputable def bC : (PC h).Base := by
  refine Base.mk' (PC h) ({0, 1, 2, 3} : Set (Fin 32)) ?_ ?_
  · rw [show ({0, 1, 2, 3} : Set (Fin 32)) = (({0, 1, 2, 3} : Finset (Fin 32)) : Set (Fin 32)) by simp]
    rw [linearIndepOn_finset_iff]
    intro g hg
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      PC_root h] at hg
    have e (l : Fin 4) := congrFun hg l
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    simp [ve, h.R0, h.R1, h.R2, h.R3] at e0 e1 e2 e3
    simp [e0, e1, e2, e3]
  · intro i
    rcases h.tab_sign i with hs | hs
    · left; exact ve_mem h hs
    · right
      have : -(PC h).root i = ve (fun l => - R i l) := by ext l; simp [PC_root h, ve]
      rw [this]; exact ve_mem h hs

lemma bC_support : (bC h).support = {0, 1, 2, 3} := by
  ext i; simp [bC, Base.mk']

def ff (R : Fin 32 → Fin 4 → ℤ) (i : Fin 32) (j : Fin 32) : ℤ :=
  if j = 0 then R i 0 else if j = 1 then R i 1 else if j = 2 then R i 2 else R i 3

lemma root_sum (i : Fin 32) : (PC h).root i = ∑ j ∈ (bC h).support, ff R i j • (PC h).root j := by
  rw [bC_support h]
  have := ve_expand h (ve (R i))
  rw [PC_root h, this]
  simp [ff, PC_root h, ← Int.cast_smul_eq_zsmul ℝ, add_assoc]
  rfl

lemma heightC (i : Fin 32) : (bC h).height i = R i 0 + R i 1 + R i 2 + R i 3 := by
  rw [Base.height_eq_sum (root_sum h i), bC_support h]
  simp [ff, add_assoc]

lemma highC : IsHighest (bC h) 15 := by
  intro i
  rw [heightC h, heightC h]
  exact h.tab_high i

lemma coxC : coxeter (bC h) 15 = 8 := by
  rw [coxeter, heightC h, h.tab_cox]; rfl

lemma countC (m : ℤ) (hm : 0 < m) : count (bC h) 2 m = cnt R m := by
  have h2 : (2 : Fin 32) ∈ (bC h).support := by rw [bC_support h]; simp
  have hco (i : Fin 32) : co (bC h) ⟨2, h2⟩ ((PC h).root i) = R i 2 := by
    have := co_sum (bC h) (fun j => (ff R i j : ℝ)) ⟨2, h2⟩
    simp only [Int.cast_smul_eq_zsmul] at this
    rw [root_sum h i, this]; simp [ff]
  unfold count cnt
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h3, h4, h5⟩
    rw [above_iff (bC h) ⟨2, h2⟩ h3, hco] at h4
    exact ⟨by rw [← heightC h, h5], by exact_mod_cast h4⟩
  · rintro ⟨h3, h4⟩
    rw [← heightC h] at h3
    have h5 : (bC h).IsPos i := by rw [Base.isPos_iff, h3]; exact hm
    refine ⟨h5, ?_, h3⟩
    rw [above_iff (bC h) ⟨2, h2⟩ h5, hco]; exact_mod_cast h4

include h

lemma not_source : ¬ SourceClaim := by
  intro hc
  have h2 : (2 : Fin 32) ∈ (bC h).support := by rw [bC_support h]; simp
  have := hc (Fin 32) V V (PC h) (bC h) 15 (highC h) 2 h2 3 (by norm_num)
    (by rw [coxC h]; norm_num)
  rw [coxC h, countC h _ (by norm_num), countC h _ (by norm_num), h.tab_c3] at this
  norm_num [h.tab_c4] at this

lemma not_shifted : ¬ ShiftedClaim := by
  intro hc
  have h2 : (2 : Fin 32) ∈ (bC h).support := by rw [bC_support h]; simp
  have := hc (Fin 32) V V (PC h) (bC h) 15 (highC h) 2 h2 2 (by norm_num)
    (by rw [coxC h]; norm_num)
  rw [coxC h, countC h _ (by norm_num), countC h _ (by norm_num), h.tab_c2] at this
  norm_num [h.tab_c6] at this

end model

def R (i : Fin 32) (l : Fin 4) : ℤ := ((16184171927794502911883449393400063512409584162768107204607303356584231919570710858827380883500798271420094664067365 / 8 ^ (4 * i.1 + l.1) % 8 : ℕ) : ℤ) - 4

def C (i : Fin 32) (l : Fin 4) : ℤ := ((22505793689444109051443646208886973629176172229982035722507758408588255587965913492294252583927849717199386568505630 / 8 ^ (4 * i.1 + l.1) % 8 : ℕ) : ℤ) - 4

def T (i j : Fin 32) : Fin 32 :=
  ⟨88174406012838207724719856559114700030727594695956840112782500189703635247578072484139844500964936844850188222898544033727976856128410445818213017003057817121603283886262813425510591178176578033135656811996836038631189378932761428624262752137478437547986348606543220448436122191727890149080885409931846859928239381525492164727065966198726489160254179324999873318167948627830136215005663802359516144913789337950582803953536443540509722126882870025123305775775427841276578586628747923880454329589649523364632124879691911099480421629873107062650535569231269273921320047705009463416709511360879181474599628808169004472424184138605657594251446072242312521612793634165652068368611994791666354770185711527990517316376257121190842749913122212296692813668650514813404508835509356254241362081706035176804186955377018021533583538169553716771675423758582665545914764633203955908569973859075377436152062875317068761910940879413889431229575258936276273300814760416440077296819965839341256342891071606811496343684535058994468569033222767751132079861937790497849035334204956047399528781200614819597555966866079432234696625585609795303722055359336950250465790575597251046737112108954580852475993677913365729787630653671980408505839357354764633562379382573927549327950925641791949696284734981500523128993812299815347862001966154303020671623580865077887652062204764745983585113625214926327351851375634194237079498627666432179778160994097152594445590876928022350959230040010375063973434551259926543835223354243210395857164294693821862619828580975648119003908240 / 32 ^ (32 * i.1 + j.1) % 32, Nat.mod_lt _ (by decide)⟩

lemma R0 : R 0 = ![1, 0, 0, 0] := by decide +kernel
lemma R1 : R 1 = ![0, 1, 0, 0] := by decide +kernel
lemma R2 : R 2 = ![0, 0, 1, 0] := by decide +kernel
lemma R3 : R 3 = ![0, 0, 0, 1] := by decide +kernel
lemma C0 : C 0 = ![2, -1, 0, 0] := by decide +kernel
lemma C1 : C 1 = ![-1, 2, -1, 0] := by decide +kernel
lemma C2 : C 2 = ![0, -1, 2, -2] := by decide +kernel
lemma C3 : C 3 = ![0, 0, -1, 2] := by decide +kernel

lemma tab_two : ∀ i, pz (R i) (C i) = 2 := by decide +kernel
lemma tab_inv : ∀ i j, T i (T i j) = j := by decide +kernel
lemma tab_root : ∀ i j l, R j l - pz (R j) (C i) * R i l = R (T i j) l := by decide +kernel
lemma tab_coroot : ∀ i j l, C j l - pz (R i) (C j) * C i l = C (T i j) l := by decide +kernel
lemma tab_Rinj : ∀ i j, (∀ l, R i l = R j l) → i = j := by decide +kernel
lemma tab_Cinj : ∀ i j, (∀ l, C i l = C j l) → i = j := by decide +kernel
lemma tab_indep : ∀ i j, i ≠ j → (∃ l, R i l ≠ - R j l) →
    ∃ a b, R i a * R j b - R i b * R j a ≠ 0 := by decide +kernel
lemma tab_sign : ∀ i, (∀ l, 0 ≤ R i l) ∨ (∀ l, 0 ≤ - R i l) := by decide +kernel

lemma tab_high : ∀ i, R i 0 + R i 1 + R i 2 + R i 3 ≤ R 15 0 + R 15 1 + R 15 2 + R 15 3 := by decide +kernel
lemma tab_cox : R 15 0 + R 15 1 + R 15 2 + R 15 3 = 7 := by decide +kernel
lemma tab_c2 : cnt R 2 = 2 := by decide +kernel
lemma tab_c3 : cnt R 3 = 3 := by decide +kernel
lemma tab_c4 : cnt R 4 = 2 := by decide +kernel
lemma tab_c6 : cnt R 6 = 1 := by decide +kernel
theorem tab : Tab R C T := ⟨R0, R1, R2, R3, C0, C1, C2, C3, tab_two, tab_inv, tab_root, tab_coroot, tab_Rinj, tab_Cinj, tab_indep, tab_sign, tab_high, tab_cox, tab_c2, tab_c3, tab_c4, tab_c6⟩

end OMA.P_mo_472517_c2

theorem OMA.solution : type_of% @OMA.S_mo_472517_c2.main :=
  ⟨OMA.P_mo_472517_c2.not_source OMA.P_mo_472517_c2.tab,
    OMA.P_mo_472517_c2.not_shifted OMA.P_mo_472517_c2.tab, OMA.P_mo_472517_c2.coeffOneClaim⟩
