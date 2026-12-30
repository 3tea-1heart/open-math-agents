import OMAStatements.S_mo_306675
import Mathlib

/-!
Proof of `mo-306675` (Casselman, Proposition 1.2.7, as encoded).

Write `w ↦ a_w` for the permutation of root indices with `root' i ∘ w = root' (a_w i)`, and
`Inv(w) = {i | i > 0, a_w i < 0}`.

* Every element of the Weyl group is a word in simple coreflections (each coreflection is
  conjugate to a simple one, by `Base.induction_reflect`).
* For a simple `s`, `|Inv(s w)| = |Inv(w)| ± 1` (a simple reflection permutes the positive roots
  other than `α_s`). Hence `|Inv(w)| ≤` the length of every word for `w`, and the exchange
  argument shows that a word longer than `|Inv(w)|` can be shortened by two letters, so
  `ℓ(w) = |Inv(w)|`.
* On a chamber `C_Θ` a positive (negative) root is `≥ 0` (`≤ 0`), and it vanishes there only if it
  vanishes on all of `𝔞_Θ`. Hence the hyperplanes separating `C_Θ` and `w C_Ω` are exactly the
  `𝔞_Θ ∩ ker α_i` with `i ∈ Inv(w)` and `α_i` not vanishing on `𝔞_Θ`.
* Two roots with the same hyperplane in `𝔞_Θ` are proportional there. So the separating set for
  `w₂ w₁` lies in the symmetric difference of the set for `w₂` and the image under `w₂` of the set
  for `w₁`; the height hypothesis forces these two sets to be disjoint, which forces
  `Inv(w₁) ∩ Inv(w₂⁻¹) = ∅`. Then `Inv(w₂) ∪ a_{w₂}⁻¹ Inv(w₁) ⊆ Inv(w₂ w₁)` is a disjoint union,
  so `ℓ(w₂ w₁) ≥ ℓ(w₂) + ℓ(w₁)`; the other inequality holds by concatenating words.
-/

namespace OMA.mo306675_proof

open OMA.S_mo_306675

/-- An elementary counting fact. -/
theorem count_aux {α : Type*} {X A B : Set α} (hA : A.Finite) (hB : B.Finite)
    (hX : X ⊆ (A \ B) ∪ (B \ A)) {H : α} (hHA : H ∈ A) (hHB : H ∈ B) :
    X.ncard + 2 ≤ A.ncard + B.ncard := by
  have hAB : (A \ B).Finite := hA.subset Set.sdiff_subset
  have hBA : (B \ A).Finite := hB.subset Set.sdiff_subset
  have h1 : X.ncard ≤ (A \ B).ncard + (B \ A).ncard :=
    (Set.ncard_le_ncard hX (hAB.union hBA)).trans (Set.ncard_union_le _ _)
  have h2 : (A \ B).ncard ≤ (A \ {H}).ncard :=
    Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.mpr hHB))
      (hA.subset Set.sdiff_subset)
  have h3 : (B \ A).ncard ≤ (B \ {H}).ncard :=
    Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.mpr hHA))
      (hB.subset Set.sdiff_subset)
  have h4 := Set.ncard_sdiff_singleton_add_one hHA hA
  have h5 := Set.ncard_sdiff_singleton_add_one hHB hB
  omega

section general

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

/-- Two functionals with nested kernels on a submodule are proportional there. -/
theorem fibre {V : Submodule ℝ N} {f g : Module.Dual ℝ N} (hfg : ∀ v ∈ V, f v = 0 → g v = 0)
    {x0 : N} (hx0 : x0 ∈ V) {v : N} (hv : v ∈ V) : g v * f x0 = f v * g x0 := by
  have hu : f x0 • v - f v • x0 ∈ V := V.sub_mem (V.smul_mem _ hv) (V.smul_mem _ hx0)
  have hfu : f (f x0 • v - f v • x0) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul]
    ring
  have hgu := hfg _ hu hfu
  simp only [map_sub, map_smul, smul_eq_mul] at hgu
  linear_combination hgu

variable (P : RootPairing ι ℝ M N)

/-! ### Words and the induced permutation of root indices -/

/-- The product of the coreflections along a word. -/
def prodW (L : List ι) : N ≃ₗ[ℝ] N := (L.map P.coreflection).prod

/-- The permutation of root indices induced by a word: `root' i ∘ prodW L = root' (actP L i)`. -/
def actP : List ι → Equiv.Perm ι
  | [] => Equiv.refl ι
  | a :: L => (P.reflectionPerm a).trans (actP L)

theorem prodW_nil : prodW P [] = 1 := by
  simp [prodW]

theorem prodW_cons (a : ι) (L : List ι) : prodW P (a :: L) = P.coreflection a * prodW P L := by
  simp [prodW]

theorem prodW_append (L₁ L₂ : List ι) : prodW P (L₁ ++ L₂) = prodW P L₁ * prodW P L₂ := by
  simp [prodW, List.prod_append]

theorem prodW_single (a : ι) : prodW P [a] = P.coreflection a := by
  simp [prodW]

theorem act_nil (i : ι) : actP P [] i = i := rfl

theorem act_cons (a : ι) (L : List ι) (i : ι) :
    actP P (a :: L) i = actP P L (P.reflectionPerm a i) := rfl

theorem act_append (L₁ L₂ : List ι) (i : ι) :
    actP P (L₁ ++ L₂) i = actP P L₂ (actP P L₁ i) := by
  induction L₁ generalizing i with
  | nil => rfl
  | cons a L ih => exact ih (P.reflectionPerm a i)

theorem act_cons_cons (s : ι) (L : List ι) : actP P (s :: s :: L) = actP P L := by
  ext i
  show actP P L (P.reflectionPerm s (P.reflectionPerm s i)) = actP P L i
  rw [P.reflectionPerm_self]

theorem coreflection_mul_self (i : ι) : P.coreflection i * P.coreflection i = 1 :=
  (sq _).symm.trans (P.coreflection_sq i)

theorem prodW_inv (L : List ι) : (prodW P L)⁻¹ = prodW P L.reverse := by
  induction L with
  | nil => simp [prodW]
  | cons a L ih =>
    rw [List.reverse_cons, prodW_append, prodW_single, prodW_cons P a L, mul_inv_rev, ih,
      RootPairing.coreflection_inv]

theorem root'_coreflection (i j : ι) (x : N) :
    P.root' j (P.coreflection i x) = P.root' (P.reflectionPerm i j) x := by
  show P.toLinearMap (P.root j) (P.coreflection i x) =
    P.toLinearMap (P.root (P.reflectionPerm i j)) x
  rw [← P.reflectionPerm_root i j, RootPairing.coreflection_apply]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  first
  | ring
  | (simp only [RootPairing.root']; ring)

theorem root'_reflectionPerm_self (k : ι) (x : N) :
    P.root' (P.reflectionPerm k k) x = - P.root' k x := by
  show P.toLinearMap (P.root (P.reflectionPerm k k)) x = -(P.toLinearMap (P.root k) x)
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, map_neg,
    LinearMap.neg_apply]

theorem root'_inj {i j : ι} (h : ∀ x, P.root' i x = P.root' j x) : i = j := by
  apply P.root.injective
  apply P.toPerfPair.injective
  ext x
  first
  | exact h x
  | simpa using h x

theorem coreflection_reflectionPerm (i j : ι) :
    P.coreflection (P.reflectionPerm j i) =
      P.coreflection j * P.coreflection i * P.coreflection j := by
  first
  | exact P.flip.reflection_reflectionPerm
  | (ext x
     rw [RootPairing.coreflection_apply, ← root'_coreflection, RootPairing.coroot_reflectionPerm]
     simp only [LinearEquiv.mul_apply]
     rw [P.coreflection_apply i (P.coreflection j x), map_sub, map_smul,
       RootPairing.coreflection_same])
  | (ext x
     simp [RootPairing.coreflection_apply, RootPairing.reflection_apply]
     module)

theorem coreflection_reflectionPerm_self (i : ι) :
    P.coreflection (P.reflectionPerm i i) = P.coreflection i := by
  rw [coreflection_reflectionPerm, coreflection_mul_self, one_mul]

theorem act_spec (L : List ι) :
    ∀ (i : ι) (x : N), P.root' i (prodW P L x) = P.root' (actP P L i) x := by
  induction L with
  | nil =>
    intro i x
    first
    | rfl
    | simp [prodW, actP]
  | cons a L ih =>
    intro i x
    rw [prodW_cons, LinearEquiv.mul_apply, root'_coreflection]
    exact ih (P.reflectionPerm a i) x

theorem act_eq_of_prodW_eq {L L' : List ι} (h : prodW P L = prodW P L') :
    actP P L = actP P L' := by
  ext i
  apply root'_inj P
  intro x
  rw [← act_spec, ← act_spec, h]

theorem act_neg (L : List ι) (k : ι) :
    actP P L (P.reflectionPerm k k) = P.reflectionPerm (actP P L k) (actP P L k) := by
  apply root'_inj P
  intro x
  rw [← act_spec P L (P.reflectionPerm k k) x, root'_reflectionPerm_self P k (prodW P L x),
    act_spec P L k x, root'_reflectionPerm_self P (actP P L k) x]

/-! ### The subspaces `𝔞_Θ` -/

/-- `α_i` vanishes on `𝔞_Θ`. -/
def VAN (i : ι) (Θ : Set ι) : Prop := ∀ y ∈ aSub P Θ, P.root' i y = 0

theorem mem_aSub {Θ : Set ι} {x : N} : x ∈ aSub P Θ ↔ ∀ i ∈ Θ, P.root' i x = 0 := by
  simp [aSub, Submodule.mem_iInf, LinearMap.mem_ker]

theorem mem_assoc {Θ Ω : Set ι} {w : N ≃ₗ[ℝ] N} : w ∈ assoc P Θ Ω ↔ w ∈ weyl P ∧
    (fun i => P.root' i ∘ₗ (w.symm : N →ₗ[ℝ] N)) '' Ω = (fun i => P.root' i) '' Θ := Iff.rfl

theorem van_of_mem_span {Θ : Set ι} {k : ι} (h : P.root k ∈ Submodule.span ℝ (P.root '' Θ)) :
    VAN P k Θ := by
  intro y hy
  have hle : Submodule.span ℝ (P.root '' Θ) ≤ LinearMap.ker (P.toLinearMap.flip y) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
    exact (mem_aSub P).mp hy s hs
  have := hle h
  first
  | exact LinearMap.mem_ker.mp this
  | simpa [LinearMap.mem_ker, LinearMap.flip_apply] using this

theorem assoc_index {Θ Ω : Set ι} {w : N ≃ₗ[ℝ] N} (hw : w ∈ assoc P Θ Ω) {L : List ι}
    (hL : prodW P L = w) :
    (∀ s ∈ Θ, actP P L s ∈ Ω) ∧ (∀ t ∈ Ω, ∃ s ∈ Θ, actP P L s = t) := by
  have himg := ((mem_assoc P).mp hw).2
  constructor
  · intro s hs
    have hmem : P.root' s ∈ (fun i => P.root' i) '' Θ := ⟨s, hs, rfl⟩
    rw [← himg] at hmem
    obtain ⟨t, ht, hts⟩ := hmem
    have htt : t = actP P L s := by
      apply root'_inj P
      intro y
      have h1 := LinearMap.congr_fun hts (w y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
      rw [h1, ← hL, act_spec]
    rw [← htt]
    exact ht
  · intro t ht
    have hmem : (fun i => P.root' i ∘ₗ (w.symm : N →ₗ[ℝ] N)) t ∈ (fun i => P.root' i) '' Θ := by
      rw [← himg]
      exact ⟨t, ht, rfl⟩
    obtain ⟨s, hs, hst⟩ := hmem
    refine ⟨s, hs, ?_⟩
    apply root'_inj P
    intro y
    have h1 := LinearMap.congr_fun hst (w y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
    rw [← act_spec, hL]
    exact h1

theorem mapsub {Θ Ω : Set ι} {w : N ≃ₗ[ℝ] N} (hw : w ∈ assoc P Θ Ω) {L : List ι}
    (hL : prodW P L = w) (x : N) : x ∈ aSub P Ω ↔ w x ∈ aSub P Θ := by
  obtain ⟨h1, h2⟩ := assoc_index P hw hL
  rw [mem_aSub, mem_aSub]
  constructor
  · intro hx s hs
    rw [← hL, act_spec]
    exact hx _ (h1 s hs)
  · intro hx t ht
    obtain ⟨s, hs, rfl⟩ := h2 t ht
    rw [← act_spec, hL]
    exact hx s hs

theorem van_transport {Θ Ω : Set ι} {w : N ≃ₗ[ℝ] N} {L : List ι} (hL : prodW P L = w)
    (hmap : ∀ x, x ∈ aSub P Ω ↔ w x ∈ aSub P Θ) (i : ι) :
    VAN P i Θ ↔ VAN P (actP P L i) Ω := by
  constructor
  · intro h x hx
    rw [← act_spec, hL]
    exact h _ ((hmap x).mp hx)
  · intro h y hy
    have hx : w.symm y ∈ aSub P Ω := (hmap _).mpr (by rwa [LinearEquiv.apply_symm_apply])
    have h1 := h _ hx
    rw [← act_spec, hL, LinearEquiv.apply_symm_apply] at h1
    exact h1

variable [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-! ### Positivity -/

theorem pos_neg_iff (k : ι) : b.IsPos (P.reflectionPerm k k) ↔ ¬ b.IsPos k := by
  have h := RootPairing.Base.IsPos.neg_iff_not b k
  first
  | exact h
  | simpa using h

theorem pos_simple {s : ι} (hs : s ∈ b.support) : b.IsPos s :=
  RootPairing.Base.isPos_of_mem_support hs

theorem pos_refl {i s : ι} (hi : b.IsPos i) (hs : s ∈ b.support) (hne : i ≠ s) :
    b.IsPos (P.reflectionPerm s i) :=
  hi.reflectionPerm hs hne

/-! ### Generation by simple coreflections -/

theorem coreflection_word (i : ι) :
    ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧ prodW P L = P.coreflection i := by
  refine RootPairing.Base.induction_reflect (b := b)
    (p := fun i => ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧ prodW P L = P.coreflection i)
    i ?_ ?_ ?_
  · rintro k ⟨L, hL, h⟩
    exact ⟨L, hL, by rw [coreflection_reflectionPerm_self, h]⟩
  · intro k hk
    exact ⟨[k], fun j hj => by rw [List.mem_singleton.mp hj]; exact hk, prodW_single P k⟩
  · rintro k t ⟨L, hL, h⟩ ht
    refine ⟨t :: (L ++ [t]), ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ht
      rcases List.mem_append.mp hj with hj | hj
      · exact hL j hj
      · rw [List.mem_singleton.mp hj]
        exact ht
    · rw [prodW_cons, prodW_append, prodW_single, h, coreflection_reflectionPerm, mul_assoc]

theorem gen {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) :
    ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧ prodW P L = w := by
  let H : Subgroup (N ≃ₗ[ℝ] N) :=
    { carrier := {w | ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧ prodW P L = w}
      mul_mem' := by
        rintro _ _ ⟨L₁, h₁, rfl⟩ ⟨L₂, h₂, rfl⟩
        exact ⟨L₁ ++ L₂, fun j hj => (List.mem_append.mp hj).elim (h₁ j) (h₂ j),
          prodW_append P L₁ L₂⟩
      one_mem' := ⟨[], fun j hj => by simp at hj, prodW_nil P⟩
      inv_mem' := by
        rintro _ ⟨L, hL, rfl⟩
        exact ⟨L.reverse, fun j hj => hL j (List.mem_reverse.mp hj), (prodW_inv P L).symm⟩ }
  have hle : weyl P ≤ H := by
    rw [weyl, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact coreflection_word P b i
  exact hle hw

/-! ### Inversion sets and length -/

/-- The inversion set of a permutation of root indices. -/
def invSet (σ : Equiv.Perm ι) : Set ι := {i | b.IsPos i ∧ ¬ b.IsPos (σ i)}

theorem mem_invSet {σ : Equiv.Perm ι} {i : ι} :
    i ∈ invSet P b σ ↔ b.IsPos i ∧ ¬ b.IsPos (σ i) := Iff.rfl

/-- The number of inversions of a word. -/
noncomputable def nInv (L : List ι) : ℕ := (invSet P b (actP P L)).ncard

theorem nInv_cons_pos {s : ι} (hs : s ∈ b.support) (L : List ι) (h : b.IsPos (actP P L s)) :
    nInv P b (s :: L) = nInv P b L + 1 := by
  have key : invSet P b (actP P (s :: L)) =
      insert s (P.reflectionPerm s '' invSet P b (actP P L)) := by
    ext i
    rw [mem_invSet, Set.mem_insert_iff, Set.mem_image, act_cons]
    constructor
    · rintro ⟨hpi, hni⟩
      by_cases his : i = s
      · exact Or.inl his
      · exact Or.inr ⟨P.reflectionPerm s i, (mem_invSet P b).mpr ⟨pos_refl P b hpi hs his, hni⟩,
          P.reflectionPerm_self s i⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · refine ⟨pos_simple P b hs, ?_⟩
        rw [act_neg, pos_neg_iff]
        exact not_not.mpr h
      · obtain ⟨hpj, hnj⟩ := (mem_invSet P b).mp hj
        have hjs : j ≠ s := by
          rintro rfl
          exact hnj h
        refine ⟨pos_refl P b hpj hs hjs, ?_⟩
        rw [P.reflectionPerm_self]
        exact hnj
  have hnot : s ∉ P.reflectionPerm s '' invSet P b (actP P L) := by
    rintro ⟨j, hj, hjs⟩
    have hpj := ((mem_invSet P b).mp hj).1
    have hj' : j = P.reflectionPerm s s := by
      have h1 := congrArg (P.reflectionPerm s) hjs
      rwa [P.reflectionPerm_self] at h1
    rw [hj', pos_neg_iff] at hpj
    exact hpj (pos_simple P b hs)
  unfold nInv
  rw [key, Set.ncard_insert_of_notMem hnot,
    Set.ncard_image_of_injective _ (P.reflectionPerm s).injective]

theorem nInv_cons_neg {s : ι} (hs : s ∈ b.support) (L : List ι) (h : ¬ b.IsPos (actP P L s)) :
    nInv P b (s :: L) + 1 = nInv P b L := by
  have h' : b.IsPos (actP P (s :: L) s) := by
    rw [act_cons, act_neg, pos_neg_iff]
    exact h
  have h2 := nInv_cons_pos P b hs (s :: L) h'
  unfold nInv at h2 ⊢
  rw [act_cons_cons] at h2
  omega

theorem nInv_le (L : List ι) (hL : ∀ i ∈ L, i ∈ b.support) : nInv P b L ≤ L.length := by
  induction L with
  | nil =>
    have h0 : invSet P b (actP P []) = ∅ := by
      ext i
      rw [mem_invSet, act_nil]
      simp
    simp [nInv, h0]
  | cons s L ih =>
    have hs : s ∈ b.support := hL s (by simp)
    have hL' : ∀ i ∈ L, i ∈ b.support := fun i hi => hL i (by simp [hi])
    have h1 := ih hL'
    by_cases h : b.IsPos (actP P L s)
    · rw [nInv_cons_pos P b hs L h, List.length_cons]
      omega
    · have h2 := nInv_cons_neg P b hs L h
      rw [List.length_cons]
      omega

theorem exchange (L : List ι) (hL : ∀ i ∈ L, i ∈ b.support) (hn : nInv P b L = L.length) :
    ∀ i, b.IsPos i → ¬ b.IsPos (actP P L i) →
      ∃ L' : List ι, (∀ j ∈ L', j ∈ b.support) ∧ L'.length + 1 = L.length ∧
        prodW P L' = P.coreflection i * prodW P L := by
  induction L with
  | nil =>
    intro i hi hni
    rw [act_nil] at hni
    exact absurd hi hni
  | cons t L ih =>
    intro i hi hni
    have ht : t ∈ b.support := hL t (by simp)
    have hL' : ∀ j ∈ L, j ∈ b.support := fun j hj => hL j (by simp [hj])
    have hle := nInv_le P b L hL'
    have hpos : b.IsPos (actP P L t) := by
      by_contra hc
      have h1 := nInv_cons_neg P b ht L hc
      simp only [List.length_cons] at hn
      omega
    have hn' : nInv P b L = L.length := by
      have h1 := nInv_cons_pos P b ht L hpos
      simp only [List.length_cons] at hn
      omega
    by_cases hit : i = t
    · subst hit
      refine ⟨L, hL', by simp, ?_⟩
      rw [prodW_cons, ← mul_assoc, coreflection_mul_self, one_mul]
    · have hi' : b.IsPos (P.reflectionPerm t i) := pos_refl P b hi ht hit
      have hni' : ¬ b.IsPos (actP P L (P.reflectionPerm t i)) := by
        rw [act_cons] at hni
        exact hni
      obtain ⟨L'', hL'', hlen, hprod⟩ := ih hL' hn' _ hi' hni'
      refine ⟨t :: L'', ?_, ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ht
        · exact hL'' j hj
      · simp only [List.length_cons]
        omega
      · rw [prodW_cons P t L'', hprod, coreflection_reflectionPerm, prodW_cons P t L]
        simp only [mul_assoc]
        rw [← mul_assoc (P.coreflection t) (P.coreflection t), coreflection_mul_self, one_mul]

theorem deletion (L : List ι) (hL : ∀ i ∈ L, i ∈ b.support) (hn : nInv P b L < L.length) :
    ∃ L' : List ι, (∀ j ∈ L', j ∈ b.support) ∧ L'.length + 2 = L.length ∧
      prodW P L' = prodW P L := by
  induction L with
  | nil => simp at hn
  | cons s L ih =>
    have hs : s ∈ b.support := hL s (by simp)
    have hL' : ∀ j ∈ L, j ∈ b.support := fun j hj => hL j (by simp [hj])
    have hle := nInv_le P b L hL'
    rcases hle.lt_or_eq with hlt | heq
    · obtain ⟨L'', h1, h2, h3⟩ := ih hL' hlt
      refine ⟨s :: L'', ?_, ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hs
        · exact h1 j hj
      · simp only [List.length_cons]
        omega
      · rw [prodW_cons P s L'', prodW_cons P s L, h3]
    · have hneg : ¬ b.IsPos (actP P L s) := by
        intro hp
        have h1 := nInv_cons_pos P b hs L hp
        simp only [List.length_cons] at hn
        omega
      obtain ⟨L', h1, h2, h3⟩ := exchange P b L hL' heq s (pos_simple P b hs) hneg
      refine ⟨L', h1, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · rw [h3, prodW_cons]

theorem reduced_word (k : ℕ) : ∀ L : List ι, (∀ i ∈ L, i ∈ b.support) → L.length ≤ k →
    ∃ L' : List ι, (∀ j ∈ L', j ∈ b.support) ∧ prodW P L' = prodW P L ∧
      nInv P b L' = L'.length := by
  induction k with
  | zero =>
    intro L hL hk
    cases L with
    | nil =>
      refine ⟨[], hL, rfl, ?_⟩
      have h1 := nInv_le P b [] hL
      simp only [List.length_nil] at h1 ⊢
      omega
    | cons a L => simp at hk
  | succ k ih =>
    intro L hL hk
    rcases (nInv_le P b L hL).lt_or_eq with hlt | heq
    · obtain ⟨L', h1, h2, h3⟩ := deletion P b L hL hlt
      obtain ⟨L'', g1, g2, g3⟩ := ih L' h1 (by omega)
      exact ⟨L'', g1, g2.trans h3, g3⟩
    · exact ⟨L, hL, rfl, heq⟩

theorem exists_reduced (w : N ≃ₗ[ℝ] N) (hw : w ∈ weyl P) :
    ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧ prodW P L = w ∧ nInv P b L = L.length := by
  obtain ⟨L0, h0, rfl⟩ := gen P b hw
  exact reduced_word P b L0.length L0 h0 le_rfl

theorem length_eq (L : List ι) (hL : ∀ j ∈ L, j ∈ b.support) (hn : nInv P b L = L.length) :
    length P b (prodW P L) = L.length := by
  unfold OMA.S_mo_306675.length
  apply le_antisymm
  · exact Nat.sInf_le ⟨L, hL, rfl, rfl⟩
  · refine le_csInf ⟨L.length, L, hL, rfl, rfl⟩ ?_
    rintro m ⟨L', hL', rfl, hprod⟩
    have h1 := nInv_le P b L' hL'
    have h2 : nInv P b L' = nInv P b L := by
      unfold nInv
      rw [act_eq_of_prodW_eq P (L := L') (L' := L) hprod]
    omega

theorem nInv_append_ge (L₁ L₂ : List ι)
    (hD : ∀ j, b.IsPos j → ¬ b.IsPos (actP P L₁ j) → b.IsPos ((actP P L₂).symm j)) :
    nInv P b L₂ + nInv P b L₁ ≤ nInv P b (L₂ ++ L₁) := by
  unfold nInv
  have hsub : invSet P b (actP P L₂) ∪ (actP P L₂).symm '' invSet P b (actP P L₁) ⊆
      invSet P b (actP P (L₂ ++ L₁)) := by
    intro i hi
    rw [mem_invSet, act_append]
    rcases hi with hi | ⟨j, hj, rfl⟩
    · obtain ⟨hpi, hni⟩ := (mem_invSet P b).mp hi
      refine ⟨hpi, ?_⟩
      have hk : b.IsPos (P.reflectionPerm (actP P L₂ i) (actP P L₂ i)) :=
        (pos_neg_iff P b _).mpr hni
      intro hc
      have h1 : ¬ b.IsPos (actP P L₁ (P.reflectionPerm (actP P L₂ i) (actP P L₂ i))) := by
        rw [act_neg, pos_neg_iff]
        exact not_not.mpr hc
      have h2 := hD _ hk h1
      have heq : (actP P L₂).symm (P.reflectionPerm (actP P L₂ i) (actP P L₂ i)) =
          P.reflectionPerm i i := by
        rw [← act_neg, Equiv.symm_apply_apply]
      rw [heq, pos_neg_iff] at h2
      exact h2 hpi
    · obtain ⟨hpj, hnj⟩ := (mem_invSet P b).mp hj
      refine ⟨hD j hpj hnj, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact hnj
  have hdisj : Disjoint (invSet P b (actP P L₂)) ((actP P L₂).symm '' invSet P b (actP P L₁)) := by
    rw [Set.disjoint_left]
    rintro i hi ⟨j, hj, rfl⟩
    have hni := ((mem_invSet P b).mp hi).2
    rw [Equiv.apply_symm_apply] at hni
    exact hni ((mem_invSet P b).mp hj).1
  have h1 := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ (actP P L₂).symm.injective] at h1
  omega

/-! ### Signs of roots on chambers -/

/-- The coefficients of a root in the base. -/
noncomputable def coef (k : ι) : ι → ℤ := (b.exists_root_eq_sum_int k).choose

theorem coef_spec (k : ι) : P.root k = ∑ s ∈ b.support, coef P b k s • P.root s :=
  (b.exists_root_eq_sum_int k).choose_spec.2.2

theorem coef_sign (k : ι) : 0 < coef P b k ∨ coef P b k < 0 :=
  (b.exists_root_eq_sum_int k).choose_spec.2.1

theorem height_eq (k : ι) : b.height k = ∑ s ∈ b.support, coef P b k s := rfl

theorem coef_nonneg {k : ι} (hk : b.IsPos k) (s : ι) : 0 ≤ coef P b k s := by
  rcases coef_sign P b k with h | h
  · exact h.le s
  · exfalso
    have h1 : b.height k ≤ 0 := by
      rw [height_eq]
      exact Finset.sum_nonpos (fun s _ => h.le s)
    exact absurd hk (not_lt.mpr h1)

theorem coef_nonpos {k : ι} (hk : ¬ b.IsPos k) (s : ι) : coef P b k s ≤ 0 := by
  rcases coef_sign P b k with h | h
  · exfalso
    have h1 : 0 ≤ b.height k := by
      rw [height_eq]
      exact Finset.sum_nonneg (fun s _ => h.le s)
    exact hk (lt_of_le_of_ne h1 (Ne.symm (b.height_ne_zero k)))
  · exact h.le s

theorem root'_expand (k : ι) (x : N) :
    P.root' k x = ∑ s ∈ b.support, (coef P b k s : ℝ) * P.root' s x := by
  have h := congrArg (P.toLinearMap.flip x) (coef_spec P b k)
  rw [map_sum] at h
  simp only [map_zsmul, zsmul_eq_mul, LinearMap.flip_apply] at h
  exact h

theorem mem_chamber {Θ : Set ι} {x : N} :
    x ∈ chamber P b Θ ↔ x ∈ aSub P Θ ∧ ∀ i ∈ b.support, i ∉ Θ → 0 < P.root' i x := Iff.rfl

theorem chamber_nonneg_simple {Θ : Set ι} {x : N} (hx : x ∈ chamber P b Θ) {s : ι}
    (hs : s ∈ b.support) : 0 ≤ P.root' s x := by
  by_cases h : s ∈ Θ
  · exact le_of_eq ((mem_aSub P).mp ((mem_chamber P b).mp hx).1 s h).symm
  · exact (((mem_chamber P b).mp hx).2 s hs h).le

theorem chamber_sign_pos {Θ : Set ι} {x : N} (hx : x ∈ chamber P b Θ) {k : ι}
    (hk : b.IsPos k) : 0 ≤ P.root' k x := by
  rw [root'_expand P b k x]
  exact Finset.sum_nonneg (fun s hs => mul_nonneg (by exact_mod_cast coef_nonneg P b hk s)
    (chamber_nonneg_simple P b hx hs))

theorem chamber_sign_neg {Θ : Set ι} {x : N} (hx : x ∈ chamber P b Θ) {k : ι}
    (hk : ¬ b.IsPos k) : P.root' k x ≤ 0 := by
  rw [root'_expand P b k x]
  refine Finset.sum_nonpos (fun s hs => ?_)
  have h1 : (coef P b k s : ℝ) ≤ 0 := by exact_mod_cast coef_nonpos P b hk s
  have h2 := chamber_nonneg_simple P b hx hs
  nlinarith

theorem chamber_zero {Θ : Set ι} {x : N} (hx : x ∈ chamber P b Θ) {k : ι}
    (h0 : P.root' k x = 0) : ∀ s ∈ b.support, s ∉ Θ → coef P b k s = 0 := by
  intro s hs hsΘ
  have hrs : 0 < P.root' s x := ((mem_chamber P b).mp hx).2 s hs hsΘ
  rw [root'_expand P b k x] at h0
  by_cases hk : b.IsPos k
  · have hnn : ∀ t ∈ b.support, 0 ≤ (coef P b k t : ℝ) * P.root' t x := fun t ht =>
      mul_nonneg (by exact_mod_cast coef_nonneg P b hk t) (chamber_nonneg_simple P b hx ht)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 s hs
    rcases mul_eq_zero.mp h1 with h | h
    · exact_mod_cast h
    · exact absurd h hrs.ne'
  · have hnp : ∀ t ∈ b.support, (coef P b k t : ℝ) * P.root' t x ≤ 0 := fun t ht => by
      have h1 : (coef P b k t : ℝ) ≤ 0 := by exact_mod_cast coef_nonpos P b hk t
      have h2 := chamber_nonneg_simple P b hx ht
      nlinarith
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos hnp).mp h0 s hs
    rcases mul_eq_zero.mp h1 with h | h
    · exact_mod_cast h
    · exact absurd h hrs.ne'

theorem van_of_coef {Θ : Set ι} {k : ι} (h : ∀ s ∈ b.support, s ∉ Θ → coef P b k s = 0) :
    VAN P k Θ := by
  intro y hy
  rw [root'_expand P b k y]
  apply Finset.sum_eq_zero
  intro s hs
  by_cases hsΘ : s ∈ Θ
  · rw [(mem_aSub P).mp hy s hsΘ, mul_zero]
  · rw [h s hs hsΘ, Int.cast_zero, zero_mul]

theorem chamber_pos {Θ : Set ι} {x : N} (hx : x ∈ chamber P b Θ) {k : ι} (hk : b.IsPos k)
    (hv : ¬ VAN P k Θ) : 0 < P.root' k x := by
  rcases (chamber_sign_pos P b hx hk).lt_or_eq with h | h
  · exact h
  · exact absurd (van_of_coef P b (chamber_zero P b hx h.symm)) hv

theorem chamber_neg {Θ : Set ι} {x : N} (hx : x ∈ chamber P b Θ) {k : ι} (hk : ¬ b.IsPos k)
    (hv : ¬ VAN P k Θ) : P.root' k x < 0 := by
  rcases (chamber_sign_neg P b hx hk).lt_or_eq with h | h
  · exact h
  · exact absurd (van_of_coef P b (chamber_zero P b hx h)) hv

theorem chamber_nonempty {Θ : Set ι} (hΘ : Θ ⊆ b.support) : ∃ x, x ∈ chamber P b Θ := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : N, ∀ s ∈ b.support, P.root' s x = if s ∈ Θ then 0 else 1 := by
    refine ⟨P.toLinearMap.flip.toPerfPair.symm
      (b.toWeightBasis.constr ℝ (fun s : b.support => if (s : ι) ∈ Θ then (0 : ℝ) else 1)), ?_⟩
    intro s hs
    have h1 := LinearMap.apply_toPerfPair_flip (p := P.toLinearMap)
      (b.toWeightBasis.constr ℝ (fun s : b.support => if (s : ι) ∈ Θ then (0 : ℝ) else 1))
      (P.root s)
    have h2 := Module.Basis.constr_basis (b := b.toWeightBasis) (S := ℝ)
      (f := fun s : b.support => if (s : ι) ∈ Θ then (0 : ℝ) else 1) (i := ⟨s, hs⟩)
    rw [RootPairing.Base.toWeightBasis_apply] at h2
    exact h1.trans h2
  refine ⟨x, (mem_chamber P b).mpr ⟨(mem_aSub P).mpr fun i hi => ?_, fun i hi hiΘ => ?_⟩⟩
  · rw [hx i (hΘ hi), if_pos hi]
  · rw [hx i hi, if_neg hiΘ]
    exact one_pos

theorem pos_of_van {Θ Ω : Set ι} (hΘ : Θ ⊆ b.support) (hΩ : Ω ⊆ b.support) {L : List ι}
    (hs : ∀ s ∈ Θ, actP P L s ∈ Ω) {j : ι} (hpj : b.IsPos j) (hvj : VAN P j Θ) :
    b.IsPos (actP P L j) := by
  obtain ⟨xΘ, hxΘ⟩ := chamber_nonempty P b hΘ
  obtain ⟨x0, hx0⟩ := chamber_nonempty P b (Set.empty_subset _)
  have hz : ∀ s ∈ b.support, s ∉ Θ → coef P b j s = 0 :=
    chamber_zero P b hxΘ (hvj xΘ ((mem_chamber P b).mp hxΘ).1)
  have hval : 0 ≤ P.root' (actP P L j) x0 := by
    rw [← act_spec, root'_expand P b j]
    apply Finset.sum_nonneg
    intro s hs'
    by_cases hsΘ : s ∈ Θ
    · apply mul_nonneg (by exact_mod_cast coef_nonneg P b hpj s)
      rw [act_spec]
      exact chamber_nonneg_simple P b hx0 (hΩ (hs s hsΘ))
    · rw [hz s hs' hsΘ, Int.cast_zero, zero_mul]
  by_contra hn
  have h0 : P.root' (actP P L j) x0 = 0 := le_antisymm (chamber_sign_neg P b hx0 hn) hval
  have hzero := chamber_zero P b hx0 h0
  apply P.ne_zero (actP P L j)
  rw [coef_spec P b (actP P L j)]
  apply Finset.sum_eq_zero
  intro s hs'
  rw [hzero s hs' (by simp), zero_smul]

/-! ### Separating hyperplanes -/

theorem mem_separating {Θ Ω : Set ι} (hΘ : Θ ⊆ b.support) (hΩ : Ω ⊆ b.support)
    {w : N ≃ₗ[ℝ] N} {L : List ι} (hL : prodW P L = w)
    (hmap : ∀ x, x ∈ aSub P Ω ↔ w x ∈ aSub P Θ) (H : Submodule ℝ N) :
    H ∈ separating P b Θ Ω w ↔ ∃ i, b.IsPos i ∧ ¬ b.IsPos (actP P L i) ∧ ¬ VAN P i Θ ∧
      H = aSub P Θ ⊓ LinearMap.ker (P.root' i) := by
  obtain ⟨xΘ, hxΘ⟩ := chamber_nonempty P b hΘ
  obtain ⟨xΩ, hxΩ⟩ := chamber_nonempty P b hΩ
  constructor
  · rintro ⟨i, -, hH, hpos, hneg⟩
    have h1 : 0 < P.root' i xΘ := hpos xΘ hxΘ
    have h2 : P.root' (actP P L i) xΩ < 0 := by
      rw [← act_spec, hL]
      exact hneg (w xΩ) ⟨xΩ, hxΩ, rfl⟩
    refine ⟨i, ?_, ?_, ?_, hH⟩
    · by_contra hc
      exact absurd (chamber_sign_neg P b hxΘ hc) (not_le.mpr h1)
    · intro hc
      exact absurd (chamber_sign_pos P b hxΩ hc) (not_le.mpr h2)
    · intro hc
      exact absurd (hc xΘ ((mem_chamber P b).mp hxΘ).1) h1.ne'
  · rintro ⟨i, hpi, hni, hvi, hH⟩
    refine ⟨i, fun hspan => hvi (van_of_mem_span P hspan), hH,
      fun x hx => chamber_pos P b hx hpi hvi, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [← hL, act_spec]
    exact chamber_neg P b hx hni ((van_transport P hL hmap i).not.mp hvi)

theorem sep_finite (Θ Ω : Set ι) (w : N ≃ₗ[ℝ] N) : (separating P b Θ Ω w).Finite := by
  apply (Set.finite_range (fun i : ι => aSub P Θ ⊓ LinearMap.ker (P.root' i))).subset
  rintro H ⟨i, -, hH, -, -⟩
  exact ⟨i, hH.symm⟩

theorem sep_subset {Θ₁ Θ₂ Θ₃ : Set ι} (h₁ : Θ₁ ⊆ b.support) (h₂ : Θ₂ ⊆ b.support)
    (h₃ : Θ₃ ⊆ b.support) {w₁ w₂ : N ≃ₗ[ℝ] N} {L₁ L₂ : List ι} (hL₁ : prodW P L₁ = w₁)
    (hL₂ : prodW P L₂ = w₂) (hm₁ : ∀ x, x ∈ aSub P Θ₁ ↔ w₁ x ∈ aSub P Θ₂)
    (hm₂ : ∀ x, x ∈ aSub P Θ₂ ↔ w₂ x ∈ aSub P Θ₃) :
    separating P b Θ₃ Θ₁ (w₂ * w₁) ⊆
      (separating P b Θ₃ Θ₂ w₂ \
          (Submodule.map (w₂ : N →ₗ[ℝ] N) '' separating P b Θ₂ Θ₁ w₁)) ∪
        ((Submodule.map (w₂ : N →ₗ[ℝ] N) '' separating P b Θ₂ Θ₁ w₁) \
          separating P b Θ₃ Θ₂ w₂) := by
  have hL : prodW P (L₂ ++ L₁) = w₂ * w₁ := by rw [prodW_append, hL₁, hL₂]
  have hm : ∀ x, x ∈ aSub P Θ₁ ↔ (w₂ * w₁) x ∈ aSub P Θ₃ := fun x =>
    (hm₁ x).trans (hm₂ (w₁ x))
  obtain ⟨x₁, hx₁⟩ := chamber_nonempty P b h₁
  obtain ⟨x₂, hx₂⟩ := chamber_nonempty P b h₂
  obtain ⟨x₃, hx₃⟩ := chamber_nonempty P b h₃
  intro H hH
  obtain ⟨i, hpi, hni, hvi, rfl⟩ := (mem_separating P b h₃ h₁ hL hm H).mp hH
  rw [act_append] at hni
  have hv2 : ¬ VAN P (actP P L₂ i) Θ₂ := (van_transport P hL₂ hm₂ i).not.mp hvi
  have hv1 : ¬ VAN P (actP P L₁ (actP P L₂ i)) Θ₁ := (van_transport P hL₁ hm₁ _).not.mp hv2
  by_cases hp2 : b.IsPos (actP P L₂ i)
  · -- the hyperplane comes from `w₁`, and not from `w₂`
    have hmapH : Submodule.map (w₂ : N →ₗ[ℝ] N)
        (aSub P Θ₂ ⊓ LinearMap.ker (P.root' (actP P L₂ i))) =
          aSub P Θ₃ ⊓ LinearMap.ker (P.root' i) := by
      ext y
      simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
        refine ⟨(hm₂ x).mp hx, ?_⟩
        rw [← hL₂, act_spec]
        exact hx0
      · rintro ⟨hy, hy0⟩
        refine ⟨w₂.symm y, ⟨(hm₂ _).mpr (by rwa [LinearEquiv.apply_symm_apply]), ?_⟩,
          by simp⟩
        rw [← act_spec, hL₂, LinearEquiv.apply_symm_apply]
        exact hy0
    have hB' := (mem_separating P b h₂ h₁ hL₁ hm₁
      (aSub P Θ₂ ⊓ LinearMap.ker (P.root' (actP P L₂ i)))).mpr ⟨actP P L₂ i, hp2, hni, hv2, rfl⟩
    have hB : aSub P Θ₃ ⊓ LinearMap.ker (P.root' i) ∈
        Submodule.map (w₂ : N →ₗ[ℝ] N) '' separating P b Θ₂ Θ₁ w₁ := ⟨_, hB', hmapH⟩
    have hnA : aSub P Θ₃ ⊓ LinearMap.ker (P.root' i) ∉ separating P b Θ₃ Θ₂ w₂ := by
      intro hA
      obtain ⟨i', hpi', hni', hvi', hH'⟩ := (mem_separating P b h₃ h₂ hL₂ hm₂ _).mp hA
      have hfg : ∀ v ∈ aSub P Θ₃, P.root' i v = 0 → P.root' i' v = 0 := by
        intro v hv hv0
        have h1 : v ∈ aSub P Θ₃ ⊓ LinearMap.ker (P.root' i) :=
          Submodule.mem_inf.mpr ⟨hv, LinearMap.mem_ker.mpr hv0⟩
        rw [hH'] at h1
        exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp h1).2
      have hx3 := ((mem_chamber P b).mp hx₃).1
      have hy : w₂ x₂ ∈ aSub P Θ₃ := (hm₂ x₂).mp ((mem_chamber P b).mp hx₂).1
      have key := fibre hfg hx3 hy
      have a1 : 0 < P.root' i x₃ := chamber_pos P b hx₃ hpi hvi
      have a2 : 0 < P.root' i' x₃ := chamber_pos P b hx₃ hpi' hvi'
      have a3 : 0 < P.root' i (w₂ x₂) := by
        rw [← hL₂, act_spec]
        exact chamber_pos P b hx₂ hp2 hv2
      have a4 : P.root' i' (w₂ x₂) < 0 := by
        rw [← hL₂, act_spec]
        exact chamber_neg P b hx₂ hni' ((van_transport P hL₂ hm₂ i').not.mp hvi')
      have e1 := mul_pos a3 a2
      have e2 := mul_neg_of_neg_of_pos a4 a1
      linarith
    exact Set.mem_union_right _ (Set.mem_sdiff_of_mem hB hnA)
  · -- the hyperplane comes from `w₂`, and not from `w₁`
    have hA := (mem_separating P b h₃ h₂ hL₂ hm₂ (aSub P Θ₃ ⊓ LinearMap.ker (P.root' i))).mpr
      ⟨i, hpi, hp2, hvi, rfl⟩
    have hnB : aSub P Θ₃ ⊓ LinearMap.ker (P.root' i) ∉
        Submodule.map (w₂ : N →ₗ[ℝ] N) '' separating P b Θ₂ Θ₁ w₁ := by
      rintro ⟨H', hH', hHeq⟩
      obtain ⟨j, hpj, hnj, hvj, rfl⟩ := (mem_separating P b h₂ h₁ hL₁ hm₁ H').mp hH'
      have hfg : ∀ v ∈ aSub P Θ₂, P.root' j v = 0 → P.root' (actP P L₂ i) v = 0 := by
        intro v hv hv0
        have h1 : w₂ v ∈ Submodule.map (w₂ : N →ₗ[ℝ] N)
            (aSub P Θ₂ ⊓ LinearMap.ker (P.root' j)) :=
          Submodule.mem_map.mpr ⟨v, Submodule.mem_inf.mpr ⟨hv, LinearMap.mem_ker.mpr hv0⟩, rfl⟩
        rw [hHeq] at h1
        have h2 := (Submodule.mem_inf.mp h1).2
        rw [LinearMap.mem_ker, ← hL₂, act_spec] at h2
        exact h2
      have hx2 := ((mem_chamber P b).mp hx₂).1
      have hy : w₁ x₁ ∈ aSub P Θ₂ := (hm₁ x₁).mp ((mem_chamber P b).mp hx₁).1
      have key := fibre hfg hx2 hy
      have a1 : 0 < P.root' j x₂ := chamber_pos P b hx₂ hpj hvj
      have a2 : P.root' (actP P L₂ i) x₂ < 0 := chamber_neg P b hx₂ hp2 hv2
      have a3 : P.root' j (w₁ x₁) < 0 := by
        rw [← hL₁, act_spec]
        exact chamber_neg P b hx₁ hnj ((van_transport P hL₁ hm₁ j).not.mp hvj)
      have a4 : P.root' (actP P L₂ i) (w₁ x₁) < 0 := by
        rw [← hL₁, act_spec]
        exact chamber_neg P b hx₁ hni hv1
      have e1 := mul_neg_of_neg_of_pos a4 a1
      have e2 := mul_pos_of_neg_of_neg a3 a2
      linarith
    exact Set.mem_union_left _ (Set.mem_sdiff_of_mem hA hnB)

theorem disjoint_inv {Θ₁ Θ₂ Θ₃ : Set ι} (h₁ : Θ₁ ⊆ b.support) (h₂ : Θ₂ ⊆ b.support)
    (h₃ : Θ₃ ⊆ b.support) {w₁ w₂ : N ≃ₗ[ℝ] N} (hw₁ : w₁ ∈ assoc P Θ₂ Θ₁)
    (hw₂ : w₂ ∈ assoc P Θ₃ Θ₂) {L₁ L₂ : List ι} (hL₁ : prodW P L₁ = w₁) (hL₂ : prodW P L₂ = w₂)
    (hht : ht P b Θ₃ Θ₁ (w₂ * w₁) = ht P b Θ₃ Θ₂ w₂ + ht P b Θ₂ Θ₁ w₁) (j : ι)
    (hpj : b.IsPos j) (hnj : ¬ b.IsPos (actP P L₁ j)) : b.IsPos ((actP P L₂).symm j) := by
  have hm₁ := mapsub P hw₁ hL₁
  have hm₂ := mapsub P hw₂ hL₂
  by_contra hc
  obtain ⟨i, hi_def⟩ : ∃ i, i = P.reflectionPerm ((actP P L₂).symm j) ((actP P L₂).symm j) :=
    ⟨_, rfl⟩
  have hpi : b.IsPos i := by
    rw [hi_def]
    exact (pos_neg_iff P b _).mpr hc
  have ha2 : actP P L₂ i = P.reflectionPerm j j := by
    rw [hi_def, act_neg, Equiv.apply_symm_apply]
  have hvj : ¬ VAN P j Θ₂ := fun hv =>
    hnj (pos_of_van P b h₂ h₁ (assoc_index P hw₁ hL₁).1 hpj hv)
  have hvi : ¬ VAN P i Θ₃ := by
    intro hv
    have h1 := (van_transport P hL₂ hm₂ i).mp hv
    rw [ha2] at h1
    apply hvj
    intro y hy
    have h2 := h1 y hy
    rw [root'_reflectionPerm_self] at h2
    exact neg_eq_zero.mp h2
  have hni2 : ¬ b.IsPos (actP P L₂ i) := by
    rw [ha2, pos_neg_iff]
    exact not_not.mpr hpj
  have hA := (mem_separating P b h₃ h₂ hL₂ hm₂ (aSub P Θ₃ ⊓ LinearMap.ker (P.root' i))).mpr
    ⟨i, hpi, hni2, hvi, rfl⟩
  have hB' := (mem_separating P b h₂ h₁ hL₁ hm₁ (aSub P Θ₂ ⊓ LinearMap.ker (P.root' j))).mpr
    ⟨j, hpj, hnj, hvj, rfl⟩
  have hr : ∀ x, P.root' i (w₂ x) = - P.root' j x := by
    intro x
    rw [← hL₂, act_spec, ha2, root'_reflectionPerm_self]
  have hmapj : Submodule.map (w₂ : N →ₗ[ℝ] N) (aSub P Θ₂ ⊓ LinearMap.ker (P.root' j)) =
      aSub P Θ₃ ⊓ LinearMap.ker (P.root' i) := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      exact ⟨(hm₂ x).mp hx, by rw [hr, hx0, neg_zero]⟩
    · rintro ⟨hy, hy0⟩
      refine ⟨w₂.symm y, ⟨(hm₂ _).mpr (by rwa [LinearEquiv.apply_symm_apply]), ?_⟩,
        by simp⟩
      have h1 := hr (w₂.symm y)
      rw [LinearEquiv.apply_symm_apply, hy0] at h1
      linarith
  have hB : aSub P Θ₃ ⊓ LinearMap.ker (P.root' i) ∈
      Submodule.map (w₂ : N →ₗ[ℝ] N) '' separating P b Θ₂ Θ₁ w₁ := ⟨_, hB', hmapj⟩
  have hX := count_aux (sep_finite P b Θ₃ Θ₂ w₂)
    ((sep_finite P b Θ₂ Θ₁ w₁).image (Submodule.map (w₂ : N →ₗ[ℝ] N)))
    (sep_subset P b h₁ h₂ h₃ hL₁ hL₂ hm₁ hm₂) hA hB
  rw [Set.ncard_image_of_injective _
    (Submodule.map_injective_of_injective (f := (w₂ : N →ₗ[ℝ] N)) w₂.injective)] at hX
  unfold OMA.S_mo_306675.ht at hht
  omega

theorem main_aux {Θ₁ Θ₂ Θ₃ : Set ι} (h₁ : Θ₁ ⊆ b.support) (h₂ : Θ₂ ⊆ b.support)
    (h₃ : Θ₃ ⊆ b.support) {w₁ w₂ : N ≃ₗ[ℝ] N} (hw₁ : w₁ ∈ assoc P Θ₂ Θ₁)
    (hw₂ : w₂ ∈ assoc P Θ₃ Θ₂)
    (hht : ht P b Θ₃ Θ₁ (w₂ * w₁) = ht P b Θ₃ Θ₂ w₂ + ht P b Θ₂ Θ₁ w₁) :
    length P b (w₂ * w₁) = length P b w₂ + length P b w₁ := by
  have hW₁ : w₁ ∈ weyl P := ((mem_assoc P).mp hw₁).1
  have hW₂ : w₂ ∈ weyl P := ((mem_assoc P).mp hw₂).1
  obtain ⟨L₁, hs₁, hL₁, hn₁⟩ := exists_reduced P b w₁ hW₁
  obtain ⟨L₂, hs₂, hL₂, hn₂⟩ := exists_reduced P b w₂ hW₂
  obtain ⟨L₃, hs₃, hL₃, hn₃⟩ := exists_reduced P b (w₂ * w₁) (mul_mem hW₂ hW₁)
  have hD := disjoint_inv P b h₁ h₂ h₃ hw₁ hw₂ hL₁ hL₂ hht
  have hge := nInv_append_ge P b L₁ L₂ hD
  have hs : ∀ i ∈ L₂ ++ L₁, i ∈ b.support := fun i hi =>
    (List.mem_append.mp hi).elim (hs₂ i) (hs₁ i)
  have hle := nInv_le P b (L₂ ++ L₁) hs
  rw [List.length_append] at hle
  have h23 : prodW P L₃ = prodW P (L₂ ++ L₁) := by rw [prodW_append, hL₁, hL₂, hL₃]
  have h3 : nInv P b L₃ = nInv P b (L₂ ++ L₁) := by
    unfold nInv
    rw [act_eq_of_prodW_eq P h23]
  have e1 := length_eq P b L₁ hs₁ hn₁
  have e2 := length_eq P b L₂ hs₂ hn₂
  have e3 := length_eq P b L₃ hs₃ hn₃
  rw [hL₁] at e1
  rw [hL₂] at e2
  rw [hL₃] at e3
  rw [e1, e2, e3]
  omega

end general

theorem result : ∀ {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
      [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic]
      [P.IsReduced] (b : P.Base)
      (Θ₁ Θ₂ Θ₃ : Set ι), Θ₁ ⊆ b.support → Θ₂ ⊆ b.support → Θ₃ ⊆ b.support →
      ∀ w₁ ∈ assoc P Θ₂ Θ₁, ∀ w₂ ∈ assoc P Θ₃ Θ₂,
        ht P b Θ₃ Θ₁ (w₂ * w₁) = ht P b Θ₃ Θ₂ w₂ + ht P b Θ₂ Θ₁ w₁ →
        length P b (w₂ * w₁) = length P b w₂ + length P b w₁ := by
  intro ι M N _ _ _ _ _ P _ _ _ b Θ₁ Θ₂ Θ₃ h₁ h₂ h₃ w₁ hw₁ w₂ hw₂ hht
  exact main_aux P b h₁ h₂ h₃ hw₁ hw₂ hht

end OMA.mo306675_proof

theorem OMA.solution : type_of% @OMA.S_mo_306675.main :=
  OMA.mo306675_proof.result
