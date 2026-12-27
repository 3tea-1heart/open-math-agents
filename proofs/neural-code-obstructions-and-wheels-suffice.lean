import OMAStatements.S_neural_code_obstructions_and_wheels_suffice
import Mathlib

namespace NCQ

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma seg_in {A : Set E} (hA : IsOpen A) (hc : Convex ℝ A) {y z : E} {u t : ℝ}
    (hu : 0 ≤ u) (hut : u < t) (hy : y ∈ A)
    (h : AffineMap.lineMap y z t ∈ closure A) : AffineMap.lineMap y z u ∈ A := by
  have ht : 0 < t := lt_of_le_of_lt hu hut
  have key := hc.combo_interior_closure_mem_interior (x := y) (y := AffineMap.lineMap y z t)
    (by rwa [hA.interior_eq]) h (a := 1 - u / t) (b := u / t)
    (by rw [sub_pos, div_lt_one ht]; exact hut) (by positivity) (by ring)
  rw [hA.interior_eq] at key
  convert key using 1
  simp only [AffineMap.lineMap_apply_module]
  have e : u = u / t * t := by field_simp
  rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, ← e]
  congr 2
  linear_combination -e

lemma mem_closure_left {S : Set E} {y z : E} {a t : ℝ} (ha : a < t)
    (h : ∀ u, a ≤ u → u < t → AffineMap.lineMap y z u ∈ S) :
    AffineMap.lineMap y z t ∈ closure S := by
  have hcont : Continuous (fun u : ℝ => (AffineMap.lineMap y z u : E)) :=
    AffineMap.lineMap_continuous
  have h1 : t ∈ closure (Ico a t) := by
    rw [closure_Ico ha.ne]; exact ⟨ha.le, le_rfl⟩
  refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨t, h1, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu.1 hu.2

/-- Two convex open sets that both have the point `P` of an open set `Z` in their closure and that
meet, also meet inside `Z`. -/
lemma meet_near {Z P Q : Set E} (hZ : IsOpen Z) (hP : IsOpen P) (hQ : IsOpen Q)
    (cP : Convex ℝ P) (cQ : Convex ℝ Q) {w e : E} (hw : w ∈ Z) (hwP : w ∈ closure P)
    (hwQ : w ∈ closure Q) (eP : e ∈ P) (eQ : e ∈ Q) : ∃ v, v ∈ Z ∧ v ∈ P ∧ v ∈ Q := by
  by_contra hne
  push_neg at hne
  have h1 : AffineMap.lineMap e w (1 : ℝ) ∈ closure Zᶜ := by
    refine mem_closure_left zero_lt_one fun u h0 h1 hu => ?_
    exact hne _ hu (seg_in hP cP h0 h1 eP (by simpa using hwP))
      (seg_in hQ cQ h0 h1 eQ (by simpa using hwQ))
  rw [hZ.isClosed_compl.closure_eq] at h1
  exact h1 (by simpa using hw)

/-- The geometric core: a point of `Z` that is a limit of `Z ∩ A \ B` and of `Z ∩ B \ A`. -/
lemma exists_limit {Z A B : Set E} (hA : IsOpen A) (hB : IsOpen B)
    (cZ : Convex ℝ Z) (cA : Convex ℝ A) (cB : Convex ℝ B) {c d x : E}
    (cz : c ∈ Z) (ca : c ∈ A) (dz : d ∈ Z) (db : d ∈ B) (xz : x ∈ Z) (xa : x ∈ A) (xb : x ∈ B)
    (hcd : ∀ v ∈ segment ℝ c d, v ∈ A → v ∉ B) :
    ∃ w ∈ Z, w ∈ closure (Z ∩ (A \ B)) ∧ w ∈ closure (Z ∩ (B \ A)) := by
  let f : ℝ × ℝ → E := fun r =>
    AffineMap.lineMap (AffineMap.lineMap x c r.1 : E) (AffineMap.lineMap x d r.1 : E) r.2
  have hf : Continuous f := by
    simp only [f, AffineMap.lineMap_apply_module]
    fun_prop
  -- the uncovered parameters form a nonempty compact set
  let K : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ∩ f ⁻¹' (A ∪ B)ᶜ
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right ((hA.union hB).isClosed_compl.preimage hf)
  have hKne : K.Nonempty := by
    by_contra hne
    have hcov : segment ℝ c d ⊆ A ∪ B := by
      intro v hv
      rw [segment_eq_image_lineMap] at hv
      obtain ⟨t, ht, rfl⟩ := hv
      by_contra hv
      exact hne ⟨(1, t), ⟨⟨by simp, ht⟩, by simpa [f] using hv⟩⟩
    obtain ⟨v, hv, hva, hvb⟩ := (convex_segment c d).isPreconnected A B hA hB hcov
      ⟨c, left_mem_segment ℝ c d, ca⟩ ⟨d, right_mem_segment ℝ c d, db⟩
    exact hcd v hv hva hvb
  obtain ⟨⟨s, t⟩, ⟨⟨hs, ht⟩, hst⟩, hmin⟩ := hK.exists_isMinOn hKne continuous_fst.continuousOn
  simp only [mem_Icc] at hs ht
  have hstA : f (s, t) ∉ A := fun h => hst (Or.inl h)
  have hstB : f (s, t) ∉ B := fun h => hst (Or.inr h)
  have hs0 : 0 < s := by
    rcases hs.1.eq_or_lt with h | h
    · subst h
      exact absurd (by simpa [f] using xa) hstA
    · exact h
  have hbefore : ∀ s' t', 0 ≤ s' → s' < s → 0 ≤ t' → t' ≤ 1 → f (s', t') ∈ A ∪ B := by
    intro s' t' h1 h2 h3 h4
    by_contra h
    have := hmin (show (s', t') ∈ K from ⟨⟨⟨h1, h2.le.trans hs.2⟩, ⟨h3, h4⟩⟩, h⟩)
    simp only [mem_setOf_eq] at this
    linarith
  have hclos : ∀ t', 0 ≤ t' → t' ≤ 1 → f (s, t') ∈ closure A ∨ f (s, t') ∈ closure B := by
    intro t' h3 h4
    have h1 : s ∈ closure (Ico 0 s) := by
      rw [closure_Ico hs0.ne]; exact ⟨hs0.le, le_rfl⟩
    have hg : Continuous fun s' : ℝ => f (s', t') := by fun_prop
    have h2 : f (s, t') ∈ closure (A ∪ B) := by
      refine closure_mono ?_ (image_closure_subset_closure_image hg ⟨s, h1, rfl⟩)
      rintro _ ⟨u, hu, rfl⟩
      exact hbefore u t' hu.1 hu.2 h3 h4
    rwa [closure_union] at h2
  set y : E := AffineMap.lineMap x c s with hy
  set z : E := AffineMap.lineMap x d s with hz
  have ya : y ∈ A := cA.lineMap_mem xa ca hs
  have yz : y ∈ Z := cZ.lineMap_mem xz cz hs
  have zb : z ∈ B := cB.lineMap_mem xb db hs
  have zz : z ∈ Z := cZ.lineMap_mem xz dz hs
  have fdef : ∀ r, f (s, r) = AffineMap.lineMap y z r := fun r => rfl
  have frev : ∀ r, f (s, r) = AffineMap.lineMap z y (1 - r) := fun r => by
    rw [fdef, AffineMap.lineMap_apply_one_sub]
  have fZ : ∀ r, 0 ≤ r → r ≤ 1 → f (s, r) ∈ Z := fun r h0 h1 => cZ.lineMap_mem yz zz ⟨h0, h1⟩
  -- a point in the closure of `A` puts every earlier point in `A`; likewise for `B` and later
  have goA : ∀ u r, 0 ≤ u → u < r → f (s, r) ∈ closure A → f (s, u) ∈ A :=
    fun u r h0 h1 h => seg_in hA cA h0 h1 ya h
  have goB : ∀ u r, u ≤ 1 → r < u → f (s, r) ∈ closure B → f (s, u) ∈ B := by
    intro u r h0 h1 h
    rw [frev] at h ⊢
    exact seg_in hB cB (by linarith) (by linarith) zb h
  have t0 : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · subst h
      exact absurd (by simpa [f] using ya) hstA
    · exact h
  have t1 : t < 1 := by
    rcases ht.2.eq_or_lt with h | h
    · subst h
      exact absurd (by simpa [f] using zb) hstB
    · exact h
  have left : ∀ u, 0 ≤ u → u < t → f (s, u) ∈ Z ∩ (A \ B) := by
    intro u h0 h1
    refine ⟨fZ u h0 (by linarith), ?_, fun h => hstB (goB t u ht.2 h1 (subset_closure h))⟩
    rcases hclos ((u + t) / 2) (by linarith) (by linarith) with h | h
    · exact goA u _ h0 (by linarith) h
    · exact absurd (goB t _ ht.2 (by linarith) h) hstB
  have right : ∀ u, t < u → u ≤ 1 → f (s, u) ∈ Z ∩ (B \ A) := by
    intro u h0 h1
    refine ⟨fZ u (by linarith) h1, ?_, fun h => hstA (goA t u ht.1 h0 (subset_closure h))⟩
    rcases hclos ((u + t) / 2) (by linarith) (by linarith) with h | h
    · exact absurd (goA t _ ht.1 (by linarith) h) hstA
    · exact goB u _ h1 (by linarith) h
  refine ⟨f (s, t), fZ t ht.1 ht.2, mem_closure_left t0 left, ?_⟩
  rw [frev]
  refine mem_closure_left (a := 0) (by linarith) fun u h0 h1 => ?_
  have := right (1 - u) (by linarith) (by linarith)
  rwa [frev, sub_sub_cancel] at this

/-- The general non-convexity criterion, for convex open sets `Z A B G P Q`. -/
theorem criterion {Z A B G P Q : Set E}
    (hZ : IsOpen Z) (hA : IsOpen A) (hB : IsOpen B) (hP : IsOpen P) (hQ : IsOpen Q)
    (cZ : Convex ℝ Z) (cA : Convex ℝ A) (cB : Convex ℝ B) (cG : Convex ℝ G)
    (cP : Convex ℝ P) (cQ : Convex ℝ Q)
    (h1 : ∀ v, v ∈ Z → v ∈ A → v ∉ B → v ∈ P)
    (h2 : ∀ v, v ∈ Z → v ∈ B → v ∉ A → v ∈ Q)
    (h3 : ∀ v, v ∈ Z → v ∈ A → v ∈ B → v ∉ G)
    (h4 : ∀ v, v ∈ Z → v ∈ P → v ∉ Q)
    {c d x e : E} (cz : c ∈ Z) (ca : c ∈ A) (cg : c ∈ G) (dz : d ∈ Z) (db : d ∈ B) (dg : d ∈ G)
    (xz : x ∈ Z) (xa : x ∈ A) (xb : x ∈ B) (ep : e ∈ P) (eq : e ∈ Q) : False := by
  obtain ⟨w, wz, w1, w2⟩ := exists_limit hA hB cZ cA cB cz ca dz db xz xa xb
    fun v hv va vb => h3 v (cZ.segment_subset cz dz hv) va vb (cG.segment_subset cg dg hv)
  obtain ⟨v, vz, vp, vq⟩ := meet_near hZ hP hQ cP cQ wz
    (closure_mono (fun v hv => h1 v hv.1 hv.2.1 hv.2.2) w1)
    (closure_mono (fun v hv => h2 v hv.1 hv.2.1 hv.2.2) w2) ep eq
  exact h4 v vz vp vq

end NCQ

namespace OMA_H_O
open OMA.S_neural_code_obstructions_and_wheels_suffice
open scoped RealInnerProductSpace

/-- A facet of the neural complex is an inclusion-maximal word of the code. -/
def IsFacet {n : ℕ} (C : Set (Finset (Fin n))) (F : Finset (Fin n)) : Prop :=
  F ∈ C ∧ ∀ c ∈ C, F ⊆ c → c = F

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Linear coordinates splitting off two extra dimensions. -/
lemma coords (d : ℕ) : ∃ (P : E (d+2) →ₗ[ℝ] E d) (y s : E (d+2) →ₗ[ℝ] ℝ),
    ∀ (x : E d) (a b : ℝ), ∃ w, P w = x ∧ y w = a ∧ s w = b := by
  refine ⟨(WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.funLeft ℝ ℝ (Fin.castAdd 2) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin (d+2) → ℝ)).toLinearMap,
    LinearMap.proj (Fin.natAdd d 0) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin (d+2) → ℝ)).toLinearMap,
    LinearMap.proj (Fin.natAdd d 1) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin (d+2) → ℝ)).toLinearMap, ?_⟩
  intro x a b
  refine ⟨WithLp.toLp 2 (Fin.append x.ofLp ![a, b]), ?_, ?_, ?_⟩
  · ext i
    simp [LinearMap.funLeft_apply]
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      WithLp.linearEquiv_apply]
    exact (Fin.append_right x.ofLp ![a, b] 0)
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      WithLp.linearEquiv_apply]
    exact (Fin.append_right x.ofLp ![a, b] 1)

section Lift
variable {n d : ℕ} (C : Set (Finset (Fin n))) (U : Fin n → Set (E d))
  (t t' : Finset (Fin n)) (P : E (d+2) →ₗ[ℝ] E d) (y s : E (d+2) →ₗ[ℝ] ℝ)
  (q : Finset (Fin n) → E d) (k : Finset (Fin n) → ℕ) (ε : Finset (Fin n) → ℝ)

def dome : Set (E (d+2)) := {w | ‖P w‖ ^ 2 + (y w) ^ 2 < s w}

/-- Complement of a closed cap: an open half-space. -/
def off (c : Finset (Fin n)) : Set (E (d+2)) :=
  {w | 2 * ⟪q c, P w⟫ + 2 * k c * y w - ‖q c‖ ^ 2 - (k c : ℝ) ^ 2 + ε c < s w}

def slab (c : Finset (Fin n)) : Set (E (d+2)) := {w | -(k c : ℝ) - 1 < s w ∧ s w < -(k c : ℝ)}

/-- The lifted realization. -/
def lift (i : Fin n) : Set (E (d+2)) :=
  {w | (w ∈ dome P y s ∧ P w ∈ region U t' ∧ P w ∈ U i ∧
      ∀ c ∈ C, t ⊆ c → i ∉ c → w ∈ off P y s q k ε c) ∨
    ∃ c ∈ C, ¬ t ⊆ c ∧ i ∈ c ∧ w ∈ slab s k c}

lemma dome_pos {w} (h : w ∈ dome P y s) : 0 < s w := by
  have : ‖P w‖ ^ 2 + (y w) ^ 2 < s w := h
  nlinarith [sq_nonneg ‖P w‖, sq_nonneg (y w)]

lemma slab_neg {w c} (h : w ∈ slab s k c) : s w < 0 := by
  have h2 := h.2
  have : (0:ℝ) ≤ k c := Nat.cast_nonneg _
  linarith

lemma slab_inj (hk : Function.Injective k) {w c c'} (h : w ∈ slab s k c) (h' : w ∈ slab s k c') :
    c = c' := by
  apply hk
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  have a : (k c : ℝ) < k c' + 1 := by linarith
  have b : (k c' : ℝ) < k c + 1 := by linarith
  have a' : k c < k c' + 1 := by exact_mod_cast a
  have b' : k c' < k c + 1 := by exact_mod_cast b
  omega

lemma cap_dist {w c} (h : w ∈ dome P y s) (h' : w ∉ off P y s q k ε c) :
    ‖P w - q c‖ ^ 2 + (y w - k c) ^ 2 < ε c := by
  have h1 : ‖P w‖ ^ 2 + (y w) ^ 2 < s w := h
  have h2 : s w ≤ 2 * ⟪q c, P w⟫ + 2 * k c * y w - ‖q c‖ ^ 2 - (k c : ℝ) ^ 2 + ε c := not_lt.mp h'
  rw [norm_sub_sq_real, real_inner_comm]
  nlinarith

lemma cap_inj (hk : Function.Injective k) (hε : ∀ c, ε c ≤ 1/9) {w c c'} (h : w ∈ dome P y s)
    (h1 : w ∉ off P y s q k ε c) (h2 : w ∉ off P y s q k ε c') : c = c' := by
  apply hk
  have a1 := cap_dist P y s q k ε h h1
  have a2 := cap_dist P y s q k ε h h2
  have e1 := hε c
  have e2 := hε c'
  have b1 : (y w - k c) ^ 2 < (1/3) ^ 2 := by nlinarith [sq_nonneg ‖P w - q c‖]
  have b2 : (y w - k c') ^ 2 < (1/3) ^ 2 := by nlinarith [sq_nonneg ‖P w - q c'‖]
  have c1 := abs_lt_of_sq_lt_sq' b1 (by norm_num)
  have c2 := abs_lt_of_sq_lt_sq' b2 (by norm_num)
  have a : (k c : ℝ) < k c' + 1 := by linarith [c1.1, c1.2, c2.1, c2.2]
  have b : (k c' : ℝ) < k c + 1 := by linarith [c1.1, c1.2, c2.1, c2.2]
  have a' : k c < k c' + 1 := by exact_mod_cast a
  have b' : k c' < k c + 1 := by exact_mod_cast b
  omega

lemma isOpen_region (hU : ∀ i, IsOpen (U i)) (σ : Finset (Fin n)) : IsOpen (region U σ) := by
  have : region U σ = ⋂ i ∈ σ, U i := by ext x; simp [region]
  rw [this]
  exact isOpen_biInter_finset fun i _ => hU i

lemma isOpen_dome : IsOpen (dome P y s) := by
  have := P.continuous_of_finiteDimensional
  have := y.continuous_of_finiteDimensional
  have := s.continuous_of_finiteDimensional
  exact isOpen_lt (by fun_prop) (by fun_prop)

lemma isOpen_off (c) : IsOpen (off P y s q k ε c) := by
  have := P.continuous_of_finiteDimensional
  have := y.continuous_of_finiteDimensional
  have := s.continuous_of_finiteDimensional
  exact isOpen_lt (by fun_prop) (by fun_prop)

lemma isOpen_slab (c) : IsOpen (slab s k c) := by
  have := s.continuous_of_finiteDimensional
  have h1 : IsOpen {w : E (d+2) | -(k c : ℝ) - 1 < s w} := isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {w : E (d+2) | s w < -(k c : ℝ)} := isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

lemma isOpen_lift (hU : ∀ i, IsOpen (U i)) (i) : IsOpen (lift C U t t' P y s q k ε i) := by
  have hP := P.continuous_of_finiteDimensional
  have : lift C U t t' P y s q k ε i =
      (dome P y s ∩ (P ⁻¹' region U t' ∩ (P ⁻¹' U i ∩
        ⋂ c : Finset (Fin n), ⋂ _ : c ∈ C ∧ t ⊆ c ∧ i ∉ c, off P y s q k ε c))) ∪
      ⋃ c : Finset (Fin n), ⋃ _ : c ∈ C ∧ ¬ t ⊆ c ∧ i ∈ c, slab s k c := by
    ext w
    simp [lift, and_assoc]
  rw [this]
  refine IsOpen.union ((isOpen_dome P y s).inter (((isOpen_region U hU t').preimage hP).inter
    (((hU i).preimage hP).inter ?_))) ?_
  · exact isOpen_iInter_of_finite fun c => isOpen_iInter_of_finite fun _ => isOpen_off P y s q k ε c
  · exact isOpen_iUnion fun c => isOpen_iUnion fun _ => isOpen_slab s k c

lemma convex_dome : Convex ℝ (dome P y s) := by
  have h1 : ConvexOn ℝ Set.univ (fun w : E (d+2) => ‖P w‖ ^ 2) := by
    have := (convexOn_univ_norm (E := E d)).pow (fun _ _ => norm_nonneg _) 2
    exact this.comp_linearMap P
  have h2 : ConvexOn ℝ Set.univ (fun w : E (d+2) => (y w) ^ 2) := by
    have : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := even_two.convexOn_pow
    exact this.comp_linearMap y
  have h3 : ConcaveOn ℝ Set.univ (fun w : E (d+2) => s w) := s.concaveOn convex_univ
  have := ((h1.add h2).sub h3).convex_lt 0
  have e : dome P y s = {w | w ∈ Set.univ ∧ (((fun w => ‖P w‖ ^ 2) + fun w => (y w) ^ 2) -
      fun w => s w) w < 0} := by
    ext w
    simp [dome]
  rw [e]
  exact this

lemma convex_off (c) : Convex ℝ (off P y s q k ε c) := by
  intro u hu v hv a b ha hb hab
  simp only [off, Set.mem_setOf_eq, map_add, map_smul, inner_add_right, inner_smul_right,
    smul_eq_mul] at *
  obtain rfl : b = 1 - a := by linarith
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp; linarith
  · nlinarith [mul_lt_mul_of_pos_left hu ha', mul_le_mul_of_nonneg_left hv.le hb]

/-- Region of `σ` inside the lifted rim region. -/
lemma region_lift_rim (htt : t ⊆ t') (ht : t.Nonempty) (hk : Function.Injective k) :
    region (lift C U t t' P y s q k ε) t = dome P y s ∩ P ⁻¹' region U t' := by
  ext w
  constructor
  · intro h
    obtain ⟨i, hi⟩ := ht
    rcases h i hi with h1 | ⟨c, hc, htc, hic, hw⟩
    · exact ⟨h1.1, h1.2.1⟩
    · exfalso
      obtain ⟨j, hj, hjc⟩ := Finset.not_subset.mp htc
      rcases h j hj with h2 | ⟨c', hc', _, hjc', hw'⟩
      · have := dome_pos P y s h2.1
        have := slab_neg s k hw
        linarith
      · exact hjc (slab_inj s k hk hw hw' ▸ hjc')
  · rintro ⟨h1, h2⟩ i hi
    exact Or.inl ⟨h1, h2, h2 i (htt hi), fun c _ htc hic => absurd (htc hi) hic⟩

lemma region_lift (htt : t ⊆ t') (σ : Finset (Fin n)) {w} (hw : w ∈ dome P y s)
    (hw' : P w ∈ region U t') :
    w ∈ region (lift C U t t' P y s q k ε) σ ↔ P w ∈ region U σ ∧
      ∀ c ∈ C, t ⊆ c → ¬ σ ⊆ c → w ∈ off P y s q k ε c := by
  have key : ∀ i, w ∈ lift C U t t' P y s q k ε i ↔ (P w ∈ U i ∧
      ∀ c ∈ C, t ⊆ c → i ∉ c → w ∈ off P y s q k ε c) := by
    intro i
    constructor
    · rintro (h | ⟨c, _, _, _, h⟩)
      · exact h.2.2
      · have := dome_pos P y s hw
        have := slab_neg s k h
        linarith
    · intro h
      exact Or.inl ⟨hw, hw', h⟩
  constructor
  · intro h
    refine ⟨fun i hi => ((key i).1 (h i hi)).1, fun c hc htc hσ => ?_⟩
    obtain ⟨i, hi, hic⟩ := Finset.not_subset.mp hσ
    exact ((key i).1 (h i hi)).2 c hc htc hic
  · rintro ⟨h1, h2⟩ i hi
    exact (key i).2 ⟨h1 i hi, fun c hc htc hic => h2 c hc htc fun h => hic (h hi)⟩

lemma convex_lift (htt : t ⊆ t') (ht : t.Nonempty) (hk : Function.Injective k)
    (σ : Finset (Fin n)) (hc : Convex ℝ (region U σ ∩ region U t')) :
    Convex ℝ (region (lift C U t t' P y s q k ε) σ ∩ region (lift C U t t' P y s q k ε) t) := by
  have : region (lift C U t t' P y s q k ε) σ ∩ region (lift C U t t' P y s q k ε) t =
      (dome P y s ∩ P ⁻¹' (region U σ ∩ region U t')) ∩
        ⋂ c : Finset (Fin n), ⋂ _ : c ∈ C ∧ t ⊆ c ∧ ¬ σ ⊆ c, off P y s q k ε c := by
    ext w
    rw [region_lift_rim C U t t' P y s q k ε htt ht hk]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [region_lift C U t t' P y s q k ε htt σ h2 h3] at h1
      refine ⟨⟨h2, h1.1, h3⟩, ?_⟩
      simp only [Set.mem_iInter]
      exact fun c hc => h1.2 c hc.1 hc.2.1 hc.2.2
    · rintro ⟨⟨h2, h1, h3⟩, h4⟩
      simp only [Set.mem_iInter] at h4
      exact ⟨(region_lift C U t t' P y s q k ε htt σ h2 h3).2
        ⟨h1, fun c a b e => h4 c ⟨a, b, e⟩⟩, h2, h3⟩
  rw [this]
  exact ((convex_dome P y s).inter (hc.linear_preimage P)).inter
    (convex_iInter fun c => convex_iInter fun _ => convex_off P y s q k ε c)

end Lift

/-- Facets containing a word. -/
lemma exists_facet {n : ℕ} {C : Set (Finset (Fin n))} {c} (hc : c ∈ C) :
    ∃ F, IsFacet C F ∧ c ⊆ F := by
  obtain ⟨F, hF, hm⟩ := (Set.toFinite C).exists_le_maximal hc
  exact ⟨F, ⟨hm.prop, fun c' hc' h => le_antisymm (hm.le_of_ge hc' h) h⟩, hF⟩

/-- Key step: a failure of the segment condition for `t'` lifts to one for `t`. -/
lemma key {n : ℕ} {C : Set (Finset (Fin n))} (h0 : ∅ ∈ C) {a b c t t' : Finset (Fin n)}
    (ht : t.Nonempty) (htt : t ⊆ t') (hF : ∀ c ∈ C, t ⊆ c → ∃ F, IsFacet C F ∧ c ⊆ F ∧ t' ⊆ F)
    (hw : IsWheel C a b c t) : IsWheel C a b c t' := by
  classical
  intro d U hU hR
  have h1 := hw d U hU hR
  refine ⟨h1.1, ?_, ?_⟩
  · have h2 := h1.2.1
    rw [Set.eq_empty_iff_forall_notMem] at h2 ⊢
    exact fun x hx => h2 x ⟨hx.1, fun i hi => hx.2 i (htt hi)⟩
  intro cT cA cB cD
  obtain ⟨P, y, s, hP⟩ := coords d
  obtain ⟨k, hk⟩ := exists_injective_nat (Finset (Fin n))
  have hq : ∀ e : Finset (Fin n), ∃ (q : E d) (ε : ℝ), 0 < ε ∧ ε ≤ 1/9 ∧ (e ∈ C → t ⊆ e →
      ∀ x : E d, ‖x - q‖ ^ 2 < ε → ∃ F, e ⊆ F ∧ t' ⊆ F ∧ ∀ i, x ∈ U i ↔ i ∈ F) := by
    intro e
    by_cases he : e ∈ C ∧ t ⊆ e
    · obtain ⟨F, hF1, heF, htF⟩ := hF e he.1 he.2
      obtain ⟨q, hq⟩ := (hR F).1 hF1.1
      have ho := isOpen_region U hU F
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho q (fun i hi => (hq i).2 hi)
      refine ⟨q, min (r^2) (1/9), by positivity, min_le_right _ _, fun _ _ x hx => ⟨F, heF, htF, ?_⟩⟩
      have hx1 : ‖x - q‖ < r := lt_of_pow_lt_pow_left₀ 2 hr.le (hx.trans_le (min_le_left _ _))
      have hx2 : x ∈ region U F := hb (by simpa [dist_eq_norm] using hx1)
      have hx3 : (Finset.univ.filter fun i => x ∈ U i) ∈ C := (hR _).2 ⟨x, by simp⟩
      have := hF1.2 _ hx3 (fun i hi => by simpa using hx2 i hi)
      intro i
      rw [← this]; simp
    · exact ⟨0, 1/9, by norm_num, le_rfl, fun h h' => absurd ⟨h, h'⟩ he⟩
  choose q ε hε hε' hq using hq
  set W := lift C U t t' P y s q k ε with hW
  have hrim := region_lift_rim C U t t' P y s q k ε htt ht hk
  have hRW : Realizes C W := by
    intro σ
    constructor
    · intro hσ
      by_cases hts : t ⊆ σ
      · obtain ⟨w, w1, w2, w3⟩ := hP (q σ) (k σ) (‖q σ‖ ^ 2 + (k σ : ℝ) ^ 2 + ε σ / 2)
        have hwd : w ∈ dome P y s := by
          change ‖P w‖ ^ 2 + (y w) ^ 2 < s w
          rw [w1, w2, w3]; linarith [hε σ]
        have hwo : w ∉ off P y s q k ε σ := by
          change ¬ (2 * ⟪q σ, P w⟫ + 2 * k σ * y w - ‖q σ‖ ^ 2 - (k σ : ℝ) ^ 2 + ε σ < s w)
          rw [w1, w2, w3, real_inner_self_eq_norm_sq]
          nlinarith [hε σ]
        obtain ⟨F, hF1, hF2, hF3⟩ := hq σ hσ hts (P w) (by rw [w1]; simpa using hε σ)
        refine ⟨w, fun i => ?_⟩
        constructor
        · rintro (h | ⟨e, _, _, _, h⟩)
          · by_contra hi
            exact hwo (h.2.2.2 σ hσ hts hi)
          · have := dome_pos P y s hwd
            have := slab_neg s k h
            linarith
        · intro hi
          refine Or.inl ⟨hwd, fun j hj => (hF3 j).2 (hF2 hj), (hF3 i).2 (hF1 hi), ?_⟩
          intro e _ _ hie
          by_contra hoff
          have := cap_inj P y s q k ε hk hε' hwd hwo hoff
          exact hie (this ▸ hi)
      · obtain ⟨w, w1, w2, w3⟩ := hP 0 0 (-(k σ : ℝ) - 1/2)
        have hws : w ∈ slab s k σ := by
          constructor <;> rw [w3] <;> linarith
        refine ⟨w, fun i => ⟨?_, fun hi => Or.inr ⟨σ, hσ, hts, hi, hws⟩⟩⟩
        rintro (h | ⟨e, _, _, hi, h⟩)
        · have := dome_pos P y s h.1
          have := slab_neg s k hws
          linarith
        · rwa [slab_inj s k hk hws h]
    · rintro ⟨w, hw⟩
      by_cases hr : w ∈ dome P y s ∧ P w ∈ region U t'
      · by_cases hoff : ∃ e ∈ C, t ⊆ e ∧ w ∉ off P y s q k ε e
        · obtain ⟨e, he, hte, hwo⟩ := hoff
          suffices σ = e by rwa [this]
          have hd := cap_dist P y s q k ε hr.1 hwo
          obtain ⟨F, hF1, hF2, hF3⟩ := hq e he hte (P w) (by nlinarith [sq_nonneg (y w - k e)])
          ext i
          rw [← hw i]
          constructor
          · rintro (h | ⟨e', _, _, _, h⟩)
            · by_contra hi
              exact hwo (h.2.2.2 e he hte hi)
            · have := dome_pos P y s hr.1
              have := slab_neg s k h
              linarith
          · intro hi
            refine Or.inl ⟨hr.1, hr.2, (hF3 i).2 (hF1 hi), ?_⟩
            intro e' _ _ hie
            by_contra hoff
            have := cap_inj P y s q k ε hk hε' hr.1 hwo hoff
            exact hie (this ▸ hi)
        · push Not at hoff
          refine (hR σ).2 ⟨P w, fun i => ?_⟩
          rw [← hw i]
          constructor
          · exact fun h => Or.inl ⟨hr.1, hr.2, h, fun e he hte _ => hoff e he hte⟩
          · rintro (h | ⟨e', _, _, _, h⟩)
            · exact h.2.2.1
            · have := dome_pos P y s hr.1
              have := slab_neg s k h
              linarith
      · by_cases hs : ∃ e ∈ C, ¬ t ⊆ e ∧ w ∈ slab s k e
        · obtain ⟨e, he, hte, hws⟩ := hs
          suffices σ = e by rwa [this]
          ext i
          rw [← hw i]
          constructor
          · rintro (h | ⟨e', _, _, hi, h⟩)
            · exact absurd ⟨h.1, h.2.1⟩ hr
            · rwa [slab_inj s k hk hws h]
          · exact fun hi => Or.inr ⟨e, he, hte, hi, hws⟩
        · suffices σ = ∅ by rwa [this]
          ext i
          rw [← hw i]
          simp only [Finset.notMem_empty, iff_false]
          rintro (h | ⟨e', he, hte, hi, h⟩)
          · exact hr ⟨h.1, h.2.1⟩
          · exact hs ⟨e', he, hte, h⟩
  have h2 := (hw (d+2) W (isOpen_lift C U t t' P y s q k ε hU) hRW).2.2
  have proj : ∀ σ w, w ∈ region W σ → w ∈ region W t → P w ∈ region U σ ∩ region U t' := by
    intro σ w h3 h4
    rw [hrim] at h4
    exact ⟨((region_lift C U t t' P y s q k ε htt σ h4.1 h4.2).1 h3).1, h4.2⟩
  have hcT : Convex ℝ (region W t) := by
    rw [hrim]
    exact (convex_dome P y s).inter (cT.linear_preimage P)
  obtain ⟨u, hu, v, hv, z, hz, hz'⟩ := h2 hcT
    (convex_lift C U t t' P y s q k ε htt ht hk a cA)
    (convex_lift C U t t' P y s q k ε htt ht hk b cB)
    (convex_lift C U t t' P y s q k ε htt ht hk c cD)
  refine ⟨P u, proj a u hu.1 hu.2, P v, proj c v hv.1 hv.2, P z, ?_, proj b z hz'.1 hz'.2⟩
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hz
  exact ⟨α, β, hα, hβ, hab, by simp⟩

/-- Every code with the empty word has an open realization with convex regions for facets. -/
lemma slabs {n : ℕ} (C : Set (Finset (Fin n))) (h0 : ∅ ∈ C) :
    ∃ U : Fin n → Set (E 2), (∀ i, IsOpen (U i)) ∧ Realizes C U ∧
      ∀ F, IsFacet C F → F.Nonempty → Convex ℝ (region U F) := by
  obtain ⟨P, y, s, hP⟩ := coords 0
  obtain ⟨k, hk⟩ := exists_injective_nat (Finset (Fin n))
  have hpat : ∀ e ∈ C, ∀ w ∈ slab s k e, ∀ i,
      (w ∈ ⋃ c : Finset (Fin n), ⋃ _ : c ∈ C ∧ i ∈ c, slab s k c) ↔ i ∈ e := by
    intro e he w hw i
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨c, hc, h⟩
      rw [slab_inj s k hk hw h]; exact hc.2
    · exact fun hi => ⟨e, ⟨he, hi⟩, hw⟩
  refine ⟨fun i => ⋃ c : Finset (Fin n), ⋃ _ : c ∈ C ∧ i ∈ c, slab s k c, ?_, ?_, ?_⟩
  · exact fun i => isOpen_iUnion fun c => isOpen_iUnion fun _ => isOpen_slab s k c
  · intro σ
    constructor
    · intro hσ
      obtain ⟨w, -, -, w3⟩ := hP 0 0 (-(k σ : ℝ) - 1/2)
      have hws : w ∈ slab s k σ := by
        constructor <;> rw [w3] <;> linarith
      exact ⟨w, hpat σ hσ w hws⟩
    · rintro ⟨w, hw⟩
      by_cases hs : ∃ e ∈ C, w ∈ slab s k e
      · obtain ⟨e, he, hws⟩ := hs
        suffices σ = e by rwa [this]
        ext i
        rw [← hw i, hpat e he w hws i]
      · suffices σ = ∅ by rwa [this]
        ext i
        rw [← hw i]
        simp only [Finset.notMem_empty, iff_false, Set.mem_iUnion]
        rintro ⟨c, hc, h⟩
        exact hs ⟨c, hc.1, h⟩
  · intro F hF hne
    have : region (fun i => ⋃ c : Finset (Fin n), ⋃ _ : c ∈ C ∧ i ∈ c, slab s k c) F
        = slab s k F := by
      ext w
      constructor
      · intro h
        obtain ⟨i, hi⟩ := hne
        have h1 := h i hi
        simp only [Set.mem_iUnion] at h1
        obtain ⟨c, hc, hwc⟩ := h1
        have := hF.2 c hc.1 fun j hj => (hpat c hc.1 w hwc j).1 (h j hj)
        rwa [this] at hwc
      · exact fun h i hi => (hpat F hF.1 w h i).2 hi
    rw [this]
    intro u hu v hv a b ha hb hab
    have : Convex ℝ (Set.Ioo (-(k F : ℝ) - 1) (-(k F : ℝ))) := convex_Ioo _ _
    have h := this hu hv ha hb hab
    simpa [slab] using h

lemma facet_not_rim {n : ℕ} {C : Set (Finset (Fin n))} (h0 : ∅ ∈ C) {a b c F : Finset (Fin n)}
    (hF : IsFacet C F) (hne : F.Nonempty) (hw : IsWheel C a b c F) : False := by
  classical
  obtain ⟨U, hU, hR, hc⟩ := slabs C h0
  have hcF := hc F hF hne
  obtain ⟨-, h2, h3⟩ := hw 2 U hU hR
  have full : ∀ x ∈ region U F, ∀ i, x ∈ U i ↔ i ∈ F := by
    intro x hx i
    have hx3 : (Finset.univ.filter fun i => x ∈ U i) ∈ C := (hR _).2 ⟨x, by simp⟩
    have := hF.2 _ hx3 (fun i hi => by simpa using hx i hi)
    rw [← this]; simp
  have sub : ∀ σ, (∃ x, x ∈ region U σ ∩ region U F) → σ ⊆ F := by
    rintro σ ⟨x, h, h'⟩ i hi
    exact (full x h' i).1 (h i hi)
  have cv : ∀ σ, Convex ℝ (region U σ ∩ region U F) := by
    intro σ
    by_cases h : σ ⊆ F
    · rwa [Set.inter_eq_right.2 (show region U F ⊆ region U σ from fun x hx i hi => hx i (h hi))]
    · have : region U σ ∩ region U F = ∅ := by
        by_contra hh
        exact h (sub σ (Set.nonempty_iff_ne_empty.2 hh))
      rw [this]; exact convex_empty
  obtain ⟨x, hx, v, hv, z, -, hz⟩ := h3 hcF (cv a) (cv b) (cv c)
  have ha := sub a ⟨x, hx⟩
  have hb := sub b ⟨z, hz⟩
  have hd := sub c ⟨v, hv⟩
  rw [Set.eq_empty_iff_forall_notMem] at h2
  exact h2 x ⟨⟨⟨hx.1, fun i hi => hx.2 i (hb hi)⟩, fun i hi => hx.2 i (hd hi)⟩, hx.2⟩


/-- A wheel can be moved to a rim that is the intersection of at least two facets. -/
lemma bubble {n : ℕ} {C : Set (Finset (Fin n))} (h0 : ∅ ∈ C) {a b c t : Finset (Fin n)}
    (hw : IsWheel C a b c t) :
    ∃ t' : Finset (Fin n), IsWheel C a b c t' ∧ ∃ S : Finset (Finset (Fin n)), 2 ≤ S.card ∧
      (∀ F ∈ S, IsFacet C F) ∧ ∀ j, j ∈ t' ↔ ∀ F ∈ S, j ∈ F := by
  classical
  obtain ⟨U, hU, hR, -⟩ := slabs C h0
  have h1 := hw 2 U hU hR
  have ht : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    obtain ⟨x, hx⟩ := h1.1.2.2.2
    have h2 := h1.2.1
    rw [Set.eq_empty_iff_forall_notMem] at h2
    exact h2 x ⟨hx, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  set S : Finset (Finset (Fin n)) := Finset.univ.filter fun F => IsFacet C F ∧ t ⊆ F with hS
  set t' : Finset (Fin n) := Finset.univ.filter fun j => ∀ F ∈ S, j ∈ F with ht'
  have htt : t ⊆ t' := by
    intro i hi
    simp only [ht', hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun F hF => hF.2 hi
  have hSF : ∀ F ∈ S, t' ⊆ F := by
    intro F hF i hi
    simp only [ht', Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi F hF
  have hw' : IsWheel C a b c t' := by
    refine key h0 ht htt ?_ hw
    intro e he hte
    obtain ⟨F, hF, heF⟩ := exists_facet he
    exact ⟨F, hF, heF, hSF F (by simp [hS, hF, hte.trans heF])⟩
  refine ⟨t', hw', S, ?_, fun F hF => (by simpa [hS] using hF : _ ∧ _).1,
    fun j => by simp [ht']⟩
  by_contra hcard
  have hcard : S.card = 0 ∨ S.card = 1 := by omega
  rcases hcard with h | h
  · -- no facet contains `t`: every region of `t` is empty
    have hempty : region U t = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hx3 : (Finset.univ.filter fun i => x ∈ U i) ∈ C := (hR _).2 ⟨x, by simp⟩
      obtain ⟨F, hF, heF⟩ := exists_facet hx3
      have : F ∈ S := by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hF, fun i hi => heF (by simpa using hx i hi)⟩
      rw [Finset.card_eq_zero.1 h] at this
      exact absurd this (Finset.notMem_empty _)
    have h3 := h1.2.2
    simp only [hempty, Set.inter_empty, Set.mem_empty_iff_false, false_and, exists_false] at h3
    exact h3 convex_empty convex_empty convex_empty convex_empty
  · obtain ⟨F, hF⟩ := Finset.card_eq_one.1 h
    have hFS : F ∈ S := by simp [hF]
    have hF1 : IsFacet C F ∧ t ⊆ F := by simpa [hS] using hFS
    have : t' = F := by
      ext j; simp [ht', hF]
    rw [this] at hw'
    exact facet_not_rim h0 hF1.1 (ht.mono hF1.2) hw'

/-! ## The code, with words stored as bit masks -/

def mk (s : Finset (Fin 6)) : ℕ := ∑ i ∈ s, 2 ^ (i : ℕ)
def sb (x w : ℕ) : Bool := x &&& w == x
def CM : List ℕ := [0, 1, 2, 4, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 32, 33,
  34, 36, 37, 38, 39, 40, 41, 44, 45, 48]
def FM : List ℕ := [27, 45, 23, 39, 48]
def RIMS : List ℕ := [19, 7, 37, 9, 3, 5, 1, 16, 32]
def C0 : Set (Finset (Fin 6)) := {s | mk s ∈ CM}

lemma mk_lt : ∀ s : Finset (Fin 6), mk s < 64 := by decide +kernel
lemma br_sub : ∀ s : Finset (Fin 6), ∀ m < 64,
    ((∀ i ∈ s, m.testBit (i : ℕ) = true) ↔ sb (mk s) m = true) := by decide +kernel
lemma br_eq : ∀ s : Finset (Fin 6), ∀ m < 64,
    (∀ i : Fin 6, m.testBit (i : ℕ) = true ↔ i ∈ s) → m = mk s := by decide +kernel
lemma br_bit : ∀ s : Finset (Fin 6), ∀ i : Fin 6, ((mk s).testBit (i : ℕ) = true ↔ i ∈ s) := by
  decide +kernel
lemma cm_lt : ∀ w ∈ CM, w < 64 := by decide
lemma cm_fm : ∀ w ∈ CM, ∃ F ∈ FM, sb w F = true := by decide
lemma fm_cm : ∀ F ∈ FM, F ∈ CM := by decide

lemma sb_bit {x w : ℕ} (h : sb x w = true) (i : ℕ) (hi : x.testBit i = true) :
    w.testBit i = true := by
  have h' : x &&& w = x := by simpa [sb] using h
  have h2 := Nat.testBit_and x w i
  rw [h', hi] at h2
  simpa using h2.symm

lemma sb_trans {x w F : ℕ} (h1 : sb x w = true) (h2 : sb w F = true) : sb x F = true := by
  have a : x &&& w = x := by simpa [sb] using h1
  have b : w &&& F = w := by simpa [sb] using h2
  have : x &&& F = x := by
    calc x &&& F = (x &&& w) &&& F := by rw [a]
      _ = x &&& (w &&& F) := Nat.and_assoc _ _ _
      _ = x := by rw [b, a]
  simpa [sb] using this

/-! ## One-dimensional realizations from zigzag walks -/

abbrev Zig (wl : List ℕ) : Prop := ∀ k < wl.length,
  sb (wl.getD (2 * k) 0) (wl.getD (2 * k + 1) 0) = true ∧
    sb (wl.getD (2 * k + 2) 0) (wl.getD (2 * k + 1) 0) = true
abbrev OkW (wl : List ℕ) : Prop := Zig wl ∧ (∀ w ∈ wl, w ∈ CM) ∧ (∀ c ∈ CM, c ∈ wl)
abbrev PP (wl : List ℕ) (m1 m2 j : ℕ) : Prop :=
  sb m1 (wl.getD j 0) = true ∧ sb m2 (wl.getD j 0) = true
abbrev Ctg (wl : List ℕ) (m1 m2 : ℕ) : Prop :=
  ∀ j1 < wl.length, PP wl m1 m2 j1 → ∀ j3 < wl.length, PP wl m1 m2 j3 → j1 < j3 →
    PP wl m1 m2 (j3 - 1)
abbrev Qt (T x y : ℕ) : Prop := (∃ w ∈ CM, sb x w = true ∧ sb y w = true) ∧
  ∀ w ∈ CM, ¬ (sb x w = true ∧ sb y w = true ∧ sb T w = true)
def ctg3B (wl : List ℕ) (m1 m2 j1 j3 : ℕ) : Bool :=
  decide (PP wl m1 m2 j3 → j1 < j3 → PP wl m1 m2 (j3 - 1))
def ctg2B (wl : List ℕ) (m1 m2 j1 : ℕ) : Bool :=
  decide (∀ j3 < wl.length, ctg3B wl m1 m2 j1 j3 = true)
def ctg1B (wl : List ℕ) (m1 m2 j1 : ℕ) : Bool :=
  decide (PP wl m1 m2 j1 → ctg2B wl m1 m2 j1 = true)
def ctgB (wl : List ℕ) (m1 m2 : ℕ) : Bool :=
  decide (∀ j1 < wl.length, ctg1B wl m1 m2 j1 = true)

lemma ctgB_ok {wl : List ℕ} {m1 m2 : ℕ} (h : ctgB wl m1 m2 = true) : Ctg wl m1 m2 := by
  intro j1 h1 p1 j3 h3 p3 hlt
  have a1 : ctg1B wl m1 m2 j1 = true := of_decide_eq_true h j1 h1
  have a2 : ctg2B wl m1 m2 j1 = true := of_decide_eq_true a1 p1
  have a3 : ctg3B wl m1 m2 j1 j3 = true := of_decide_eq_true a2 j3 h3
  exact of_decide_eq_true a3 p3 hlt
def qtB (T x y : ℕ) : Bool := decide (Qt T x y)
def zigB (wl : List ℕ) : Bool := decide (Zig wl)
def okB (wl : List ℕ) : Bool := zigB wl && decide ((∀ w ∈ wl, w ∈ CM) ∧ (∀ c ∈ CM, c ∈ wl))
abbrev H3 (T : ℕ) (w1 w2 : List ℕ) : Prop :=
  ∀ x < 64, ctgB w1 x T = true ∨
    ∀ y < 64, qtB T x y = true → ctgB w2 x T = true ∧ ctgB w2 y T = true

lemma okB_ok {wl : List ℕ} (h : okB wl = true) : OkW wl := by
  unfold okB at h
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

lemma ctg_full {wl : List ℕ} {m1 m2 : ℕ} (h : Ctg wl m1 m2) {j1 j2 j3 : ℕ}
    (h3 : j3 < wl.length) (p1 : PP wl m1 m2 j1) (p3 : PP wl m1 m2 j3) (h12 : j1 ≤ j2)
    (h23 : j2 ≤ j3) : PP wl m1 m2 j2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h23
  induction d with
  | zero => exact p3
  | succ d ih =>
    have hlt : j1 < j2 + (d + 1) := by omega
    have h4 := h j1 (by omega) p1 _ h3 p3 hlt
    have e : j2 + (d + 1) - 1 = j2 + d := by omega
    rw [e] at h4
    exact ih (by omega) h4 (by omega)

lemma zig_all {wl : List ℕ} (h : Zig wl) (k : ℕ) :
    sb (wl.getD (2 * k) 0) (wl.getD (2 * k + 1) 0) = true ∧
      sb (wl.getD (2 * k + 2) 0) (wl.getD (2 * k + 1) 0) = true := by
  by_cases hk : k < wl.length
  · exact h k hk
  · have e : ∀ j, wl.length ≤ j → wl.getD j 0 = 0 := fun j hj => List.getD_eq_default _ _ hj
    rw [e (2 * k) (by omega), e (2 * k + 1) (by omega), e (2 * k + 2) (by omega)]
    exact ⟨rfl, rfl⟩

noncomputable def idxZ (x : ℝ) : ℤ := 2 * ⌊x⌋ + (if Int.fract x = 0 then 0 else 1)
noncomputable def wd (wl : List ℕ) (x : ℝ) : ℕ := wl.getD (idxZ x).toNat 0
def UU (wl : List ℕ) (i : Fin 6) : Set (E 1) := {v | (wd wl (v 0)).testBit (i : ℕ) = true}

lemma wd_mem {wl : List ℕ} (h : ∀ w ∈ wl, w ∈ CM) (x : ℝ) : wd wl x ∈ CM := by
  unfold wd
  by_cases hj : (idxZ x).toNat < wl.length
  · rw [List.getD_eq_getElem _ _ hj]; exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; decide

lemma idx_half (j : ℕ) : (idxZ ((j : ℝ) / 2)).toNat = j := by
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · have e : (((2 * m : ℕ) : ℝ)) / 2 = ((m : ℤ) : ℝ) := by push_cast; ring
    unfold idxZ
    rw [e, Int.floor_intCast, Int.fract_intCast]
    simp
    omega
  · have e : (((2 * m + 1 : ℕ) : ℝ)) / 2 = ((m : ℤ) : ℝ) + 1 / 2 := by push_cast; ring
    have hf : ⌊((m : ℤ) : ℝ) + 1 / 2⌋ = (m : ℤ) := by
      rw [Int.floor_eq_iff]; constructor <;> norm_num
    have hfr : Int.fract (((m : ℤ) : ℝ) + 1 / 2) ≠ 0 := by
      unfold Int.fract; rw [hf]; norm_num
    unfold idxZ
    rw [e, hf, if_neg hfr]
    omega

lemma idx_mono : Monotone fun x : ℝ => (idxZ x).toNat := by
  intro x y hxy
  apply Int.toNat_le_toNat
  unfold idxZ
  have hf : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy
  rcases hf.lt_or_eq with h | h
  · split_ifs <;> omega
  · by_cases hx : Int.fract x = 0
    · rw [if_pos hx, h]; split_ifs <;> omega
    · have hy : Int.fract y ≠ 0 := by
        intro hy
        have h1 : Int.fract x ≤ Int.fract y := by
          unfold Int.fract; rw [h]; linarith
        have h2 := Int.fract_nonneg x
        exact hx (le_antisymm (hy ▸ h1) h2)
      rw [if_neg hx, if_neg hy, h]

lemma step_bits {wl : List ℕ} (hz : Zig wl) (i : ℕ) (n : ℤ)
    (h : (wl.getD (2 * n).toNat 0).testBit i = true) :
    (wl.getD (2 * n - 1).toNat 0).testBit i = true ∧
      (wl.getD (2 * n + 1).toNat 0).testBit i = true := by
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have e1 : (2 * n - 1).toNat = (2 * n).toNat := by omega
    have e2 : (2 * n + 1).toNat = (2 * n).toNat := by omega
    rw [e1, e2]; exact ⟨h, h⟩
  · subst hn
    have e0 : (2 * (0 : ℤ)).toNat = 0 := by decide
    have e1 : (2 * (0 : ℤ) - 1).toNat = 0 := by decide
    have e2 : (2 * (0 : ℤ) + 1).toNat = 1 := by decide
    rw [e0] at h
    rw [e1, e2]
    exact ⟨h, sb_bit (zig_all hz 0).1 i h⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    have e0 : (2 * ((m : ℤ) + 1)).toNat = 2 * m + 2 := by omega
    have e1 : (2 * ((m : ℤ) + 1) - 1).toNat = 2 * m + 1 := by omega
    have e2 : (2 * ((m : ℤ) + 1) + 1).toNat = 2 * (m + 1) + 1 := by omega
    rw [e0] at h
    rw [e1, e2]
    have z2 := (zig_all hz (m + 1)).1
    rw [show 2 * (m + 1) = 2 * m + 2 by ring] at z2
    refine ⟨sb_bit (zig_all hz m).2 i h, ?_⟩
    rw [show 2 * (m + 1) = 2 * m + 2 by ring]
    exact sb_bit z2 i h

lemma isOpen_UU {wl : List ℕ} (hz : Zig wl) (i : Fin 6) : IsOpen (UU wl i) := by
  have hc : Continuous fun v : E 1 => v 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).continuous
  have key : IsOpen {x : ℝ | (wd wl x).testBit (i : ℕ) = true} := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have hx' : (wl.getD (idxZ x).toNat 0).testBit (i : ℕ) = true := hx
    have hfl := Int.floor_le x
    have hlt := Int.lt_floor_add_one x
    have hsf := Int.self_sub_floor x
    by_cases hfr : Int.fract x = 0
    · have hxn : ((⌊x⌋ : ℤ) : ℝ) = x := by linarith
      have ex : idxZ x = 2 * ⌊x⌋ := by unfold idxZ; rw [if_pos hfr]; ring
      rw [ex] at hx'
      obtain ⟨b1, b2⟩ := step_bits hz i ⌊x⌋ hx'
      refine ⟨Set.Ioo (((⌊x⌋ : ℤ) : ℝ) - 1) (((⌊x⌋ : ℤ) : ℝ) + 1), ?_, isOpen_Ioo,
        ⟨by linarith, by linarith⟩⟩
      intro y hy
      show (wl.getD (idxZ y).toNat 0).testBit (i : ℕ) = true
      rcases lt_trichotomy y x with hyx | hyx | hyx
      · have hfy : ⌊y⌋ = ⌊x⌋ - 1 := by
          rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hy.1]
        have hne : Int.fract y ≠ 0 := by
          intro h0
          have := Int.self_sub_floor y
          rw [hfy, h0] at this; push_cast at this; linarith [hy.1]
        have ey : idxZ y = 2 * ⌊x⌋ - 1 := by unfold idxZ; rw [hfy, if_neg hne]; ring
        rw [ey]; exact b1
      · rw [hyx, ex]; exact hx'
      · have hfy : ⌊y⌋ = ⌊x⌋ := by
          rw [Int.floor_eq_iff]; constructor <;> linarith [hy.2]
        have hne : Int.fract y ≠ 0 := by
          intro h0
          have := Int.self_sub_floor y
          rw [hfy, h0] at this; linarith
        have ey : idxZ y = 2 * ⌊x⌋ + 1 := by unfold idxZ; rw [hfy, if_neg hne]
        rw [ey]; exact b2
    · have hpos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hfr)
      refine ⟨Set.Ioo ((⌊x⌋ : ℤ) : ℝ) (((⌊x⌋ : ℤ) : ℝ) + 1), ?_, isOpen_Ioo,
        ⟨by linarith, by linarith⟩⟩
      intro y hy
      show (wl.getD (idxZ y).toNat 0).testBit (i : ℕ) = true
      have hfy : ⌊y⌋ = ⌊x⌋ := by
        rw [Int.floor_eq_iff]; exact ⟨hy.1.le, hy.2⟩
      have hne : Int.fract y ≠ 0 := by
        intro h0
        have := Int.self_sub_floor y
        rw [hfy, h0] at this; linarith [hy.1]
      have ey : idxZ y = idxZ x := by unfold idxZ; rw [hfy, if_neg hne, if_neg hfr]
      rw [ey]; exact hx'
  exact key.preimage hc

lemma pt_UU {wl : List ℕ} (h : OkW wl) : ∀ w ∈ CM, ∃ v : E 1, wd wl (v 0) = w := by
  intro w hw
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (h.2.2 w hw)
  refine ⟨EuclideanSpace.single 0 ((j : ℝ) / 2), ?_⟩
  have e : (EuclideanSpace.single (0 : Fin 1) ((j : ℝ) / 2) : E 1) 0 = (j : ℝ) / 2 := by simp
  rw [e]
  unfold wd
  rw [idx_half, List.getD_eq_getElem _ _ hj, hje]

lemma real_UU {wl : List ℕ} (h : OkW wl) : Realizes C0 (UU wl) := by
  intro σ
  constructor
  · intro hσ
    obtain ⟨v, hv⟩ := pt_UU h (mk σ) hσ
    refine ⟨v, fun i => ?_⟩
    show (wd wl (v 0)).testBit (i : ℕ) = true ↔ i ∈ σ
    rw [hv]; exact br_bit σ i
  · rintro ⟨v, hv⟩
    have hm := wd_mem h.2.1 (v 0)
    have e : wd wl (v 0) = mk σ := br_eq σ _ (cm_lt _ hm) hv
    show mk σ ∈ CM
    rw [← e]; exact hm

lemma reg_UU {wl : List ℕ} (h : OkW wl) (s : Finset (Fin 6)) (v : E 1) :
    v ∈ region (UU wl) s ↔ sb (mk s) (wd wl (v 0)) = true := by
  rw [← br_sub s _ (cm_lt _ (wd_mem h.2.1 (v 0)))]
  rfl

lemma conv_UU {wl : List ℕ} (h : OkW wl) (a t : Finset (Fin 6)) (ht : mk t ≠ 0)
    (hc : Ctg wl (mk a) (mk t)) : Convex ℝ (region (UU wl) a ∩ region (UU wl) t) := by
  have hS : Convex ℝ {x : ℝ | PP wl (mk a) (mk t) (idxZ x).toNat} := by
    apply Set.OrdConnected.convex
    constructor
    intro x hx z hz y hy
    have lt : ∀ w : ℝ, PP wl (mk a) (mk t) (idxZ w).toNat → (idxZ w).toNat < wl.length := by
      intro w hw
      by_contra hlt
      have h0 := hw.2
      rw [List.getD_eq_default _ _ (not_lt.mp hlt)] at h0
      have h1 : mk t &&& 0 = mk t := by simpa [sb] using h0
      rw [Nat.and_zero] at h1
      exact ht h1.symm
    exact ctg_full hc (lt z hz) hx hz (idx_mono hy.1) (idx_mono hy.2)
  intro u hu v hv p q hp hq hpq
  have hu' : PP wl (mk a) (mk t) (idxZ (u 0)).toNat :=
    ⟨(reg_UU h a u).1 hu.1, (reg_UU h t u).1 hu.2⟩
  have hv' : PP wl (mk a) (mk t) (idxZ (v 0)).toNat :=
    ⟨(reg_UU h a v).1 hv.1, (reg_UU h t v).1 hv.2⟩
  have h3 := hS hu' hv' hp hq hpq
  have e : (p • u + q • v) 0 = p • u 0 + q • v 0 := by simp
  exact ⟨(reg_UU h a _).2 (by rw [e]; exact h3.1), (reg_UU h t _).2 (by rw [e]; exact h3.2)⟩

/-! ## No partial wheel at a max-intersection rim, and the two walks of each rim -/

abbrev lv (t a : ℕ) : Prop := ∃ F ∈ FM, sb a F = true ∧ sb t F = true
abbrev lv2 (t a b : ℕ) : Prop := ∃ F ∈ FM, sb a F = true ∧ sb b F = true ∧ sb t F = true
abbrev pr (a b : ℕ) : Prop := ∃ F ∈ FM, sb a F = true ∧ sb b F = true
abbrev cor (a b c : ℕ) : Prop := ∃ F ∈ FM, sb a F = true ∧ sb b F = true ∧ sb c F = true
abbrev PI (a b c : ℕ) : Prop := ∀ w ∈ CM,
  (sb a w = true → sb b w = true → sb c w = true) ∧
  (sb a w = true → sb c w = true → sb b w = true) ∧
  (sb b w = true → sb c w = true → sb a w = true)

def piB (a b c : ℕ) : Bool := decide (PI a b c)
def np3B (t a b c : ℕ) : Bool :=
  decide (lv t c → cor a b c → ¬ lv2 t a c → ¬ lv2 t b c → piB a b c = false)
def np2aB (t a b : ℕ) : Bool := (List.range 64).all (fun c => np3B t a b c)
def np2B (t a b : ℕ) : Bool :=
  decide (lv t b → pr a b → ¬ lv2 t a b → np2aB t a b = true)

lemma npwB : ∀ t ∈ RIMS, ∀ a < 64, lv t a → ∀ b < 64, np2B t a b = true := by
  decide +kernel

lemma npw : ∀ t ∈ RIMS, ∀ a < 64, lv t a → ∀ b < 64, lv t b → pr a b → ¬ lv2 t a b →
    ∀ c < 64, lv t c → cor a b c → ¬ lv2 t a c → ¬ lv2 t b c → ¬ PI a b c := by
  intro t ht a ha la b hb lb pab n2 c hc lc co n3 n4 hpi
  have h0 : np2aB t a b = true := of_decide_eq_true (npwB t ht a ha la b hb) lb pab n2
  have h1 : np3B t a b c = true := List.all_eq_true.1 h0 c (List.mem_range.2 hc)
  have h2 : piB a b c = false := of_decide_eq_true h1 lc co n3 n4
  have h3 : piB a b c = true := decide_eq_true hpi
  rw [h2] at h3
  exact Bool.false_ne_true h3

lemma fin_step {wl : List ℕ} (h : OkW wl) {a b c t : Finset (Fin 6)} (hT : mk t ∈ RIMS)
    (W : IsWheelOf (UU wl) a b c t) (ct : Ctg wl (mk t) (mk t))
    (ga : Ctg wl (mk a) (mk t)) (gb : Ctg wl (mk b) (mk t)) (gc : Ctg wl (mk c) (mk t)) :
    False := by
  have ht0 : mk t ≠ 0 := by
    intro e; rw [e] at hT; revert hT; decide
  obtain ⟨⟨eAB, eAD, eBD, x0, hx0⟩, hii, hiii⟩ := W
  have R := fun s v => reg_UU h s v
  have cT : Convex ℝ (region (UU wl) t) := by
    have h5 := conv_UU h t t ht0 ct
    rwa [Set.inter_self] at h5
  obtain ⟨x, hx, y, hy, p, -, hp⟩ :=
    hiii cT (conv_UU h a t ht0 ga) (conv_UU h b t ht0 gb) (conv_UU h c t ht0 gc)
  have fac : ∀ v : E 1, ∃ F ∈ FM, sb (wd wl (v 0)) F = true :=
    fun v => cm_fm _ (wd_mem h.2.1 _)
  have no2 : ∀ (s1 s2 : Finset (Fin 6)), region (UU wl) s1 ∩ region (UU wl) s2 ⊆
      region (UU wl) a ∩ region (UU wl) b ∩ region (UU wl) c →
      ¬ ∃ F ∈ FM, sb (mk s1) F = true ∧ sb (mk s2) F = true ∧ sb (mk t) F = true := by
    rintro s1 s2 hsub ⟨F, hF, f1, f2, f3⟩
    obtain ⟨v, rfl⟩ := pt_UU h F (fm_cm F hF)
    have hv := hsub ⟨(R s1 v).2 f1, (R s2 v).2 f2⟩
    have h6 : v ∈ (∅ : Set (E 1)) := hii.subset ⟨hv, (R t v).2 f3⟩
    exact h6
  have lvx : ∀ (s : Finset (Fin 6)) (v : E 1), v ∈ region (UU wl) s ∩ region (UU wl) t →
      ∃ F ∈ FM, sb (mk s) F = true ∧ sb (mk t) F = true := by
    intro s v hv
    obtain ⟨F, hF, hF'⟩ := fac v
    exact ⟨F, hF, sb_trans ((R s v).1 hv.1) hF', sb_trans ((R t v).1 hv.2) hF'⟩
  obtain ⟨F0, hF0, hF0'⟩ := fac x0
  have pi : PI (mk a) (mk b) (mk c) := by
    intro w hw
    obtain ⟨v, rfl⟩ := pt_UU h w hw
    exact ⟨fun h1 h2 => (R c v).1 (eAB.subset ⟨(R a v).2 h1, (R b v).2 h2⟩).2,
      fun h1 h2 => (R b v).1 (eAD.subset ⟨(R a v).2 h1, (R c v).2 h2⟩).1.2,
      fun h1 h2 => (R a v).1 (eBD.subset ⟨(R b v).2 h1, (R c v).2 h2⟩).1.1⟩
  exact npw _ hT _ (mk_lt a) (lvx a x hx) _ (mk_lt b) (lvx b p hp)
    ⟨F0, hF0, sb_trans ((R a x0).1 hx0.1.1) hF0', sb_trans ((R b x0).1 hx0.1.2) hF0'⟩
    (no2 a b eAB.subset) _ (mk_lt c) (lvx c y hy)
    ⟨F0, hF0, sb_trans ((R a x0).1 hx0.1.1) hF0', sb_trans ((R b x0).1 hx0.1.2) hF0',
      sb_trans ((R c x0).1 hx0.2) hF0'⟩
    (no2 a c eAD.subset) (no2 b c eBD.subset) pi

lemma qsymm {T x y : ℕ} (h : Qt T x y) : Qt T y x := by
  obtain ⟨⟨w, hw, h1, h2⟩, h3⟩ := h
  exact ⟨⟨w, hw, h2, h1⟩, fun w hw hh => h3 w hw ⟨hh.2.1, hh.1, hh.2.2⟩⟩

theorem rim_no_wheel (t : Finset (Fin 6)) (w1 w2 : List ℕ) (hT : mk t ∈ RIMS)
    (o1 : okB w1 = true) (o2 : okB w2 = true) (k1 : ctgB w1 (mk t) (mk t) = true)
    (k2 : ctgB w2 (mk t) (mk t) = true)
    (h3 : H3 (mk t) w1 w2) (a b c : Finset (Fin 6)) : ¬ IsWheel C0 a b c t := by
  intro hw
  have h1 := okB_ok o1
  have h2 := okB_ok o2
  have c1 : Ctg w1 (mk t) (mk t) := ctgB_ok k1
  have c2 : Ctg w2 (mk t) (mk t) := ctgB_ok k2
  have W1 := hw 1 (UU w1) (isOpen_UU h1.1) (real_UU h1)
  have W2 := hw 1 (UU w2) (isOpen_UU h2.1) (real_UU h2)
  have R := fun s v => reg_UU h1 s v
  obtain ⟨x0, hx0⟩ := W1.1.2.2.2
  have qq : ∀ (s1 s2 : Finset (Fin 6)), x0 ∈ region (UU w1) s1 → x0 ∈ region (UU w1) s2 →
      region (UU w1) s1 ∩ region (UU w1) s2 ⊆
        region (UU w1) a ∩ region (UU w1) b ∩ region (UU w1) c →
      Qt (mk t) (mk s1) (mk s2) := by
    intro s1 s2 m1 m2 hsub
    refine ⟨⟨wd w1 (x0 0), wd_mem h1.2.1 _, (R s1 x0).1 m1, (R s2 x0).1 m2⟩, ?_⟩
    rintro w hw' ⟨f1, f2, f3⟩
    obtain ⟨v, rfl⟩ := pt_UU h1 w hw'
    have hv := hsub ⟨(R s1 v).2 f1, (R s2 v).2 f2⟩
    have h6 : v ∈ (∅ : Set (E 1)) := W1.2.1.subset ⟨hv, (R t v).2 f3⟩
    exact h6
  have qab := qq a b hx0.1.1 hx0.1.2 W1.1.1.subset
  have qac := qq a c hx0.1.1 hx0.2 W1.1.2.1.subset
  have qbc := qq b c hx0.1.2 hx0.2 W1.1.2.2.1.subset
  have ma := mk_lt a
  have mb := mk_lt b
  have mc := mk_lt c
  have D : ∀ {x y : ℕ}, Qt (mk t) x y → qtB (mk t) x y = true := fun h => decide_eq_true h
  have O : ∀ {wl : List ℕ} {x : ℕ}, ctgB wl x (mk t) = true → Ctg wl x (mk t) :=
    fun h => ctgB_ok h
  rcases h3 _ ma with ga | ga
  · rcases h3 _ mb with gb | gb
    · rcases h3 _ mc with gc | gc
      · exact fin_step h1 hT W1 c1 (O ga) (O gb) (O gc)
      · exact fin_step h2 hT W2 c2 (O (gc _ ma (D (qsymm qac))).2) (O (gc _ mb (D (qsymm qbc))).2)
          (O (gc _ ma (D (qsymm qac))).1)
    · exact fin_step h2 hT W2 c2 (O (gb _ ma (D (qsymm qab))).2) (O (gb _ ma (D (qsymm qab))).1)
        (O (gb _ mc (D qbc)).2)
  · exact fin_step h2 hT W2 c2 (O (ga _ mb (D qab)).1) (O (ga _ mb (D qab)).2)
      (O (ga _ mc (D qac)).2)

lemma h0C : (∅ : Finset (Fin 6)) ∈ C0 := by
  show mk ∅ ∈ CM
  decide

lemma facet_mask : ∀ F : Finset (Fin 6), mk F ∈ CM →
    (∀ c : Finset (Fin 6), mk c ∈ CM → F ⊆ c → c = F) → mk F ∈ FM := by decide +kernel

def FS : Finset (Finset (Fin 6)) := {{0, 1, 3, 4}, {0, 2, 3, 5}, {0, 1, 2, 4}, {0, 1, 2, 5}, {4, 5}}

lemma fm_fs : ∀ F : Finset (Fin 6), mk F ∈ FM → F ∈ FS := by decide +kernel

lemma rims_of : ∀ t : Finset (Fin 6),
    (∃ F1 ∈ FS, ∃ F2 ∈ FS, F1 ≠ F2 ∧ t ⊆ F1 ∧ t ⊆ F2) →
    (∀ j, (∀ F ∈ FS, t ⊆ F → j ∈ F) → j ∈ t) → mk t ∈ 0 :: RIMS := by decide +kernel

lemma mk_zero : ∀ s : Finset (Fin 6), mk s = 0 → s = ∅ := by decide +kernel

def wA19 : List ℕ := [0, 27, 19, 23, 0, 1, 0, 2, 0, 4, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 12, 0, 16, 0, 17, 0, 18, 0, 20, 0, 22, 0, 24, 0, 25, 0, 26, 0, 32, 0, 33, 0, 34, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 41, 0, 44, 0, 45, 0, 48, 0]
def wB19 : List ℕ := [0, 27, 19, 23, 0, 1, 0, 2, 0, 4, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 12, 0, 16, 0, 17, 0, 18, 0, 20, 0, 22, 0, 24, 0, 25, 0, 26, 0, 32, 0, 33, 0, 34, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 41, 0, 44, 0, 45, 0, 48, 0]
def wA7 : List ℕ := [0, 23, 7, 39, 0, 1, 0, 2, 0, 4, 0, 6, 0, 8, 0, 9, 0, 10, 0, 12, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 22, 0, 24, 0, 25, 0, 26, 0, 27, 0, 32, 0, 33, 0, 34, 0, 36, 0, 37, 0, 38, 0, 40, 0, 41, 0, 44, 0, 45, 0, 48, 0]
def wB7 : List ℕ := [0, 23, 7, 39, 0, 1, 0, 2, 0, 4, 0, 6, 0, 8, 0, 9, 0, 10, 0, 12, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 22, 0, 24, 0, 25, 0, 26, 0, 27, 0, 32, 0, 33, 0, 34, 0, 36, 0, 37, 0, 38, 0, 40, 0, 41, 0, 44, 0, 45, 0, 48, 0]
def wA37 : List ℕ := [0, 45, 37, 39, 0, 1, 0, 2, 0, 4, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 12, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 32, 0, 33, 0, 34, 0, 36, 0, 38, 0, 40, 0, 41, 0, 44, 0, 48, 0]
def wB37 : List ℕ := [0, 45, 37, 39, 0, 1, 0, 2, 0, 4, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 12, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 32, 0, 33, 0, 34, 0, 36, 0, 38, 0, 40, 0, 41, 0, 44, 0, 48, 0]
def wA9 : List ℕ := [0, 27, 25, 25, 9, 41, 41, 45, 0, 1, 0, 2, 0, 4, 0, 6, 0, 7, 0, 8, 0, 10, 0, 12, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 22, 0, 23, 0, 24, 0, 26, 0, 32, 0, 33, 0, 34, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 44, 0, 48, 0]
def wB9 : List ℕ := [0, 27, 25, 25, 9, 41, 41, 45, 0, 1, 0, 2, 0, 4, 0, 6, 0, 7, 0, 8, 0, 10, 0, 12, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 22, 0, 23, 0, 24, 0, 26, 0, 32, 0, 33, 0, 34, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 44, 0, 48, 0]
def wA3 : List ℕ := [0, 27, 19, 23, 7, 39, 0, 1, 0, 2, 0, 4, 0, 6, 0, 8, 0, 9, 0, 10, 0, 12, 0, 16, 0, 17, 0, 18, 0, 20, 0, 22, 0, 24, 0, 25, 0, 26, 0, 32, 0, 33, 0, 34, 0, 36, 0, 37, 0, 38, 0, 40, 0, 41, 0, 44, 0, 45, 0, 48, 0]
def wB3 : List ℕ := [0, 27, 19, 23, 7, 39, 0, 1, 0, 2, 0, 4, 0, 6, 0, 8, 0, 9, 0, 10, 0, 12, 0, 16, 0, 17, 0, 18, 0, 20, 0, 22, 0, 24, 0, 25, 0, 26, 0, 32, 0, 33, 0, 34, 0, 36, 0, 37, 0, 38, 0, 40, 0, 41, 0, 44, 0, 45, 0, 48, 0]
def wA5 : List ℕ := [0, 45, 37, 39, 7, 23, 0, 1, 0, 2, 0, 4, 0, 6, 0, 8, 0, 9, 0, 10, 0, 12, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 22, 0, 24, 0, 25, 0, 26, 0, 27, 0, 32, 0, 33, 0, 34, 0, 36, 0, 38, 0, 40, 0, 41, 0, 44, 0, 48, 0]
def wB5 : List ℕ := [0, 45, 37, 39, 7, 23, 0, 1, 0, 2, 0, 4, 0, 6, 0, 8, 0, 9, 0, 10, 0, 12, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 22, 0, 24, 0, 25, 0, 26, 0, 27, 0, 32, 0, 33, 0, 34, 0, 36, 0, 38, 0, 40, 0, 41, 0, 44, 0, 48, 0]
def wA1 : List ℕ := [0, 23, 19, 27, 25, 25, 17, 17, 1, 7, 1, 9, 1, 33, 33, 41, 41, 45, 37, 39, 0, 2, 0, 4, 0, 6, 0, 8, 0, 10, 0, 12, 0, 16, 0, 18, 0, 20, 0, 22, 0, 24, 0, 26, 0, 32, 0, 34, 0, 36, 0, 38, 0, 40, 0, 44, 0, 48, 0]
def wB1 : List ℕ := [0, 23, 19, 27, 25, 25, 17, 17, 1, 7, 1, 9, 1, 33, 33, 41, 41, 45, 37, 39, 0, 2, 0, 4, 0, 6, 0, 8, 0, 10, 0, 12, 0, 16, 0, 18, 0, 20, 0, 22, 0, 24, 0, 26, 0, 32, 0, 34, 0, 36, 0, 38, 0, 40, 0, 44, 0, 48, 0]
def wA16 : List ℕ := [0, 20, 20, 22, 22, 23, 19, 19, 17, 25, 25, 27, 26, 26, 24, 24, 16, 18, 16, 48, 0, 1, 0, 2, 0, 4, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 12, 0, 32, 0, 33, 0, 34, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 41, 0, 44, 0, 45, 0]
def wB16 : List ℕ := [0, 17, 17, 25, 25, 27, 19, 23, 22, 22, 18, 26, 24, 24, 16, 20, 16, 48, 0, 1, 0, 2, 0, 4, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 12, 0, 32, 0, 33, 0, 34, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 41, 0, 44, 0, 45, 0]
def wA32 : List ℕ := [0, 34, 34, 38, 38, 39, 37, 37, 33, 41, 41, 45, 44, 44, 40, 40, 32, 36, 32, 48, 0, 1, 0, 2, 0, 4, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 12, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0]
def wB32 : List ℕ := [0, 33, 33, 41, 41, 45, 37, 39, 38, 38, 36, 44, 40, 40, 32, 34, 32, 48, 0, 1, 0, 2, 0, 4, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 12, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0]

lemma walks : ∀ T ∈ RIMS, ∃ w1 w2 : List ℕ,
    okB w1 = true ∧ okB w2 = true ∧ ctgB w1 T T = true ∧ ctgB w2 T T = true ∧ H3 T w1 w2 := by
  intro T hT
  simp only [RIMS, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨wA19, wB19, by decide +kernel⟩
  · exact ⟨wA7, wB7, by decide +kernel⟩
  · exact ⟨wA37, wB37, by decide +kernel⟩
  · exact ⟨wA9, wB9, by decide +kernel⟩
  · exact ⟨wA3, wB3, by decide +kernel⟩
  · exact ⟨wA5, wB5, by decide +kernel⟩
  · exact ⟨wA1, wB1, by decide +kernel⟩
  · exact ⟨wA16, wB16, by decide +kernel⟩
  · exact ⟨wA32, wB32, by decide +kernel⟩

theorem no_wheel (a b c t : Finset (Fin 6)) : ¬ IsWheel C0 a b c t := by
  intro hw
  obtain ⟨t', hw', S, hS2, hSF, hSt⟩ := bubble h0C hw
  have hsub : ∀ F ∈ S, F ∈ FS := by
    intro F hF
    exact fm_fs F (facet_mask F (hSF F hF).1 (fun c hc hFc => (hSF F hF).2 c hc hFc))
  obtain ⟨F1, hF1, F2, hF2, hne⟩ := Finset.one_lt_card.1 hS2
  have hr := rims_of t' ⟨F1, hsub F1 hF1, F2, hsub F2 hF2, hne,
    fun j hj => (hSt j).1 hj F1 hF1, fun j hj => (hSt j).1 hj F2 hF2⟩
    (fun j hj => (hSt j).2 fun F hF => hj F (hsub F hF) fun i hi => (hSt i).1 hi F hF)
  rcases List.mem_cons.1 hr with h | h
  · have h7 := mk_zero t' h
    subst h7
    obtain ⟨U, hU, hR, -⟩ := slabs C0 h0C
    have h1 := hw' 2 U hU hR
    obtain ⟨x, hx⟩ := h1.1.2.2.2
    have h2 := h1.2.1
    rw [Set.eq_empty_iff_forall_notMem] at h2
    exact h2 x ⟨hx, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  · obtain ⟨w1, w2, o1, o2, k1, k2, k3⟩ := walks _ h
    exact rim_no_wheel t' w1 w2 h o1 o2 k1 k2 k3 a b c hw'

/-! ## No local obstruction -/

lemma six : ∀ c : Finset (Fin 6), mk c ∈ CM → ∀ σ : Finset (Fin 6), σ ⊆ c → σ.Nonempty →
    mk σ ∉ CM → σ ∈ ({{0, 1}, {0, 1, 3}, {0, 1, 5}, {0, 2}, {0, 2, 3}, {0, 2, 4}} :
      Finset (Finset (Fin 6))) := by decide +kernel

/-- A link that collapses a dominated vertex `u` onto `v` and is then a cone over `w`
is contractible. -/
lemma collapse (σ : Finset (Fin 6)) (u v w : Fin 6) (huv : u ≠ v) (hv : v ∉ σ) (hw : w ∉ σ)
    (hne : ∃ c : Finset (Fin 6), mk c ∈ CM ∧ σ ⊆ c)
    (d1 : ∀ c : Finset (Fin 6), mk c ∈ CM → σ ⊆ c → u ∈ c →
      ∃ c' : Finset (Fin 6), mk c' ∈ CM ∧ c ⊆ c' ∧ v ∈ c')
    (d2 : ∀ c : Finset (Fin 6), mk c ∈ CM → σ ⊆ c →
      ∃ c' : Finset (Fin 6), mk c' ∈ CM ∧ σ ⊆ c' ∧ w ∈ c' ∧ (∀ i ∈ c, i ≠ u → i ∈ c') ∧
        (u ∈ c → v ∈ c')) :
    ContractibleSpace (linkSpace C0 σ) := by
  classical
  let g : ℝ → ℝ → (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun l m x i =>
    (1 - m) * (x i + l * x u * ((if i = v then 1 else 0) - (if i = u then 1 else 0)))
      + m * (if i = w then 1 else 0)
  have gi : ∀ l m x i, g l m x i = (1 - m) * (x i + l * x u *
      ((if i = v then 1 else 0) - (if i = u then 1 else 0))) + m * (if i = w then 1 else 0) :=
    fun l m x i => rfl
  have mem : ∀ (l m : ℝ), 0 ≤ l → l ≤ 1 → 0 ≤ m → m ≤ 1 → (m = 0 ∨ l = 1) →
      ∀ x ∈ linkSpace C0 σ, g l m x ∈ linkSpace C0 σ := by
    rintro l m hl0 hl1 hm0 hm1 hlm x ⟨hx0, hx1, c, hc, hσc, hsup⟩
    have hxu := hx0 u
    have yi : ∀ i, 0 ≤ x i + l * x u *
        ((if i = v then (1 : ℝ) else 0) - (if i = u then 1 else 0)) := by
      intro i
      have hxi := hx0 i
      by_cases hiv : i = v
      · have hiu : i ≠ u := fun e => huv (e.symm.trans hiv)
        rw [if_pos hiv, if_neg hiu]
        nlinarith [mul_nonneg hl0 hxu]
      · by_cases hiu : i = u
        · rw [if_neg hiv, if_pos hiu, hiu]
          nlinarith [mul_le_of_le_one_left hxu hl1]
        · rw [if_neg hiv, if_neg hiu]
          simpa using hxi
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [gi]
      have hw1 : (0 : ℝ) ≤ (if i = w then 1 else 0) := by split_ifs <;> norm_num
      exact add_nonneg (mul_nonneg (by linarith) (yi i)) (mul_nonneg hm0 hw1)
    · have e1 : ∑ i : Fin 6, (if i = v then (1 : ℝ) else 0) = 1 := by simp
      have e2 : ∑ i : Fin 6, (if i = u then (1 : ℝ) else 0) = 1 := by simp
      have e3 : ∑ i : Fin 6, (if i = w then (1 : ℝ) else 0) = 1 := by simp
      have e4 : ∀ i, g l m x i = (1 - m) * x i + ((1 - m) * (l * x u)) *
          (if i = v then 1 else 0) - ((1 - m) * (l * x u)) * (if i = u then 1 else 0)
          + m * (if i = w then 1 else 0) := by
        intro i; rw [gi]; ring
      simp only [e4]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2, e3, hx1]
      ring
    · rcases hlm with rfl | rfl
      · by_cases hu0 : x u = 0
        · refine ⟨c, hc, hσc, fun i hi => hsup i ?_⟩
          intro h0; apply hi; rw [gi, h0, hu0]; ring
        · obtain ⟨c', hc', hcc', hvc'⟩ := d1 c hc hσc (hsup u hu0).1
          refine ⟨c', hc', hσc.trans hcc', fun i hi => ?_⟩
          by_cases hiv : i = v
          · exact hiv ▸ ⟨hvc', hv⟩
          · have hxi : x i ≠ 0 := by
              intro h0; apply hi; rw [gi, h0, if_neg hiv]
              by_cases hiu : i = u
              · exact absurd (hiu ▸ h0) hu0
              · rw [if_neg hiu]; ring
            exact ⟨hcc' (hsup i hxi).1, (hsup i hxi).2⟩
      · obtain ⟨c', hc', hσc', hwc', hall, huv'⟩ := d2 c hc hσc
        refine ⟨c', hc', hσc', fun i hi => ?_⟩
        by_cases hiw : i = w
        · exact hiw ▸ ⟨hwc', hw⟩
        · by_cases hiv : i = v
          · by_cases hu0 : x u = 0
            · have hxi : x i ≠ 0 := by
                intro h0; apply hi; rw [gi, h0, hu0, if_neg hiw]; ring
              have hiu : i ≠ u := fun e => huv (e.symm.trans hiv)
              exact ⟨hall i (hsup i hxi).1 hiu, (hsup i hxi).2⟩
            · exact hiv ▸ ⟨huv' (hsup u hu0).1, hv⟩
          · by_cases hiu : i = u
            · exfalso; apply hi; rw [gi, if_neg hiw, if_neg hiv, if_pos hiu, hiu]; ring
            · have hxi : x i ≠ 0 := by
                intro h0; apply hi; rw [gi, h0, if_neg hiw, if_neg hiv, if_neg hiu]; ring
              exact ⟨hall i (hsup i hxi).1 hiu, (hsup i hxi).2⟩
  obtain ⟨c0, hc0, hσc0⟩ := hne
  have base : (fun i : Fin 6 => if i = w then (1 : ℝ) else 0) ∈ linkSpace C0 σ := by
    obtain ⟨c', hc', hσc', hwc', -, -⟩ := d2 c0 hc0 hσc0
    refine ⟨fun i => ?_, by simp, c', hc', hσc', fun i hi => ?_⟩
    · show (0 : ℝ) ≤ if i = w then 1 else 0
      split_ifs <;> norm_num
    by_cases hiw : i = w
    · exact hiw ▸ ⟨hwc', hw⟩
    · exact absurd (if_neg hiw) hi
  have z1 : min (1 : ℝ) (2 * 0) = 0 := by norm_num
  have z2 : max (0 : ℝ) (2 * 0 - 1) = 0 := by norm_num
  have o1 : min (1 : ℝ) (2 * 1) = 1 := by norm_num
  have o2 : max (0 : ℝ) (2 * 1 - 1) = 1 := by norm_num
  have hs : Continuous fun p : unitInterval × linkSpace C0 σ => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hl : Continuous fun p : unitInterval × linkSpace C0 σ => min 1 (2 * (p.1 : ℝ)) :=
    continuous_const.min (continuous_const.mul hs)
  have hm : Continuous fun p : unitInterval × linkSpace C0 σ => max 0 (2 * (p.1 : ℝ) - 1) :=
    continuous_const.max ((continuous_const.mul hs).sub continuous_const)
  have hxi : ∀ i, Continuous fun p : unitInterval × linkSpace C0 σ => (p.2 : Fin 6 → ℝ) i :=
    fun i => (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨_, base⟩, ⟨?_⟩⟩
  refine
    { toFun := fun p => ⟨g (min 1 (2 * (p.1 : ℝ))) (max 0 (2 * (p.1 : ℝ) - 1)) p.2.1,
        mem _ _ (le_min zero_le_one (by linarith [p.1.2.1])) (min_le_left _ _) (le_max_left _ _)
          (max_le zero_le_one (by linarith [p.1.2.2]))
          (by
            rcases le_total (2 * (p.1 : ℝ)) 1 with h | h
            · exact Or.inl (max_eq_left (by linarith))
            · exact Or.inr (min_eq_left h)) _ p.2.2⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    simp only [gi]
    exact ((continuous_const.sub hm).mul ((hxi i).add ((hl.mul (hxi u)).mul continuous_const))).add
      (hm.mul continuous_const)
  · intro x
    apply Subtype.ext
    funext i
    show g (min 1 (2 * ((0 : unitInterval) : ℝ))) (max 0 (2 * ((0 : unitInterval) : ℝ) - 1)) x.1 i
      = x.1 i
    rw [Set.Icc.coe_zero, z1, z2, gi]; ring
  · intro x
    apply Subtype.ext
    funext i
    show g (min 1 (2 * ((1 : unitInterval) : ℝ))) (max 0 (2 * ((1 : unitInterval) : ℝ) - 1)) x.1 i
      = if i = w then (1 : ℝ) else 0
    rw [Set.Icc.coe_one, o1, o2, gi]; ring

theorem nlo : NoLocalObstruction C0 := by
  intro σ hne hface hnc
  by_contra hσ
  obtain ⟨c, hc, hσc⟩ := hface
  have h6 := six c hc σ hσc hne hσ
  apply hnc
  have hne' : ∃ c : Finset (Fin 6), mk c ∈ CM ∧ σ ⊆ c := ⟨c, hc, hσc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at h6
  rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact collapse _ 5 2 4 (by decide) (by decide) (by decide) hne' (by decide +kernel)
      (by decide +kernel)
  · exact collapse _ 0 4 4 (by decide) (by decide) (by decide) hne' (by decide +kernel)
      (by decide +kernel)
  · exact collapse _ 0 2 2 (by decide) (by decide) (by decide) hne' (by decide +kernel)
      (by decide +kernel)
  · exact collapse _ 4 1 5 (by decide) (by decide) (by decide) hne' (by decide +kernel)
      (by decide +kernel)
  · exact collapse _ 0 5 5 (by decide) (by decide) (by decide) hne' (by decide +kernel)
      (by decide +kernel)
  · exact collapse _ 0 1 1 (by decide) (by decide) (by decide) hne' (by decide +kernel)
      (by decide +kernel)

/-! ## The code is not convex -/

lemma v1 : ∀ σ : Finset (Fin 6), mk σ ∈ CM → 0 ∈ σ → 1 ∈ σ → 2 ∉ σ → 4 ∈ σ := by decide +kernel
lemma v2 : ∀ σ : Finset (Fin 6), mk σ ∈ CM → 0 ∈ σ → 2 ∈ σ → 1 ∉ σ → 5 ∈ σ := by decide +kernel
lemma v3 : ∀ σ : Finset (Fin 6), mk σ ∈ CM → 0 ∈ σ → 1 ∈ σ → 2 ∈ σ → 3 ∉ σ := by decide +kernel
lemma v4 : ∀ σ : Finset (Fin 6), mk σ ∈ CM → 0 ∈ σ → 4 ∈ σ → 5 ∉ σ := by decide +kernel

theorem not_convex : ¬ IsConvexCode C0 := by
  rintro ⟨d, U, hC, hU⟩
  have word : ∀ v, ∃ σ : Finset (Fin 6), mk σ ∈ CM ∧ ∀ i, v ∈ U i ↔ i ∈ σ := by
    classical
    intro v
    refine ⟨Finset.univ.filter fun i => v ∈ U i, ?_, fun i => by simp⟩
    exact (hC _).2 ⟨v, fun i => by simp⟩
  have point : ∀ σ : Finset (Fin 6), mk σ ∈ CM → ∃ v, ∀ i, v ∈ U i ↔ i ∈ σ :=
    fun σ h => (hC σ).1 h
  obtain ⟨c, hc⟩ := point {0, 1, 3, 4} (by decide)
  obtain ⟨d', hd⟩ := point {0, 2, 3, 5} (by decide)
  obtain ⟨x, hx⟩ := point {0, 1, 2} (by decide)
  obtain ⟨e, he⟩ := point {4, 5} (by decide)
  refine NCQ.criterion (Z := U 0) (A := U 1) (B := U 2) (G := U 3) (P := U 4) (Q := U 5)
    (hU _).1 (hU _).1 (hU _).1 (hU _).1 (hU _).1
    (hU _).2 (hU _).2 (hU _).2 (hU _).2 (hU _).2 (hU _).2 ?_ ?_ ?_ ?_
    (c := c) (d := d') (x := x) (e := e)
    ((hc _).2 (by decide)) ((hc _).2 (by decide)) ((hc _).2 (by decide))
    ((hd _).2 (by decide)) ((hd _).2 (by decide)) ((hd _).2 (by decide))
    ((hx _).2 (by decide)) ((hx _).2 (by decide)) ((hx _).2 (by decide))
    ((he _).2 (by decide)) ((he _).2 (by decide))
  all_goals
    intro v
    obtain ⟨σ, hσ, h⟩ := word v
    simp only [h]
  · exact v1 σ hσ
  · exact v2 σ hσ
  · exact v3 σ hσ
  · exact v4 σ hσ

end OMA_H_O

open OMA_H_O OMA.S_neural_code_obstructions_and_wheels_suffice in
/-- The six-neuron code `C0` has no local obstruction and no wheel, but it is not convex. -/
theorem OMA.disproof :
    ¬ (type_of% @OMA.S_neural_code_obstructions_and_wheels_suffice.main) := by
  intro h
  exact not_convex (h 6 C0 h0C nlo no_wheel)
