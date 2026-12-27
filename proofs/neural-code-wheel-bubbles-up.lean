import OMAStatements.S_neural_code_wheel_bubbles_up
import Mathlib

namespace OMA_H_O
open scoped RealInnerProductSpace

/-- The exact membership patterns of the regions, including that of a point
outside all regions when the empty word belongs to the code. -/
def Realizes {n d : ℕ} (C : Set (Finset (Fin n)))
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ σ : Finset (Fin n), σ ∈ C ↔
    ∃ x : EuclideanSpace ℝ (Fin d), ∀ i, x ∈ U i ↔ i ∈ σ

/-- The intersection of the regions indexed by a subset of neurons.
The empty intersection is the whole space. -/
def region {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ : Finset (Fin n)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i ∈ σ, x ∈ U i}

/-- Conditions W(i), W(ii) and W(iii) of Definition 3.1 of Ruys de Perez et al.
The segment condition is conditional on convexity of four particular intersections. -/
def IsWheelOf {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (a b c t : Finset (Fin n)) : Prop :=
  let A := region U a
  let B := region U b
  let D := region U c
  let T := region U t
  let core := A ∩ B ∩ D
  (A ∩ B = core ∧ A ∩ D = core ∧ B ∩ D = core ∧ core.Nonempty) ∧
  core ∩ T = ∅ ∧
  (Convex ℝ T → Convex ℝ (A ∩ T) → Convex ℝ (B ∩ T) → Convex ℝ (D ∩ T) →
    ∃ x ∈ A ∩ T, ∃ y ∈ D ∩ T, (segment ℝ x y ∩ (B ∩ T)).Nonempty)

/-- A wheel of the code must work for every realization by open sets.
The realization itself need not be convex. -/
def IsWheel {n : ℕ} (C : Set (Finset (Fin n))) (a b c t : Finset (Fin n)) : Prop :=
  ∀ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))),
    (∀ i, IsOpen (U i)) → Realizes C U → IsWheelOf U a b c t

/-- A facet of the neural complex is an inclusion-maximal word of the code. -/
def IsFacet {n : ℕ} (C : Set (Finset (Fin n))) (F : Finset (Fin n)) : Prop :=
  F ∈ C ∧ ∀ c ∈ C, F ⊆ c → c = F

/-- Membership in the rim is equivalent to membership in every selected facet. -/
def IsMaxIntersection {n : ℕ} (C : Set (Finset (Fin n))) (t : Finset (Fin n)) : Prop :=
  ∃ S : Finset (Finset (Fin n)), 2 ≤ S.card ∧ (∀ F ∈ S, IsFacet C F) ∧
    ∀ j, j ∈ t ↔ ∀ F ∈ S, j ∈ F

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

lemma region_eq {n d : ℕ} (U : Fin n → Set (E d)) (σ : Finset (Fin n)) :
    OMA.S_neural_code_wheel_bubbles_up.region U σ = region U σ := by
  ext x; simp [region, OMA.S_neural_code_wheel_bubbles_up.region]

/-- The wheels of the statement are the wheels used here. -/
lemma isWheel_iff {n : ℕ} (C : Finset (Finset (Fin n))) (a b c t : Finset (Fin n)) :
    OMA.S_neural_code_wheel_bubbles_up.IsWheel C a b c t ↔
      IsWheel (C : Set (Finset (Fin n))) a b c t := by
  have key : ∀ (d : ℕ) (U : Fin n → Set (E d)),
      OMA.S_neural_code_wheel_bubbles_up.IsWheelOf U a b c t ↔ IsWheelOf U a b c t := by
    intro d U
    simp only [OMA.S_neural_code_wheel_bubbles_up.IsWheelOf, IsWheelOf, region_eq, and_imp]
  constructor
  · exact fun h d U hU hR => (key d U).1 (h d U ⟨hU, fun σ => by simpa using hR σ⟩)
  · exact fun h d U hR => (key d U).2 (h d U hR.1 fun σ => by simpa using hR.2 σ)

/-- The conjecture for the definitions above. -/
theorem bubbles {n : ℕ} (C : Set (Finset (Fin n))) (h0 : ∅ ∈ C)
    (h : ∃ a b c t : Finset (Fin n), IsWheel C a b c t) :
    ∃ a b c t : Finset (Fin n), IsWheel C a b c t ∧ IsMaxIntersection C t := by
  classical
  obtain ⟨a, b, c, t, hw⟩ := h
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
  refine ⟨a, b, c, t', hw', S, ?_, fun F hF => (by simpa [hS] using hF : _ ∧ _).1,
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

end OMA_H_O

open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_neural_code_wheel_bubbles_up.main := by
  rintro n C h0 ⟨a, b, c, t, hw⟩
  obtain ⟨a', b', c', t', hw', S, hS, hF, ht⟩ := bubbles (C : Set (Finset (Fin n)))
    (by simpa using h0) ⟨a, b, c, t, (isWheel_iff C a b c t).1 hw⟩
  refine ⟨a', b', c', t', (isWheel_iff C a' b' c' t').2 hw', S, hS, fun F hFS => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hF F hFS
    exact ⟨by simpa using h1, fun e he hle => (h2 e (by simpa using he) hle).le⟩
  · ext j
    rw [ht j, Finset.mem_inf]
    rfl
