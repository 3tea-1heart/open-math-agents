import OMAStatements.S_mo_137884_c2

open OMA.S_mo_137884_c2

namespace OMA.P_mo_137884_c2

/-- The strip swept by a planar set moving by `-w`. -/
def sweep (Q : Set (ℝ × ℝ)) (w : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ q ∈ Q, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = q - s • w}

lemma ext_left {Q : Set (ℝ × ℝ)} (w : ℝ × ℝ) (hQ : Convex ℝ Q) {q : ℝ × ℝ}
    (hq : q ∈ Set.extremePoints ℝ Q) (h : ∀ t : ℝ, 0 < t → q + t • w ∉ Q) :
    q ∈ Set.extremePoints ℝ (sweep Q w) := by
  rw [mem_extremePoints_iff_left] at hq ⊢
  refine ⟨⟨q, hq.1, 0, le_rfl, zero_le_one, by simp⟩, ?_⟩
  rintro _ ⟨q1, h1, s1, hs1, _, rfl⟩ _ ⟨q2, h2, s2, hs2, _, rfl⟩ ⟨a, b, ha, hb, hab, he⟩
  have hc : q + (a * s1 + b * s2) • w = a • q1 + b • q2 := by
    rw [← he]; module
  have hm : a • q1 + b • q2 ∈ Q := hQ h1 h2 ha.le hb.le hab
  have h0 : a * s1 + b * s2 = 0 := by
    by_contra hne
    exact h _ (lt_of_le_of_ne (by positivity) (Ne.symm hne)) (hc ▸ hm)
  have e1 : s1 = 0 := by
    have := mul_nonneg ha.le hs1
    have := mul_nonneg hb.le hs2
    have h3 : a * s1 = 0 := by linarith
    simpa [ha.ne'] using h3
  rw [h0, zero_smul, add_zero] at hc
  have := hq.2 q1 h1 q2 h2 ⟨a, b, ha, hb, hab, hc.symm⟩
  rw [e1, this]; simp

lemma sweep_flip (Q : Set (ℝ × ℝ)) (w : ℝ × ℝ) :
    sweep Q w = (fun x => x - w) '' sweep Q (-w) := by
  ext x
  constructor
  · rintro ⟨q, hq, s, h0, h1, rfl⟩
    exact ⟨q - (1 - s) • (-w), ⟨q, hq, 1 - s, by linarith, by linarith, rfl⟩, by module⟩
  · rintro ⟨_, ⟨q, hq, s, h0, h1, rfl⟩, rfl⟩
    exact ⟨q, hq, 1 - s, by linarith, by linarith, by module⟩

lemma ext_right {Q : Set (ℝ × ℝ)} (w : ℝ × ℝ) (hQ : Convex ℝ Q) {q : ℝ × ℝ}
    (hq : q ∈ Set.extremePoints ℝ Q) (h : ∀ t : ℝ, 0 < t → q - t • w ∉ Q) :
    q - w ∈ Set.extremePoints ℝ (sweep Q w) := by
  have h1 := ext_left (-w) hQ hq (fun t ht => by
    have := h t ht
    rwa [smul_neg, ← sub_eq_add_neg])
  rw [mem_extremePoints_iff_left] at h1 ⊢
  rw [sweep_flip]
  refine ⟨⟨q, h1.1, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨a, b, ha, hb, hab, he⟩
  have := h1.2 x hx y hy ⟨a, b, ha, hb, hab, by
    have h2 : a • x + b • y - (a + b) • w = q - w := by rw [← he]; module
    rw [hab, one_smul] at h2
    exact sub_left_injective h2⟩
  simp [this]

lemma ext_sweep {Q : Set (ℝ × ℝ)} {w : ℝ × ℝ} (hw : w ≠ 0) (hQ : Convex ℝ Q) :
    Set.extremePoints ℝ (sweep Q w) =
      {q ∈ Set.extremePoints ℝ Q | ∀ t : ℝ, 0 < t → q + t • w ∉ Q} ∪
      (fun x => x - w) '' {q ∈ Set.extremePoints ℝ Q | ∀ t : ℝ, 0 < t → q - t • w ∉ Q} := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_extremePoints_iff_left] at hx
    obtain ⟨⟨q, hq, s, h0, h1, rfl⟩, hx⟩ := hx
    have mem0 : ∀ y ∈ Q, y ∈ sweep Q w := fun y hy => ⟨y, hy, 0, le_rfl, zero_le_one, by simp⟩
    have mem1 : ∀ y ∈ Q, y - w ∈ sweep Q w := fun y hy => ⟨y, hy, 1, zero_le_one, le_rfl, by simp⟩
    rcases eq_or_lt_of_le h0 with rfl | h0
    · left
      simp only [zero_smul, sub_zero] at hx ⊢
      refine ⟨?_, ?_⟩
      · rw [mem_extremePoints_iff_left]
        exact ⟨hq, fun y hy z hz h => hx y (mem0 y hy) z (mem0 z hz) h⟩
      · intro t ht hmem
        have := hx _ (mem0 _ hmem) _ (mem1 q hq) ⟨1 / (1 + t), t / (1 + t), by positivity,
          by positivity, by field_simp, by
            ext <;> simp <;> field_simp <;> ring⟩
        have h3 : t • w = 0 := by simpa using this
        rcases smul_eq_zero.1 h3 with h | h
        · exact ht.ne' h
        · exact hw h
    rcases eq_or_lt_of_le h1 with rfl | h1
    · right
      simp only [one_smul] at hx ⊢
      refine ⟨q, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_extremePoints_iff_left]
        refine ⟨hq, ?_⟩
        rintro y hy z hz ⟨a, b, ha, hb, hab, he⟩
        have := hx _ (mem1 y hy) _ (mem1 z hz) ⟨a, b, ha, hb, hab, by
          have h2 : a • (y - w) + b • (z - w) = a • y + b • z - (a + b) • w := by module
          rw [h2, he, hab, one_smul]⟩
        exact sub_left_injective this
      · intro t ht hmem
        have := hx _ (mem1 _ hmem) _ (mem0 q hq) ⟨1 / (1 + t), t / (1 + t), by positivity,
          by positivity, by field_simp, by
            ext <;> simp <;> field_simp <;> ring⟩
        have h3 : t • w = 0 := by
          have h4 := sub_left_injective this
          simpa using h4
        rcases smul_eq_zero.1 h3 with h | h
        · exact ht.ne' h
        · exact hw h
    · exfalso
      have := hx _ (mem0 q hq) _ (mem1 q hq) ⟨1 - s, s, by linarith, h0, by ring, by module⟩
      have h3 : s • w = 0 := by
        have h4 : q - (q - s • w) = 0 := by rw [← this]; simp
        simpa using h4
      rcases smul_eq_zero.1 h3 with h | h
      · exact h0.ne' h
      · exact hw h
  · rintro x (⟨hx, h⟩ | ⟨q, ⟨hq, h⟩, rfl⟩)
    · exact ext_left w hQ hx h
    · exact ext_right w hQ hq h

/-- A planar convex set with `p` extreme points sweeps out a set with `p + 2` extreme points. -/
lemma ncard_sweep {Q : Set (ℝ × ℝ)} {w : ℝ × ℝ} (hw : w ≠ 0) (hQ : Convex ℝ Q)
    (hfin : (Set.extremePoints ℝ Q).Finite) {a b : ℝ × ℝ} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b)
    (hA : ∀ q ∈ Q, q ≠ a → w.2 * q.1 - w.1 * q.2 < w.2 * a.1 - w.1 * a.2)
    (hB : ∀ q ∈ Q, q ≠ b → w.2 * b.1 - w.1 * b.2 < w.2 * q.1 - w.1 * q.2) :
    (Set.extremePoints ℝ (sweep Q w)).ncard = (Set.extremePoints ℝ Q).ncard + 2 := by
  have key : ∀ q ∈ Set.extremePoints ℝ Q, ∀ t s : ℝ, 0 < t → 0 < s → q + t • w ∈ Q →
      q - s • w ∈ Q → False := by
    intro q hq t s ht hs h1 h2
    rw [mem_extremePoints_iff_left] at hq
    have := hq.2 _ h1 _ h2 ⟨s / (s + t), t / (s + t), by positivity, by positivity,
      by field_simp, by ext <;> simp <;> field_simp <;> ring⟩
    have h3 : t • w = 0 := by simpa using this
    rcases smul_eq_zero.1 h3 with h | h
    · exact ht.ne' h
    · exact hw h
  have haE : a ∈ Set.extremePoints ℝ Q := by
    rw [mem_extremePoints_iff_left]
    refine ⟨ha, ?_⟩
    rintro x hx y hy ⟨c, d, hc, hd, hcd, he⟩
    by_contra hne
    have h1 := hA x hx hne
    have h2 : w.2 * y.1 - w.1 * y.2 ≤ w.2 * a.1 - w.1 * a.2 := by
      by_cases h : y = a
      · rw [h]
      · exact (hA y hy h).le
    have e1 : a.1 = c * x.1 + d * y.1 := by rw [← he]; simp
    have e2 : a.2 = c * x.2 + d * y.2 := by rw [← he]; simp
    have h3 := mul_lt_mul_of_pos_left h1 hc
    have h4 := mul_le_mul_of_nonneg_left h2 hd.le
    have h5 : c * (w.2 * x.1 - w.1 * x.2) + d * (w.2 * y.1 - w.1 * y.2) =
      w.2 * a.1 - w.1 * a.2 := by rw [e1, e2]; ring
    have h6 : (c + d) * (w.2 * a.1 - w.1 * a.2) = w.2 * a.1 - w.1 * a.2 := by rw [hcd, one_mul]
    nlinarith
  have hbE : b ∈ Set.extremePoints ℝ Q := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hb, ?_⟩
    rintro x hx y hy ⟨c, d, hc, hd, hcd, he⟩
    by_contra hne
    have h1 := hB x hx hne
    have h2 : w.2 * b.1 - w.1 * b.2 ≤ w.2 * y.1 - w.1 * y.2 := by
      by_cases h : y = b
      · rw [h]
      · exact (hB y hy h).le
    have e1 : b.1 = c * x.1 + d * y.1 := by rw [← he]; simp
    have e2 : b.2 = c * x.2 + d * y.2 := by rw [← he]; simp
    have h3 := mul_lt_mul_of_pos_left h1 hc
    have h4 := mul_le_mul_of_nonneg_left h2 hd.le
    have h5 : c * (w.2 * x.1 - w.1 * x.2) + d * (w.2 * y.1 - w.1 * y.2) =
      w.2 * b.1 - w.1 * b.2 := by rw [e1, e2]; ring
    have h6 : (c + d) * (w.2 * b.1 - w.1 * b.2) = w.2 * b.1 - w.1 * b.2 := by rw [hcd, one_mul]
    nlinarith
  have hline : ∀ (q : ℝ × ℝ) (t : ℝ), t ≠ 0 → q + t • w ≠ q := by
    intro q t ht h
    have h3 : t • w = 0 := by simpa using h
    rcases smul_eq_zero.1 h3 with h | h
    · exact ht h
    · exact hw h
  have hAt : ∀ t : ℝ, t ≠ 0 → a + t • w ∉ Q := by
    intro t ht h
    have := hA _ h (hline a t ht)
    simp at this
    nlinarith
  have hBt : ∀ t : ℝ, t ≠ 0 → b + t • w ∉ Q := by
    intro t ht h
    have := hB _ h (hline b t ht)
    simp at this
    nlinarith
  rw [ext_sweep hw hQ]
  set A := {q ∈ Set.extremePoints ℝ Q | ∀ t : ℝ, 0 < t → q + t • w ∉ Q} with hAdef
  set B := {q ∈ Set.extremePoints ℝ Q | ∀ t : ℝ, 0 < t → q - t • w ∉ Q} with hBdef
  have fA : A.Finite := hfin.subset fun x hx => hx.1
  have fB : B.Finite := hfin.subset fun x hx => hx.1
  have hdisj : Disjoint A ((fun x => x - w) '' B) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨q, hq, rfl⟩
    apply h.2 1 one_pos
    simpa using hq.1.1
  have hU : A ∪ B = Set.extremePoints ℝ Q := by
    apply Set.Subset.antisymm
    · rintro x (h | h) <;> exact h.1
    · intro x hx
      by_contra hne
      simp only [Set.mem_union, not_or] at hne
      obtain ⟨h1, h2⟩ := hne
      have h1' : ∃ t : ℝ, 0 < t ∧ x + t • w ∈ Q := by
        by_contra hh; push Not at hh; exact h1 ⟨hx, hh⟩
      have h2' : ∃ t : ℝ, 0 < t ∧ x - t • w ∈ Q := by
        by_contra hh; push Not at hh; exact h2 ⟨hx, hh⟩
      obtain ⟨t, ht, h1'⟩ := h1'
      obtain ⟨s, hs, h2'⟩ := h2'
      exact key x hx t s ht hs h1' h2'
  have hI : A ∩ B = {a, b} := by
    apply Set.Subset.antisymm
    · rintro q ⟨hqA, hqB⟩
      by_contra hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
      have h1 := hA q hqA.1.1 hne.1
      have h2 := hB q hqA.1.1 hne.2
      set la := w.2 * a.1 - w.1 * a.2 with hla
      set lb := w.2 * b.1 - w.1 * b.2 with hlb
      set lq := w.2 * q.1 - w.1 * q.2 with hlq
      have hpos : 0 < la - lb := by linarith
      set c := (lq - lb) / (la - lb) with hc
      set d := (la - lq) / (la - lb) with hd
      have hc0 : 0 < c := div_pos (by linarith) hpos
      have hd0 : 0 < d := div_pos (by linarith) hpos
      have hcd : c + d = 1 := by rw [hc, hd]; field_simp; ring
      have hr : c • a + d • b ∈ Q := hQ ha hb hc0.le hd0.le hcd
      have hlr : c * la + d * lb = lq := by rw [hc, hd]; field_simp; ring
      have hker : w.2 * ((c * a.1 + d * b.1) - q.1) = w.1 * ((c * a.2 + d * b.2) - q.2) := by
        rw [hla, hlb, hlq] at hlr; linarith
      obtain ⟨t, ht⟩ : ∃ t : ℝ, c • a + d • b = q + t • w := by
        by_cases h0 : w.1 = 0
        · have h0' : w.2 ≠ 0 := fun h => hw (Prod.ext h0 h)
          refine ⟨((c * a.2 + d * b.2) - q.2) / w.2, ?_⟩
          rw [h0, zero_mul] at hker
          have := (mul_eq_zero.1 hker).resolve_left h0'
          ext
          · simp [h0]; linarith
          · simp; field_simp; ring
        · refine ⟨((c * a.1 + d * b.1) - q.1) / w.1, ?_⟩
          ext
          · simp; field_simp; ring
          · simp; field_simp; linarith
      rcases lt_trichotomy t 0 with h | h | h
      · refine hqB.2 (-t) (by linarith) ?_
        rw [neg_smul, sub_neg_eq_add, ← ht]; exact hr
      · rw [h, zero_smul, add_zero] at ht
        have h3 := (mem_extremePoints.1 hqA.1).2 a ha b hb ⟨c, d, hc0, hd0, hcd, ht⟩
        exact hab (h3.1.trans h3.2.symm)
      · exact hqA.2 t h (ht ▸ hr)
    · rintro q (rfl | rfl)
      · exact ⟨⟨haE, fun t ht => hAt t ht.ne'⟩, ⟨haE, fun t ht => by
          have := hAt (-t) (by linarith [ht] |> fun h : -t < 0 => h.ne)
          rwa [neg_smul, ← sub_eq_add_neg] at this⟩⟩
      · exact ⟨⟨hbE, fun t ht => hBt t ht.ne'⟩, ⟨hbE, fun t ht => by
          have := hBt (-t) (by linarith [ht] |> fun h : -t < 0 => h.ne)
          rwa [neg_smul, ← sub_eq_add_neg] at this⟩⟩
  rw [Set.ncard_union_eq hdisj fA (fB.image _),
    Set.ncard_image_of_injective _ sub_left_injective,
    ← Set.ncard_union_add_ncard_inter A B fA fB, hU, hI, Set.ncard_pair hab]

lemma ncard_image_ext {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (g : E →ₗ[ℝ] F) (hg : Function.Injective g) (R : Set E) :
    (Set.extremePoints ℝ (g '' R)).ncard = (Set.extremePoints ℝ R).ncard := by
  have : Set.extremePoints ℝ (g '' R) = g '' Set.extremePoints ℝ R := by
    ext y
    constructor
    · intro h
      rw [mem_extremePoints_iff_left] at h
      obtain ⟨⟨x, hx, rfl⟩, h⟩ := h
      refine ⟨x, ?_, rfl⟩
      rw [mem_extremePoints_iff_left]
      refine ⟨hx, ?_⟩
      rintro y hy z hz ⟨a, b, ha, hb, hab, he⟩
      exact hg (h _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ ⟨a, b, ha, hb, hab, by rw [← he]; simp⟩)
    · rintro ⟨x, h, rfl⟩
      rw [mem_extremePoints_iff_left] at h ⊢
      refine ⟨⟨x, h.1, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ ⟨a, b, ha, hb, hab, he⟩
      rw [h.2 y hy z hz ⟨a, b, ha, hb, hab, hg (by rw [← he]; simp)⟩]
  rw [this, Set.ncard_image_of_injective _ hg]

/-- The prism of height one over a planar set. -/
def prism (Q : Set (ℝ × ℝ)) : Set E3 := {x | (x 0, x 1) ∈ Q ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}

/-- Coordinates of three-space, as a linear map. -/
noncomputable def J : (ℝ × ℝ) × ℝ →ₗ[ℝ] E3 where
  toFun x := !₂[x.1.1, x.1.2, x.2]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

@[simp] lemma J0 (x) : J x 0 = x.1.1 := rfl
@[simp] lemma J1 (x) : J x 1 = x.1.2 := rfl
@[simp] lemma J2 (x) : J x 2 = x.2 := rfl

lemma prism_eq (Q : Set (ℝ × ℝ)) : prism Q = J '' (Q ×ˢ Set.Icc (0 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨h, h0, h1⟩
    refine ⟨((x 0, x 1), x 2), ⟨h, h0, h1⟩, ?_⟩
    ext i; fin_cases i <;> rfl
  · rintro ⟨y, ⟨h, h0, h1⟩, rfl⟩
    exact ⟨h, h0, h1⟩

lemma finrank_two {F : Set E3} {u e : E3} (hu : u ∈ vectorSpan ℝ F) (he : e ∈ vectorSpan ℝ F)
    (hi : LinearIndependent ℝ ![u, e])
    (h : ∀ x ∈ F, ∀ y ∈ F, ∃ s t : ℝ, x - y = s • u + t • e) :
    vectorSpan ℝ F = Submodule.span ℝ {u, e} ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2 := by
  have h1 : vectorSpan ℝ F = Submodule.span ℝ {u, e} := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨s, t, hst⟩ := h x hx y hy
      exact Submodule.mem_span_pair.2 ⟨s, t, hst.symm⟩
    · rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact hu
      · exact he
  refine ⟨h1, ?_⟩
  have h2 := finrank_span_eq_card hi
  have h3 : Set.range ![u, e] = {u, e} := by
    ext x; simp [eq_comm, or_comm]
  rw [h3] at h2
  rw [h1]
  simpa using h2

/-- The linear functional with coordinates `α, β, γ`. -/
noncomputable def fl (α β γ : ℝ) : E3 →L[ℝ] ℝ :=
  α • EuclideanSpace.proj 0 + β • EuclideanSpace.proj 1 + γ • EuclideanSpace.proj 2

lemma fl_apply (α β γ : ℝ) (x : E3) : fl α β γ x = α * x 0 + β * x 1 + γ * x 2 := by
  simp [fl]

lemma exposed_of {P : Set E3} {l : E3 →L[ℝ] ℝ} {M : ℝ} (h : ∀ x ∈ P, l x ≤ M)
    (h' : ∃ x ∈ P, l x = M) : IsExposed ℝ P {x ∈ P | l x = M} := by
  intro _
  refine ⟨l, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨hx, fun y hy => by rw [he]; exact h y hy⟩
  · rintro ⟨hx, he⟩
    obtain ⟨y, hy, hM⟩ := h'
    exact ⟨hx, le_antisymm (h x hx) (hM ▸ he y hy)⟩

lemma side_face {Q : Set (ℝ × ℝ)} {α β M : ℝ} (hαβ : α ≠ 0 ∨ β ≠ 0) {a a' : ℝ × ℝ}
    (ha : a ∈ Q) (ha' : a' ∈ Q) (hne : a ≠ a') (h : ∀ q ∈ Q, α * q.1 + β * q.2 ≤ M)
    (e : α * a.1 + β * a.2 = M) (e' : α * a'.1 + β * a'.2 = M) {v : E3}
    (hv : α * v 0 + β * v 1 = 0) : ParallelToFace (prism Q) v := by
  have hr : ∀ d1 d2 : ℝ, α * d1 + β * d2 = 0 →
      ∃ s : ℝ, d1 = s * (a.1 - a'.1) ∧ d2 = s * (a.2 - a'.2) := by
    intro d1 d2 hd
    have hz : α * (a.1 - a'.1) + β * (a.2 - a'.2) = 0 := by linarith
    have hdet : d1 * (a.2 - a'.2) = d2 * (a.1 - a'.1) := by
      rcases hαβ with h0 | h0
      · apply mul_left_cancel₀ h0; linear_combination (a.2 - a'.2) * hd - d2 * hz
      · apply mul_left_cancel₀ h0; linear_combination -(a.1 - a'.1) * hd + d1 * hz
    by_cases h1 : a.1 - a'.1 = 0
    · have h2 : a.2 - a'.2 ≠ 0 := fun h2 => hne (Prod.ext (by linarith) (by linarith))
      refine ⟨d2 / (a.2 - a'.2), ?_, by field_simp⟩
      rw [h1, mul_zero] at hdet ⊢
      exact (mul_eq_zero.1 hdet).resolve_right h2
    · exact ⟨d1 / (a.1 - a'.1), by field_simp, by field_simp; linarith⟩
  have hF := exposed_of (P := prism Q) (l := fl α β 0) (M := M)
    (fun x hx => by rw [fl_apply]; have := h _ hx.1; simp at this; linarith)
    ⟨J (a, 0), ⟨ha, by simp⟩, by rw [fl_apply]; simp [e]⟩
  set F := {x ∈ prism Q | fl α β 0 x = M} with hFdef
  have m1 : J (a, 0) ∈ F := ⟨⟨ha, by simp⟩, by rw [fl_apply]; simp [e]⟩
  have m2 : J (a', 0) ∈ F := ⟨⟨ha', by simp⟩, by rw [fl_apply]; simp [e']⟩
  have m3 : J (a, 1) ∈ F := ⟨⟨ha, by simp⟩, by rw [fl_apply]; simp [e]⟩
  have hu := vsub_mem_vectorSpan ℝ m1 m2
  have he := vsub_mem_vectorSpan ℝ m3 m1
  rw [vsub_eq_sub] at hu he
  have hcomb : ∀ x : E3, α * x 0 + β * x 1 = 0 →
      ∃ s t : ℝ, x = s • (J (a, 0) - J (a', 0)) + t • (J (a, 1) - J (a, 0)) := by
    intro x hx
    obtain ⟨s, h1, h2⟩ := hr _ _ hx
    refine ⟨s, x 2, ?_⟩
    ext i; fin_cases i
    · simpa using h1
    · simpa using h2
    · simp
  have h2 := finrank_two hu he (by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrArg (fun x : E3 => x 0) hst
    have h1 := congrArg (fun x : E3 => x 1) hst
    have h2 := congrArg (fun x : E3 => x 2) hst
    simp at h0 h1 h2
    refine ⟨?_, h2⟩
    by_contra hs
    exact hne (Prod.ext (by linarith [h0.resolve_left hs]) (by linarith [h1.resolve_left hs])))
    (fun x hx y hy => hcomb _ (by
      have h1 := hx.2
      have h2 := hy.2
      rw [fl_apply] at h1 h2
      simp; linarith))
  refine ⟨F, ⟨hF, h2.2⟩, ?_⟩
  rw [h2.1]
  obtain ⟨s, t, hst⟩ := hcomb v hv
  exact Submodule.mem_span_pair.2 ⟨s, t, hst.symm⟩

lemma bottom_face {Q : Set (ℝ × ℝ)} (h0 : ((0 : ℝ), (0 : ℝ)) ∈ Q) (h1 : ((1 : ℝ), (1 : ℝ)) ∈ Q)
    (h2 : ((2 : ℝ), (4 : ℝ)) ∈ Q) {v : E3} (hv : v 2 = 0) : ParallelToFace (prism Q) v := by
  have hF := exposed_of (P := prism Q) (l := fl 0 0 (-1)) (M := 0)
    (fun x hx => by rw [fl_apply]; have := hx.2.1; linarith)
    ⟨J ((0, 0), 0), ⟨h0, by simp⟩, by rw [fl_apply]; simp⟩
  set F := {x ∈ prism Q | fl 0 0 (-1) x = 0} with hFdef
  have m0 : J ((0, 0), 0) ∈ F := ⟨⟨h0, by simp⟩, by rw [fl_apply]; simp⟩
  have m1 : J ((1, 1), 0) ∈ F := ⟨⟨h1, by simp⟩, by rw [fl_apply]; simp⟩
  have m2 : J ((2, 4), 0) ∈ F := ⟨⟨h2, by simp⟩, by rw [fl_apply]; simp⟩
  have hu := vsub_mem_vectorSpan ℝ m1 m0
  have he := vsub_mem_vectorSpan ℝ m2 m0
  rw [vsub_eq_sub] at hu he
  have hcomb : ∀ x : E3, x 2 = 0 → ∃ s t : ℝ, x =
      s • (J ((1, 1), 0) - J ((0, 0), 0)) + t • (J ((2, 4), 0) - J ((0, 0), 0)) := by
    intro x hx
    refine ⟨2 * x 0 - x 1, (x 1 - x 0) / 2, ?_⟩
    ext i; fin_cases i
    · simp; ring
    · simp; ring
    · simpa using hx
  have h2 := finrank_two hu he (by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrArg (fun x : E3 => x 0) hst
    have h1 := congrArg (fun x : E3 => x 1) hst
    simp at h0 h1
    constructor <;> linarith)
    (fun x hx y hy => hcomb _ (by
      have h1 := hx.2
      have h2 := hy.2
      rw [fl_apply] at h1 h2
      simp; linarith))
  refine ⟨F, ⟨hF, h2.2⟩, ?_⟩
  rw [h2.1]
  obtain ⟨s, t, hst⟩ := hcomb v hv
  exact Submodule.mem_span_pair.2 ⟨s, t, hst.symm⟩

/-- Projecting a prism along `v` amounts to sweeping the base. -/
lemma shadow_ncard (Q : Set (ℝ × ℝ)) (v : E3) (hv : v 2 ≠ 0) :
    (Set.extremePoints ℝ (shadow (prism Q) v)).ncard =
      (Set.extremePoints ℝ (sweep Q (v 0 / v 2, v 1 / v 2))).ncard := by
  set w : ℝ × ℝ := (v 0 / v 2, v 1 / v 2) with hw
  let f : E3 →ₗ[ℝ] (ℝ ∙ v)ᗮ := ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto : E3 →L[ℝ] (ℝ ∙ v)ᗮ)
  have hfv : f v = 0 := Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero v
  let g : ℝ × ℝ →ₗ[ℝ] (ℝ ∙ v)ᗮ := f ∘ₗ J ∘ₗ LinearMap.inl ℝ (ℝ × ℝ) ℝ
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have h1 : J (q, 0) ∈ ((ℝ ∙ v)ᗮ)ᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.1 hq
    rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    have h2 := congrArg (fun x : E3 => x 2) hc
    simp [hv] at h2
    rw [h2, zero_smul] at hc
    have h3 := congrArg (fun x : E3 => x 0) hc
    have h4 := congrArg (fun x : E3 => x 1) hc
    simp at h3 h4
    exact Prod.ext h3.symm h4.symm
  have hfJ : ∀ q s, f (J (q, s)) = g (q - s • w) := by
    intro q s
    have h1 : J (q, s) = J (q - s • w, 0) + (s / v 2) • v := by
      ext i; fin_cases i
      · simp [hw]; field_simp; ring
      · simp [hw]; field_simp; ring
      · simp [hv]
    rw [h1, map_add, map_smul, hfv, smul_zero, add_zero]
    rfl
  have : shadow (prism Q) v = g '' sweep Q w := by
    have h0 : shadow (prism Q) v = f '' prism Q := rfl
    rw [h0, prism_eq]
    ext y
    constructor
    · rintro ⟨_, ⟨⟨q, s⟩, ⟨hq, h0, h1⟩, rfl⟩, rfl⟩
      exact ⟨q - s • w, ⟨q, hq, s, h0, h1, rfl⟩, (hfJ q s).symm⟩
    · rintro ⟨_, ⟨q, hq, s, h0, h1, rfl⟩, rfl⟩
      exact ⟨J (q, s), ⟨(q, s), ⟨hq, h0, h1⟩, rfl⟩, hfJ q s⟩
  rw [this, ncard_image_ext g hg]

/-- Vertices on a parabola. -/
def pts (p : ℕ) : Set (ℝ × ℝ) := (fun i : ℕ => ((i : ℝ), (i : ℝ) ^ 2)) '' Set.Iio p

lemma pts_inj : Function.Injective (fun i : ℕ => ((i : ℝ), (i : ℝ) ^ 2)) := by
  intro i j h
  have := congrArg Prod.fst h
  simpa using this

lemma hull_le {S : Set (ℝ × ℝ)} (α β M : ℝ) (h : ∀ q ∈ S, α * q.1 + β * q.2 ≤ M) :
    ∀ q ∈ convexHull ℝ S, α * q.1 + β * q.2 ≤ M := by
  have hc : Convex ℝ {q : ℝ × ℝ | α * q.1 + β * q.2 ≤ M} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
    simp
    linarith
  exact fun q hq => convexHull_min h hc hq

lemma ext_pts (p : ℕ) : Set.extremePoints ℝ (convexHull ℝ (pts p)) = pts p := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  rintro _ ⟨i, hi, rfl⟩
  have hc : Convex ℝ {q : ℝ × ℝ | q = ((i : ℝ), (i : ℝ) ^ 2) ∨
      2 * (i : ℝ) * q.1 - q.2 < (i : ℝ) ^ 2} := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha
    · have : b = 1 := by linarith
      subst this; simpa using hy
    rcases eq_or_lt_of_le hb with rfl | hb
    · have : a = 1 := by linarith
      subst this; simpa using hx
    have hb' : b = 1 - a := by linarith
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · left; rw [← add_smul, hab, one_smul]
    · right
      have h2 := mul_lt_mul_of_pos_left hy hb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      subst hb'; nlinarith
    · right
      have h1 := mul_lt_mul_of_pos_left hx ha
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      subst hb'; nlinarith
    · right
      have h1 := mul_lt_mul_of_pos_left hx ha
      have h2 := mul_lt_mul_of_pos_left hy hb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      subst hb'; nlinarith
  have hsub := convexHull_min (s := pts p) (by
    rintro _ ⟨j, _, rfl⟩
    by_cases h : j = i
    · left; rw [h]
    · right
      have h1 : (j : ℝ) - i ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
      have h2 := sq_pos_of_ne_zero h1
      simp only
      nlinarith) hc
  rw [mem_extremePoints_iff_left]
  refine ⟨subset_convexHull ℝ _ ⟨i, hi, rfl⟩, ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, hab, he⟩
  rcases hsub hx with h | h
  · exact h
  · exfalso
    have h1 := mul_lt_mul_of_pos_left h ha
    have h2 : b * (2 * (i : ℝ) * y.1 - y.2) ≤ b * (i : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hb.le
      rcases hsub hy with rfl | h
      · simp only; nlinarith
      · exact h.le
    have e1 : a * x.1 + b * y.1 = i := by simpa using congrArg Prod.fst he
    have e2 : a * x.2 + b * y.2 = (i : ℝ) ^ 2 := by simpa using congrArg Prod.snd he
    have h3 : a * (i : ℝ) ^ 2 + b * (i : ℝ) ^ 2 = (i : ℝ) ^ 2 := by rw [← add_mul, hab, one_mul]
    have h4 : a * (2 * (i : ℝ) * x.1 - x.2) + b * (2 * (i : ℝ) * y.1 - y.2) = (i : ℝ) ^ 2 := by
      have : a * (2 * (i : ℝ) * x.1 - x.2) + b * (2 * (i : ℝ) * y.1 - y.2) =
        2 * i * (a * x.1 + b * y.1) - (a * x.2 + b * y.2) := by ring
      rw [this, e1, e2]; ring
    linarith

lemma exists_max {S : Set (ℝ × ℝ)} (hS : S.Finite) (hne : S.Nonempty) (α β : ℝ) :
    ∃ a ∈ convexHull ℝ S, ∀ q ∈ convexHull ℝ S, α * q.1 + β * q.2 ≤ α * a.1 + β * a.2 := by
  obtain ⟨a, ha, h⟩ := hS.exists_maximalFor (fun q : ℝ × ℝ => α * q.1 + β * q.2) S hne
  refine ⟨a, subset_convexHull ℝ _ ha, hull_le α β _ fun q hq => ?_⟩
  by_contra hlt
  push Not at hlt
  exact absurd (h hq hlt.le) (not_le.2 hlt)

lemma isPoly (p : ℕ) (hp : 3 ≤ p) : IsPolyhedron (prism (convexHull ℝ (pts p))) := by
  constructor
  · refine ⟨J '' (pts p ×ˢ {0, 1}), (((Set.finite_Iio p).image _).prod (by simp)).image _, ?_⟩
    rw [← LinearMap.image_convexHull, convexHull_prod, convexHull_pair,
      segment_eq_Icc zero_le_one, prism_eq]
  · have m : ∀ i : ℕ, i < 3 → ((i : ℝ), (i : ℝ) ^ 2) ∈ convexHull ℝ (pts p) :=
      fun i hi => subset_convexHull ℝ _ ⟨i, lt_of_lt_of_le hi hp, rfl⟩
    have hU : IsOpen {x : E3 | (x 0 < x 1 ∧ 3 * x 0 - 2 < x 1 ∧ x 1 < 2 * x 0) ∧
        0 < x 2 ∧ x 2 < 1} := by
      have c : ∀ i, Continuous fun x : E3 => x i := fun i => by fun_prop
      refine ((isOpen_lt (c 0) (c 1)).inter ((isOpen_lt (by fun_prop) (c 1)).inter
        (isOpen_lt (c 1) (by fun_prop)))).inter ((isOpen_lt (by fun_prop) (c 2)).inter
        (isOpen_lt (c 2) (by fun_prop)))
    refine ⟨J ((1, 4 / 3), 1 / 2), mem_interior.2 ⟨_, ?_, hU, ?_⟩⟩
    · rintro x ⟨⟨h1, h2, h3⟩, h4, h5⟩
      refine ⟨?_, h4.le, h5.le⟩
      have := (convex_convexHull ℝ (pts p)).sum_mem (t := Finset.univ)
        (w := ![1 - 3 * x 0 / 2 + x 1 / 2, 2 * x 0 - x 1, (x 1 - x 0) / 2])
        (z := fun i : Fin 3 => ((i.val : ℝ), (i.val : ℝ) ^ 2))
        (by intro i _; fin_cases i <;> simp <;> linarith)
        (by simp [Fin.sum_univ_three]; ring) (fun i _ => m i i.2)
      convert this using 1
      simp [Fin.sum_univ_three]
      constructor <;> ring
    · norm_num

end OMA.P_mo_137884_c2

open OMA.P_mo_137884_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_137884_c2.main := by
  intro k hk
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 2 := ⟨k - 2, by omega⟩
  have hp : 3 ≤ p := by omega
  refine ⟨prism (convexHull ℝ (pts p)), isPoly p hp, ?_⟩
  intro v _ hnp
  have m : ∀ i : ℕ, i < 3 → ((i : ℝ), (i : ℝ) ^ 2) ∈ convexHull ℝ (pts p) :=
    fun i hi => subset_convexHull ℝ _ ⟨i, lt_of_lt_of_le hi hp, rfl⟩
  have m0 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ (pts p) := by simpa using m 0 (by norm_num)
  have m1 : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ (pts p) := by simpa using m 1 (by norm_num)
  have m2 : ((2 : ℝ), (4 : ℝ)) ∈ convexHull ℝ (pts p) := by
    have := m 2 (by norm_num); norm_num at this; exact this
  have hv2 : v 2 ≠ 0 := fun h => hnp (bottom_face m0 m1 m2 h)
  rw [shadow_ncard _ v hv2]
  have hfin : (pts p).Finite := (Set.finite_Iio p).image _
  have hcard : (pts p).ncard = p := by
    rw [pts, Set.ncard_image_of_injective _ pts_inj]; simp
  set w : ℝ × ℝ := (v 0 / v 2, v 1 / v 2) with hw
  have hw0 : w ≠ 0 := by
    intro h
    have h1 : v 0 = 0 := by simpa [hw, hv2] using congrArg Prod.fst h
    have h2 : v 1 = 0 := by simpa [hw, hv2] using congrArg Prod.snd h
    refine hnp (side_face (α := 1) (β := -1) (M := 0) (by simp) m0 m1 (by simp)
      (hull_le _ _ _ ?_) (by simp) (by simp) (by simp [h1, h2]))
    rintro _ ⟨i, _, rfl⟩
    have : (i : ℝ) ≤ (i : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero i
    simp; linarith
  have hαβ : w.2 ≠ 0 ∨ -w.1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hw0 (Prod.ext (by simpa using h.2) h.1)
  have hαβ' : -w.2 ≠ 0 ∨ w.1 ≠ 0 := by simpa using hαβ
  have hne : (pts p).Nonempty := ⟨_, 0, by simp; omega, rfl⟩
  obtain ⟨a, ha, hA⟩ := exists_max hfin hne w.2 (-w.1)
  obtain ⟨b, hb, hB⟩ := exists_max hfin hne (-w.2) w.1
  have hvw : w.2 * v 0 + -w.1 * v 1 = 0 := by simp [hw]; ring
  have hA' : ∀ q ∈ convexHull ℝ (pts p), q ≠ a →
      w.2 * q.1 - w.1 * q.2 < w.2 * a.1 - w.1 * a.2 := by
    intro q hq hqa
    refine lt_of_le_of_ne (by linarith [hA q hq]) fun he => ?_
    exact hnp (side_face hαβ ha hq (Ne.symm hqa) hA rfl (by linarith) hvw)
  have hB' : ∀ q ∈ convexHull ℝ (pts p), q ≠ b →
      w.2 * b.1 - w.1 * b.2 < w.2 * q.1 - w.1 * q.2 := by
    intro q hq hqb
    refine lt_of_le_of_ne (by linarith [hB q hq]) fun he => ?_
    exact hnp (side_face hαβ' hb hq (Ne.symm hqb) hB rfl (by linarith) (by linarith))
  have hab : a ≠ b := by
    rintro rfl
    by_cases h : ((0 : ℝ), (0 : ℝ)) = a
    · have h1 : ((1 : ℝ), (1 : ℝ)) ≠ a := by rw [← h]; simp
      linarith [hA' _ m1 h1, hB' _ m1 h1]
    · linarith [hA' _ m0 h, hB' _ m0 h]
  rw [ncard_sweep hw0 (convex_convexHull ℝ _) (by rw [ext_pts]; exact hfin) ha hb hab hA' hB',
    ext_pts, hcard]
