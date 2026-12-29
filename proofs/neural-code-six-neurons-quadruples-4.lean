import OMAStatements.S_neural_code_six_neurons_quadruples_4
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

namespace NCQ4

open OMA.S_neural_code_six_neurons_quadruples_4

/-- The codewords as a finite set. -/
def words : Finset (Finset (Fin 6)) :=
  {{0, 1, 2, 3}, {0, 1, 2, 5}, {0, 1, 4, 5}, {0, 2, 3, 4}, {1, 2, 3, 5}, {0, 1, 2}, {0, 1, 5}, {0, 2, 3},
     {1, 2, 3}, {1, 2, 5}, {0, 4}, {1, 2}, {0}, ∅}

lemma mem_code (σ : Finset (Fin 6)) : σ ∈ code ↔ σ ∈ words := Iff.rfl

lemma w1 : ∀ σ ∈ words, 0 ∈ σ → 1 ∈ σ → 2 ∉ σ → 5 ∈ σ := by decide
lemma w2 : ∀ σ ∈ words, 0 ∈ σ → 2 ∈ σ → 1 ∉ σ → 3 ∈ σ := by decide
lemma w3 : ∀ σ ∈ words, 0 ∈ σ → 1 ∈ σ → 2 ∈ σ → 4 ∉ σ := by decide
lemma w4 : ∀ σ ∈ words, 0 ∈ σ → 5 ∈ σ → 3 ∉ σ := by decide

end NCQ4

open NCQ4 OMA.S_neural_code_six_neurons_quadruples_4 in
/-- The code is not convex. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_neural_code_six_neurons_quadruples_4.main) := by
  rintro ⟨d, U, ⟨hO, hC⟩, hU⟩
  have word : ∀ v, ∃ σ ∈ words, ∀ i, v ∈ U i ↔ i ∈ σ := by
    classical
    intro v
    refine ⟨Finset.univ.filter fun i => v ∈ U i, ?_, fun i => by simp⟩
    rw [← mem_code, hC]
    exact ⟨v, fun i => by simp⟩
  have point : ∀ σ ∈ words, ∃ v, ∀ i, v ∈ U i ↔ i ∈ σ := fun σ h => (hC σ).1 ((mem_code σ).2 h)
  obtain ⟨c, hc⟩ := point {0, 1, 4, 5} (by decide)
  obtain ⟨d', hd⟩ := point {0, 2, 3, 4} (by decide)
  obtain ⟨x, hx⟩ := point {0, 1, 2} (by decide)
  obtain ⟨e, he⟩ := point {1, 2, 3, 5} (by decide)
  refine NCQ.criterion (Z := U 0) (A := U 1) (B := U 2) (G := U 4) (P := U 5) (Q := U 3)
    (hO _) (hO _) (hO _) (hO _) (hO _) (hU _) (hU _) (hU _) (hU _) (hU _) (hU _) ?_ ?_ ?_ ?_
    (c := c) (d := d') (x := x) (e := e)
    ((hc _).2 (by decide)) ((hc _).2 (by decide)) ((hc _).2 (by decide))
    ((hd _).2 (by decide)) ((hd _).2 (by decide)) ((hd _).2 (by decide))
    ((hx _).2 (by decide)) ((hx _).2 (by decide)) ((hx _).2 (by decide))
    ((he _).2 (by decide)) ((he _).2 (by decide))
  all_goals
    intro v
    obtain ⟨σ, hσ, h⟩ := word v
    simp only [h]
  · exact w1 σ hσ
  · exact w2 σ hσ
  · exact w3 σ hσ
  · exact w4 σ hσ
