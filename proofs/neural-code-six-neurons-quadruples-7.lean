import OMAStatements.S_neural_code_six_neurons_quadruples_7
import Mathlib

/-!
The code is not convex. With `Z = U 3`, `A = U 0`, `B = U 2`, `G = U 5`, `P = U 1`, `Q = U 4`, sweep a
triangle in `Z` by segments from a point of `A ∩ B` to a segment in `G`. The first segment that
`A ∪ B` does not cover has a point in the closures of both `P` and `Q`, and then `Z ∩ P ∩ Q` is
nonempty, which no codeword allows.
-/

namespace NeuralNonconvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point of a line between an inner point and a closure point of an open convex set is in the set. -/
lemma between {S : Set E} (ho : IsOpen S) (hc : Convex ℝ S) (L : ℝ →ᵃ[ℝ] E) {u v w : ℝ}
    (hu : L u ∈ S) (hv : L v ∈ closure S) (hw : w ∈ openSegment ℝ u v) : L w ∈ S := by
  have h1 : L w ∈ openSegment ℝ (L u) (L v) := by
    rw [← image_openSegment]
    exact ⟨w, hw, rfl⟩
  have h2 := hc.openSegment_interior_closure_subset_interior (by rwa [ho.interior_eq]) hv h1
  rwa [ho.interior_eq] at h2

/-- On a segment covered by two closures, an uncovered point lies in the closure of the first set. -/
lemma half {A B : Set E} (hB : IsOpen B) (hBc : Convex ℝ B) (L : ℝ →ᵃ[ℝ] E) (hL : Continuous L)
    (h0 : L 0 ∈ A) (h1 : L 1 ∈ B)
    (hcov : ∀ t ∈ Set.Icc (0 : ℝ) 1, L t ∈ closure A ∪ closure B)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (htB : L t ∉ B) : L t ∈ closure A := by
  by_contra hA
  have htc : L t ∈ closure B := (hcov t ht).resolve_left hA
  obtain ⟨r, hr, hrA, hrB⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := t))
    (L ⁻¹' closure A) (L ⁻¹' closure B) (isClosed_closure.preimage hL) (isClosed_closure.preimage hL)
    (fun s hs => hcov s ⟨hs.1, hs.2.trans ht.2⟩)
    ⟨0, ⟨le_rfl, ht.1⟩, subset_closure h0⟩ ⟨t, ⟨ht.1, le_rfl⟩, htc⟩
  have hrt : r < t := lt_of_le_of_ne hr.2 (by rintro rfl; exact hA hrA)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by rintro rfl; exact htB h1)
  apply htB
  refine between hB hBc L h1 hrB ?_
  rw [openSegment_symm, openSegment_eq_Ioo (hrt.trans ht1)]
  exact ⟨hrt, ht1⟩

/-- An uncovered point which is in the closure of `A` is in the closure of `P`. -/
lemma toP {Z A B P : Set E} (hZc : Convex ℝ Z) (hA : IsOpen A) (hAc : Convex ℝ A) (hBc : Convex ℝ B)
    (L : ℝ →ᵃ[ℝ] E) (hL : Continuous L) (h0 : L 0 ∈ A) (h1 : L 1 ∈ B) (hZ0 : L 0 ∈ Z)
    (hP : ∀ x ∈ Z, x ∈ A → x ∉ B → x ∈ P)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hZt : L t ∈ Z) (htA : L t ∉ A) (htB : L t ∉ B)
    (htc : L t ∈ closure A) : L t ∈ closure P := by
  have hpos : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact htA h0)
  have hcl : t ∈ closure (Set.Ioo 0 t) := by
    rw [closure_Ioo hpos.ne]
    exact ⟨hpos.le, le_rfl⟩
  refine map_mem_closure hL hcl fun s hs => hP _ ?_ ?_ ?_
  · exact (hZc.affine_preimage L).ordConnected.out hZ0 hZt ⟨hs.1.le, hs.2.le⟩
  · refine between hA hAc L h0 htc ?_
    rwa [openSegment_eq_Ioo hpos]
  · intro hsB
    exact htB ((hBc.affine_preimage L).ordConnected.out hsB h1 ⟨hs.2.le, ht.2⟩)

/-- The nonconvexity criterion: convex open sets with these inclusions and these nonempty
intersections do not exist. -/
theorem criterion {Z A B G P Q : Set E}
    (oZ : IsOpen Z) (oA : IsOpen A) (oB : IsOpen B) (oP : IsOpen P) (oQ : IsOpen Q)
    (cZ : Convex ℝ Z) (cA : Convex ℝ A) (cB : Convex ℝ B) (cG : Convex ℝ G)
    (cP : Convex ℝ P) (cQ : Convex ℝ Q)
    (ha : ∀ x ∈ Z, x ∈ A → x ∉ B → x ∈ P) (hb : ∀ x ∈ Z, x ∈ B → x ∉ A → x ∈ Q)
    (hc : ∀ x ∈ Z, x ∈ A → x ∈ B → x ∉ G) (hd : ∀ x ∈ Z, x ∈ P → x ∉ Q)
    {c d x e : E} (cz : c ∈ Z) (ca : c ∈ A) (cg : c ∈ G) (dz : d ∈ Z) (db : d ∈ B) (dg : d ∈ G)
    (xz : x ∈ Z) (xa : x ∈ A) (xb : x ∈ B) (ep : e ∈ P) (eq : e ∈ Q) : False := by
  let F : ℝ × ℝ → E := fun r => x + r.1 • (c - x) + (r.1 * r.2) • (d - c)
  have hF : Continuous F := by fun_prop
  have conv : ∀ {S : Set E}, Convex ℝ S → ∀ {u v : E}, u ∈ S → v ∈ S → ∀ {s : ℝ},
      s ∈ Set.Icc (0 : ℝ) 1 → u + s • (v - u) ∈ S := fun hS _ _ hu hv _ hs =>
    hS.add_smul_sub_mem hu hv hs
  have F0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ {S : Set E}, Convex ℝ S → x ∈ S → c ∈ S → F (s, 0) ∈ S := by
    intro s hs S hS h1 h2
    have := conv hS h1 h2 hs
    simpa [F] using this
  have F1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ {S : Set E}, Convex ℝ S → x ∈ S → d ∈ S → F (s, 1) ∈ S := by
    intro s hs S hS h1 h2
    have h := conv hS h1 h2 hs
    have e1 : F (s, 1) = x + s • (d - x) := by simp only [F]; module
    rwa [e1]
  have Fl : ∀ s t, AffineMap.lineMap (F (s, 0)) (F (s, 1)) t = F (s, t) := by
    intro s t
    rw [AffineMap.lineMap_apply_module']
    simp only [F]
    module
  -- the uncovered parameters
  let K : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ F ⁻¹' (A ∪ B)ᶜ
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((oA.union oB).isClosed_compl.preimage hF)
  have hKn : K.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hcov : segment ℝ c d ⊆ A ∪ B := by
      rw [segment_eq_image']
      rintro _ ⟨t, ht, rfl⟩
      by_contra hn
      have : ((1 : ℝ), t) ∈ K := by
        refine ⟨⟨⟨zero_le_one, le_rfl⟩, ht⟩, ?_⟩
        have e1 : F (1, t) = c + t • (d - c) := by simp only [F]; module
        change F (1, t) ∉ A ∪ B
        rwa [e1]
      rw [hne] at this
      exact this
    obtain ⟨w, hw, hwA, hwB⟩ := (convex_segment (𝕜 := ℝ) c d).isPreconnected A B oA oB hcov
      ⟨c, left_mem_segment ℝ c d, ca⟩ ⟨d, right_mem_segment ℝ c d, db⟩
    exact hc w (cZ.segment_subset cz dz hw) hwA hwB (cG.segment_subset cg dg hw)
  obtain ⟨⟨s, t⟩, ⟨⟨hs, ht⟩, hst⟩, hmin⟩ := hK.exists_isMinOn hKn continuous_fst.continuousOn
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := hs
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ht
  have hnA : F (s, t) ∉ A := fun h => hst (Or.inl h)
  have hnB : F (s, t) ∉ B := fun h => hst (Or.inr h)
  have spos : 0 < s := by
    refine lt_of_le_of_ne hs'.1 ?_
    rintro rfl
    apply hnA
    simpa [F] using xa
  have hcov : ∀ r ∈ Set.Icc (0 : ℝ) 1, F (s, r) ∈ closure A ∪ closure B := by
    intro r hr
    rw [← closure_union]
    have hcl : s ∈ closure (Set.Ioo 0 s) := by
      rw [closure_Ioo spos.ne]
      exact ⟨spos.le, le_rfl⟩
    refine map_mem_closure (f := fun u => F (u, r)) (by fun_prop) hcl fun u hu => ?_
    by_contra hn
    have hm : s ≤ u := hmin (a := (u, r)) ⟨⟨⟨hu.1.le, hu.2.le.trans hs'.2⟩, hr⟩, hn⟩
    exact absurd hu.2 (not_lt.2 hm)
  have Z0 := F0 s hs' cZ xz cz
  have Z1 := F1 s hs' cZ xz dz
  have A0 := F0 s hs' cA xa ca
  have B1 := F1 s hs' cB xb db
  let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap (F (s, 0)) (F (s, 1))
  let M : ℝ →ᵃ[ℝ] E := AffineMap.lineMap (F (s, 1)) (F (s, 0))
  have Lt : ∀ r, L r = F (s, r) := Fl s
  have Mt : ∀ r, M r = F (s, 1 - r) := by
    intro r
    rw [← Fl s (1 - r), AffineMap.lineMap_apply_one_sub]
  have hL : Continuous L := by
    have : (L : ℝ → E) = fun r => F (s, r) := funext Lt
    rw [this]; fun_prop
  have hM : Continuous M := by
    have : (M : ℝ → E) = fun r => F (s, 1 - r) := funext Mt
    rw [this]; fun_prop
  have ht1 : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
  have Mt1 : M (1 - t) = F (s, t) := by rw [Mt, sub_sub_cancel]
  have L0 : L 0 = F (s, 0) := Lt 0
  have L1 : L 1 = F (s, 1) := Lt 1
  have M0 : M 0 = F (s, 1) := by rw [Mt, sub_zero]
  have M1 : M 1 = F (s, 0) := by rw [Mt, sub_self]
  have Zt : F (s, t) ∈ Z := by
    rw [← Lt]
    exact (cZ.affine_preimage L).ordConnected.out (by simpa [L0] using Z0) (by simpa [L1] using Z1) ht'
  have clA : F (s, t) ∈ closure A := by
    rw [← Lt]
    exact half oB cB L hL (by rwa [L0]) (by rwa [L1]) (fun r hr => by rw [Lt]; exact hcov r hr) ht'
      (by rwa [Lt])
  have clB : F (s, t) ∈ closure B := by
    rw [← Mt1]
    refine half oA cA M hM (by rwa [M0]) (by rwa [M1]) (fun r hr => ?_) ht1 (by rwa [Mt1])
    rw [Mt, Set.union_comm]
    exact hcov _ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have clP : F (s, t) ∈ closure P := by
    rw [← Lt]
    exact toP cZ oA cA cB L hL (by rwa [L0]) (by rwa [L1]) (by rwa [L0]) ha ht'
      (by rwa [Lt]) (by rwa [Lt]) (by rwa [Lt]) (by rwa [Lt])
  have clQ : F (s, t) ∈ closure Q := by
    rw [← Mt1]
    exact toP cZ oB cB cA M hM (by rwa [M0]) (by rwa [M1]) (by rwa [M0]) hb ht1
      (by rwa [Mt1]) (by rwa [Mt1]) (by rwa [Mt1]) (by rwa [Mt1])
  have hcl : F (s, t) ∈ closure (openSegment ℝ e (F (s, t))) := by
    rw [closure_openSegment]
    exact right_mem_segment ℝ _ _
  obtain ⟨w, hwZ, hw⟩ := mem_closure_iff.1 hcl Z oZ Zt
  have hwP := cP.openSegment_interior_closure_subset_interior (by rwa [oP.interior_eq]) clP hw
  have hwQ := cQ.openSegment_interior_closure_subset_interior (by rwa [oQ.interior_eq]) clQ hw
  exact hd w hwZ (interior_subset hwP) (interior_subset hwQ)

end NeuralNonconvex

namespace NeuralQuadSeven

def codeF : Finset (Finset (Fin 6)) :=
  {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 5}, {0, 1, 4, 5}, {0, 2, 3, 4}, {2, 3, 4, 5}, {0, 1, 2}, {0, 1, 3},
     {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {2, 3, 4}, {0, 1}, {0, 2}, {3, 5}, {4, 5}, {3}, {4}, {5}, ∅}

lemma code_eq : OMA.S_neural_code_six_neurons_quadruples_7.code = (codeF : Set (Finset (Fin 6))) := rfl

lemma words1 : ∀ σ ∈ codeF, ¬(3 ∈ σ ∧ 0 ∈ σ ∧ 2 ∉ σ ∧ 1 ∉ σ) := by decide +kernel

lemma words2 : ∀ σ ∈ codeF, ¬(3 ∈ σ ∧ 2 ∈ σ ∧ 0 ∉ σ ∧ 4 ∉ σ) := by decide +kernel

lemma words3 : ∀ σ ∈ codeF, ¬(3 ∈ σ ∧ 0 ∈ σ ∧ 2 ∈ σ ∧ 5 ∈ σ) := by decide +kernel

lemma words4 : ∀ σ ∈ codeF, ¬(3 ∈ σ ∧ 1 ∈ σ ∧ 4 ∈ σ) := by decide +kernel

theorem not_convex : ¬ OMA.S_neural_code_six_neurons_quadruples_7.IsConvexCode
    OMA.S_neural_code_six_neurons_quadruples_7.code := by
  rintro ⟨d, U, ⟨ho, hr⟩, hc⟩
  rw [code_eq] at hr
  have key : ∀ x, ∃ σ ∈ codeF, ∀ i, x ∈ U i ↔ i ∈ σ := by
    classical
    intro x
    exact ⟨Finset.univ.filter (fun i => x ∈ U i), Finset.mem_coe.1 ((hr _).2 ⟨x, by simp⟩), by simp⟩
  have pt : ∀ σ ∈ codeF, ∃ x, ∀ i ∈ σ, x ∈ U i := fun σ hσ =>
    let ⟨x, hx⟩ := (hr σ).1 (Finset.mem_coe.2 hσ)
    ⟨x, fun i hi => (hx i).2 hi⟩
  obtain ⟨c, hcc⟩ := pt {0, 1, 3, 5} (by decide +kernel)
  obtain ⟨e, hdd⟩ := pt {2, 3, 4, 5} (by decide +kernel)
  obtain ⟨x, hx⟩ := pt {0, 1, 2, 3} (by decide +kernel)
  obtain ⟨y, hy⟩ := pt {0, 1, 2, 4} (by decide +kernel)
  refine NeuralNonconvex.criterion (Z := U 3) (A := U 0) (B := U 2) (G := U 5) (P := U 1) (Q := U 4)
    (ho _) (ho _) (ho _) (ho _) (ho _) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _) ?_ ?_ ?_ ?_
    (hcc 3 (by decide)) (hcc 0 (by decide)) (hcc 5 (by decide))
    (hdd 3 (by decide)) (hdd 2 (by decide)) (hdd 5 (by decide))
    (hx 3 (by decide)) (hx 0 (by decide)) (hx 2 (by decide)) (hy 1 (by decide)) (hy 4 (by decide))
  all_goals
    intro w
    obtain ⟨σ, hσ, h⟩ := key w
    have h1 := words1 σ hσ
    have h2 := words2 σ hσ
    have h3 := words3 σ hσ
    have h4 := words4 σ hσ
    simp only [h]
    tauto

end NeuralQuadSeven

theorem OMA.disproof : ¬ (type_of% @OMA.S_neural_code_six_neurons_quadruples_7.main) :=
  NeuralQuadSeven.not_convex
