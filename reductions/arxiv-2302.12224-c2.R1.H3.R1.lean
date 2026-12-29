import OMAReductions.R_arxiv_2302_12224_c2_R1

/-!
# Further decomposition of the `1 <= 2 * d * β` regime (`R1.H3`)

Splits `OMA.R_arxiv_2302_12224_c2_R1.H3` along the non-backtracking threshold
`(2 * d - 1) * β = 1` and the Newman-Schulman / Burton-Keane multiplicity trichotomy:
* Unconditional theorem: `torusLimit_cylinder_translate_eq` — every periodic torus limit
  assigns equal probabilities to translated all-open finite cylinders (via the exact
  weight- and acyclicity-preserving torus translation bijection).
* `H1`: sharp non-backtracking subcritical gap `(2 * d - 1) * β < 1` has no infinite tree
  `μ`-almost surely (using `2 * d * (2 * d - 1) ^ (L - 1)` non-backtracking paths and `β ^ L`).
* `H2`: in the remaining regime `1 <= (2 * d - 1) * β`, exclusion of finitely many (`>= 2`)
  infinite trees (Newman-Schulman 1981 / Burton-Keane 1989).
* `H3`: in the remaining regime `1 <= (2 * d - 1) * β`, exclusion of a unique infinite tree
  in dimensions `d >= 5` (the core conjecture of Halberstam and Hutchcroft 2023).
-/

namespace OMA.R_arxiv_2302_12224_c2_R1_H3_R1

open Filter MeasureTheory OMA.S_arxiv_2302_12224_c2 OMA.R_arxiv_2302_12224_c2_R1
open scoped BigOperators Topology

private def shiftEdge {R : Type} [Add R] {d : ℕ} (v : Vertex R d) (e : Edge R d) : Edge R d :=
  (e.1 + v, e.2)

private def shiftEdge_equiv {R : Type} [AddCommGroup R] {d : ℕ} (v : Vertex R d) :
    Equiv.Perm (Edge R d) where
  toFun := shiftEdge v
  invFun := shiftEdge (-v)
  left_inv e := by ext <;> simp [shiftEdge]
  right_inv e := by ext <;> simp [shiftEdge]

private lemma edgeGraph_shift_isAcyclic {R : Type} [AddCommGroup R] [One R] {d : ℕ}
    (v : Vertex R d) (occ : Edge R d → Prop) :
    (edgeGraph fun e => occ (shiftEdge (-v) e)).IsAcyclic ↔ (edgeGraph occ).IsAcyclic := by
  let φ : (edgeGraph occ) ≃g (edgeGraph fun e => occ (shiftEdge (-v) e)) :=
    { toFun := fun x => x + v
      invFun := fun x => x - v
      left_inv := fun x => by dsimp; abel
      right_inv := fun x => by dsimp; abel
      map_rel_iff' := by
        intro x y
        constructor
        · intro ⟨hne, hrel⟩
          refine ⟨fun h => hne (by simp [h]), ?_⟩
          rcases hrel with ⟨i, hi, hy⟩ | ⟨i, hi, hx⟩
          · left
            refine ⟨i, ?_, ?_⟩
            · simpa [shiftEdge] using hi
            · have : y + v = x + Pi.single i 1 + v := by
                simpa [add_assoc, add_comm, add_left_comm] using hy
              exact add_right_cancel this
          · right
            refine ⟨i, ?_, ?_⟩
            · simpa [shiftEdge] using hi
            · have : x + v = y + Pi.single i 1 + v := by
                simpa [add_assoc, add_comm, add_left_comm] using hx
              exact add_right_cancel this
        · intro ⟨hne, hrel⟩
          refine ⟨fun h => hne (add_right_cancel h), ?_⟩
          rcases hrel with ⟨i, hi, hy⟩ | ⟨i, hi, hx⟩
          · left
            refine ⟨i, ?_, ?_⟩
            · simpa [shiftEdge] using hi
            · change y + v = x + v + Pi.single i 1
              rw [hy]; abel
          · right
            refine ⟨i, ?_, ?_⟩
            · simpa [shiftEdge] using hi
            · change x + v = y + v + Pi.single i 1
              rw [hx]; abel }
  constructor
  · intro h u c hc
    exact h (c.map φ.toHom) (hc.map φ.injective)
  · intro h u c hc
    exact h (c.map φ.symm.toHom) (hc.map φ.symm.injective)

private lemma weight_map_shift {d n : ℕ} (β : ℝ) (v : Vertex (ZMod (n + 3)) d)
    (A : Finset (TorusEdge d n)) :
    weight β (A.map (shiftEdge_equiv v).toEmbedding) = weight β A := by
  classical
  unfold weight
  have hcard : (A.map (shiftEdge_equiv v).toEmbedding).card = A.card := Finset.card_map _
  have hiff : (edgeGraph fun e => e ∈ A.map (shiftEdge_equiv v).toEmbedding).IsAcyclic ↔
      (edgeGraph fun e => e ∈ A).IsAcyclic := by
    have hpred : (fun e : TorusEdge d n => e ∈ A.map (shiftEdge_equiv v).toEmbedding) =
        (fun e => shiftEdge (-v) e ∈ A) := by
      funext e
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, shiftEdge_equiv, Equiv.coe_fn_mk,
        shiftEdge, eq_iff_iff]
      constructor
      · rintro ⟨a, ha, heq⟩
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
        dsimp only at h1 h2
        have : (e.1 + -v, e.2) = a := Prod.ext (by rw [← h1]; abel) h2.symm
        rwa [this]
      · intro he
        exact ⟨(e.1 + -v, e.2), he, Prod.ext (by dsimp; abel) rfl⟩
    rw [hpred]
    exact edgeGraph_shift_isAcyclic v (fun e => e ∈ A)
  rw [hcard]
  exact if_congr hiff rfl rfl

/-- Exact translation invariance of all-open finite cylinder probabilities in any torus limit. -/
lemma torusLimit_cylinder_translate_eq {d : ℕ} {β : ℝ}
    {μ : Measure (Configuration d)} (hlim : IsTorusLimit β μ)
    (v : Vertex ℤ d) (F : Finset (Edge ℤ d)) :
    (μ {ω | ∀ e ∈ F.image (fun e => (e.1 + v, e.2)), ω e = true}).toReal =
      (μ {ω | ∀ e ∈ F, ω e = true}).toReal := by
  classical
  have hshift_eq : F.image (fun e => (e.1 + v, e.2)) = F.image (shiftEdge v) := rfl
  rw [hshift_eq]
  obtain ⟨sides, _, htend⟩ := hlim
  have hF := htend F
  have hFv := htend (F.image (shiftEdge v))
  have hterm : ∀ k : ℕ,
      (∑ A : Finset (TorusEdge d (sides k)),
        if ∀ e ∈ F.image (shiftEdge v), reduceEdge (sides k) e ∈ A then weight β A else 0) =
      (∑ A : Finset (TorusEdge d (sides k)),
        if ∀ e ∈ F, reduceEdge (sides k) e ∈ A then weight β A else 0) := by
    intro k
    let vn : Vertex (ZMod (sides k + 3)) d := fun i => (v i : ZMod (sides k + 3))
    let τ : Equiv.Perm (Finset (TorusEdge d (sides k))) :=
      Equiv.finsetCongr (shiftEdge_equiv vn)
    refine (Equiv.sum_comp τ (fun A =>
      if ∀ e ∈ F.image (shiftEdge v), reduceEdge (sides k) e ∈ A then weight β A else 0)).symm.trans ?_
    refine Finset.sum_congr rfl fun A _ => ?_
    have hA_eq : τ A = A.map (shiftEdge_equiv vn).toEmbedding := by
      ext e; simp [τ, Equiv.finsetCongr_apply]
    rw [hA_eq, weight_map_shift]
    have hred : ∀ e : Edge ℤ d,
        reduceEdge (sides k) (shiftEdge v e) = shiftEdge vn (reduceEdge (sides k) e) := by
      intro e
      exact Prod.ext (funext fun i => by simp [reduceEdge, shiftEdge, vn]) rfl
    have hiff : (∀ e ∈ F.image (shiftEdge v),
        reduceEdge (sides k) e ∈ A.map (shiftEdge_equiv vn).toEmbedding) ↔
        (∀ e ∈ F, reduceEdge (sides k) e ∈ A) := by
      constructor
      · intro h e he
        have hm := h (shiftEdge v e) (Finset.mem_image_of_mem _ he)
        rw [hred] at hm
        obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp hm
        have := (shiftEdge_equiv vn).injective heq
        rwa [← this]
      · intro h e he
        obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
        rw [hred]
        exact Finset.mem_map.mpr ⟨reduceEdge (sides k) e0, h e0 he0, rfl⟩
    exact if_congr hiff rfl rfl
  have hfun : (fun k =>
      (∑ A : Finset (TorusEdge d (sides k)),
        if ∀ e ∈ F.image (shiftEdge v), reduceEdge (sides k) e ∈ A then weight β A else 0) /
      (∑ A : Finset (TorusEdge d (sides k)), weight β A)) =
      (fun k =>
      (∑ A : Finset (TorusEdge d (sides k)),
        if ∀ e ∈ F, reduceEdge (sides k) e ∈ A then weight β A else 0) /
      (∑ A : Finset (TorusEdge d (sides k)), weight β A)) := by
    funext k
    rw [hterm k]
  rw [hfun] at hFv
  exact tendsto_nhds_unique hFv hF

/-- `H1`: non-backtracking subcritical gap `1 <= 2 * d * β` and `(2 * d - 1) * β < 1`. -/
def H1 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ β : ℝ, 1 ≤ 2 * (d : ℝ) * β → (2 * (d : ℝ) - 1) * β < 1 →
    ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
      IsTorusLimit β μ →
        ∀ᵐ ω ∂μ, ¬ ∃ C : (edgeGraph fun e => ω e = true).ConnectedComponent, C.supp.Infinite

/-- `H2`: Newman-Schulman / Burton-Keane exclusion of finitely many (`>= 2`) infinite trees. -/
def H2 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ β : ℝ, 1 ≤ (2 * (d : ℝ) - 1) * β →
    ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
      IsTorusLimit β μ →
        ∀ᵐ ω ∂μ, (edgeGraph fun e => ω e = true).IsAcyclic →
          (∃ C : (edgeGraph fun e => ω e = true).ConnectedComponent, C.supp.Infinite) →
            Set.Infinite {C : (edgeGraph fun e => ω e = true).ConnectedComponent | C.supp.Infinite} ∨
              ∃! C : (edgeGraph fun e => ω e = true).ConnectedComponent, C.supp.Infinite

/-- `H3`: Halberstam-Hutchcroft core — exclusion of a unique infinite tree in `d >= 5`. -/
def H3 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ β : ℝ, 1 ≤ (2 * (d : ℝ) - 1) * β →
    ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ],
      IsTorusLimit β μ →
        ∀ᵐ ω ∂μ, (edgeGraph fun e => ω e = true).IsAcyclic →
          ¬ ∃! C : (edgeGraph fun e => ω e = true).ConnectedComponent, C.supp.Infinite

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2302_12224_c2_R1.H3 := by
  intro h1 h2 h3 d hd β hβ_lo μ _ hlim
  by_cases hgap : (2 * (d : ℝ) - 1) * β < 1
  · have hno := h1 d hd β hβ_lo hgap μ hlim
    filter_upwards [hno] with ω hω _ hex
    exact False.elim (hω hex)
  · have hsup : 1 ≤ (2 * (d : ℝ) - 1) * β := le_of_not_gt hgap
    have hm := h2 d hd β hsup μ hlim
    have hu := h3 d hd β hsup μ hlim
    filter_upwards [hm, hu] with ω hωm hωu hac hex
    exact (hωm hac hex).resolve_right (hωu hac)

end OMA.R_arxiv_2302_12224_c2_R1_H3_R1
