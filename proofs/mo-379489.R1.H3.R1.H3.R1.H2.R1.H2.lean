import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# Broad-narrow Wolff hairbrush and rescaling reduction of mo-379489.R1.H3.R1.H3.R1.H2.R1.H2

We reduce `OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1.H2` into three independent lemmas:
- `H1`: broad-angle Wolff hairbrush volume bound at angle threshold `θ = δ^α`;
- `H2`: lossy prism Convex Wolff Axiom boosting via finite-grid random translations;
- `H3`: narrow-angle prism cover and anisotropic rescaling extraction at scale `δ / (50 * δ^α)`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

/-- Broad-angle Wolff hairbrush volume bound under the rectangular prism Convex Wolff Axiom. -/
def H1 : Prop :=
  open Classical in
  let tube : ℝ → Direction 3 × Space 3 → Set (Space 3) := fun d p =>
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ d}
  let prism : (Space 3 ≃ₗᵢ[ℝ] Space 3) → Space 3 → ℝ → ℝ → ℝ → Set (Space 3) :=
    fun U x₀ a₀ a₁ a₂ => (fun z : Space 3 => U z + x₀) ''
      {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}
  let sPerp : Direction 3 → Direction 3 → ℝ := fun ω₁ ω₂ =>
    ‖(ω₂ : Space 3) - ⟪(ω₂ : Space 3), (ω₁ : Space 3)⟫ • (ω₁ : Space 3)‖
  ∀ α : ℝ, 0 < α → α < 1 → ∀ γ : ℝ, 0 < γ →
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)),
          MeasurableSet V → T.Nonempty → (∀ p ∈ T, ‖p.2‖ ≤ 2) →
          (∀ U x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
            ∀ T' ⊆ T, (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
              (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ)) →
          (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tube δ p ∩ V)) →
          ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤
            ∫⁻ x in {x ∈ V | ∀ p₀ ∈ T, x ∈ tube δ p₀ →
              2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α).card ≤
                (T.filter fun p => x ∈ tube δ p).card},
              ∑ p ∈ T, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x →
          ENNReal.ofReal (C * δ ^ (1 / 2 + α / 2 + γ)) ≤ volume V

/-- Lossy prism Convex Wolff Axiom boosting via finite-grid random translations. -/
def H2 : Prop :=
  let tube : ℝ → Direction 3 × Space 3 → Set (Space 3) := fun d p =>
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ d}
  let prism : (Space 3 ≃ₗᵢ[ℝ] Space 3) → Space 3 → ℝ → ℝ → ℝ → Set (Space 3) :=
    fun U x₀ a₀ a₁ a₂ => (fun z : Space 3 => U z + x₀) ''
      {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}
  ∀ η' : ℝ, 0 < η' →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ K : ℝ, 1 ≤ K →
        ∀ (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)),
          MeasurableSet V → T.Nonempty → (∀ p ∈ T, ‖p.2‖ ≤ 1) →
          (∀ U x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
            ∀ T' ⊆ T, (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
              (T'.card : ℝ) ≤ K * (a₀ * a₁ * a₂) * (T.card : ℝ)) →
          (∀ p ∈ T, ENNReal.ofReal (δ ^ η' * δ ^ 2) ≤ volume (tube δ p ∩ V)) →
          ∃ (Tb : Finset (Direction 3 × Space 3)) (Vb : Set (Space 3)),
            MeasurableSet Vb ∧ Tb.Nonempty ∧ (∀ p ∈ Tb, ‖p.2‖ ≤ 2) ∧
            (∀ U x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
              ∀ T' ⊆ Tb, (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
                (T'.card : ℝ) ≤ δ ^ (-η') * (a₀ * a₁ * a₂) * (Tb.card : ℝ)) ∧
            (∀ p ∈ Tb, ENNReal.ofReal (δ ^ η' * δ ^ 2) ≤ volume (tube δ p ∩ Vb)) ∧
            volume Vb ≤ ENNReal.ofReal (2 * K) * volume V

/-- Narrow-angle prism cover and anisotropic rescaling extraction. -/
def H3 : Prop :=
  open Classical in
  let tube (d : ℝ) (p : Direction 3 × Space 3) : Set (Space 3) :=
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ d}
  let cwa (d K : ℝ) (T : Finset (Direction 3 × Space 3)) : Prop :=
    ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' ⊆ T, (∀ p ∈ T', tube d p ⊆ (fun z : Space 3 => U z + x₀) ''
          {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
        (T'.card : ℝ) ≤ K * (a₀ * a₁ * a₂) * (T.card : ℝ)
  ∀ α : ℝ, 0 < α → α < 1 → ∀ η' : ℝ, 0 < η' → ∀ ηₘ : ℝ, 0 < ηₘ →
    ∃ η : ℝ, 0 < η ∧ η ≤ ηₘ ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ Cr : ℝ, 0 < Cr ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)),
        MeasurableSet V → T.Nonempty → (∀ p ∈ T, ‖p.2‖ ≤ 2) → cwa δ (δ ^ (-η)) T →
        (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tube δ p ∩ V)) →
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤
          ∫⁻ x in V \ {x ∈ V | ∀ p₀ ∈ T, x ∈ tube δ p₀ →
            2 * (T.filter fun p => x ∈ tube δ p ∧
              ‖(p.1 : Space 3) - ⟪(p.1 : Space 3), (p₀.1 : Space 3)⟫ • (p₀.1 : Space 3)‖ ≤ δ ^ α).card ≤
              (T.filter fun p => x ∈ tube δ p).card},
            ∑ p ∈ T, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x →
        let δt := δ / (50 * δ ^ α)
        ∃ (m : ℕ) (Ts : Fin m → Finset (Direction 3 × Space 3))
          (Vs : Fin m → Set (Space 3)) (Ks : Fin m → ℝ),
          (∀ j, MeasurableSet (Vs j) ∧ (Ts j).Nonempty ∧ 1 ≤ Ks j ∧
            (∀ p ∈ Ts j, ‖p.2‖ ≤ 1) ∧ cwa δt (Ks j) (Ts j) ∧
            (∀ p ∈ Ts j, ENNReal.ofReal (δt ^ η' * δt ^ 2) ≤ volume (tube δt p ∩ Vs j))) ∧
          ∑ j : Fin m, ENNReal.ofReal ((50 * δ ^ α) ^ 2) * volume (Vs j) ≤ volume V ∧
          Cr * δ ^ (2 * η) ≤ ∑ j : Fin m, (50 * δ ^ α) ^ 2 / Ks j

lemma measurableSet_tube (δ : ℝ) (p : Direction 3 × Space 3) :
    MeasurableSet {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} := by
  have heq : {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} =
      (fun q : ℝ × Space 3 => p.2 + q.1 • (p.1 : Space 3) + q.2) ''
        (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space 3) δ) := by
    ext x
    constructor
    · rintro ⟨t, ht, hdist⟩
      refine ⟨(t, x - (p.2 + t • (p.1 : Space 3))), ⟨ht, ?_⟩, add_sub_cancel _ _⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hdist
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  rw [heq]
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space 3) δ) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : Space 3) δ)
  have hcont : Continuous (fun q : ℝ × Space 3 => p.2 + q.1 • (p.1 : Space 3) + q.2) := by
    fun_prop
  exact (hcomp.image hcont).isClosed.measurableSet

lemma measurableSet_broadSet (δ θ : ℝ) (T : Finset (Direction 3 × Space 3))
    {V : Set (Space 3)} (hV : MeasurableSet V) :
    MeasurableSet (open Classical in
      {x ∈ V | ∀ p₀ ∈ T, x ∈ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
          dist x (p₀.2 + t • (p₀.1 : Space 3)) ≤ δ} →
        2 * (T.filter fun p => x ∈ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
            dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∧
          ‖(p.1 : Space 3) - ⟪(p.1 : Space 3), (p₀.1 : Space 3)⟫ • (p₀.1 : Space 3)‖ ≤ θ).card ≤
        (T.filter fun p => x ∈ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
            dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}).card}) := by
  classical
  let tube : Direction 3 × Space 3 → Set (Space 3) := fun p =>
    {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}
  let sPerp : Direction 3 → Direction 3 → ℝ := fun ω₁ ω₂ =>
    ‖(ω₂ : Space 3) - ⟪(ω₂ : Space 3), (ω₁ : Space 3)⟫ • (ω₁ : Space 3)‖
  let good : Finset (Finset (Direction 3 × Space 3)) :=
    T.powerset.filter fun A =>
      ∀ p₀ ∈ A, 2 * (A.filter (fun p => sPerp p₀.1 p.1 ≤ θ)).card ≤ A.card
  let cell : Finset (Direction 3 × Space 3) → Set (Space 3) := fun A =>
    (⋂ p ∈ A, tube p) ∩ (⋂ p ∈ T \ A, (tube p)ᶜ)
  have heq : {x ∈ V | ∀ p₀ ∈ T, x ∈ tube p₀ →
      2 * (T.filter fun p => x ∈ tube p ∧ sPerp p₀.1 p.1 ≤ θ).card ≤
        (T.filter fun p => x ∈ tube p).card} = V ∩ ⋃ A ∈ good, cell A := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hxV, hbroad⟩
      refine ⟨hxV, T.filter (fun p => x ∈ tube p), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.filter_subset _ _, fun p₀ hp₀ => ?_⟩
        obtain ⟨hp₀T, hp₀x⟩ := Finset.mem_filter.mp hp₀
        have hfilt : (T.filter (fun p => x ∈ tube p)).filter (fun p => sPerp p₀.1 p.1 ≤ θ) =
            T.filter (fun p => x ∈ tube p ∧ sPerp p₀.1 p.1 ≤ θ) := by
          ext p; simp [and_assoc]
        rw [hfilt]
        exact hbroad p₀ hp₀T hp₀x
      · refine ⟨?_, ?_⟩
        · simp only [mem_iInter]
          intro p hp
          exact (Finset.mem_filter.mp hp).2
        · simp only [mem_iInter, mem_compl_iff]
          intro p hp hxp
          have hmem := Finset.mem_sdiff.mp hp
          exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hxp⟩)
    · rintro ⟨hxV, A, hAgood, hxA, hxNA⟩
      have hAeq : A = T.filter (fun p => x ∈ tube p) := by
        have hAsub : A ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hAgood).1
        ext p
        simp only [Finset.mem_filter]
        constructor
        · intro hpA
          exact ⟨hAsub hpA, (mem_iInter₂.mp hxA) p hpA⟩
        · rintro ⟨hpT, hpx⟩
          by_contra hpNA
          have hps : p ∈ T \ A := Finset.mem_sdiff.mpr ⟨hpT, hpNA⟩
          exact (mem_iInter₂.mp hxNA) p hps hpx
      refine ⟨hxV, fun p₀ hp₀T hp₀x => ?_⟩
      have hprop := (Finset.mem_filter.mp hAgood).2
      rw [hAeq] at hprop
      have hp₀A : p₀ ∈ T.filter (fun p => x ∈ tube p) := Finset.mem_filter.mpr ⟨hp₀T, hp₀x⟩
      have hfilt : (T.filter (fun p => x ∈ tube p)).filter (fun p => sPerp p₀.1 p.1 ≤ θ) =
          T.filter (fun p => x ∈ tube p ∧ sPerp p₀.1 p.1 ≤ θ) := by
        ext p; simp [and_assoc]
      rw [← hfilt]
      exact hprop p₀ hp₀A
  change MeasurableSet {x ∈ V | ∀ p₀ ∈ T, x ∈ tube p₀ →
      2 * (T.filter fun p => x ∈ tube p ∧ sPerp p₀.1 p.1 ≤ θ).card ≤
        (T.filter fun p => x ∈ tube p).card}
  rw [heq]
  refine hV.inter (Finset.measurableSet_biUnion good fun A _ => ?_)
  refine (Finset.measurableSet_biInter A fun p _ => measurableSet_tube δ p).inter ?_
  exact Finset.measurableSet_biInter (T \ A) fun p _ => (measurableSet_tube δ p).compl

lemma ennreal_half_or {A B : ℝ≥0∞} {X : ℝ} (hX : 0 ≤ X)
    (h : ENNReal.ofReal X ≤ A + B) :
    ENNReal.ofReal (X / 2) ≤ A ∨ ENNReal.ofReal (X / 2) ≤ B := by
  by_contra hnot
  push Not at hnot
  have hsum : A + B < ENNReal.ofReal (X / 2) + ENNReal.ofReal (X / 2) :=
    ENNReal.add_lt_add hnot.1 hnot.2
  have heq : ENNReal.ofReal (X / 2) + ENNReal.ofReal (X / 2) = ENNReal.ofReal X := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  rw [heq] at hsum
  exact not_lt_of_ge h hsum

lemma exists_rpow_le_pos {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d → δ ^ r ≤ c := by
  let d : ℝ := min 1 (c ^ (1 / r))
  have hd : 0 < d := lt_min one_pos (Real.rpow_pos_of_pos hc _)
  refine ⟨d, hd, fun δ hδ0 hδd => ?_⟩
  have hle : δ ≤ c ^ (1 / r) := hδd.trans (min_le_right _ _)
  calc δ ^ r
      ≤ (c ^ (1 / r)) ^ r := Real.rpow_le_rpow hδ0.le hle hr.le
    _ = c ^ ((1 / r) * r) := (Real.rpow_mul hc.le _ _).symm
    _ = c ^ (1 : ℝ) := by congr 1; field_simp [hr.ne']
    _ = c := Real.rpow_one c

theorem main : H1 → H2 → H3 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 ε hε_lo hε_hi h_ind
  let fε : ℝ := 2 * ε / (2 * ε + 1)
  have hden_pos : 0 < 2 * ε + 1 := by linarith
  have hgap_pos : 0 < ε - fε := by
    dsimp [fε]
    rw [sub_pos, div_lt_iff₀ hden_pos]
    nlinarith
  let gap : ℝ := ε - fε
  let ε' : ℝ := ε + gap / 2
  have hε'_gt : ε < ε' := by dsimp [ε', gap]; linarith
  let ε'' : ℝ := ε - gap / 2
  have hfε_pos : 0 < fε := by dsimp [fε]; positivity
  have hε''_pos : 0 < ε'' := by dsimp [ε'', gap]; linarith
  have hε''_lt : ε'' < ε := by dsimp [ε'', gap]; linarith
  let fε' : ℝ := 2 * ε' / (2 * ε' + 1)
  have hden'_pos : 0 < 2 * ε' + 1 := by linarith
  have hfε'_lt : fε' < ε'' := by
    have hdiff : fε' - fε = 2 * (ε' - ε) / ((2 * ε' + 1) * (2 * ε + 1)) := by
      dsimp [fε', fε]
      field_simp [hden_pos.ne', hden'_pos.ne']
      ring
    have hprod_ge : (4 : ℝ) < (2 * ε' + 1) * (2 * ε + 1) := by nlinarith
    have hstep : fε' - fε < (ε' - ε) / 2 := by
      rw [hdiff, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hpos_sub : 0 < ε' - ε := by linarith
      nlinarith
    have hε'_sub : ε' - ε = gap / 2 := by dsimp [ε']; ring
    have hε''_eq : ε'' = fε + gap / 2 := by dsimp [ε'', gap]; ring
    linarith
  let α : ℝ := (ε' - 1 / 2) / (ε' + 1 / 2)
  have hα_pos : 0 < α := by
    dsimp [α]
    exact div_pos (by linarith) (by linarith)
  have hα_lt1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one (by linarith)]
    linarith
  have h_broad_exp : 1 / 2 + α / 2 = fε' := by
    dsimp [α, fε']
    have hne1 : ε' + 1 / 2 ≠ 0 := by linarith
    have hne2 : 2 * ε' + 1 ≠ 0 := by linarith
    field_simp [hne1, hne2]
    ring
  have h_narrow_exp : (1 - α) * ε' = fε' := by
    dsimp [α, fε']
    have hne1 : ε' + 1 / 2 ≠ 0 := by linarith
    have hne2 : 2 * ε' + 1 ≠ 0 := by linarith
    have h1 : (1 - (ε' - 1 / 2) / (ε' + 1 / 2)) * (ε' + 1 / 2) = 1 := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hne1]; ring
    have h2 : (1 - (ε' - 1 / 2) / (ε' + 1 / 2)) * ε' * (2 * ε' + 1) = 2 * ε' := by
      have : 2 * ε' + 1 = 2 * (ε' + 1 / 2) := by ring
      rw [this]; linear_combination 2 * ε' * h1
    exact (eq_div_iff hne2).mpr h2
  let γ : ℝ := (ε'' - fε') / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  obtain ⟨η', hη', δ₀', hδ₀', C', hC', hCWA'⟩ := h_ind ε' hε'_gt
  obtain ⟨η₁, hη₁, δ₀₁, hδ₀₁, C₁, hC₁, hBroad⟩ := h1 α hα_pos hα_lt1 γ hγ_pos
  obtain ⟨δ₀₂, hδ₀₂, hBoost⟩ := h2 η' hη'
  obtain ⟨η₃, hη₃_pos, hη₃_le, δ₀₃, hδ₀₃, C₃, hC₃, hNarrow⟩ :=
    h3 α hα_pos hα_lt1 η' hη' (γ / 4) (by positivity)
  have h1ma_pos : 0 < 1 - α := by linarith
  obtain ⟨d_tilde, hd_tilde, h_d_tilde⟩ :=
    exists_rpow_le_pos h1ma_pos (show 0 < 50 * min δ₀' δ₀₂ by positivity)
  obtain ⟨d_b, hd_b, h_d_b⟩ := exists_rpow_le_pos hγ_pos hC₁
  let K_n : ℝ := C' * C₃ / (2 * (50 : ℝ) ^ ε')
  have hKn_pos : 0 < K_n := by dsimp [K_n]; positivity
  obtain ⟨d_n, hd_n, h_d_n⟩ := exists_rpow_le_pos (show 0 < 3 * γ / 2 by positivity) hKn_pos
  let η : ℝ := min η₁ η₃
  have hη_pos : 0 < η := lt_min hη₁ hη₃_pos
  let δ₀ : ℝ := min 1 (min δ₀₁ (min δ₀₃ (min d_tilde (min d_b d_n))))
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]
    exact lt_min one_pos (lt_min hδ₀₁ (lt_min hδ₀₃ (lt_min hd_tilde (lt_min hd_b hd_n))))
  refine ⟨ε'', hε''_pos, hε''_lt, η, hη_pos, δ₀, hδ₀_pos, 1, one_pos, ?_⟩
  intro δ hδpos hδle T V hVmeas hTne hTbd hWolff hShade
  have hδ_le1 : δ ≤ 1 := hδle.trans (min_le_left _ _)
  have hδ_r1 := hδle.trans (min_le_right _ _)
  have hδ_le1' : δ ≤ δ₀₁ := hδ_r1.trans (min_le_left _ _)
  have hδ_r2 := hδ_r1.trans (min_le_right _ _)
  have hδ_le3 : δ ≤ δ₀₃ := hδ_r2.trans (min_le_left _ _)
  have hδ_r3 := hδ_r2.trans (min_le_right _ _)
  have hδ_dt : δ ≤ d_tilde := hδ_r3.trans (min_le_left _ _)
  have hδ_r4 := hδ_r3.trans (min_le_right _ _)
  have hδ_db : δ ≤ d_b := hδ_r4.trans (min_le_left _ _)
  have hδ_dn : δ ≤ d_n := hδ_r4.trans (min_le_right _ _)
  let mult : Space 3 → ℝ≥0∞ := fun x =>
    ∑ p ∈ T, ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
      dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}).indicator (1 : Space 3 → ℝ≥0∞) x
  have hInt_eq : ∫⁻ x in V, mult x =
      ∑ p ∈ T, volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
        dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V) := by
    dsimp [mult]
    rw [lintegral_finsetSum T (f := fun p x => ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
      dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}).indicator (1 : Space 3 → ℝ≥0∞) x)
      (fun p _ => measurable_const.indicator (measurableSet_tube δ p))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [lintegral_indicator_one (measurableSet_tube δ p),
      Measure.restrict_apply (measurableSet_tube δ p)]
  have hInt_lb : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2)) ≤ ∫⁻ x in V, mult x := by
    rw [hInt_eq]
    calc ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2))
        = (T.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ η * δ ^ 2) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ∑ _p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ T, volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
            dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V) :=
          Finset.sum_le_sum fun p hp => hShade p hp
  let Bset : Set (Space 3) := open Classical in
    {x ∈ V | ∀ p₀ ∈ T, x ∈ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
        dist x (p₀.2 + t • (p₀.1 : Space 3)) ≤ δ} →
      2 * (T.filter fun p => x ∈ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
          dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∧
        ‖(p.1 : Space 3) - ⟪(p.1 : Space 3), (p₀.1 : Space 3)⟫ • (p₀.1 : Space 3)‖ ≤ δ ^ α).card ≤
      (T.filter fun p => x ∈ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
          dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}).card}
  have hBmeas : MeasurableSet Bset := measurableSet_broadSet δ (δ ^ α) T hVmeas
  have hBsub : Bset ⊆ V := fun _ hx => hx.1
  have hsplit_int : ∫⁻ x in V, mult x =
      (∫⁻ x in Bset, mult x) + ∫⁻ x in V \ Bset, mult x := by
    have hunion : V = Bset ∪ (V \ Bset) := (Set.union_sdiff_cancel hBsub).symm
    have hdisj : Disjoint Bset (V \ Bset) := disjoint_sdiff_self_right
    conv_lhs => rw [hunion]
    exact lintegral_union (hVmeas.diff hBmeas) hdisj
  rw [hsplit_int] at hInt_lb
  rcases ennreal_half_or (by positivity) hInt_lb with hB_big | hN_big
  · have hη_le1 : η ≤ η₁ := min_le_left _ _
    have hW1 : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
        0 < a₀ → 0 < a₁ → 0 < a₂ →
        ∀ T' ⊆ T, (∀ p ∈ T', {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
            dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
          (fun z : Space 3 => U z + x₀) ''
            {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
          (T'.card : ℝ) ≤ δ ^ (-η₁) * (a₀ * a₁ * a₂) * (T.card : ℝ) := by
      intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in
      have hpow : δ ^ (-η) ≤ δ ^ (-η₁) :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 (neg_le_neg hη_le1)
      exact (hWolff U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow (by positivity))
          (Nat.cast_nonneg _))
    have hS1 : ∀ p ∈ T, ENNReal.ofReal (δ ^ η₁ * δ ^ 2) ≤
        volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
          dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V) := by
      intro p hp
      have hpow : δ ^ η₁ ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 hη_le1
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow (sq_nonneg δ))).trans
        (hShade p hp)
    have hB_big1 : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η₁ * δ ^ 2) / 2) ≤
        ∫⁻ x in Bset, mult x := by
      refine le_trans ?_ hB_big
      apply ENNReal.ofReal_le_ofReal
      have hpow : δ ^ η₁ ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 hη_le1
      have hmul : (T.card : ℝ) * (δ ^ η₁ * δ ^ 2) ≤ (T.card : ℝ) * (δ ^ η * δ ^ 2) := by
        gcongr
      linarith
    have hV_lb := hBroad δ hδpos hδ_le1' T V hVmeas hTne hTbd hW1 hS1 hB_big1
    refine le_trans ?_ hV_lb
    apply ENNReal.ofReal_le_ofReal
    rw [one_mul, h_broad_exp]
    have hδγ : δ ^ γ ≤ C₁ := h_d_b δ hδpos hδ_db
    have hε''_eq : ε'' = (fε' + γ) + γ := by dsimp [γ]; ring
    calc δ ^ ε''
        = δ ^ ((fε' + γ) + γ) := by rw [hε''_eq]
      _ = δ ^ (fε' + γ) * δ ^ γ := Real.rpow_add hδpos (fε' + γ) γ
      _ ≤ δ ^ (fε' + γ) * C₁ :=
          mul_le_mul_of_nonneg_left hδγ (Real.rpow_nonneg hδpos.le _)
      _ = C₁ * δ ^ (fε' + γ) := by ring
  · have hη_le3 : η ≤ η₃ := min_le_right _ _
    have hW3 : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
        0 < a₀ → 0 < a₁ → 0 < a₂ →
        ∀ T' ⊆ T, (∀ p ∈ T', {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
            dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
          (fun z : Space 3 => U z + x₀) ''
            {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
          (T'.card : ℝ) ≤ δ ^ (-η₃) * (a₀ * a₁ * a₂) * (T.card : ℝ) := by
      intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in
      have hpow : δ ^ (-η) ≤ δ ^ (-η₃) :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 (neg_le_neg hη_le3)
      exact (hWolff U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow (by positivity))
          (Nat.cast_nonneg _))
    have hS3 : ∀ p ∈ T, ENNReal.ofReal (δ ^ η₃ * δ ^ 2) ≤
        volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
          dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V) := by
      intro p hp
      have hpow : δ ^ η₃ ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 hη_le3
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow (sq_nonneg δ))).trans
        (hShade p hp)
    have hN_big3 : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η₃ * δ ^ 2) / 2) ≤
        ∫⁻ x in V \ Bset, mult x := by
      refine le_trans ?_ hN_big
      apply ENNReal.ofReal_le_ofReal
      have hpow : δ ^ η₃ ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 hη_le3
      have hmul : (T.card : ℝ) * (δ ^ η₃ * δ ^ 2) ≤ (T.card : ℝ) * (δ ^ η * δ ^ 2) := by
        gcongr
      linarith
    obtain ⟨m, Ts, Vs, Ks, hAll, hVs_sum, hKs_sum⟩ :=
      hNarrow δ hδpos hδ_le3 T V hVmeas hTne hTbd hW3 hS3 hN_big3
    let δ_tilde : ℝ := δ / (50 * δ ^ α)
    have hδt_pos : 0 < δ_tilde := by dsimp [δ_tilde]; positivity
    have hδt_eq : δ_tilde = δ ^ (1 - α) / 50 := by
      dsimp [δ_tilde]
      rw [Real.rpow_sub hδpos, Real.rpow_one]
      have hne : δ ^ α ≠ 0 := (Real.rpow_pos_of_pos hδpos α).ne'
      field_simp [hne]
    have hδt_le_min : δ_tilde ≤ min δ₀' δ₀₂ := by
      rw [hδt_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 50)]
      have h1 := h_d_tilde δ hδpos hδ_dt
      linarith
    have hδt_le' : δ_tilde ≤ δ₀' := hδt_le_min.trans (min_le_left _ _)
    have hδt_le2 : δ_tilde ≤ δ₀₂ := hδt_le_min.trans (min_le_right _ _)
    have hterm : ∀ j : Fin m,
        ENNReal.ofReal ((C' / 2) * δ_tilde ^ ε' * ((50 * δ ^ α) ^ 2 / Ks j)) ≤
          ENNReal.ofReal ((50 * δ ^ α) ^ 2) * volume (Vs j) := by
      intro j
      obtain ⟨hVjm, hTjne, hKj1, hTjbd, hTjcwa, hTjshd⟩ := hAll j
      obtain ⟨Tb, Vb, hVbm, hTbne, hTbbd, hTbcwa, hTbshd, hVbvol⟩ :=
        hBoost δ_tilde hδt_pos hδt_le2 (Ks j) hKj1 (Ts j) (Vs j)
          hVjm hTjne hTjbd hTjcwa hTjshd
      have hCWA_big : ENNReal.ofReal (C' * δ_tilde ^ ε') ≤ volume Vb :=
        hCWA' δ_tilde hδt_pos hδt_le' Tb Vb hVbm hTbne hTbbd hTbcwa hTbshd
      have hstep1 : ENNReal.ofReal (C' * δ_tilde ^ ε') ≤
          ENNReal.ofReal (2 * Ks j) * volume (Vs j) := hCWA_big.trans hVbvol
      have hKj_pos : 0 < Ks j := lt_of_lt_of_le one_pos hKj1
      let fac : ℝ := (50 * δ ^ α) ^ 2 / (2 * Ks j)
      have hfac_nonneg : 0 ≤ fac := by dsimp [fac]; positivity
      have hstep2 : ENNReal.ofReal fac * ENNReal.ofReal (C' * δ_tilde ^ ε') ≤
          ENNReal.ofReal fac * (ENNReal.ofReal (2 * Ks j) * volume (Vs j)) := by
        gcongr
      have hlhs : ENNReal.ofReal fac * ENNReal.ofReal (C' * δ_tilde ^ ε') =
          ENNReal.ofReal ((C' / 2) * δ_tilde ^ ε' * ((50 * δ ^ α) ^ 2 / Ks j)) := by
        rw [← ENNReal.ofReal_mul hfac_nonneg]
        congr 1; dsimp [fac]; field_simp [hKj_pos.ne']
      have hrhs : ENNReal.ofReal fac * (ENNReal.ofReal (2 * Ks j) * volume (Vs j)) =
          ENNReal.ofReal ((50 * δ ^ α) ^ 2) * volume (Vs j) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hfac_nonneg]
        congr 2; dsimp [fac]; field_simp [hKj_pos.ne']
      rwa [hlhs, hrhs] at hstep2
    have hsum_lb :
        ENNReal.ofReal ((C' / 2) * δ_tilde ^ ε' * (C₃ * δ ^ (2 * η₃))) ≤ volume V := by
      calc ENNReal.ofReal ((C' / 2) * δ_tilde ^ ε' * (C₃ * δ ^ (2 * η₃)))
          ≤ ENNReal.ofReal ((C' / 2) * δ_tilde ^ ε' *
              (∑ j : Fin m, (50 * δ ^ α) ^ 2 / Ks j)) := by
            apply ENNReal.ofReal_le_ofReal
            exact mul_le_mul_of_nonneg_left hKs_sum (by positivity)
        _ = ENNReal.ofReal (∑ j : Fin m,
              (C' / 2) * δ_tilde ^ ε' * ((50 * δ ^ α) ^ 2 / Ks j)) := by
            rw [Finset.mul_sum]
        _ = ∑ j : Fin m,
              ENNReal.ofReal ((C' / 2) * δ_tilde ^ ε' * ((50 * δ ^ α) ^ 2 / Ks j)) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _
            have hKj_pos : 0 < Ks j := lt_of_lt_of_le one_pos (hAll j).2.2.1
            positivity
        _ ≤ ∑ j : Fin m, ENNReal.ofReal ((50 * δ ^ α) ^ 2) * volume (Vs j) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ ≤ volume V := hVs_sum
    refine le_trans ?_ hsum_lb
    apply ENNReal.ofReal_le_ofReal
    rw [one_mul]
    have hδt_pow : δ_tilde ^ ε' = δ ^ fε' / (50 : ℝ) ^ ε' := by
      rw [hδt_eq, Real.div_rpow (Real.rpow_nonneg hδpos.le _) (by norm_num),
        ← Real.rpow_mul hδpos.le, h_narrow_exp]
    have hprod_eq : (C' / 2) * δ_tilde ^ ε' * (C₃ * δ ^ (2 * η₃)) =
        K_n * δ ^ (fε' + 2 * η₃) := by
      rw [hδt_pow, Real.rpow_add hδpos fε' (2 * η₃)]
      dsimp [K_n]
      ring
    rw [hprod_eq]
    have hδ3g : δ ^ (3 * γ / 2) ≤ K_n := h_d_n δ hδpos hδ_dn
    have hexp_le : fε' + 2 * η₃ + 3 * γ / 2 ≤ ε'' := by
      have hγ_def : γ = (ε'' - fε') / 2 := rfl
      linarith [hη₃_le, hγ_def]
    have hpow_le : δ ^ ε'' ≤ δ ^ (fε' + 2 * η₃ + 3 * γ / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 hexp_le
    calc δ ^ ε''
        ≤ δ ^ (fε' + 2 * η₃ + 3 * γ / 2) := hpow_le
      _ = δ ^ (fε' + 2 * η₃) * δ ^ (3 * γ / 2) := Real.rpow_add hδpos _ _
      _ ≤ δ ^ (fε' + 2 * η₃) * K_n :=
          mul_le_mul_of_nonneg_left hδ3g (Real.rpow_nonneg hδpos.le _)
      _ = K_n * δ ^ (fε' + 2 * η₃) := by ring

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1

namespace Child0

/-!
# Proof of mo-379489.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1 (Broad-angle Wolff hairbrush under CWA)

We prove the broad-angle Wolff hairbrush volume lower bound under the rectangular prism
Convex Wolff Axiom: for every `α ∈ (0, 1)` and `γ > 0`, choosing `η = min ((1 - α) / 2) (γ / 4)`,
a suitable explicit `δ₀ > 0`, and an explicit `C > 0`, any nonempty bounded tube family `T`
satisfying the prism Convex Wolff Axiom and shading `vol(tube δ p ∩ V) ≥ δ^η δ^2` whose
broad set `Bset` carries at least half the incidence mass satisfies
`vol(V) ≥ C * δ^(1/2 + α/2 + γ)`.

Proof outline:
1. By AM-GM Cauchy-Schwarz on `Bset` and the broadness inequality, extract a stem `p₀ ∈ T`
   and a dyadic angle scale `θ = 2^k δ^α ∈ [δ^α, 1)` with many intersecting tubes `H_θ`.
2. Exclude a cylinder `C_r` of radius `r = θ δ^η / 64` around the stem line; every `p ∈ H_θ`
   retains at least `(1/2) δ^η δ^2` shaded volume outside `C_r`.
3. Partition `H_θ` into `M = ⌈4 θ / δ⌉` planar slabs `slab j` of thickness `10 δ` around the
   stem line. Outside `C_r`, Jordan's inequality bounds the slab overlap by `3203 δ^(-η)`.
4. Inside each slab `T_j`, apply the prism Convex Wolff Axiom to thin sub-prisms `Q(p, ψ)`
   of volume `480 ψ δ` over dyadic angles `ψ` to obtain an `L^2` bound and AM-GM lower bound
   on `vol((V \ C_r) ∩ slab j)`. Summing over `j` closes the contradiction against a small `vol V`.
-/

-- Credit: @bigdegenenergy

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1

/-! ### Section 1: Basic Euclidean frames, rotations, and prism volumes -/

private noncomputable def e0 : Space 3 :=
  EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private noncomputable def e1 : Space 3 :=
  EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private lemma norm_e1 : ‖e1‖ = 1 := by
  simp [e1]

private lemma inner_e0 (z : Space 3) : ⟪z, e0⟫ = z 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [e0]

private lemma inner_e1 (z : Space 3) : ⟪z, e1⟫ = z 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [e1]

private noncomputable def reflectToE0 (ω : Direction 3) : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  (ℝ ∙ ((ω : Space 3) - e0))ᗮ.reflection

private lemma reflectToE0_apply (ω : Direction 3) : reflectToE0 ω (ω : Space 3) = e0 := by
  have h1 : reflectToE0 ω ((ω : Space 3) - e0) = -((ω : Space 3) - e0) :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have hω_norm : ‖(ω : Space 3)‖ = 1 := by simp
  have hmem : (ω : Space 3) + e0 ∈ (ℝ ∙ ((ω : Space 3) - e0))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm e0 (ω : Space 3), hω_norm, norm_e0]
    ring
  have h2 : reflectToE0 ω ((ω : Space 3) + e0) = (ω : Space 3) + e0 :=
    Submodule.reflection_mem_subspace_eq_self hmem
  rw [map_sub] at h1
  rw [map_add] at h2
  have hsum : (2 : ℝ) • reflectToE0 ω (ω : Space 3) = (2 : ℝ) • e0 := by
    rw [two_smul, two_smul]
    calc reflectToE0 ω (ω : Space 3) + reflectToE0 ω (ω : Space 3)
        = (reflectToE0 ω (ω : Space 3) + reflectToE0 ω e0) +
            (reflectToE0 ω (ω : Space 3) - reflectToE0 ω e0) := by abel
      _ = ((ω : Space 3) + e0) + -((ω : Space 3) - e0) := by rw [h2, h1]
      _ = e0 + e0 := by abel
  exact smul_right_injective (Space 3) (by norm_num : (2 : ℝ) ≠ 0) hsum

private lemma reflectToE0_coord0 (ω : Direction 3) (v : Space 3) :
    (reflectToE0 ω v) 0 = ⟪v, (ω : Space 3)⟫ := by
  rw [← inner_e0, ← reflectToE0_apply ω, (reflectToE0 ω).inner_map_map]

private noncomputable def perpVec (ω : Direction 3) (v : Space 3) : Space 3 :=
  v - ⟪v, (ω : Space 3)⟫ • (ω : Space 3)

private lemma perpVec_self (ω : Direction 3) : perpVec ω (ω : Space 3) = 0 := by
  have hω : ‖(ω : Space 3)‖ = 1 := by simp
  dsimp [perpVec]
  rw [real_inner_self_eq_norm_sq, hω]
  simp

private lemma perpVec_add (ω : Direction 3) (u v : Space 3) :
    perpVec ω (u + v) = perpVec ω u + perpVec ω v := by
  dsimp [perpVec]
  rw [inner_add_left, add_smul]
  module

private lemma perpVec_sub (ω : Direction 3) (u v : Space 3) :
    perpVec ω (u - v) = perpVec ω u - perpVec ω v := by
  dsimp [perpVec]
  rw [inner_sub_left, sub_smul]
  module

private lemma perpVec_smul (ω : Direction 3) (c : ℝ) (v : Space 3) :
    perpVec ω (c • v) = c • perpVec ω v := by
  dsimp [perpVec]
  rw [inner_smul_left]
  simp only [RCLike.conj_to_real]
  module

private lemma norm_perpVec_le (ω : Direction 3) (v : Space 3) : ‖perpVec ω v‖ ≤ ‖v‖ := by
  have hω : ‖(ω : Space 3)‖ = 1 := by simp
  have hsq : ‖perpVec ω v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    dsimp [perpVec]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (ω : Space 3) v, hω]
    simp only [RCLike.conj_to_real]
    nlinarith [sq_nonneg ⟪v, (ω : Space 3)⟫]
  nlinarith [norm_nonneg (perpVec ω v), norm_nonneg v]

private lemma norm_perpVec_sq_eq (ω : Direction 3) (v : Space 3) :
    ‖perpVec ω v‖ ^ 2 = (reflectToE0 ω v 1) ^ 2 + (reflectToE0 ω v 2) ^ 2 := by
  let z := reflectToE0 ω v
  have hmap : reflectToE0 ω (perpVec ω v) = z - (z 0) • e0 := by
    dsimp [perpVec, z]
    rw [map_sub, map_smul, reflectToE0_apply, reflectToE0_coord0]
  have hnorm : ‖perpVec ω v‖ = ‖z - (z 0) • e0‖ := by
    rw [← hmap, LinearIsometryEquiv.norm_map]
  rw [hnorm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h0 : (z - (z 0) • e0) 0 = 0 := by simp [e0]
  have h1 : (z - (z 0) • e0) 1 = z 1 := by simp [e0]
  have h2 : (z - (z 0) • e0) 2 = z 2 := by simp [e0]
  rw [h0, h1, h2]
  simp only [Real.norm_eq_abs, sq_abs, abs_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  rfl

private lemma abs_coord_le_norm (v : Space 3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma abs_reflectToE0_coord_le_norm (ω : Direction 3) (v : Space 3) (i : Fin 3) :
    |(reflectToE0 ω v) i| ≤ ‖v‖ := by
  simpa using abs_coord_le_norm (reflectToE0 ω v) i

private noncomputable def sPerp (ω₁ ω₂ : Direction 3) : ℝ :=
  ‖perpVec ω₁ (ω₂ : Space 3)‖

private lemma sPerp_nonneg (ω₁ ω₂ : Direction 3) : 0 ≤ sPerp ω₁ ω₂ :=
  norm_nonneg _

private lemma sPerp_le_one (ω₁ ω₂ : Direction 3) : sPerp ω₁ ω₂ ≤ 1 := by
  calc sPerp ω₁ ω₂ = ‖perpVec ω₁ (ω₂ : Space 3)‖ := rfl
    _ ≤ ‖(ω₂ : Space 3)‖ := norm_perpVec_le ω₁ (ω₂ : Space 3)
    _ = 1 := by simp

private noncomputable def rot12CS (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  { toLinearEquiv :=
      { toFun := fun z => WithLp.toLp 2 ![z 0, c * z 1 + s * z 2, -s * z 1 + c * z 2]
        invFun := fun z => WithLp.toLp 2 ![z 0, c * z 1 - s * z 2, s * z 1 + c * z 2]
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp <;> ring
        left_inv := fun z => by
          ext i; fin_cases i
          · simp
          · simp; linear_combination (z 1) * hcs
          · simp; linear_combination (z 2) * hcs
        right_inv := fun z => by
          ext i; fin_cases i
          · simp
          · simp; linear_combination (z 1) * hcs
          · simp; linear_combination (z 2) * hcs }
    norm_map' := fun z => by
      change ‖WithLp.toLp 2 ![z 0, c * z 1 + s * z 2, -s * z 1 + c * z 2]‖ = ‖z‖
      have hsq : ‖WithLp.toLp 2 ![z 0, c * z 1 + s * z 2, -s * z 1 + c * z 2]‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linear_combination ((z 1) ^ 2 + (z 2) ^ 2) * hcs
      nlinarith [norm_nonneg (WithLp.toLp 2 ![z 0, c * z 1 + s * z 2, -s * z 1 + c * z 2]),
        norm_nonneg z] }

private noncomputable def rot12 (φ : ℝ) : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  rot12CS (Real.cos φ) (Real.sin φ) (Real.cos_sq_add_sin_sq φ)

private lemma rot12_apply_0 (φ : ℝ) (z : Space 3) : (rot12 φ z) 0 = z 0 := by
  simp [rot12, rot12CS]

private lemma rot12_apply_1 (φ : ℝ) (z : Space 3) :
    (rot12 φ z) 1 = Real.cos φ * z 1 + Real.sin φ * z 2 := by
  simp [rot12, rot12CS]

private lemma rot12_apply_2 (φ : ℝ) (z : Space 3) :
    (rot12 φ z) 2 = -Real.sin φ * z 1 + Real.cos φ * z 2 := by
  simp [rot12, rot12CS]

private noncomputable def rot01CS (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  { toLinearEquiv :=
      { toFun := fun z => WithLp.toLp 2 ![c * z 0 + s * z 1, -s * z 0 + c * z 1, z 2]
        invFun := fun z => WithLp.toLp 2 ![c * z 0 - s * z 1, s * z 0 + c * z 1, z 2]
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp <;> ring
        left_inv := fun z => by
          ext i; fin_cases i
          · simp; linear_combination (z 0) * hcs
          · simp; linear_combination (z 1) * hcs
          · simp
        right_inv := fun z => by
          ext i; fin_cases i
          · simp; linear_combination (z 0) * hcs
          · simp; linear_combination (z 1) * hcs
          · simp }
    norm_map' := fun z => by
      change ‖WithLp.toLp 2 ![c * z 0 + s * z 1, -s * z 0 + c * z 1, z 2]‖ = ‖z‖
      have hsq : ‖WithLp.toLp 2 ![c * z 0 + s * z 1, -s * z 0 + c * z 1, z 2]‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linear_combination ((z 0) ^ 2 + (z 1) ^ 2) * hcs
      nlinarith [norm_nonneg (WithLp.toLp 2 ![c * z 0 + s * z 1, -s * z 0 + c * z 1, z 2]),
        norm_nonneg z] }

private lemma rot01CS_apply_1 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (z : Space 3) :
    (rot01CS c s hcs z) 1 = -s * z 0 + c * z 1 := by
  simp [rot01CS]

private lemma rot01CS_apply_2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (z : Space 3) :
    (rot01CS c s hcs z) 2 = z 2 := by
  simp [rot01CS]

private lemma volume_preimage_linearIsometryEquiv (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (s : Set (Space 3)) :
    volume (U ⁻¹' s) = volume s := by
  have hmp : MeasurePreserving U.toMeasurableEquiv volume volume := by
    simpa [LinearIsometryEquiv.coe_toMeasurableEquiv] using U.measurePreserving
  have hpre : (U : Space 3 → Space 3) ⁻¹' s = U.toMeasurableEquiv ⁻¹' s := by
    ext x; simp [LinearIsometryEquiv.coe_toMeasurableEquiv]
  rw [hpre, hmp.measure_preimage_equiv s]

private noncomputable def toPi3 : Space 3 ≃ᵐ (Fin 3 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm

private lemma mp_toPi3 : MeasurePreserving toPi3 volume volume :=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)

private lemma volume_pi_box (S0 S1 S2 : Set ℝ) :
    volume {x : Space 3 | x 0 ∈ S0 ∧ x 1 ∈ S1 ∧ x 2 ∈ S2} =
      volume S0 * volume S1 * volume S2 := by
  let P : Set (Fin 3 → ℝ) := Set.univ.pi ![S0, S1, S2]
  have hpre : toPi3 ⁻¹' P = {x : Space 3 | x 0 ∈ S0 ∧ x 1 ∈ S1 ∧ x 2 ∈ S2} := by
    ext x
    simp only [mem_preimage, P, mem_univ_pi, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i <;> assumption
  rw [← hpre, mp_toPi3.measure_preimage_equiv P, MeasureTheory.volume_pi_pi]
  simp [Fin.prod_univ_three, mul_assoc]

private lemma volume_affine_box (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3)
    {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (_ha₂ : 0 ≤ a₂) :
    volume ((fun z : Space 3 => U z + x₀) ''
      {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) =
      ENNReal.ofReal (a₀ * a₁ * a₂) := by
  let S : Set (Space 3) := {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}
  have heq : (fun z : Space 3 => U z + x₀) '' S =
      (fun y : Space 3 => y + (-x₀)) ⁻¹' (U.symm ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [add_assoc] using hz
    · intro hy
      refine ⟨U.symm (y + (-x₀)), hy, ?_⟩
      simp [add_assoc]
  rw [heq, MeasureTheory.measure_preimage_add_right, volume_preimage_linearIsometryEquiv,
    volume_pi_box]
  simp only [Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_mul ha₀, ← ENNReal.ofReal_mul (mul_nonneg ha₀ ha₁)]

/-! ### Section 2: Tubes, intersections, and cylinder exclusion -/

private def tube (δ : ℝ) (p : Direction 3 × Space 3) : Set (Space 3) :=
  {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}

private lemma measurableSet_tube (δ : ℝ) (p : Direction 3 × Space 3) :
    MeasurableSet (tube δ p) := by
  have heq : tube δ p =
      (fun q : ℝ × Space 3 => p.2 + q.1 • (p.1 : Space 3) + q.2) ''
        (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space 3) δ) := by
    ext x
    constructor
    · rintro ⟨t, ht, hdist⟩
      refine ⟨(t, x - (p.2 + t • (p.1 : Space 3))), ⟨ht, ?_⟩, by exact add_sub_cancel _ _⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hdist
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  rw [heq]
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space 3) δ) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : Space 3) δ)
  have hcont : Continuous (fun q : ℝ × Space 3 => p.2 + q.1 • (p.1 : Space 3) + q.2) := by
    fun_prop
  exact (hcomp.image hcont).isClosed.measurableSet

private lemma volume_tube_le {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (p : Direction 3 × Space 3) :
    volume (tube δ p) ≤ ENNReal.ofReal (8 * δ ^ 2) := by
  let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := (reflectToE0 p.1).symm
  let shift : Space 3 := WithLp.toLp 2 ![δ, δ, δ]
  let x₀ : Space 3 := p.2 - U shift
  let B : Set (Space 3) := (fun z : Space 3 => U z + x₀) ''
    {z : Space 3 | z 0 ∈ Icc 0 (1 + 2 * δ) ∧ z 1 ∈ Icc 0 (2 * δ) ∧ z 2 ∈ Icc 0 (2 * δ)}
  have hsub : tube δ p ⊆ B := by
    rintro x ⟨t, ht, hdist⟩
    let u : Space 3 := x - (p.2 + t • (p.1 : Space 3))
    have hu : ‖u‖ ≤ δ := by simpa [u, dist_eq_norm] using hdist
    let z : Space 3 := reflectToE0 p.1 (x - p.2) + shift
    have hz_eq : U z + x₀ = x := by
      dsimp [z, U, x₀]
      rw [map_add, LinearIsometryEquiv.symm_apply_apply]
      abel
    have hxm : x - p.2 = t • (p.1 : Space 3) + u := by dsimp [u]; abel
    have hmap : reflectToE0 p.1 (x - p.2) = t • e0 + reflectToE0 p.1 u := by
      rw [hxm, map_add, map_smul, reflectToE0_apply]
    have hu0' := abs_le.mp ((abs_reflectToE0_coord_le_norm p.1 u 0).trans hu)
    have hu1' := abs_le.mp ((abs_reflectToE0_coord_le_norm p.1 u 1).trans hu)
    have hu2' := abs_le.mp ((abs_reflectToE0_coord_le_norm p.1 u 2).trans hu)
    refine ⟨z, ⟨?_, ?_, ?_⟩, hz_eq⟩
    · have hz0 : z 0 = t + (reflectToE0 p.1 u) 0 + δ := by simp [z, hmap, e0, shift]
      rw [hz0]; constructor <;> linarith [ht.1, ht.2, hu0'.1, hu0'.2]
    · have hz1 : z 1 = (reflectToE0 p.1 u) 1 + δ := by simp [z, hmap, e0, shift]
      rw [hz1]; constructor <;> linarith [hu1'.1, hu1'.2]
    · have hz2 : z 2 = (reflectToE0 p.1 u) 2 + δ := by simp [z, hmap, e0, shift]
      rw [hz2]; constructor <;> linarith [hu2'.1, hu2'.2]
  calc volume (tube δ p)
      ≤ volume B := measure_mono hsub
    _ = ENNReal.ofReal ((1 + 2 * δ) * (2 * δ) * (2 * δ)) :=
        volume_affine_box U x₀ (by positivity) (by positivity) (by positivity)
    _ ≤ ENNReal.ofReal (8 * δ ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith

private lemma volume_tube_inter_le {δ : ℝ} (hδ : 0 < δ)
    (p q : Direction 3 × Space 3) (hs : 0 < sPerp p.1 q.1) :
    volume (tube δ p ∩ tube δ q) ≤
      ENNReal.ofReal ((8 * δ / sPerp p.1 q.1 + 2 * δ) * (2 * δ) * (2 * δ)) := by
  by_cases hne : (tube δ p ∩ tube δ q).Nonempty
  · obtain ⟨x₀, ⟨t₁, ht₁, hd₁⟩, ⟨s₁, hs₁, hdq₁⟩⟩ := hne
    let u₁ : Space 3 := x₀ - (p.2 + t₁ • (p.1 : Space 3))
    let v₁ : Space 3 := x₀ - (q.2 + s₁ • (q.1 : Space 3))
    have hu₁ : ‖u₁‖ ≤ δ := by simpa [u₁, dist_eq_norm] using hd₁
    have hv₁ : ‖v₁‖ ≤ δ := by simpa [v₁, dist_eq_norm] using hdq₁
    let L : ℝ := 4 * δ / sPerp p.1 q.1
    have hL : 0 ≤ L := by positivity
    let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := (reflectToE0 q.1).symm
    let shift : Space 3 := WithLp.toLp 2 ![L + δ, δ, δ]
    let base : Space 3 := q.2 + s₁ • (q.1 : Space 3) - U shift
    let B : Set (Space 3) := (fun z : Space 3 => U z + base) ''
      {z : Space 3 | z 0 ∈ Icc 0 (2 * L + 2 * δ) ∧ z 1 ∈ Icc 0 (2 * δ) ∧ z 2 ∈ Icc 0 (2 * δ)}
    have hsub : tube δ p ∩ tube δ q ⊆ B := by
      rintro y ⟨⟨t₂, ht₂, hd₂⟩, ⟨s₂, hs₂, hdq₂⟩⟩
      let u₂ : Space 3 := y - (p.2 + t₂ • (p.1 : Space 3))
      let v₂ : Space 3 := y - (q.2 + s₂ • (q.1 : Space 3))
      have hu₂ : ‖u₂‖ ≤ δ := by simpa [u₂, dist_eq_norm] using hd₂
      have hv₂ : ‖v₂‖ ≤ δ := by simpa [v₂, dist_eq_norm] using hdq₂
      have hdiff : (s₂ - s₁) • (q.1 : Space 3) =
          (t₂ - t₁) • (p.1 : Space 3) + ((u₂ - u₁) - (v₂ - v₁)) := by
        dsimp [u₁, u₂, v₁, v₂]; module
      have hperp : (s₂ - s₁) • perpVec p.1 (q.1 : Space 3) =
          perpVec p.1 ((u₂ - u₁) - (v₂ - v₁)) := by
        calc (s₂ - s₁) • perpVec p.1 (q.1 : Space 3)
            = perpVec p.1 ((s₂ - s₁) • (q.1 : Space 3)) := (perpVec_smul p.1 _ _).symm
          _ = perpVec p.1 ((t₂ - t₁) • (p.1 : Space 3) + ((u₂ - u₁) - (v₂ - v₁))) := by rw [hdiff]
          _ = (t₂ - t₁) • perpVec p.1 (p.1 : Space 3) +
                perpVec p.1 ((u₂ - u₁) - (v₂ - v₁)) := by rw [perpVec_add, perpVec_smul]
          _ = perpVec p.1 ((u₂ - u₁) - (v₂ - v₁)) := by rw [perpVec_self, smul_zero, zero_add]
      have hs_diff : |s₂ - s₁| ≤ L := by
        have h1 : |s₂ - s₁| * sPerp p.1 q.1 ≤ 4 * δ := by
          calc |s₂ - s₁| * sPerp p.1 q.1
              = ‖(s₂ - s₁) • perpVec p.1 (q.1 : Space 3)‖ := by
                  rw [norm_smul, Real.norm_eq_abs]; rfl
            _ = ‖perpVec p.1 ((u₂ - u₁) - (v₂ - v₁))‖ := by rw [hperp]
            _ ≤ ‖(u₂ - u₁) - (v₂ - v₁)‖ := norm_perpVec_le p.1 _
            _ ≤ ‖u₂ - u₁‖ + ‖v₂ - v₁‖ := norm_sub_le _ _
            _ ≤ (‖u₂‖ + ‖u₁‖) + (‖v₂‖ + ‖v₁‖) :=
                add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
            _ ≤ 4 * δ := by linarith
        exact (le_div_iff₀ hs).mpr h1
      let z : Space 3 := reflectToE0 q.1 (y - (q.2 + s₁ • (q.1 : Space 3))) + shift
      have hz_eq : U z + base = y := by
        dsimp [z, U, base]
        rw [map_add, LinearIsometryEquiv.symm_apply_apply]
        abel
      have hym : y - (q.2 + s₁ • (q.1 : Space 3)) = (s₂ - s₁) • (q.1 : Space 3) + v₂ := by
        dsimp [v₂]; module
      have hmap : reflectToE0 q.1 (y - (q.2 + s₁ • (q.1 : Space 3))) =
          (s₂ - s₁) • e0 + reflectToE0 q.1 v₂ := by
        rw [hym, map_add, map_smul, reflectToE0_apply]
      have hv0' := abs_le.mp ((abs_reflectToE0_coord_le_norm q.1 v₂ 0).trans hv₂)
      have hv1' := abs_le.mp ((abs_reflectToE0_coord_le_norm q.1 v₂ 1).trans hv₂)
      have hv2' := abs_le.mp ((abs_reflectToE0_coord_le_norm q.1 v₂ 2).trans hv₂)
      have hs_diff' := abs_le.mp hs_diff
      refine ⟨z, ⟨?_, ?_, ?_⟩, hz_eq⟩
      · have hz0 : z 0 = (s₂ - s₁) + (reflectToE0 q.1 v₂) 0 + (L + δ) := by
          simp [z, hmap, e0, shift]
        rw [hz0]; constructor <;> linarith [hs_diff'.1, hs_diff'.2, hv0'.1, hv0'.2]
      · have hz1 : z 1 = (reflectToE0 q.1 v₂) 1 + δ := by simp [z, hmap, e0, shift]
        rw [hz1]; constructor <;> linarith [hv1'.1, hv1'.2]
      · have hz2 : z 2 = (reflectToE0 q.1 v₂) 2 + δ := by simp [z, hmap, e0, shift]
        rw [hz2]; constructor <;> linarith [hv2'.1, hv2'.2]
    calc volume (tube δ p ∩ tube δ q)
        ≤ volume B := measure_mono hsub
      _ = ENNReal.ofReal ((2 * L + 2 * δ) * (2 * δ) * (2 * δ)) :=
          volume_affine_box U base (by positivity) (by positivity) (by positivity)
      _ = ENNReal.ofReal ((8 * δ / sPerp p.1 q.1 + 2 * δ) * (2 * δ) * (2 * δ)) := by
          congr 1; dsimp [L]; ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

private lemma volume_tube_inter_le_of_theta {δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) (hθ2 : θ ≤ 2)
    (p q : Direction 3 × Space 3) (hlo : θ / 2 ≤ sPerp p.1 q.1) :
    volume (tube δ p ∩ tube δ q) ≤ ENNReal.ofReal (80 * δ ^ 3 / θ) := by
  have hs : 0 < sPerp p.1 q.1 := by linarith
  refine (volume_tube_inter_le hδ p q hs).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have h1 : 8 * δ / sPerp p.1 q.1 ≤ 16 * δ / θ := by
    rw [div_le_div_iff₀ hs hθ]
    nlinarith
  have h2 : 2 * δ ≤ 4 * δ / θ := by
    rw [le_div_iff₀ hθ]
    nlinarith
  have h3 : (8 * δ / sPerp p.1 q.1 + 2 * δ) * (2 * δ) * (2 * δ) ≤
      (16 * δ / θ + 4 * δ / θ) * (2 * δ) * (2 * δ) := by
    gcongr
  have h4 : (16 * δ / θ + 4 * δ / θ) * (2 * δ) * (2 * δ) = 80 * δ ^ 3 / θ := by
    field_simp [hθ.ne']; ring
  linarith

private def cyl (p₀ : Direction 3 × Space 3) (r : ℝ) : Set (Space 3) :=
  {x : Space 3 | ‖perpVec p₀.1 (x - p₀.2)‖ ≤ r}

private lemma measurableSet_cyl (p₀ : Direction 3 × Space 3) (r : ℝ) :
    MeasurableSet (cyl p₀ r) := by
  have hcont : Continuous (fun x : Space 3 => ‖perpVec p₀.1 (x - p₀.2)‖) := by
    unfold perpVec
    fun_prop
  exact isClosed_le hcont continuous_const |>.measurableSet

private lemma volume_tube_inter_cyl_le {δ θ r : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hr : 0 ≤ r) (p₀ p : Direction 3 × Space 3) (hlo : θ ≤ sPerp p₀.1 p.1) :
    volume (tube δ p ∩ cyl p₀ r) ≤ ENNReal.ofReal ((16 * r + 24 * δ) / θ * δ ^ 2) := by
  by_cases hne : (tube δ p ∩ cyl p₀ r).Nonempty
  · obtain ⟨x₁, ⟨t₁, ht₁, hd₁⟩, hcyl₁⟩ := hne
    let v₁ : Space 3 := x₁ - (p.2 + t₁ • (p.1 : Space 3))
    have hv₁ : ‖v₁‖ ≤ δ := by simpa [v₁, dist_eq_norm] using hd₁
    let L : ℝ := (2 * r + 2 * δ) / θ
    have hL : 0 ≤ L := by positivity
    let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := (reflectToE0 p.1).symm
    let shift : Space 3 := WithLp.toLp 2 ![L + δ, δ, δ]
    let base : Space 3 := p.2 + t₁ • (p.1 : Space 3) - U shift
    let B : Set (Space 3) := (fun z : Space 3 => U z + base) ''
      {z : Space 3 | z 0 ∈ Icc 0 (2 * L + 2 * δ) ∧ z 1 ∈ Icc 0 (2 * δ) ∧ z 2 ∈ Icc 0 (2 * δ)}
    have hsub : tube δ p ∩ cyl p₀ r ⊆ B := by
      rintro y ⟨⟨t₂, ht₂, hd₂⟩, hcyl₂⟩
      let v₂ : Space 3 := y - (p.2 + t₂ • (p.1 : Space 3))
      have hv₂ : ‖v₂‖ ≤ δ := by simpa [v₂, dist_eq_norm] using hd₂
      have hdiff : (t₂ - t₁) • (p.1 : Space 3) = ((y - p₀.2) - (x₁ - p₀.2)) - (v₂ - v₁) := by
        dsimp [v₁, v₂]; module
      have hperp : (t₂ - t₁) • perpVec p₀.1 (p.1 : Space 3) =
          (perpVec p₀.1 (y - p₀.2) - perpVec p₀.1 (x₁ - p₀.2)) - perpVec p₀.1 (v₂ - v₁) := by
        calc (t₂ - t₁) • perpVec p₀.1 (p.1 : Space 3)
            = perpVec p₀.1 ((t₂ - t₁) • (p.1 : Space 3)) := (perpVec_smul p₀.1 _ _).symm
          _ = perpVec p₀.1 (((y - p₀.2) - (x₁ - p₀.2)) - (v₂ - v₁)) := by rw [hdiff]
          _ = (perpVec p₀.1 (y - p₀.2) - perpVec p₀.1 (x₁ - p₀.2)) -
                perpVec p₀.1 (v₂ - v₁) := by rw [perpVec_sub, perpVec_sub]
      have ht_diff : |t₂ - t₁| ≤ L := by
        have h1 : |t₂ - t₁| * θ ≤ 2 * r + 2 * δ := by
          calc |t₂ - t₁| * θ
              ≤ |t₂ - t₁| * sPerp p₀.1 p.1 := mul_le_mul_of_nonneg_left hlo (abs_nonneg _)
            _ = ‖(t₂ - t₁) • perpVec p₀.1 (p.1 : Space 3)‖ := by
                rw [norm_smul, Real.norm_eq_abs]; rfl
            _ = ‖(perpVec p₀.1 (y - p₀.2) - perpVec p₀.1 (x₁ - p₀.2)) -
                  perpVec p₀.1 (v₂ - v₁)‖ := by rw [hperp]
            _ ≤ ‖perpVec p₀.1 (y - p₀.2) - perpVec p₀.1 (x₁ - p₀.2)‖ +
                  ‖perpVec p₀.1 (v₂ - v₁)‖ := norm_sub_le _ _
            _ ≤ (‖perpVec p₀.1 (y - p₀.2)‖ + ‖perpVec p₀.1 (x₁ - p₀.2)‖) +
                  ‖v₂ - v₁‖ := add_le_add (norm_sub_le _ _) (norm_perpVec_le p₀.1 _)
            _ ≤ (r + r) + (‖v₂‖ + ‖v₁‖) := by
                have hc1 : ‖perpVec p₀.1 (x₁ - p₀.2)‖ ≤ r := hcyl₁
                have hc2 : ‖perpVec p₀.1 (y - p₀.2)‖ ≤ r := hcyl₂
                linarith [norm_sub_le v₂ v₁]
            _ ≤ 2 * r + 2 * δ := by linarith
        exact (le_div_iff₀ hθ).mpr h1
      let z : Space 3 := reflectToE0 p.1 (y - (p.2 + t₁ • (p.1 : Space 3))) + shift
      have hz_eq : U z + base = y := by
        dsimp [z, U, base]
        rw [map_add, LinearIsometryEquiv.symm_apply_apply]
        abel
      have hym : y - (p.2 + t₁ • (p.1 : Space 3)) = (t₂ - t₁) • (p.1 : Space 3) + v₂ := by
        dsimp [v₂]; module
      have hmap : reflectToE0 p.1 (y - (p.2 + t₁ • (p.1 : Space 3))) =
          (t₂ - t₁) • e0 + reflectToE0 p.1 v₂ := by
        rw [hym, map_add, map_smul, reflectToE0_apply]
      have hv0' := abs_le.mp ((abs_reflectToE0_coord_le_norm p.1 v₂ 0).trans hv₂)
      have hv1' := abs_le.mp ((abs_reflectToE0_coord_le_norm p.1 v₂ 1).trans hv₂)
      have hv2' := abs_le.mp ((abs_reflectToE0_coord_le_norm p.1 v₂ 2).trans hv₂)
      have ht_diff' := abs_le.mp ht_diff
      refine ⟨z, ⟨?_, ?_, ?_⟩, hz_eq⟩
      · have hz0 : z 0 = (t₂ - t₁) + (reflectToE0 p.1 v₂) 0 + (L + δ) := by
          simp [z, hmap, e0, shift]
        rw [hz0]; constructor <;> linarith [ht_diff'.1, ht_diff'.2, hv0'.1, hv0'.2]
      · have hz1 : z 1 = (reflectToE0 p.1 v₂) 1 + δ := by simp [z, hmap, e0, shift]
        rw [hz1]; constructor <;> linarith [hv1'.1, hv1'.2]
      · have hz2 : z 2 = (reflectToE0 p.1 v₂) 2 + δ := by simp [z, hmap, e0, shift]
        rw [hz2]; constructor <;> linarith [hv2'.1, hv2'.2]
    calc volume (tube δ p ∩ cyl p₀ r)
        ≤ volume B := measure_mono hsub
      _ = ENNReal.ofReal ((2 * L + 2 * δ) * (2 * δ) * (2 * δ)) :=
          volume_affine_box U base (by positivity) (by positivity) (by positivity)
      _ ≤ ENNReal.ofReal ((16 * r + 24 * δ) / θ * δ ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have h2δ : 2 * δ ≤ 2 * δ / θ := by
            rw [le_div_iff₀ hθ]; nlinarith
          have hstep : 2 * L + 2 * δ ≤ (4 * r + 6 * δ) / θ := by
            dsimp [L]
            have : (4 * r + 6 * δ) / θ = 2 * ((2 * r + 2 * δ) / θ) + 2 * δ / θ := by
              field_simp [hθ.ne']; ring
            linarith
          have hmul : (2 * L + 2 * δ) * (2 * δ) * (2 * δ) ≤
              ((4 * r + 6 * δ) / θ) * (2 * δ) * (2 * δ) := by gcongr
          have heq : ((4 * r + 6 * δ) / θ) * (2 * δ) * (2 * δ) = (16 * r + 24 * δ) / θ * δ ^ 2 := by
            field_simp [hθ.ne']; ring
          linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

/-! ### Section 3: Angle quantization, slabs, sub-prisms, and overlap bound -/

private lemma abs_sin_add_int_mul_pi (x : ℝ) (k : ℤ) :
    |Real.sin (x + (k : ℝ) * Real.pi)| = |Real.sin x| := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show x + ((n : ℝ) + 1) * Real.pi = (x + (n : ℝ) * Real.pi) + Real.pi by ring,
      Real.sin_add_pi, abs_neg, ih]
  | pred n ih =>
    push_cast at ih ⊢
    rw [show x + (-(n : ℝ) - 1) * Real.pi = (x + (-(n : ℝ)) * Real.pi) - Real.pi by ring,
      Real.sin_sub_pi, abs_neg, ih]

private lemma exists_angle_sector {M : ℕ} (hM : 0 < M) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ j : Fin M,
      |-Real.sin (Real.pi * (j.val : ℝ) / (M : ℝ)) * a +
        Real.cos (Real.pi * (j.val : ℝ) / (M : ℝ)) * b| ≤ Real.pi / (M : ℝ) := by
  let z : ℂ := ⟨a, b⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [z]; nlinarith
    nlinarith [norm_nonneg z]
  have ha : a = Real.cos z.arg := by
    have h := Complex.norm_mul_cos_arg z
    rw [hz_norm, one_mul] at h
    exact h.symm
  have hb : b = Real.sin z.arg := by
    have h := Complex.sin_arg z
    rw [hz_norm, div_one] at h
    exact h.symm
  let k₀ : ℤ := ⌊z.arg / Real.pi⌋
  let β : ℝ := z.arg - (k₀ : ℝ) * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hβ_lo : 0 ≤ β := by
    dsimp [β, k₀]
    have hfl : (⌊z.arg / Real.pi⌋ : ℝ) ≤ z.arg / Real.pi := Int.floor_le _
    have hmul : (⌊z.arg / Real.pi⌋ : ℝ) * Real.pi ≤ z.arg := (le_div_iff₀ hpi).mp hfl
    linarith
  have hβ_hi : β < Real.pi := by
    dsimp [β, k₀]
    have hlt : z.arg / Real.pi < (⌊z.arg / Real.pi⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : z.arg < ((⌊z.arg / Real.pi⌋ : ℝ) + 1) * Real.pi := (div_lt_iff₀ hpi).mp hlt
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let t : ℝ := β * (M : ℝ) / Real.pi
  have ht_lo : 0 ≤ t := by dsimp [t]; positivity
  have ht_hi : t < (M : ℝ) := by
    dsimp [t]
    rw [div_lt_iff₀ hpi]
    nlinarith
  let jn : ℕ := Nat.floor t
  have hjn_lt : jn < M := by
    have : (jn : ℝ) < (M : ℝ) := (Nat.floor_le ht_lo).trans_lt ht_hi
    exact_mod_cast this
  refine ⟨⟨jn, hjn_lt⟩, ?_⟩
  let φ : ℝ := Real.pi * (jn : ℝ) / (M : ℝ)
  change |-Real.sin φ * a + Real.cos φ * b| ≤ Real.pi / (M : ℝ)
  have htrig : -Real.sin φ * a + Real.cos φ * b = Real.sin (z.arg - φ) := by
    rw [ha, hb, Real.sin_sub]
    ring
  rw [htrig]
  have hshift : |Real.sin (z.arg - φ)| = |Real.sin (β - φ)| := by
    have heq : z.arg - φ = (β - φ) + (k₀ : ℝ) * Real.pi := by dsimp [β]; ring
    rw [heq, abs_sin_add_int_mul_pi]
  rw [hshift]
  have hdiff_lo : 0 ≤ β - φ := by
    have hle : (jn : ℝ) ≤ t := Nat.floor_le ht_lo
    have h1 : (jn : ℝ) * Real.pi ≤ β * (M : ℝ) := (le_div_iff₀ hpi).mp hle
    have h2 : φ ≤ β := by
      dsimp [φ]
      rw [div_le_iff₀ hM_pos]
      linarith
    linarith
  have hdiff_hi : β - φ ≤ Real.pi / (M : ℝ) := by
    have hlt : t < (jn : ℝ) + 1 := Nat.lt_floor_add_one t
    have h1 : β * (M : ℝ) < ((jn : ℝ) + 1) * Real.pi := (div_lt_iff₀ hpi).mp hlt
    have h2 : (β - φ) * (M : ℝ) = β * (M : ℝ) - Real.pi * (jn : ℝ) := by
      dsimp [φ]; field_simp [hM_pos.ne']
    rw [le_div_iff₀ hM_pos]
    linarith
  calc |Real.sin (β - φ)|
      ≤ |β - φ| := Real.abs_sin_le_abs
    _ = β - φ := abs_of_nonneg hdiff_lo
    _ ≤ Real.pi / (M : ℝ) := hdiff_hi

private lemma card_nat_in_real_Icc (S : Finset ℕ) (a b : ℝ) (hab : a ≤ b)
    (hS : ∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b) :
    (S.card : ℝ) ≤ b - a + 1 := by
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    let n := S.max' hne
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have hn_mem : n ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc m n := fun k hk =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
    have hmn : m ≤ n := Finset.min'_le S n hn_mem
    have hcard : S.card ≤ n + 1 - m := by
      have := Finset.card_le_card hsub
      rwa [Nat.card_Icc] at this
    have hcard_r : (S.card : ℝ) ≤ (n : ℝ) - (m : ℝ) + 1 := by
      have h1 : (S.card : ℝ) ≤ ((n + 1 - m : ℕ) : ℝ) := by exact_mod_cast hcard
      have h2 : ((n + 1 - m : ℕ) : ℝ) = (n : ℝ) + 1 - (m : ℝ) := by
        rw [Nat.cast_sub (by omega : m ≤ n + 1), Nat.cast_add, Nat.cast_one]
      linarith
    linarith [(hS m hm_mem).1, (hS n hn_mem).2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    linarith

private lemma card_fin_sin_le {M : ℕ} (hM : 0 < M) (β τ : ℝ) (hτ : 0 ≤ τ) :
    open Classical in
    (((Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
      |Real.sin (β - Real.pi * (j.val : ℝ) / (M : ℝ))| ≤ τ).card : ℝ) ≤
      2 * (M : ℝ) * τ + 3 := by
  classical
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let k₀ : ℤ := ⌊β / Real.pi⌋
  let β' : ℝ := β - (k₀ : ℝ) * Real.pi
  have hβ'_lo : 0 ≤ β' := by
    dsimp [β', k₀]
    have hfl : (⌊β / Real.pi⌋ : ℝ) ≤ β / Real.pi := Int.floor_le _
    linarith [(le_div_iff₀ hpi).mp hfl]
  have hβ'_hi : β' < Real.pi := by
    dsimp [β', k₀]
    have hlt : β / Real.pi < (⌊β / Real.pi⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    linarith [(div_lt_iff₀ hpi).mp hlt]
  let F := (Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
    |Real.sin (β - Real.pi * (j.val : ℝ) / (M : ℝ))| ≤ τ
  let S : Finset ℕ := F.image Fin.val
  have hS_card : S.card = F.card := Finset.card_image_of_injective F Fin.val_injective
  let c : ℝ := (M : ℝ) * β' / Real.pi
  let h : ℝ := (M : ℝ) * τ / 2
  have hh : 0 ≤ h := by dsimp [h]; positivity
  let S1 : Finset ℕ := S.filter fun (n : ℕ) => c - h ≤ (n : ℝ) ∧ (n : ℝ) ≤ c + h
  let S2 : Finset ℕ := S.filter fun (n : ℕ) => (0 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ h
  let S3 : Finset ℕ := S.filter fun (n : ℕ) => (M : ℝ) - h ≤ (n : ℝ) ∧ (n : ℝ) ≤ (M : ℝ)
  have hcover : S ⊆ S1 ∪ (S2 ∪ S3) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨j, hjF, rfl⟩
    have hsin0 : |Real.sin (β - Real.pi * (j.val : ℝ) / (M : ℝ))| ≤ τ :=
      (Finset.mem_filter.mp hjF).2
    let x : ℝ := β' - Real.pi * (j.val : ℝ) / (M : ℝ)
    have hsin : |Real.sin x| ≤ τ := by
      have heq : β - Real.pi * (j.val : ℝ) / (M : ℝ) = x + (k₀ : ℝ) * Real.pi := by
        dsimp [x, β']; ring
      rwa [heq, abs_sin_add_int_mul_pi] at hsin0
    have hj_lt : (j.val : ℝ) < (M : ℝ) := by exact_mod_cast j.isLt
    have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    have hx_gt : -Real.pi < x := by
      dsimp [x]
      have h1 : Real.pi * (j.val : ℝ) / (M : ℝ) < Real.pi := by
        rw [div_lt_iff₀ hM_pos]; nlinarith
      linarith
    have hx_lt : x < Real.pi := by
      dsimp [x]
      have h1 : 0 ≤ Real.pi * (j.val : ℝ) / (M : ℝ) := by positivity
      linarith
    by_cases hmid : |x| ≤ Real.pi / 2
    · have hjor : 2 / Real.pi * |x| ≤ |Real.sin x| := Real.mul_abs_le_abs_sin hmid
      have hx_bd : |x| ≤ Real.pi / 2 * τ := by
        have h1 : 2 / Real.pi * |x| ≤ τ := hjor.trans hsin
        rw [div_mul_eq_mul_div] at h1
        have h2 : 2 * |x| ≤ τ * Real.pi := (div_le_iff₀ hpi).mp h1
        linarith
      have hxb := abs_le.mp hx_bd
      have hc1 : c - h ≤ (j.val : ℝ) := by
        have h1 : β' - Real.pi / 2 * τ ≤ Real.pi * (j.val : ℝ) / (M : ℝ) := by dsimp [x] at hxb; linarith
        have h2 : (β' - Real.pi / 2 * τ) * (M : ℝ) ≤ Real.pi * (j.val : ℝ) := (le_div_iff₀ hM_pos).mp h1
        have h3 : (c - h) * Real.pi = (β' - Real.pi / 2 * τ) * (M : ℝ) := by
          dsimp [c, h]; field_simp [hpi.ne']
        nlinarith
      have hc2 : (j.val : ℝ) ≤ c + h := by
        have h1 : Real.pi * (j.val : ℝ) / (M : ℝ) ≤ β' + Real.pi / 2 * τ := by dsimp [x] at hxb; linarith
        have h2 : Real.pi * (j.val : ℝ) ≤ (β' + Real.pi / 2 * τ) * (M : ℝ) := (div_le_iff₀ hM_pos).mp h1
        have h3 : (c + h) * Real.pi = (β' + Real.pi / 2 * τ) * (M : ℝ) := by
          dsimp [c, h]; field_simp [hpi.ne']
        nlinarith
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hc1, hc2⟩)
    · push Not at hmid
      rcases lt_abs.mp hmid with hpos | hneg
      · let y := Real.pi - x
        have hy_abs : |y| ≤ Real.pi / 2 := by
          rw [abs_le]; dsimp [y]; constructor <;> linarith
        have hys : |Real.sin y| = |Real.sin x| := by
          dsimp [y]; rw [Real.sin_pi_sub]
        have hjor : 2 / Real.pi * |y| ≤ |Real.sin y| := Real.mul_abs_le_abs_sin hy_abs
        have hy_bd : Real.pi - x ≤ Real.pi / 2 * τ := by
          have hy_nn : 0 ≤ y := by dsimp [y]; linarith
          have h1 : 2 / Real.pi * y ≤ τ := by rw [abs_of_nonneg hy_nn] at hjor; linarith
          rw [div_mul_eq_mul_div] at h1
          have h2 : 2 * y ≤ τ * Real.pi := (div_le_iff₀ hpi).mp h1
          dsimp [y] at h2; linarith
        have hj_hi : (j.val : ℝ) ≤ h := by
          have h1 : Real.pi * (j.val : ℝ) / (M : ℝ) ≤ Real.pi / 2 * τ := by dsimp [x] at hy_bd; linarith
          have h2 : Real.pi * (j.val : ℝ) ≤ Real.pi / 2 * τ * (M : ℝ) := (div_le_iff₀ hM_pos).mp h1
          have h3 : h * Real.pi = Real.pi / 2 * τ * (M : ℝ) := by dsimp [h]; ring
          nlinarith
        exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hj_nn, hj_hi⟩))
      · let y := x + Real.pi
        have hy_abs : |y| ≤ Real.pi / 2 := by
          rw [abs_le]; dsimp [y]; constructor <;> linarith
        have hys : |Real.sin y| = |Real.sin x| := by
          dsimp [y]; rw [Real.sin_add_pi, abs_neg]
        have hjor : 2 / Real.pi * |y| ≤ |Real.sin y| := Real.mul_abs_le_abs_sin hy_abs
        have hy_bd : x + Real.pi ≤ Real.pi / 2 * τ := by
          have hy_nn : 0 ≤ y := by dsimp [y]; linarith
          have h1 : 2 / Real.pi * y ≤ τ := by rw [abs_of_nonneg hy_nn] at hjor; linarith
          rw [div_mul_eq_mul_div] at h1
          have h2 : 2 * y ≤ τ * Real.pi := (div_le_iff₀ hpi).mp h1
          dsimp [y] at h2; linarith
        have hj_lo : (M : ℝ) - h ≤ (j.val : ℝ) := by
          have h1 : Real.pi - Real.pi / 2 * τ ≤ Real.pi * (j.val : ℝ) / (M : ℝ) := by
            dsimp [x] at hy_bd; linarith
          have h2 : (Real.pi - Real.pi / 2 * τ) * (M : ℝ) ≤ Real.pi * (j.val : ℝ) :=
            (le_div_iff₀ hM_pos).mp h1
          have h3 : ((M : ℝ) - h) * Real.pi = (Real.pi - Real.pi / 2 * τ) * (M : ℝ) := by
            dsimp [h]; ring
          nlinarith
        exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hj_lo, hj_lt.le⟩))
  have h1 : (S1.card : ℝ) ≤ (c + h) - (c - h) + 1 :=
    card_nat_in_real_Icc S1 (c - h) (c + h) (by linarith) (fun n hn => (Finset.mem_filter.mp hn).2)
  have h2 : (S2.card : ℝ) ≤ h - 0 + 1 :=
    card_nat_in_real_Icc S2 0 h hh (fun n hn => (Finset.mem_filter.mp hn).2)
  have h3 : (S3.card : ℝ) ≤ (M : ℝ) - ((M : ℝ) - h) + 1 :=
    card_nat_in_real_Icc S3 ((M : ℝ) - h) (M : ℝ) (by linarith)
      (fun n hn => (Finset.mem_filter.mp hn).2)
  have hcard_le : S.card ≤ S1.card + (S2.card + S3.card) := by
    calc S.card ≤ (S1 ∪ (S2 ∪ S3)).card := Finset.card_le_card hcover
      _ ≤ S1.card + (S2 ∪ S3).card := Finset.card_union_le _ _
      _ ≤ S1.card + (S2.card + S3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
  have hcard_r : (F.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
    rw [← hS_card]
    have : (S.card : ℝ) ≤ ((S1.card + (S2.card + S3.card) : ℕ) : ℝ) := by exact_mod_cast hcard_le
    push_cast at this
    linarith
  have h4h : 4 * h = 2 * (M : ℝ) * τ := by dsimp [h]; ring
  linarith

private noncomputable def slab (p₀ : Direction 3 × Space 3) (φ δ : ℝ) : Set (Space 3) :=
  {x : Space 3 | |(rot12 φ (reflectToE0 p₀.1 (x - p₀.2))) 2| ≤ 5 * δ}

private lemma measurableSet_slab (p₀ : Direction 3 × Space 3) (φ δ : ℝ) :
    MeasurableSet (slab p₀ φ δ) := by
  have hcont : Continuous (fun x : Space 3 => |(rot12 φ (reflectToE0 p₀.1 (x - p₀.2))) 2|) := by
    have h1 : Continuous (fun x : Space 3 => rot12 φ (reflectToE0 p₀.1 (x - p₀.2))) :=
      (rot12 φ).continuous.comp ((reflectToE0 p₀.1).continuous.comp (continuous_id.sub continuous_const))
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp h1).abs
  exact isClosed_le hcont continuous_const |>.measurableSet

private lemma tube_subset_slab {δ : ℝ} (_hδ : 0 < δ)
    (p₀ p : Direction 3 × Space 3) (φ : ℝ)
    (hne : (tube δ p₀ ∩ tube δ p).Nonempty)
    (hdir : |(rot12 φ (reflectToE0 p₀.1 (p.1 : Space 3))) 2| ≤ 2 * δ) :
    tube δ p ⊆ slab p₀ φ δ := by
  obtain ⟨x₀, ⟨t₀, ht₀, hd₀⟩, ⟨s₀, hs₀, hdp₀⟩⟩ := hne
  let u₀ : Space 3 := x₀ - (p₀.2 + t₀ • (p₀.1 : Space 3))
  let v₀ : Space 3 := x₀ - (p.2 + s₀ • (p.1 : Space 3))
  have hu₀ : ‖u₀‖ ≤ δ := by simpa [u₀, dist_eq_norm] using hd₀
  have hv₀ : ‖v₀‖ ≤ δ := by simpa [v₀, dist_eq_norm] using hdp₀
  rintro y ⟨s, hsI, hdp⟩
  let w : Space 3 := y - (p.2 + s • (p.1 : Space 3))
  have hw : ‖w‖ ≤ δ := by simpa [w, dist_eq_norm] using hdp
  let err : Space 3 := u₀ - v₀ + w
  have herr : ‖err‖ ≤ 3 * δ := by
    calc ‖err‖ = ‖u₀ - v₀ + w‖ := rfl
      _ ≤ ‖u₀ - v₀‖ + ‖w‖ := norm_add_le _ _
      _ ≤ (‖u₀‖ + ‖v₀‖) + ‖w‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ 3 * δ := by linarith
  have hydiff : y - p₀.2 = t₀ • (p₀.1 : Space 3) + (s - s₀) • (p.1 : Space 3) + err := by
    dsimp [u₀, v₀, w, err]; module
  let W : Space 3 ≃ₗᵢ[ℝ] Space 3 := (reflectToE0 p₀.1).trans (rot12 φ)
  have hW_p0 : (W (p₀.1 : Space 3)) 2 = 0 := by
    change (rot12 φ (reflectToE0 p₀.1 (p₀.1 : Space 3))) 2 = 0
    rw [reflectToE0_apply, rot12_apply_2]
    simp [e0]
  have hW_y : (W (y - p₀.2)) 2 = (s - s₀) * (W (p.1 : Space 3)) 2 + (W err) 2 := by
    rw [hydiff, map_add, map_add, map_smul, map_smul]
    simp [hW_p0]
  have hs_abs : |s - s₀| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hsI.1, hsI.2, hs₀.1, hs₀.2]
  have herr2 : |(W err) 2| ≤ 3 * δ := by
    calc |(W err) 2| ≤ ‖W err‖ := abs_coord_le_norm (W err) 2
      _ = ‖err‖ := W.norm_map err
      _ ≤ 3 * δ := herr
  have hdir' : |(W (p.1 : Space 3)) 2| ≤ 2 * δ := hdir
  show |(W (y - p₀.2)) 2| ≤ 5 * δ
  rw [hW_y]
  calc |(s - s₀) * (W (p.1 : Space 3)) 2 + (W err) 2|
      ≤ |(s - s₀) * (W (p.1 : Space 3)) 2| + |(W err) 2| := abs_add_le _ _
    _ = |s - s₀| * |(W (p.1 : Space 3)) 2| + |(W err) 2| := by rw [abs_mul]
    _ ≤ 1 * (2 * δ) + 3 * δ := by
        have hm := mul_le_mul hs_abs hdir' (abs_nonneg _) (by norm_num)
        linarith
    _ = 5 * δ := by ring

private lemma exists_slab_subprism {δ ψ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hδψ : δ ≤ ψ)
    (p₀ p : Direction 3 × Space 3) (φ : ℝ)
    (hdir : |(rot12 φ (reflectToE0 p₀.1 (p.1 : Space 3))) 2| ≤ 2 * δ) :
    ∃ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3),
      ∀ q : Direction 3 × Space 3,
        (tube δ p ∩ tube δ q).Nonempty →
        sPerp p.1 q.1 ≤ ψ →
        tube δ q ⊆ slab p₀ φ δ →
        tube δ q ⊆ (fun z : Space 3 => U z + x₀) ''
          {z : Space 3 | z 0 ∈ Icc 0 6 ∧ z 1 ∈ Icc 0 (8 * ψ) ∧ z 2 ∈ Icc 0 (10 * δ)} := by
  let W : Space 3 ≃ₗᵢ[ℝ] Space 3 := (reflectToE0 p₀.1).trans (rot12 φ)
  let dp : Space 3 := W (p.1 : Space 3)
  have hdp_norm : ‖dp‖ = 1 := by
    dsimp [dp]; rw [W.norm_map]; simp
  have hdp_sq : (dp 0) ^ 2 + (dp 1) ^ 2 + (dp 2) ^ 2 = 1 := by
    have h1 : ‖dp‖ ^ 2 = 1 := by rw [hdp_norm]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    linarith
  have hdp2_sq : (dp 2) ^ 2 ≤ 1 / 4 := by
    have h1 : |dp 2| ≤ 1 / 2 := hdir.trans (by linarith)
    nlinarith [sq_abs (dp 2), abs_nonneg (dp 2)]
  have hr2_pos : 0 < (dp 0) ^ 2 + (dp 1) ^ 2 := by linarith
  let r₀ : ℝ := Real.sqrt ((dp 0) ^ 2 + (dp 1) ^ 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hr2_pos
  let c : ℝ := dp 0 / r₀
  let s : ℝ := dp 1 / r₀
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    have hsq : r₀ ^ 2 = (dp 0) ^ 2 + (dp 1) ^ 2 := Real.sq_sqrt hr2_pos.le
    field_simp [hr₀_pos.ne']
    linarith
  let Q : Space 3 ≃ₗᵢ[ℝ] Space 3 := W.trans (rot01CS c s hcs)
  have hQ_p1 : (Q (p.1 : Space 3)) 1 = 0 := by
    change (rot01CS c s hcs dp) 1 = 0
    rw [rot01CS_apply_1]
    dsimp [c, s]
    field_simp [hr₀_pos.ne']
    ring
  have hQ_coord2 : ∀ v : Space 3, (Q v) 2 = (W v) 2 := fun v => rot01CS_apply_2 c s hcs (W v)
  let shift : Space 3 := WithLp.toLp 2 ![3, 4 * ψ, 5 * δ - (Q (p₀.2 - p.2)) 2]
  let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := Q.symm
  let x₀ : Space 3 := p.2 - U shift
  refine ⟨U, x₀, ?_⟩
  intro q hne hsp hq_slab
  obtain ⟨x₁, ⟨t₁, ht₁, hdp₁⟩, ⟨s₁, hs₁, hdq₁⟩⟩ := hne
  let u₁ : Space 3 := x₁ - (p.2 + t₁ • (p.1 : Space 3))
  let v₁ : Space 3 := x₁ - (q.2 + s₁ • (q.1 : Space 3))
  have hu₁ : ‖u₁‖ ≤ δ := by simpa [u₁, dist_eq_norm] using hdp₁
  have hv₁ : ‖v₁‖ ≤ δ := by simpa [v₁, dist_eq_norm] using hdq₁
  rintro y hyq
  rcases hyq with ⟨s₂, hs₂, hdq₂⟩
  let w : Space 3 := y - (q.2 + s₂ • (q.1 : Space 3))
  have hw : ‖w‖ ≤ δ := by simpa [w, dist_eq_norm] using hdq₂
  let err : Space 3 := u₁ - v₁ + w
  have herr : ‖err‖ ≤ 3 * δ := by
    calc ‖err‖ = ‖u₁ - v₁ + w‖ := rfl
      _ ≤ ‖u₁ - v₁‖ + ‖w‖ := norm_add_le _ _
      _ ≤ (‖u₁‖ + ‖v₁‖) + ‖w‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ 3 * δ := by linarith
  have hydiff : y - p.2 = t₁ • (p.1 : Space 3) + (s₂ - s₁) • (q.1 : Space 3) + err := by
    dsimp [u₁, v₁, w, err]; module
  have hs_abs : |s₂ - s₁| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hs₂.1, hs₂.2, hs₁.1, hs₁.2]
  have hq1_bound : |(Q (q.1 : Space 3)) 1| ≤ ψ := by
    have hperp_eq : (Q (q.1 : Space 3)) 1 = (Q (perpVec p.1 (q.1 : Space 3))) 1 := by
      dsimp [perpVec]
      rw [map_sub, map_smul]
      simp [hQ_p1]
    rw [hperp_eq]
    calc |(Q (perpVec p.1 (q.1 : Space 3))) 1|
        ≤ ‖Q (perpVec p.1 (q.1 : Space 3))‖ := abs_coord_le_norm _ 1
      _ = ‖perpVec p.1 (q.1 : Space 3)‖ := Q.norm_map _
      _ = sPerp p.1 q.1 := rfl
      _ ≤ ψ := hsp
  have hQ_y0 : |(Q (y - p.2)) 0| ≤ 3 := by
    have hexp : (Q (y - p.2)) 0 =
        t₁ * (Q (p.1 : Space 3)) 0 + (s₂ - s₁) * (Q (q.1 : Space 3)) 0 + (Q err) 0 := by
      rw [hydiff, map_add, map_add, map_smul, map_smul]
      simp
    have hp0 : |(Q (p.1 : Space 3)) 0| ≤ 1 := by
      calc |(Q (p.1 : Space 3)) 0| ≤ ‖Q (p.1 : Space 3)‖ := abs_coord_le_norm _ 0
        _ = ‖(p.1 : Space 3)‖ := Q.norm_map _
        _ = 1 := by simp
    have hq0 : |(Q (q.1 : Space 3)) 0| ≤ 1 := by
      calc |(Q (q.1 : Space 3)) 0| ≤ ‖Q (q.1 : Space 3)‖ := abs_coord_le_norm _ 0
        _ = ‖(q.1 : Space 3)‖ := Q.norm_map _
        _ = 1 := by simp
    have he0 : |(Q err) 0| ≤ 3 * δ := by
      calc |(Q err) 0| ≤ ‖Q err‖ := abs_coord_le_norm _ 0
        _ = ‖err‖ := Q.norm_map _
        _ ≤ 3 * δ := herr
    rw [hexp]
    have ht1_abs : |t₁| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht₁.1, ht₁.2]
    calc |t₁ * (Q (p.1 : Space 3)) 0 + (s₂ - s₁) * (Q (q.1 : Space 3)) 0 + (Q err) 0|
        ≤ |t₁ * (Q (p.1 : Space 3)) 0 + (s₂ - s₁) * (Q (q.1 : Space 3)) 0| + |(Q err) 0| :=
          abs_add_le _ _
      _ ≤ |t₁ * (Q (p.1 : Space 3)) 0| + |(s₂ - s₁) * (Q (q.1 : Space 3)) 0| + |(Q err) 0| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |t₁| * |(Q (p.1 : Space 3)) 0| + |s₂ - s₁| * |(Q (q.1 : Space 3)) 0| + |(Q err) 0| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 + 1 * 1 + 3 * δ := by
          have m1 := mul_le_mul ht1_abs hp0 (abs_nonneg _) (by norm_num)
          have m2 := mul_le_mul hs_abs hq0 (abs_nonneg _) (by norm_num)
          linarith
      _ ≤ 3 := by linarith
  have hQ_y1 : |(Q (y - p.2)) 1| ≤ 4 * ψ := by
    have hexp : (Q (y - p.2)) 1 = (s₂ - s₁) * (Q (q.1 : Space 3)) 1 + (Q err) 1 := by
      rw [hydiff, map_add, map_add, map_smul, map_smul]
      simp [hQ_p1]
    have he1 : |(Q err) 1| ≤ 3 * δ := by
      calc |(Q err) 1| ≤ ‖Q err‖ := abs_coord_le_norm _ 1
        _ = ‖err‖ := Q.norm_map _
        _ ≤ 3 * δ := herr
    rw [hexp]
    calc |(s₂ - s₁) * (Q (q.1 : Space 3)) 1 + (Q err) 1|
        ≤ |(s₂ - s₁) * (Q (q.1 : Space 3)) 1| + |(Q err) 1| := abs_add_le _ _
      _ = |s₂ - s₁| * |(Q (q.1 : Space 3)) 1| + |(Q err) 1| := by rw [abs_mul]
      _ ≤ 1 * ψ + 3 * δ := by
          have m1 := mul_le_mul hs_abs hq1_bound (abs_nonneg _) (by norm_num)
          linarith
      _ ≤ 4 * ψ := by linarith
  have hy_slab : |(W (y - p₀.2)) 2| ≤ 5 * δ := hq_slab ⟨s₂, hs₂, hdq₂⟩
  let z : Space 3 := Q (y - p.2) + shift
  have hz_eq : U z + x₀ = y := by
    dsimp [z, U, x₀]
    rw [map_add, LinearIsometryEquiv.symm_apply_apply]
    abel
  have hc0 := abs_le.mp hQ_y0
  have hc1 := abs_le.mp hQ_y1
  have hc2 := abs_le.mp hy_slab
  refine ⟨z, ⟨?_, ?_, ?_⟩, hz_eq⟩
  · have hz0 : z 0 = (Q (y - p.2)) 0 + 3 := by simp [z, shift]
    rw [hz0]; constructor <;> linarith
  · have hz1 : z 1 = (Q (y - p.2)) 1 + 4 * ψ := by simp [z, shift]
    rw [hz1]; constructor <;> linarith
  · have hz2 : z 2 = (W (y - p₀.2)) 2 + 5 * δ := by
      have hsub_eq : y - p.2 = (y - p₀.2) + (p₀.2 - p.2) := by abel
      have hq2 : (Q (y - p.2)) 2 = (Q (y - p₀.2)) 2 + (Q (p₀.2 - p.2)) 2 := by
        rw [hsub_eq, map_add]; rfl
      have hz2' : z 2 = (Q (y - p.2)) 2 + (5 * δ - (Q (p₀.2 - p.2)) 2) := by simp [z, shift]
      rw [hz2', hq2, hQ_coord2]
      ring
    rw [hz2]; constructor <;> linarith

private lemma slab_overlap_outside_cyl {M : ℕ} (hM : 0 < M) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (p₀ : Direction 3 × Space 3) {x : Space 3} (hx : x ∉ cyl p₀ r) :
    open Classical in
    (((Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
      x ∈ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).card : ℝ) ≤
      2 * (M : ℝ) * (5 * δ / r) + 3 := by
  classical
  let v : Space 3 := reflectToE0 p₀.1 (x - p₀.2)
  have hnorm_gt : r < ‖perpVec p₀.1 (x - p₀.2)‖ := lt_of_not_ge hx
  let w : ℂ := ⟨v 1, v 2⟩
  have hw_norm : ‖w‖ = ‖perpVec p₀.1 (x - p₀.2)‖ := by
    have hsq : ‖w‖ ^ 2 = ‖perpVec p₀.1 (x - p₀.2)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, norm_perpVec_sq_eq]
      dsimp [w, v]; ring
    nlinarith [norm_nonneg w, norm_nonneg (perpVec p₀.1 (x - p₀.2))]
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw1 : v 1 = ‖w‖ * Real.cos w.arg := by
    have h := Complex.norm_mul_cos_arg w
    exact h.symm
  have hw2 : v 2 = ‖w‖ * Real.sin w.arg := by
    have h := Complex.sin_arg w
    have h1 : Real.sin w.arg * ‖w‖ = v 2 := (eq_div_iff hw_pos.ne').mp h
    linarith
  have hsub :
      ((Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
        x ∈ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ) ⊆
      ((Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
        |Real.sin (w.arg - Real.pi * (j.val : ℝ) / (M : ℝ))| ≤ 5 * δ / r) := by
    intro j hj
    have hmem : |(rot12 (Real.pi * (j.val : ℝ) / (M : ℝ)) v) 2| ≤ 5 * δ :=
      (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    let φ := Real.pi * (j.val : ℝ) / (M : ℝ)
    have heq : (rot12 φ v) 2 = ‖w‖ * Real.sin (w.arg - φ) := by
      rw [rot12_apply_2, hw1, hw2, Real.sin_sub]
      ring
    rw [heq, abs_mul, abs_of_pos hw_pos] at hmem
    have h1 : r * |Real.sin (w.arg - φ)| ≤ 5 * δ := by
      calc r * |Real.sin (w.arg - φ)|
          ≤ ‖w‖ * |Real.sin (w.arg - φ)| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ 5 * δ := hmem
    exact (le_div_iff₀ hr).mpr (by linarith)
  have hle : (((Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
      x ∈ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).card : ℝ) ≤
      (((Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
      |Real.sin (w.arg - Real.pi * (j.val : ℝ) / (M : ℝ))| ≤ 5 * δ / r).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hle.trans (card_fin_sin_le hM w.arg (5 * δ / r) (by positivity))

/-! ### Section 4: Analytical helpers (AM-GM, Bernoulli dyadic bound, averaging) -/

private lemma am_gm_ennreal {lam : ℝ} (hlam : 0 < lam) (a : ℝ≥0∞) :
    2 * a ≤ ENNReal.ofReal lam + ENNReal.ofReal (lam⁻¹) * (a * a) := by
  by_cases ha : a = ⊤
  · subst ha
    have hne : ENNReal.ofReal (lam⁻¹) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      linarith [inv_pos.mpr hlam]
    rw [ENNReal.top_mul_top, ENNReal.mul_top hne, add_top]
    exact le_top
  · have ha_eq : a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
    rw [ha_eq]
    have hr : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul hr,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le),
      ← ENNReal.ofReal_add hlam.le (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsq : 0 ≤ (lam - a.toReal) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ lam⁻¹ * (lam - a.toReal) ^ 2 := mul_nonneg (inv_nonneg.mpr hlam.le) hsq
    have hexp : lam⁻¹ * (lam - a.toReal) ^ 2 = lam - 2 * a.toReal + lam⁻¹ * (a.toReal * a.toReal) := by
      field_simp [hlam.ne']; ring
    linarith

private lemma indicator_one_mul_indicator_one (s t : Set (Space 3)) (x : Space 3) :
    s.indicator (1 : Space 3 → ℝ≥0∞) x * t.indicator (1 : Space 3 → ℝ≥0∞) x =
      (s ∩ t).indicator (1 : Space 3 → ℝ≥0∞) x := by
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp [Set.indicator, hs, ht]

private lemma exists_ge_div_card {ι : Type*} {S : Finset ι} (hSne : S.Nonempty)
    {g : ι → ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) (hsum : ENNReal.ofReal r ≤ ∑ x ∈ S, g x) :
    ∃ x ∈ S, ENNReal.ofReal (r / (S.card : ℝ)) ≤ g x := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · obtain ⟨x, hx⟩ := hSne
    refine ⟨x, hx, ?_⟩
    simp
  · by_contra h
    push Not at h
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    have hlt_real : ∀ x ∈ S, (g x).toReal < r / (S.card : ℝ) := fun x hx => by
      have hfin : g x ≠ ⊤ := ne_top_of_lt ((h x hx).trans ENNReal.ofReal_lt_top)
      have h1 : ENNReal.ofReal (g x).toReal < ENNReal.ofReal (r / (S.card : ℝ)) := by
        rw [ENNReal.ofReal_toReal hfin]
        exact h x hx
      exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hr_pos hcard_pos)).mp h1
    have hsum_lt : ∑ x ∈ S, (g x).toReal < ∑ _x ∈ S, (r / (S.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hSne hlt_real
    have hrhs_real : ∑ _x ∈ S, (r / (S.card : ℝ)) = r := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
    have hsum_eq : ∑ x ∈ S, g x = ENNReal.ofReal (∑ x ∈ S, (g x).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
      refine Finset.sum_congr rfl fun x hx => ?_
      exact (ENNReal.ofReal_toReal (ne_top_of_lt ((h x hx).trans ENNReal.ofReal_lt_top))).symm
    have hstrict : ∑ x ∈ S, g x < ENNReal.ofReal r := by
      rw [hsum_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith)
    exact not_lt_of_ge hsum hstrict

private lemma dyadic_count_bernoulli {δ a η : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ha : 0 < a) (hη : 0 < η) {K : ℕ} (hK : ∀ m : ℕ, m < K → (2 : ℝ) ^ m * δ ^ a < 1) :
    (K : ℝ) ≤ (1 + 1 / ((2 : ℝ) ^ (η / a) - 1)) * δ ^ (-η) := by
  have hb : (1 : ℝ) < (2 : ℝ) ^ (η / a) :=
    Real.one_lt_rpow (by norm_num) (div_pos hη ha)
  have ht : 0 < (2 : ℝ) ^ (η / a) - 1 := by linarith
  have h1_le : (1 : ℝ) ≤ δ ^ (-η) := by
    have h0 : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδ.le η
    rw [h0, one_le_inv₀ (Real.rpow_pos_of_pos hδ η)]
    exact Real.rpow_le_one hδ.le hδ1 hη.le
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp only [Nat.cast_zero]
    positivity
  · let m := K - 1
    have hm_lt : m < K := Nat.sub_lt hKpos Nat.one_pos
    have h2m : (2 : ℝ) ^ m * δ ^ a < 1 := hK m hm_lt
    have h2m_le : (2 : ℝ) ^ m ≤ δ ^ (-a) := by
      rw [Real.rpow_neg hδ.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hδ a)]
      exact h2m.le
    have hpow : ((2 : ℝ) ^ (η / a)) ^ m ≤ δ ^ (-η) := by
      calc ((2 : ℝ) ^ (η / a)) ^ m
          = ((2 : ℝ) ^ (η / a)) ^ (m : ℝ) := (Real.rpow_natCast _ m).symm
        _ = (2 : ℝ) ^ ((η / a) * (m : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ ((m : ℝ) * (η / a)) := by ring_nf
        _ = ((2 : ℝ) ^ (m : ℝ)) ^ (η / a) := Real.rpow_mul (by norm_num) _ _
        _ = ((2 : ℝ) ^ m) ^ (η / a) := by rw [Real.rpow_natCast]
        _ ≤ (δ ^ (-a)) ^ (η / a) :=
            Real.rpow_le_rpow (by positivity) h2m_le (div_pos hη ha).le
        _ = δ ^ ((-a) * (η / a)) := (Real.rpow_mul hδ.le _ _).symm
        _ = δ ^ (-η) := by congr 1; field_simp [ha.ne']
    have hbern : 1 + (m : ℝ) * ((2 : ℝ) ^ (η / a) - 1) ≤ ((2 : ℝ) ^ (η / a)) ^ m := by
      have := one_add_mul_le_pow (a := (2 : ℝ) ^ (η / a) - 1) (by linarith) m
      simpa [add_sub_cancel] using this
    have hm_le : (m : ℝ) ≤ δ ^ (-η) / ((2 : ℝ) ^ (η / a) - 1) := by
      rw [le_div_iff₀ ht]
      linarith
    have hKm : (K : ℝ) = (m : ℝ) + 1 := by
      dsimp [m]
      rw [Nat.cast_sub hKpos, Nat.cast_one]
      ring
    rw [hKm]
    calc (m : ℝ) + 1
        ≤ δ ^ (-η) / ((2 : ℝ) ^ (η / a) - 1) + δ ^ (-η) := add_le_add hm_le h1_le
      _ = (1 + 1 / ((2 : ℝ) ^ (η / a) - 1)) * δ ^ (-η) := by ring

/-! ### Section 5: Plate L^2 sum and broad-set measurability / counting -/

private lemma sum_inter_in_slab_le {δ η : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (T Tj : Finset (Direction 3 × Space 3)) (hTj_sub : Tj ⊆ T)
    (p₀ : Direction 3 × Space 3) (φ : ℝ)
    (hWolff : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' : Finset (Direction 3 × Space 3), T' ⊆ T →
        (∀ p ∈ T',
          tube δ p ⊆
          (fun z : Space 3 => U z + x₀) ''
            {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
        (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ))
    (hTj_slab : ∀ q ∈ Tj, tube δ q ⊆ slab p₀ φ δ)
    (L : ℕ) (hL_ge : 1 ≤ (2 : ℝ) ^ L * δ) (hL_lt : (2 : ℝ) ^ L * δ < 2)
    (p : Direction 3 × Space 3)
    (hdir : |(rot12 φ (reflectToE0 p₀.1 (p.1 : Space 3))) 2| ≤ 2 * δ) :
    ∑ q ∈ Tj, volume (tube δ p ∩ tube δ q) ≤
      ENNReal.ofReal (38400 * ((L : ℝ) + 1) * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
  classical
  have hδ2 : δ ≤ 1 / 2 := by linarith
  let A₀ : Finset (Direction 3 × Space 3) :=
    Tj.filter (fun q => (tube δ p ∩ tube δ q).Nonempty ∧ sPerp p.1 q.1 ≤ δ)
  let A : ℕ → Finset (Direction 3 × Space 3) := fun b =>
    Tj.filter (fun q => (tube δ p ∩ tube δ q).Nonempty ∧
      (2 : ℝ) ^ b * δ < sPerp p.1 q.1 ∧ sPerp p.1 q.1 ≤ (2 : ℝ) ^ (b + 1) * δ)
  have hcover : ∀ q ∈ Tj,
      volume (tube δ p ∩ tube δ q) ≤
        (if q ∈ A₀ then volume (tube δ p ∩ tube δ q) else 0) +
        ∑ b ∈ Finset.range L, (if q ∈ A b then volume (tube δ p ∩ tube δ q) else 0) := by
    intro q hq
    by_cases hne : (tube δ p ∩ tube δ q).Nonempty
    · by_cases hle : sPerp p.1 q.1 ≤ δ
      · have hmem : q ∈ A₀ := Finset.mem_filter.mpr ⟨hq, hne, hle⟩
        rw [if_pos hmem]
        exact le_self_add
      · push Not at hle
        have hexm : ∃ m : ℕ, sPerp p.1 q.1 ≤ (2 : ℝ) ^ m * δ :=
          ⟨L, (sPerp_le_one p.1 q.1).trans hL_ge⟩
        let m : ℕ := Nat.find hexm
        have hm_spec : sPerp p.1 q.1 ≤ (2 : ℝ) ^ m * δ := Nat.find_spec hexm
        have hm_leL : m ≤ L := Nat.find_min' hexm ((sPerp_le_one p.1 q.1).trans hL_ge)
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
          rw [hm0', pow_zero, one_mul] at hm_spec
          linarith
        let b : ℕ := m - 1
        have hb_lt : b < L := lt_of_lt_of_le (Nat.sub_lt hm_pos Nat.one_pos) hm_leL
        have hb_gt : (2 : ℝ) ^ b * δ < sPerp p.1 q.1 := by
          have hnot := Nat.find_min hexm (Nat.sub_lt hm_pos Nat.one_pos)
          exact lt_of_not_ge hnot
        have hb_le : sPerp p.1 q.1 ≤ (2 : ℝ) ^ (b + 1) * δ := by
          rwa [Nat.sub_add_cancel hm_pos]
        have hmem : q ∈ A b := Finset.mem_filter.mpr ⟨hq, hne, hb_gt, hb_le⟩
        refine le_trans ?_ le_add_self
        have hterm : volume (tube δ p ∩ tube δ q) =
            (if q ∈ A b then volume (tube δ p ∩ tube δ q) else 0) := by
          rw [if_pos hmem]
        exact hterm.le.trans (Finset.single_le_sum
          (f := fun i => if q ∈ A i then volume (tube δ p ∩ tube δ q) else 0)
          (fun _ _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_range.mpr hb_lt))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact zero_le
  have hsum_split :
      ∑ q ∈ Tj, volume (tube δ p ∩ tube δ q) ≤
        ∑ q ∈ A₀, volume (tube δ p ∩ tube δ q) +
        ∑ b ∈ Finset.range L, ∑ q ∈ A b, volume (tube δ p ∩ tube δ q) := by
    calc ∑ q ∈ Tj, volume (tube δ p ∩ tube δ q)
        ≤ ∑ q ∈ Tj, ((if q ∈ A₀ then volume (tube δ p ∩ tube δ q) else 0) +
            ∑ b ∈ Finset.range L, (if q ∈ A b then volume (tube δ p ∩ tube δ q) else 0)) :=
          Finset.sum_le_sum hcover
      _ = (∑ q ∈ Tj, if q ∈ A₀ then volume (tube δ p ∩ tube δ q) else 0) +
            ∑ q ∈ Tj, ∑ b ∈ Finset.range L,
              (if q ∈ A b then volume (tube δ p ∩ tube δ q) else 0) :=
          Finset.sum_add_distrib
      _ = ∑ q ∈ A₀, volume (tube δ p ∩ tube δ q) +
            ∑ b ∈ Finset.range L, ∑ q ∈ A b, volume (tube δ p ∩ tube δ q) := by
          congr 1
          · rw [← Finset.sum_filter]
            have hf : Tj.filter (fun q => q ∈ A₀) = A₀ := by ext q; simp [A₀]
            rw [hf]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.sum_filter]
            have hf : Tj.filter (fun q => q ∈ A b) = A b := by ext q; simp [A]
            rw [hf]
  have hA₀_sum :
      ∑ q ∈ A₀, volume (tube δ p ∩ tube δ q) ≤
        ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
    obtain ⟨U, x₀, hprism⟩ := exists_slab_subprism hδ hδ4 le_rfl p₀ p φ hdir
    have hA₀_card : (A₀.card : ℝ) ≤ 480 * δ ^ (-η) * δ ^ 2 * (T.card : ℝ) := by
      have hw := hWolff U x₀ 6 (8 * δ) (10 * δ)
        (by norm_num) (by positivity) (by positivity)
        A₀ ((Finset.filter_subset _ Tj).trans hTj_sub)
        (fun q hq => by
          have hq' := Finset.mem_filter.mp hq
          exact hprism q hq'.2.1 hq'.2.2 (hTj_slab q hq'.1))
      calc (A₀.card : ℝ)
          ≤ δ ^ (-η) * (6 * (8 * δ) * (10 * δ)) * (T.card : ℝ) := hw
        _ = 480 * δ ^ (-η) * δ ^ 2 * (T.card : ℝ) := by ring
    calc ∑ q ∈ A₀, volume (tube δ p ∩ tube δ q)
        ≤ ∑ _q ∈ A₀, ENNReal.ofReal (8 * δ ^ 2) :=
          Finset.sum_le_sum fun q _ => (measure_mono Set.inter_subset_left).trans
            (volume_tube_le hδ hδ2 p)
      _ = (A₀.card : ℝ≥0∞) * ENNReal.ofReal (8 * δ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((A₀.card : ℝ) * (8 * δ ^ 2)) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (A₀.card : ℝ) * (8 * δ ^ 2) ≤
              (480 * δ ^ (-η) * δ ^ 2 * (T.card : ℝ)) * (8 * δ ^ 2) :=
            mul_le_mul_of_nonneg_right hA₀_card (by positivity)
          have hnn : 0 ≤ δ ^ (-η) * δ ^ 4 * (T.card : ℝ) := by positivity
          nlinarith
  have hAb_sum : ∀ b ∈ Finset.range L,
      ∑ q ∈ A b, volume (tube δ p ∩ tube δ q) ≤
        ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
    intro b hb
    have hb_lt : b < L := Finset.mem_range.mp hb
    let ψ : ℝ := (2 : ℝ) ^ (b + 1) * δ
    have hψ_pos : 0 < ψ := by dsimp [ψ]; positivity
    have hδψ : δ ≤ ψ := by
      dsimp [ψ]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (b + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hψ_le2 : ψ ≤ 2 := by
      dsimp [ψ]
      have hpow : (2 : ℝ) ^ (b + 1) ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hb_lt
      nlinarith
    obtain ⟨U, x₀, hprism⟩ := exists_slab_subprism hδ hδ4 hδψ p₀ p φ hdir
    have hAb_card : ((A b).card : ℝ) ≤ 480 * δ ^ (-η) * ψ * δ * (T.card : ℝ) := by
      have hw := hWolff U x₀ 6 (8 * ψ) (10 * δ)
        (by norm_num) (by positivity) (by positivity)
        (A b) ((Finset.filter_subset _ Tj).trans hTj_sub)
        (fun q hq => by
          have hq' := Finset.mem_filter.mp hq
          exact hprism q hq'.2.1 hq'.2.2.2 (hTj_slab q hq'.1))
      calc ((A b).card : ℝ)
          ≤ δ ^ (-η) * (6 * (8 * ψ) * (10 * δ)) * (T.card : ℝ) := hw
        _ = 480 * δ ^ (-η) * ψ * δ * (T.card : ℝ) := by ring
    calc ∑ q ∈ A b, volume (tube δ p ∩ tube δ q)
        ≤ ∑ _q ∈ A b, ENNReal.ofReal (80 * δ ^ 3 / ψ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq' := (Finset.mem_filter.mp hq).2
          have hlo : ψ / 2 ≤ sPerp p.1 q.1 := by
            have hhalf : ψ / 2 = (2 : ℝ) ^ b * δ := by dsimp [ψ]; rw [pow_succ']; ring
            rw [hhalf]
            exact hq'.2.1.le
          exact volume_tube_inter_le_of_theta hδ hψ_pos hψ_le2 p q hlo
      _ = ((A b).card : ℝ≥0∞) * ENNReal.ofReal (80 * δ ^ 3 / ψ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (((A b).card : ℝ) * (80 * δ ^ 3 / ψ)) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : ((A b).card : ℝ) * (80 * δ ^ 3 / ψ) ≤
              (480 * δ ^ (-η) * ψ * δ * (T.card : ℝ)) * (80 * δ ^ 3 / ψ) :=
            mul_le_mul_of_nonneg_right hAb_card (by positivity)
          have h2 : (480 * δ ^ (-η) * ψ * δ * (T.card : ℝ)) * (80 * δ ^ 3 / ψ) =
              38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ) := by
            field_simp [hψ_pos.ne']; ring
          linarith
  calc ∑ q ∈ Tj, volume (tube δ p ∩ tube δ q)
      ≤ ∑ q ∈ A₀, volume (tube δ p ∩ tube δ q) +
          ∑ b ∈ Finset.range L, ∑ q ∈ A b, volume (tube δ p ∩ tube δ q) := hsum_split
    _ ≤ ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) +
          ∑ _b ∈ Finset.range L, ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) :=
        add_le_add hA₀_sum (Finset.sum_le_sum hAb_sum)
    _ = ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) +
          (L : ℝ≥0∞) * ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal (38400 * ((L : ℝ) + 1) * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

private lemma measurable_filter_card (δ : ℝ) (S : Finset (Direction 3 × Space 3)) :
    Measurable (fun x : Space 3 =>
      open Classical in (S.filter fun p => x ∈ tube δ p).card) := by
  classical
  have heq : (fun x : Space 3 => (S.filter fun p => x ∈ tube δ p).card) =
      fun x => ∑ p ∈ S, (tube δ p).indicator (fun _ => (1 : ℕ)) x := by
    ext x
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : x ∈ tube δ p <;> simp [Set.indicator, h]
  rw [heq]
  exact Finset.measurable_sum S fun p _ =>
    measurable_const.indicator (measurableSet_tube δ p)

private lemma measurableSet_broadSet (δ α : ℝ) (T : Finset (Direction 3 × Space 3))
    {V : Set (Space 3)} (hVmeas : MeasurableSet V) :
    MeasurableSet {x ∈ V |
      open Classical in
      ∀ p₀ ∈ T, x ∈ tube δ p₀ →
        2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α).card ≤
          (T.filter fun p => x ∈ tube δ p).card} := by
  classical
  have heq :
      {x ∈ V | ∀ p₀ ∈ T, x ∈ tube δ p₀ →
        2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α).card ≤
          (T.filter fun p => x ∈ tube δ p).card} =
      V ∩ ⋂ p₀ ∈ (T : Set (Direction 3 × Space 3)),
        ((tube δ p₀)ᶜ ∪
          {x : Space 3 |
            2 * ((T.filter fun p => sPerp p₀.1 p.1 ≤ δ ^ α).filter fun p => x ∈ tube δ p).card ≤
              (T.filter fun p => x ∈ tube δ p).card}) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_coe, mem_union, mem_compl_iff]
    refine and_congr_right fun _ => forall₂_congr fun p₀ _ => ?_
    have hf : (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α) =
        ((T.filter fun p => sPerp p₀.1 p.1 ≤ δ ^ α).filter fun p => x ∈ tube δ p) := by
      ext p; simp only [Finset.mem_filter]; tauto
    rw [hf, imp_iff_not_or]
  rw [heq]
  refine hVmeas.inter (MeasurableSet.biInter T.countable_toSet fun p₀ _ => ?_)
  refine (measurableSet_tube δ p₀).compl.union ?_
  exact measurableSet_le
    (measurable_const.mul (measurable_filter_card δ (T.filter fun p => sPerp p₀.1 p.1 ≤ δ ^ α)))
    (measurable_filter_card δ T)

private lemma extract_stem_and_dyadic {δ α η V₀ : ℝ}
    (hδpos : 0 < δ) (_hα0 : 0 < α) (hδα_le : δ ^ α ≤ 1 / 2) (hV₀_pos : 0 < V₀)
    (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3))
    (_hVmeas : MeasurableSet V) (hTne : T.Nonempty)
    (hvol_le : volume V ≤ ENNReal.ofReal V₀)
    (hBroad :
      open Classical in
      ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤
        ∫⁻ x in {x ∈ V | ∀ p₀ ∈ T, x ∈ tube δ p₀ →
          2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α).card ≤
            (T.filter fun p => x ∈ tube δ p).card},
          ∑ p ∈ T, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x) :
    ∃ (p₀ : Direction 3 × Space 3) (K : ℕ) (θ : ℝ) (Hθ : Finset (Direction 3 × Space 3)),
      0 < K ∧
      (∀ m : ℕ, m < K → (2 : ℝ) ^ m * δ ^ α < 1) ∧
      δ ^ α ≤ θ ∧ θ < 1 ∧
      Hθ ⊆ T ∧
      (∀ p ∈ Hθ, (tube δ p₀ ∩ tube δ p).Nonempty ∧ θ < sPerp p₀.1 p.1 ∧ sPerp p₀.1 p.1 ≤ 2 * θ) ∧
      θ * (T.card : ℝ) * δ ^ (2 * η) * δ / (320 * (K : ℝ) * V₀) ≤ (Hθ.card : ℝ) := by
  classical
  let Bset : Set (Space 3) := {x ∈ V | ∀ p₀ ∈ T, x ∈ tube δ p₀ →
    2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α).card ≤
      (T.filter fun p => x ∈ tube δ p).card}
  have hBvol_le : volume Bset ≤ ENNReal.ofReal V₀ :=
    (measure_mono (fun _ hx => hx.1)).trans hvol_le
  let f : Space 3 → ℝ≥0∞ := fun x => ∑ p ∈ T, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x
  have hf_meas : Measurable f :=
    Finset.measurable_sum T fun p _ => measurable_const.indicator (measurableSet_tube δ p)
  have hf2_meas : Measurable (fun x => f x * f x) := hf_meas.mul hf_meas
  have hTcard_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
  let A₁ : ℝ := (T.card : ℝ) * (δ ^ η * δ ^ 2) / 2
  have hA₁_pos : 0 < A₁ := by dsimp [A₁]; positivity
  let lam₁ : ℝ := A₁ / V₀
  have hlam₁ : 0 < lam₁ := div_pos hA₁_pos hV₀_pos
  have hAMGM1 : 2 * ∫⁻ x in Bset, f x ≤
      ENNReal.ofReal lam₁ * volume Bset + ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x := by
    calc 2 * ∫⁻ x in Bset, f x
        = ∫⁻ x in Bset, 2 * f x := (lintegral_const_mul 2 hf_meas).symm
      _ ≤ ∫⁻ x in Bset, (ENNReal.ofReal lam₁ + ENNReal.ofReal (lam₁⁻¹) * (f x * f x)) :=
          lintegral_mono fun x => am_gm_ennreal hlam₁ (f x)
      _ = (∫⁻ _x in Bset, ENNReal.ofReal lam₁) +
            ∫⁻ x in Bset, ENNReal.ofReal (lam₁⁻¹) * (f x * f x) :=
          lintegral_add_left measurable_const _
      _ = ENNReal.ofReal lam₁ * volume Bset +
            ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x := by
          rw [setLIntegral_const, lintegral_const_mul _ hf2_meas]
  have hInt2_B_lb : ENNReal.ofReal (A₁ ^ 2 / V₀) ≤ ∫⁻ x in Bset, f x * f x := by
    have hlamV₀ : ENNReal.ofReal lam₁ * ENNReal.ofReal V₀ = ENNReal.ofReal A₁ := by
      rw [← ENNReal.ofReal_mul hlam₁.le]
      congr 1; dsimp [lam₁]; field_simp [hV₀_pos.ne']
    have hcomb : ENNReal.ofReal A₁ + ENNReal.ofReal A₁ ≤
        ENNReal.ofReal A₁ + ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x := by
      calc ENNReal.ofReal A₁ + ENNReal.ofReal A₁
          = 2 * ENNReal.ofReal A₁ := by rw [two_mul]
        _ ≤ 2 * ∫⁻ x in Bset, f x := by gcongr
        _ ≤ ENNReal.ofReal lam₁ * volume Bset +
              ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x := hAMGM1
        _ ≤ ENNReal.ofReal lam₁ * ENNReal.ofReal V₀ +
              ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x := by gcongr
        _ = ENNReal.ofReal A₁ + ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x := by
            rw [hlamV₀]
    have hcancel : ENNReal.ofReal A₁ ≤ ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x :=
      (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hcomb
    have hmul : ENNReal.ofReal lam₁ * ENNReal.ofReal A₁ ≤ ∫⁻ x in Bset, f x * f x := by
      have h1 : ENNReal.ofReal lam₁ * ENNReal.ofReal A₁ ≤
          ENNReal.ofReal lam₁ * (ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x) := by gcongr
      have h2 : ENNReal.ofReal lam₁ * (ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x) =
          ∫⁻ x in Bset, f x * f x := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hlam₁.le, mul_inv_cancel₀ hlam₁.ne',
          ENNReal.ofReal_one, one_mul]
      rwa [h2] at h1
    rw [← ENNReal.ofReal_mul hlam₁.le] at hmul
    convert hmul using 2
    dsimp [lam₁]; ring
  have hbroad_pt : ∀ x ∈ Bset, f x * f x ≤
      2 * ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
        (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x := by
    intro x hxB
    have hfx_eq : f x = ((T.filter fun p => x ∈ tube δ p).card : ℝ≥0∞) := by
      dsimp [f]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : x ∈ tube δ p <;> simp [Set.indicator, hp]
    calc f x * f x
        = (∑ p₀ ∈ T, (tube δ p₀).indicator (1 : Space 3 → ℝ≥0∞) x) *
            ((T.filter fun p => x ∈ tube δ p).card : ℝ≥0∞) := by rw [← hfx_eq]
      _ = ∑ p₀ ∈ T, (tube δ p₀).indicator (1 : Space 3 → ℝ≥0∞) x *
            ((T.filter fun p => x ∈ tube δ p).card : ℝ≥0∞) := Finset.sum_mul _ _ _
      _ ≤ ∑ p₀ ∈ T, (tube δ p₀).indicator (1 : Space 3 → ℝ≥0∞) x *
            (2 * ((T.filter fun p => x ∈ tube δ p ∧ δ ^ α < sPerp p₀.1 p.1).card : ℝ≥0∞)) := by
          refine Finset.sum_le_sum fun p₀ hp₀ => ?_
          by_cases hxp₀ : x ∈ tube δ p₀
          · simp only [Set.indicator_of_mem hxp₀, Pi.one_apply, one_mul]
            have hnar : 2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α).card ≤
                (T.filter fun p => x ∈ tube δ p).card := hxB.2 p₀ hp₀ hxp₀
            have hpart :
                (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α).card +
                (T.filter fun p => x ∈ tube δ p ∧ δ ^ α < sPerp p₀.1 p.1).card =
                (T.filter fun p => x ∈ tube δ p).card := by
              have h1 : (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α) =
                  (T.filter fun p => x ∈ tube δ p).filter (fun p => sPerp p₀.1 p.1 ≤ δ ^ α) := by
                ext p; simp [and_assoc]
              have h2 : (T.filter fun p => x ∈ tube δ p ∧ δ ^ α < sPerp p₀.1 p.1) =
                  (T.filter fun p => x ∈ tube δ p).filter (fun p => ¬ sPerp p₀.1 p.1 ≤ δ ^ α) := by
                ext p; simp [and_assoc, not_le]
              have hdisj : Disjoint
                  ((T.filter fun p => x ∈ tube δ p).filter (fun p => sPerp p₀.1 p.1 ≤ δ ^ α))
                  ((T.filter fun p => x ∈ tube δ p).filter (fun p => ¬ sPerp p₀.1 p.1 ≤ δ ^ α)) :=
                Finset.disjoint_filter.mpr fun _ _ ha hb => hb ha
              have hunion :
                  ((T.filter fun p => x ∈ tube δ p).filter (fun p => sPerp p₀.1 p.1 ≤ δ ^ α)) ∪
                  ((T.filter fun p => x ∈ tube δ p).filter (fun p => ¬ sPerp p₀.1 p.1 ≤ δ ^ α)) =
                  (T.filter fun p => x ∈ tube δ p) := by
                ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
              rw [h1, h2, ← Finset.card_union_of_disjoint hdisj, hunion]
            have hnat : (T.filter fun p => x ∈ tube δ p).card ≤
                2 * (T.filter fun p => x ∈ tube δ p ∧ δ ^ α < sPerp p₀.1 p.1).card := by omega
            exact_mod_cast hnat
          · simp [Set.indicator_of_notMem hxp₀]
      _ = 2 * ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
            (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₀ _ => ?_
          have hcard_eq :
              ((T.filter fun p => x ∈ tube δ p ∧ δ ^ α < sPerp p₀.1 p.1).card : ℝ≥0∞) =
              ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
                (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x := by
            have hf : (T.filter fun p => x ∈ tube δ p ∧ δ ^ α < sPerp p₀.1 p.1) =
                (T.filter fun p => δ ^ α < sPerp p₀.1 p.1).filter (fun p => x ∈ tube δ p) := by
              ext p; simp only [Finset.mem_filter]; tauto
            rw [hf, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : x ∈ tube δ p <;> simp [Set.indicator, hp]
          rw [hcard_eq, mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          exact indicator_one_mul_indicator_one (tube δ p₀) (tube δ p) x
  have hbroad_int :
      ENNReal.ofReal (A₁ ^ 2 / (2 * V₀)) ≤
        ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
          volume (tube δ p₀ ∩ tube δ p) := by
    have hrhs_meas : Measurable (fun x : Space 3 =>
        ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
          (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x) :=
      Finset.measurable_sum T fun p₀ _ =>
        Finset.measurable_sum _ fun p _ =>
          measurable_const.indicator ((measurableSet_tube δ p₀).inter (measurableSet_tube δ p))
    have hstep1 : ∫⁻ x in Bset, f x * f x ≤
        2 * ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
          volume (tube δ p₀ ∩ tube δ p) := by
      calc ∫⁻ x in Bset, f x * f x
          ≤ ∫⁻ x in Bset, 2 * ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
              (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x :=
            setLIntegral_mono_ae (measurable_const.mul hrhs_meas).aemeasurable
              (Filter.Eventually.of_forall fun x hx => hbroad_pt x hx)
        _ = 2 * ∫⁻ x in Bset, ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
              (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x :=
            lintegral_const_mul 2 hrhs_meas
        _ ≤ 2 * ∫⁻ x, ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
              (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x := by
            gcongr; exact Measure.restrict_le_self
        _ = 2 * ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
              volume (tube δ p₀ ∩ tube δ p) := by
            congr 1
            rw [lintegral_finsetSum T
              (f := fun p₀ x => ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
                (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x)
              (fun p₀ _ => Finset.measurable_sum _ fun p _ =>
                measurable_const.indicator ((measurableSet_tube δ p₀).inter (measurableSet_tube δ p)))]
            refine Finset.sum_congr rfl fun p₀ _ => ?_
            rw [lintegral_finsetSum (T.filter (fun p => δ ^ α < sPerp p₀.1 p.1))
              (f := fun p x => (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x)
              (fun p _ =>
                measurable_const.indicator ((measurableSet_tube δ p₀).inter (measurableSet_tube δ p)))]
            refine Finset.sum_congr rfl fun p _ =>
              lintegral_indicator_one ((measurableSet_tube δ p₀).inter (measurableSet_tube δ p))
    have h2 : ENNReal.ofReal (A₁ ^ 2 / V₀) ≤
        2 * ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
          volume (tube δ p₀ ∩ tube δ p) := hInt2_B_lb.trans hstep1
    have hmul : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (A₁ ^ 2 / V₀) ≤
        ENNReal.ofReal (1 / 2 : ℝ) * (2 * ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
          volume (tube δ p₀ ∩ tube δ p)) := by gcongr
    have hlhs : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (A₁ ^ 2 / V₀) =
        ENNReal.ofReal (A₁ ^ 2 / (2 * V₀)) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    have hhalf2 : ENNReal.ofReal (1 / 2 : ℝ) * (2 : ℝ≥0∞) = 1 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hrhs : ENNReal.ofReal (1 / 2 : ℝ) * (2 * ∑ p₀ ∈ T,
        ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1), volume (tube δ p₀ ∩ tube δ p)) =
        ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
          volume (tube δ p₀ ∩ tube δ p) := by
      rw [← mul_assoc, hhalf2, one_mul]
    rwa [hlhs, hrhs] at hmul
  obtain ⟨p₀, _hp₀T, hp₀_sum⟩ := exists_ge_div_card hTne (by positivity) hbroad_int
  have hexK : ∃ n : ℕ, 1 ≤ (2 : ℝ) ^ n * δ ^ α := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ ^ α)
    refine ⟨n, ?_⟩
    have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : 1 < (2 : ℝ) ^ n * δ ^ α := (div_lt_iff₀ (Real.rpow_pos_of_pos hδpos α)).mp (hn.trans h2n)
    exact h1.le
  let K : ℕ := Nat.find hexK
  have hK_ge : 1 ≤ (2 : ℝ) ^ K * δ ^ α := Nat.find_spec hexK
  have hK_pos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := Nat.eq_zero_of_not_pos h0
    rw [hK0, pow_zero, one_mul] at hK_ge
    linarith
  have hK_lt_all : ∀ m : ℕ, m < K → (2 : ℝ) ^ m * δ ^ α < 1 := fun m hm =>
    lt_of_not_ge (Nat.find_min hexK hm)
  let H_shell : ℕ → Finset (Direction 3 × Space 3) := fun k =>
    T.filter fun p => (tube δ p₀ ∩ tube δ p).Nonempty ∧
      (2 : ℝ) ^ k * δ ^ α < sPerp p₀.1 p.1 ∧ sPerp p₀.1 p.1 ≤ (2 : ℝ) ^ (k + 1) * δ ^ α
  have hcover_H :
      ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1), volume (tube δ p₀ ∩ tube δ p) ≤
        ∑ k ∈ Finset.range K, ∑ p ∈ H_shell k, volume (tube δ p₀ ∩ tube δ p) := by
    have hpt : ∀ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
        volume (tube δ p₀ ∩ tube δ p) ≤
          ∑ k ∈ Finset.range K, if p ∈ H_shell k then volume (tube δ p₀ ∩ tube δ p) else 0 := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      by_cases hne : (tube δ p₀ ∩ tube δ p).Nonempty
      · have hexm : ∃ m : ℕ, sPerp p₀.1 p.1 ≤ (2 : ℝ) ^ m * δ ^ α :=
          ⟨K, (sPerp_le_one p₀.1 p.1).trans hK_ge⟩
        let m : ℕ := Nat.find hexm
        have hm_spec : sPerp p₀.1 p.1 ≤ (2 : ℝ) ^ m * δ ^ α := Nat.find_spec hexm
        have hm_leK : m ≤ K := Nat.find_min' hexm ((sPerp_le_one p₀.1 p.1).trans hK_ge)
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
          rw [hm0', pow_zero, one_mul] at hm_spec
          linarith [hp'.2]
        let k : ℕ := m - 1
        have hk_lt : k < K := lt_of_lt_of_le (Nat.sub_lt hm_pos Nat.one_pos) hm_leK
        have hk_gt : (2 : ℝ) ^ k * δ ^ α < sPerp p₀.1 p.1 :=
          lt_of_not_ge (Nat.find_min hexm (Nat.sub_lt hm_pos Nat.one_pos))
        have hk_le : sPerp p₀.1 p.1 ≤ (2 : ℝ) ^ (k + 1) * δ ^ α := by
          rwa [Nat.sub_add_cancel hm_pos]
        have hmem : p ∈ H_shell k := Finset.mem_filter.mpr ⟨hp'.1, hne, hk_gt, hk_le⟩
        have hterm : volume (tube δ p₀ ∩ tube δ p) =
            (if p ∈ H_shell k then volume (tube δ p₀ ∩ tube δ p) else 0) := by
          rw [if_pos hmem]
        exact hterm.le.trans (Finset.single_le_sum
          (f := fun i => if p ∈ H_shell i then volume (tube δ p₀ ∩ tube δ p) else 0)
          (fun _ _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_range.mpr hk_lt))
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
        exact zero_le
    calc ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1), volume (tube δ p₀ ∩ tube δ p)
        ≤ ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
            ∑ k ∈ Finset.range K, if p ∈ H_shell k then volume (tube δ p₀ ∩ tube δ p) else 0 :=
          Finset.sum_le_sum hpt
      _ = ∑ k ∈ Finset.range K,
            ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
              if p ∈ H_shell k then volume (tube δ p₀ ∩ tube δ p) else 0 := Finset.sum_comm
      _ = ∑ k ∈ Finset.range K, ∑ p ∈ H_shell k, volume (tube δ p₀ ∩ tube δ p) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_filter]
          have hf : (T.filter (fun p => δ ^ α < sPerp p₀.1 p.1)).filter (fun p => p ∈ H_shell k) =
              H_shell k := by
            ext p
            simp only [Finset.mem_filter, H_shell]
            constructor
            · rintro ⟨_, h⟩; exact h
            · intro h
              refine ⟨⟨h.1, ?_⟩, h⟩
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              have h2 : δ ^ α ≤ (2 : ℝ) ^ k * δ ^ α := by
                have := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hδpos α).le
                simpa using this
              linarith [h.2.2.1]
          rw [hf]
  have hrangeK_ne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr hK_pos.ne'
  obtain ⟨k, hk_mem, hk_sum⟩ := exists_ge_div_card hrangeK_ne (by positivity)
    (hp₀_sum.trans hcover_H)
  rw [Finset.card_range] at hk_sum
  have hk_lt : k < K := Finset.mem_range.mp hk_mem
  let θ : ℝ := (2 : ℝ) ^ k * δ ^ α
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_ge_da : δ ^ α ≤ θ := by
    dsimp [θ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hδpos α).le
    simpa using this
  have hθ_lt1 : θ < 1 := hK_lt_all k hk_lt
  let Hθ : Finset (Direction 3 × Space 3) := H_shell k
  have hHθ_sub : Hθ ⊆ T := Finset.filter_subset _ T
  have hHθ_inter_ub : ∑ p ∈ Hθ, volume (tube δ p₀ ∩ tube δ p) ≤
      ENNReal.ofReal ((Hθ.card : ℝ) * (40 * δ ^ 3 / θ)) := by
    calc ∑ p ∈ Hθ, volume (tube δ p₀ ∩ tube δ p)
        ≤ ∑ _p ∈ Hθ, ENNReal.ofReal (80 * δ ^ 3 / (2 * θ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := (Finset.mem_filter.mp hp).2
          have hlo : (2 * θ) / 2 ≤ sPerp p₀.1 p.1 := by
            rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
            exact hp'.2.1.le
          exact volume_tube_inter_le_of_theta hδpos (by linarith) (by linarith) p₀ p hlo
      _ = (Hθ.card : ℝ≥0∞) * ENNReal.ofReal (80 * δ ^ 3 / (2 * θ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((Hθ.card : ℝ) * (40 * δ ^ 3 / θ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; field_simp [hθ_pos.ne']; ring
  have hHθ_card_lb :
      θ * (T.card : ℝ) * δ ^ (2 * η) * δ / (320 * (K : ℝ) * V₀) ≤ (Hθ.card : ℝ) := by
    have hchain := hk_sum.trans hHθ_inter_ub
    have hreal : A₁ ^ 2 / (2 * V₀) / (T.card : ℝ) / (K : ℝ) ≤ (Hθ.card : ℝ) * (40 * δ ^ 3 / θ) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
    have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hsq_eta : (δ ^ η) ^ 2 = δ ^ (2 * η) := by
      rw [← Real.rpow_natCast (δ ^ η) 2, ← Real.rpow_mul hδpos.le]
      congr 1; push_cast; ring
    have hlhs_eq : A₁ ^ 2 / (2 * V₀) / (T.card : ℝ) / (K : ℝ) =
        (T.card : ℝ) * δ ^ (2 * η) * δ ^ 4 / (8 * (K : ℝ) * V₀) := by
      dsimp [A₁]
      field_simp [hTcard_pos.ne', hV₀_pos.ne', hK_rpos.ne']
      rw [← hsq_eta]; ring
    rw [hlhs_eq] at hreal
    have hmul : ((T.card : ℝ) * δ ^ (2 * η) * δ ^ 4 / (8 * (K : ℝ) * V₀)) * θ ≤
        (Hθ.card : ℝ) * (40 * δ ^ 3) := by
      have h1 := mul_le_mul_of_nonneg_right hreal hθ_pos.le
      have h2 : (Hθ.card : ℝ) * (40 * δ ^ 3 / θ) * θ = (Hθ.card : ℝ) * (40 * δ ^ 3) := by
        field_simp [hθ_pos.ne']
      linarith
    have hdiv : ((T.card : ℝ) * δ ^ (2 * η) * δ ^ 4 / (8 * (K : ℝ) * V₀)) * θ / (40 * δ ^ 3) ≤
        (Hθ.card : ℝ) := (div_le_iff₀ (by positivity : (0 : ℝ) < 40 * δ ^ 3)).mpr hmul
    have hsimp : ((T.card : ℝ) * δ ^ (2 * η) * δ ^ 4 / (8 * (K : ℝ) * V₀)) * θ / (40 * δ ^ 3) =
        θ * (T.card : ℝ) * δ ^ (2 * η) * δ / (320 * (K : ℝ) * V₀) := by
      field_simp [hδpos.ne', hK_rpos.ne', hV₀_pos.ne']; ring
    linarith
  refine ⟨p₀, K, θ, Hθ, hK_pos, hK_lt_all, hθ_ge_da, hθ_lt1, hHθ_sub, ?_, hHθ_card_lb⟩
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  refine ⟨hp'.1, hp'.2.1, ?_⟩
  have h2θ : (2 : ℝ) ^ (k + 1) * δ ^ α = 2 * θ := by dsimp [θ]; rw [pow_succ']; ring
  linarith [hp'.2.2]

private lemma single_slab_volume_bound {δ η : ℝ} (hδpos : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (T Tj : Finset (Direction 3 × Space 3)) (hTne : T.Nonempty) (hTj_sub : Tj ⊆ T)
    (p₀ : Direction 3 × Space 3) (φ : ℝ)
    (hWolff : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' : Finset (Direction 3 × Space 3), T' ⊆ T →
        (∀ p ∈ T',
          tube δ p ⊆
          (fun z : Space 3 => U z + x₀) ''
            {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
        (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ))
    (hTj_dir : ∀ p ∈ Tj, |(rot12 φ (reflectToE0 p₀.1 (p.1 : Space 3))) 2| ≤ 2 * δ)
    (hTj_slab : ∀ p ∈ Tj, tube δ p ⊆ slab p₀ φ δ)
    (L : ℕ) (hL_ge : 1 ≤ (2 : ℝ) ^ L * δ) (hL_lt : (2 : ℝ) ^ L * δ < 2)
    (W : Set (Space 3))
    (hshade_W : ∀ p ∈ Tj, ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) ≤ volume (tube δ p ∩ W)) :
    ENNReal.ofReal ((Tj.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ))) ≤
      volume (W ∩ slab p₀ φ δ) := by
  have hTcard_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
  let lam_plate : ℝ := 76800 * ((L : ℝ) + 1) * δ ^ (-2 * η) * δ ^ 2 * (T.card : ℝ)
  have hlam_plate_pos : 0 < lam_plate := by dsimp [lam_plate]; positivity
  let Vj : Set (Space 3) := W ∩ slab p₀ φ δ
  let fj : Space 3 → ℝ≥0∞ := fun x => ∑ p ∈ Tj, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x
  have hfj_meas : Measurable fj :=
    Finset.measurable_sum _ fun p _ => measurable_const.indicator (measurableSet_tube δ p)
  have hfj2_meas : Measurable (fun x => fj x * fj x) := hfj_meas.mul hfj_meas
  let Aj : ℝ := (Tj.card : ℝ) * (δ ^ η * δ ^ 2 / 2)
  let Bj : ℝ := (Tj.card : ℝ) * (38400 * ((L : ℝ) + 1) * δ ^ (-η) * δ ^ 4 * (T.card : ℝ))
  have hInt1_j : ENNReal.ofReal Aj ≤ ∫⁻ x in Vj, fj x := by
    have heq : ∫⁻ x in Vj, fj x = ∑ p ∈ Tj, volume (tube δ p ∩ Vj) := by
      dsimp [fj]
      rw [lintegral_finsetSum Tj
        (f := fun p x => (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x)
        (fun p _ => measurable_const.indicator (measurableSet_tube δ p))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [lintegral_indicator_one (measurableSet_tube δ p),
        Measure.restrict_apply (measurableSet_tube δ p)]
    rw [heq]
    calc ENNReal.ofReal Aj
        = (Tj.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) := by
            dsimp [Aj]
            rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ∑ _p ∈ Tj, ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Tj, volume (tube δ p ∩ Vj) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hsub : tube δ p ∩ W ⊆ tube δ p ∩ Vj := by
              intro x ⟨hxt, hxw⟩
              exact ⟨hxt, hxw, hTj_slab p hp hxt⟩
            exact (hshade_W p hp).trans (measure_mono hsub)
  have hInt2_j : ∫⁻ x, fj x * fj x ≤ ENNReal.ofReal Bj := by
    have hsq : ∀ x : Space 3,
        fj x * fj x = ∑ p ∈ Tj, ∑ q ∈ Tj,
          (tube δ p ∩ tube δ q).indicator (1 : Space 3 → ℝ≥0∞) x := by
      intro x
      dsimp [fj]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        indicator_one_mul_indicator_one (tube δ p) (tube δ q) x
    have heq : ∫⁻ x, fj x * fj x = ∑ p ∈ Tj, ∑ q ∈ Tj, volume (tube δ p ∩ tube δ q) := by
      simp_rw [hsq]
      rw [lintegral_finsetSum Tj
        (f := fun p x => ∑ q ∈ Tj, (tube δ p ∩ tube δ q).indicator (1 : Space 3 → ℝ≥0∞) x)
        (fun p _ => Finset.measurable_sum _ fun q _ =>
          measurable_const.indicator ((measurableSet_tube δ p).inter (measurableSet_tube δ q)))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [lintegral_finsetSum Tj
        (f := fun q x => (tube δ p ∩ tube δ q).indicator (1 : Space 3 → ℝ≥0∞) x)
        (fun q _ =>
          measurable_const.indicator ((measurableSet_tube δ p).inter (measurableSet_tube δ q)))]
      refine Finset.sum_congr rfl fun q _ =>
        lintegral_indicator_one ((measurableSet_tube δ p).inter (measurableSet_tube δ q))
    rw [heq]
    calc ∑ p ∈ Tj, ∑ q ∈ Tj, volume (tube δ p ∩ tube δ q)
        ≤ ∑ _p ∈ Tj,
            ENNReal.ofReal (38400 * ((L : ℝ) + 1) * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) :=
          Finset.sum_le_sum fun p hp =>
            sum_inter_in_slab_le hδpos hδ4 T Tj hTj_sub p₀ φ hWolff hTj_slab L hL_ge hL_lt p
              (hTj_dir p hp)
      _ = (Tj.card : ℝ≥0∞) *
            ENNReal.ofReal (38400 * ((L : ℝ) + 1) * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal Bj := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hAMGM_j :
      2 * ∫⁻ x in Vj, fj x ≤
        ENNReal.ofReal lam_plate * volume Vj +
          ENNReal.ofReal (lam_plate⁻¹) * ∫⁻ x, fj x * fj x := by
    calc 2 * ∫⁻ x in Vj, fj x
        = ∫⁻ x in Vj, 2 * fj x := (lintegral_const_mul 2 hfj_meas).symm
      _ ≤ ∫⁻ x in Vj, (ENNReal.ofReal lam_plate + ENNReal.ofReal (lam_plate⁻¹) * (fj x * fj x)) :=
          lintegral_mono fun x => am_gm_ennreal hlam_plate_pos (fj x)
      _ = (∫⁻ _x in Vj, ENNReal.ofReal lam_plate) +
            ∫⁻ x in Vj, ENNReal.ofReal (lam_plate⁻¹) * (fj x * fj x) :=
          lintegral_add_left measurable_const _
      _ = ENNReal.ofReal lam_plate * volume Vj +
            ENNReal.ofReal (lam_plate⁻¹) * ∫⁻ x in Vj, fj x * fj x := by
          rw [setLIntegral_const, lintegral_const_mul _ hfj2_meas]
      _ ≤ ENNReal.ofReal lam_plate * volume Vj +
            ENNReal.ofReal (lam_plate⁻¹) * ∫⁻ x, fj x * fj x := by
          gcongr; exact Measure.restrict_le_self
  have hlamBj : ENNReal.ofReal (lam_plate⁻¹) * ENNReal.ofReal Bj = ENNReal.ofReal Aj := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hlam_plate_pos.le)]
    congr 1
    have hexp : δ ^ (-η) / δ ^ (-2 * η) = δ ^ η := by
      rw [← Real.rpow_sub hδpos]; congr 1; ring
    have hne1 : δ ^ (-2 * η) ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
    have hne2 : (L : ℝ) + 1 ≠ 0 := by positivity
    dsimp [lam_plate, Aj, Bj]
    calc (76800 * ((L : ℝ) + 1) * δ ^ (-2 * η) * δ ^ 2 * (T.card : ℝ))⁻¹ *
            ((Tj.card : ℝ) * (38400 * ((L : ℝ) + 1) * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)))
        = (Tj.card : ℝ) * ((δ ^ (-η) / δ ^ (-2 * η)) * δ ^ 2 / 2) := by
            field_simp [hne1, hne2, hδpos.ne', hTcard_pos.ne']; ring
      _ = (Tj.card : ℝ) * (δ ^ η * δ ^ 2 / 2) := by rw [hexp]
  have hcomb : ENNReal.ofReal Aj + ENNReal.ofReal Aj ≤
      ENNReal.ofReal lam_plate * volume Vj + ENNReal.ofReal Aj := by
    calc ENNReal.ofReal Aj + ENNReal.ofReal Aj
        = 2 * ENNReal.ofReal Aj := by rw [two_mul]
      _ ≤ 2 * ∫⁻ x in Vj, fj x := by gcongr
      _ ≤ ENNReal.ofReal lam_plate * volume Vj +
            ENNReal.ofReal (lam_plate⁻¹) * ∫⁻ x, fj x * fj x := hAMGM_j
      _ ≤ ENNReal.ofReal lam_plate * volume Vj +
            ENNReal.ofReal (lam_plate⁻¹) * ENNReal.ofReal Bj := by gcongr
      _ = ENNReal.ofReal lam_plate * volume Vj + ENNReal.ofReal Aj := by rw [hlamBj]
  have hcancel : ENNReal.ofReal Aj ≤ ENNReal.ofReal lam_plate * volume Vj :=
    (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomb
  have hmul : ENNReal.ofReal (lam_plate⁻¹) * ENNReal.ofReal Aj ≤ volume Vj := by
    have h1 : ENNReal.ofReal (lam_plate⁻¹) * ENNReal.ofReal Aj ≤
        ENNReal.ofReal (lam_plate⁻¹) * (ENNReal.ofReal lam_plate * volume Vj) := by gcongr
    have h2 : ENNReal.ofReal (lam_plate⁻¹) * (ENNReal.ofReal lam_plate * volume Vj) =
        volume Vj := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam_plate_pos.le),
        inv_mul_cancel₀ hlam_plate_pos.ne', ENNReal.ofReal_one, one_mul]
    rwa [h2] at h1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hlam_plate_pos.le)] at hmul
  convert hmul using 2
  have hexp : δ ^ η / δ ^ (-2 * η) = δ ^ (3 * η) := by
    rw [← Real.rpow_sub hδpos]; congr 1; ring
  have hne1 : δ ^ (-2 * η) ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
  have hne2 : (L : ℝ) + 1 ≠ 0 := by positivity
  dsimp [lam_plate, Aj]
  calc (Tj.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ))
      = (Tj.card : ℝ) * (δ ^ η / δ ^ (-2 * η)) /
          (153600 * ((L : ℝ) + 1) * (T.card : ℝ)) := by rw [hexp]
    _ = (76800 * ((L : ℝ) + 1) * δ ^ (-2 * η) * δ ^ 2 * (T.card : ℝ))⁻¹ *
          ((Tj.card : ℝ) * (δ ^ η * δ ^ 2 / 2)) := by
        field_simp [hne1, hne2, hδpos.ne', hTcard_pos.ne']; ring

private lemma sum_slab_volume_ub {δ η θ r : ℝ} (hδpos : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : 0 < η) (hθ_pos : 0 < θ) (hr_eq : r = θ * δ ^ η / 64)
    {M : ℕ} (hM_pos : 0 < M) (hM_le : (M : ℝ) ≤ 5 * θ / δ)
    (p₀ : Direction 3 × Space 3) (V : Set (Space 3)) :
    ∑ j : Fin M, volume ((V \ cyl p₀ r) ∩ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ) ≤
      ENNReal.ofReal (3203 * δ ^ (-η)) * volume V := by
  classical
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have heq : ∑ j : Fin M, volume ((V \ cyl p₀ r) ∩ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ) =
      ∫⁻ x in V \ cyl p₀ r,
        ∑ j : Fin M, (slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).indicator (1 : Space 3 → ℝ≥0∞) x := by
    rw [lintegral_finsetSum Finset.univ
      (f := fun (j : Fin M) x =>
        (slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).indicator (1 : Space 3 → ℝ≥0∞) x)
      (fun j _ => measurable_const.indicator (measurableSet_slab p₀ _ δ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_indicator_one (measurableSet_slab p₀ _ δ),
      Measure.restrict_apply (measurableSet_slab p₀ _ δ), Set.inter_comm]
  rw [heq]
  have hpt_ov : ∀ x ∈ V \ cyl p₀ r,
      ∑ j : Fin M, (slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).indicator (1 : Space 3 → ℝ≥0∞) x ≤
        ENNReal.ofReal (3203 * δ ^ (-η)) := by
    intro x hx
    have hcard_eq :
        ∑ j : Fin M, (slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).indicator (1 : Space 3 → ℝ≥0∞) x =
        (((Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
          x ∈ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).card : ℝ≥0∞) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : x ∈ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ <;> simp [Set.indicator, hj]
    rw [hcard_eq, ← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have hov := slab_overlap_outside_cyl hM_pos hr_pos hδpos p₀ hx.2
    have h1_le : (1 : ℝ) ≤ δ ^ (-η) := by
      rw [Real.rpow_neg hδpos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδpos η)]
      exact Real.rpow_le_one hδpos.le hδ1 hη.le
    have hMτ : 2 * (M : ℝ) * (5 * δ / r) ≤ 3200 * δ ^ (-η) := by
      have h1 : 2 * (M : ℝ) * (5 * δ / r) ≤ 2 * (5 * θ / δ) * (5 * δ / r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num)) (by positivity)
      have h2 : 2 * (5 * θ / δ) * (5 * δ / r) = 3200 * δ ^ (-η) := by
        rw [hr_eq, Real.rpow_neg hδpos.le]
        have hne : δ ^ η ≠ 0 := (Real.rpow_pos_of_pos hδpos η).ne'
        field_simp [hδpos.ne', hθ_pos.ne', hne]; ring
      linarith
    linarith
  calc ∫⁻ x in V \ cyl p₀ r,
          ∑ j : Fin M, (slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).indicator (1 : Space 3 → ℝ≥0∞) x
      ≤ ∫⁻ _x in V \ cyl p₀ r, ENNReal.ofReal (3203 * δ ^ (-η)) :=
        setLIntegral_mono_ae measurable_const.aemeasurable (Filter.Eventually.of_forall hpt_ov)
    _ = ENNReal.ofReal (3203 * δ ^ (-η)) * volume (V \ cyl p₀ r) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (3203 * δ ^ (-η)) * volume V := by
        gcongr; exact Set.sdiff_subset

private lemma plate_volume_bound {δ η θ : ℝ}
    (hδpos : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hη : 0 < η)
    (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1) (hδ_le_θ : δ ≤ θ * δ ^ η / 96)
    (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3))
    (hTne : T.Nonempty)
    (hWolff : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' : Finset (Direction 3 × Space 3), T' ⊆ T →
        (∀ p ∈ T',
          tube δ p ⊆
          (fun z : Space 3 => U z + x₀) ''
            {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
        (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ))
    (hShade : ∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tube δ p ∩ V))
    (p₀ : Direction 3 × Space 3) (Hθ : Finset (Direction 3 × Space 3))
    (hHθ_sub : Hθ ⊆ T)
    (hHθ_spec : ∀ p ∈ Hθ,
      (tube δ p₀ ∩ tube δ p).Nonempty ∧ θ < sPerp p₀.1 p.1 ∧ sPerp p₀.1 p.1 ≤ 2 * θ) :
    ∃ L : ℕ, 0 < L ∧ (∀ m : ℕ, m < L → (2 : ℝ) ^ m * δ ^ (1 : ℝ) < 1) ∧
      ENNReal.ofReal ((Hθ.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ))) ≤
        ENNReal.ofReal (3203 * δ ^ (-η)) * volume V := by
  classical
  have hδ1 : δ ≤ 1 := by linarith
  let r : ℝ := θ * δ ^ η / 64
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hshade_out : ∀ p ∈ Hθ,
      ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) ≤ volume (tube δ p ∩ (V \ cyl p₀ r)) := by
    intro p hp
    have hspec := hHθ_spec p hp
    have hcyl_le : volume (tube δ p ∩ cyl p₀ r) ≤ ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) := by
      refine (volume_tube_inter_cyl_le hδpos hθ_pos hθ_lt1.le hr_pos.le p₀ p hspec.2.1.le).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have h1 : (16 * r + 24 * δ) / θ ≤ δ ^ η / 2 := by
        rw [div_le_iff₀ hθ_pos]
        dsimp [r]; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)
      linarith
    have hsplit : volume (tube δ p ∩ V) ≤
        volume (tube δ p ∩ (V \ cyl p₀ r)) + volume (tube δ p ∩ cyl p₀ r) := by
      have hsub : tube δ p ∩ V ⊆ (tube δ p ∩ (V \ cyl p₀ r)) ∪ (tube δ p ∩ cyl p₀ r) := by
        intro x ⟨hxt, hxV⟩
        by_cases hxc : x ∈ cyl p₀ r
        · exact Or.inr ⟨hxt, hxc⟩
        · exact Or.inl ⟨hxt, hxV, hxc⟩
      exact (measure_mono hsub).trans (measure_union_le _ _)
    have hcomb : ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) + ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) ≤
        volume (tube δ p ∩ (V \ cyl p₀ r)) + ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) := by
      calc ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) + ENNReal.ofReal (δ ^ η * δ ^ 2 / 2)
          = ENNReal.ofReal (δ ^ η * δ ^ 2) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        _ ≤ volume (tube δ p ∩ V) := hShade p (hHθ_sub hp)
        _ ≤ volume (tube δ p ∩ (V \ cyl p₀ r)) + volume (tube δ p ∩ cyl p₀ r) := hsplit
        _ ≤ volume (tube δ p ∩ (V \ cyl p₀ r)) + ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) := by gcongr
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomb
  have hθ_ge_δ : δ ≤ θ := by
    have hη_le1 : δ ^ η ≤ 1 := Real.rpow_le_one hδpos.le hδ1 hη.le
    nlinarith
  let M : ℕ := Nat.ceil (4 * θ / δ)
  have hM_ge : 4 * θ / δ ≤ (M : ℝ) := Nat.le_ceil _
  have hM_pos : 0 < M := by
    have h1 : (4 : ℝ) ≤ (M : ℝ) := by
      have : (4 : ℝ) ≤ 4 * θ / δ := (le_div_iff₀ hδpos).mpr (by linarith)
      linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (M : ℝ))
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_le : (M : ℝ) ≤ 5 * θ / δ := by
    have hlt : (M : ℝ) < 4 * θ / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ θ / δ := (one_le_div hδpos).mpr hθ_ge_δ
    have hadd : 4 * θ / δ + θ / δ = 5 * θ / δ := by ring
    linarith
  have hpiM_le : Real.pi / (M : ℝ) ≤ δ / θ := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have h1 : Real.pi * θ ≤ 4 * θ := by nlinarith
    have h2 : Real.pi * θ ≤ δ * (M : ℝ) := by
      have := (div_le_iff₀ hδpos).mp hM_ge
      linarith
    rw [div_le_div_iff₀ hM_rpos hθ_pos]
    linarith
  have hex_j : ∀ p ∈ Hθ, ∃ j : Fin M,
      |(rot12 (Real.pi * (j.val : ℝ) / (M : ℝ)) (reflectToE0 p₀.1 (p.1 : Space 3))) 2| ≤ 2 * δ := by
    intro p hp
    have hspec := hHθ_spec p hp
    have hsp_pos : 0 < sPerp p₀.1 p.1 := lt_trans hθ_pos hspec.2.1
    let v : Space 3 := reflectToE0 p₀.1 (p.1 : Space 3)
    let s : ℝ := sPerp p₀.1 p.1
    have hs_pos : 0 < s := hsp_pos
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hv_sq : (v 1) ^ 2 + (v 2) ^ 2 = s ^ 2 := (norm_perpVec_sq_eq p₀.1 (p.1 : Space 3)).symm
    let a : ℝ := v 1 / s
    let b : ℝ := v 2 / s
    have hab : a ^ 2 + b ^ 2 = 1 := by
      dsimp [a, b]
      rw [div_pow, div_pow, ← add_div, hv_sq, div_self (pow_ne_zero 2 hs_ne)]
    obtain ⟨j, hj⟩ := exists_angle_sector hM_pos a b hab
    refine ⟨j, ?_⟩
    let φ := Real.pi * (j.val : ℝ) / (M : ℝ)
    have heq : (rot12 φ v) 2 = s * (-Real.sin φ * a + Real.cos φ * b) := by
      rw [rot12_apply_2]
      dsimp [a, b]
      field_simp [hs_ne]
    rw [heq, abs_mul, abs_of_pos hs_pos]
    calc s * |-Real.sin φ * a + Real.cos φ * b|
        ≤ (2 * θ) * (Real.pi / (M : ℝ)) :=
          mul_le_mul hspec.2.2 hj (abs_nonneg _) (by positivity)
      _ ≤ (2 * θ) * (δ / θ) := mul_le_mul_of_nonneg_left hpiM_le (by positivity)
      _ = 2 * δ := by field_simp [hθ_pos.ne']
  let assign : Direction 3 × Space 3 → Fin M := fun p =>
    if hp : p ∈ Hθ then Classical.choose (hex_j p hp) else ⟨0, hM_pos⟩
  let Tj : Fin M → Finset (Direction 3 × Space 3) := fun j => Hθ.filter (fun p => assign p = j)
  have hTj_dir : ∀ (j : Fin M) (p : Direction 3 × Space 3), p ∈ Tj j →
      |(rot12 (Real.pi * (j.val : ℝ) / (M : ℝ)) (reflectToE0 p₀.1 (p.1 : Space 3))) 2| ≤ 2 * δ := by
    intro j p hp
    have hp' := Finset.mem_filter.mp hp
    have hass : assign p = Classical.choose (hex_j p hp'.1) := dif_pos hp'.1
    rw [← hp'.2, hass]
    exact Classical.choose_spec (hex_j p hp'.1)
  have hTj_slab : ∀ (j : Fin M) (p : Direction 3 × Space 3), p ∈ Tj j →
      tube δ p ⊆ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ := by
    intro j p hp
    have hpH : p ∈ Hθ := (Finset.mem_filter.mp hp).1
    exact tube_subset_slab hδpos p₀ p _ (hHθ_spec p hpH).1 (hTj_dir j p hp)
  have hTj_sum_card : ∑ j : Fin M, (Tj j).card = Hθ.card := by
    have := Finset.card_eq_sum_card_fiberwise (f := assign) (s := Hθ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    exact this.symm
  have hexL : ∃ n : ℕ, 1 ≤ (2 : ℝ) ^ n * δ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    refine ⟨n, ?_⟩
    have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    exact ((div_lt_iff₀ hδpos).mp (hn.trans h2n)).le
  let L : ℕ := Nat.find hexL
  have hL_ge : 1 ≤ (2 : ℝ) ^ L * δ := Nat.find_spec hexL
  have hL_pos : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := Nat.eq_zero_of_not_pos h0
    rw [hL0, pow_zero, one_mul] at hL_ge
    linarith
  have hL_lt : (2 : ℝ) ^ L * δ < 2 := by
    have hprev := lt_of_not_ge (Nat.find_min hexL (Nat.sub_lt hL_pos Nat.one_pos))
    have h2 : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hL_pos, pow_succ']
    rw [h2]; linarith
  have hL_lt_all : ∀ m : ℕ, m < L → (2 : ℝ) ^ m * δ ^ (1 : ℝ) < 1 := by
    intro m hm
    rw [Real.rpow_one]
    exact lt_of_not_ge (Nat.find_min hexL hm)
  let Vj : Fin M → Set (Space 3) := fun j =>
    (V \ cyl p₀ r) ∩ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ
  have hVj_lb : ∀ j : Fin M,
      ENNReal.ofReal (((Tj j).card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ))) ≤
        volume (Vj j) := fun j =>
    single_slab_volume_bound hδpos hδ4 T (Tj j) hTne ((Finset.filter_subset _ Hθ).trans hHθ_sub)
      p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) hWolff (hTj_dir j) (hTj_slab j) L hL_ge hL_lt
      (V \ cyl p₀ r) (fun p hp => hshade_out p (Finset.mem_filter.mp hp).1)
  have hsum_Vj_lb :
      ENNReal.ofReal ((Hθ.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ))) ≤
        ∑ j : Fin M, volume (Vj j) := by
    have hfac_nn : 0 ≤ δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ)) := by
      have hTcard_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
      positivity
    calc ENNReal.ofReal ((Hθ.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ)))
        = ENNReal.ofReal (∑ j : Fin M,
            ((Tj j).card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ))) := by
            congr 1
            rw [← Finset.sum_div, ← Finset.sum_mul, ← Nat.cast_sum, hTj_sum_card]
      _ = ∑ j : Fin M,
            ENNReal.ofReal (((Tj j).card : ℝ) * δ ^ (3 * η) /
              (153600 * ((L : ℝ) + 1) * (T.card : ℝ))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _
            rw [mul_div_assoc]
            exact mul_nonneg (Nat.cast_nonneg _) hfac_nn
      _ ≤ ∑ j : Fin M, volume (Vj j) := Finset.sum_le_sum fun j _ => hVj_lb j
  have hsum_Vj_ub : ∑ j : Fin M, volume (Vj j) ≤
      ENNReal.ofReal (3203 * δ ^ (-η)) * volume V :=
    sum_slab_volume_ub hδpos hδ1 hη hθ_pos rfl hM_pos hM_le p₀ V
  exact ⟨L, hL_pos, hL_lt_all, hsum_Vj_lb.trans hsum_Vj_ub⟩

private lemma final_algebra_contradiction {δ α γ η cK cL θ Kr L1r Tcard Hcard : ℝ}
    (hδpos : 0 < δ) (hδ1 : δ ≤ 1) (hη_le_g : η ≤ γ / 4)
    (hcK : 0 < cK) (hcL : 0 < cL) (hθ_ge_da : δ ^ α ≤ θ)
    (hKr_pos : 0 < Kr) (hL1r_pos : 0 < L1r) (hTcard_pos : 0 < Tcard)
    (hK_bd : Kr ≤ cK * δ ^ (-η)) (hL_bd : L1r ≤ cL * δ ^ (-η))
    (hHcard_lb :
      θ * Tcard * δ ^ (2 * η) * δ / (320 * Kr * ((1 / (1000000 * (cK + cL))) * δ ^ (1 / 2 + α / 2 + γ))) ≤ Hcard)
    (hreal_final :
      Hcard * δ ^ (3 * η) / (153600 * L1r * Tcard) ≤
        3203 * δ ^ (-η) * ((1 / (1000000 * (cK + cL))) * δ ^ (1 / 2 + α / 2 + γ))) :
    False := by
  let C : ℝ := 1 / (1000000 * (cK + cL))
  have hC : 0 < C := by dsimp [C]; positivity
  let V₀ : ℝ := C * δ ^ (1 / 2 + α / 2 + γ)
  have hV₀_pos : 0 < V₀ := by dsimp [V₀]; positivity
  have hθ_pos : 0 < θ := lt_of_lt_of_le (Real.rpow_pos_of_pos hδpos α) hθ_ge_da
  have hlb1 :
      θ * δ ^ (1 + 5 * η) / (49152000 * Kr * L1r * V₀) ≤
        Hcard * δ ^ (3 * η) / (153600 * L1r * Tcard) := by
    have h1 : (θ * Tcard * δ ^ (2 * η) * δ / (320 * Kr * V₀)) * δ ^ (3 * η) /
        (153600 * L1r * Tcard) ≤ Hcard * δ ^ (3 * η) / (153600 * L1r * Tcard) := by gcongr
    have hexp : δ ^ (2 * η) * δ * δ ^ (3 * η) = δ ^ (1 + 5 * η) := by
      calc δ ^ (2 * η) * δ * δ ^ (3 * η)
          = δ ^ (1 : ℝ) * (δ ^ (2 * η) * δ ^ (3 * η)) := by rw [Real.rpow_one]; ring
        _ = δ ^ (1 : ℝ) * δ ^ (2 * η + 3 * η) := by rw [Real.rpow_add hδpos]
        _ = δ ^ (1 + (2 * η + 3 * η)) := (Real.rpow_add hδpos _ _).symm
        _ = δ ^ (1 + 5 * η) := by congr 1; ring
    have heq : (θ * Tcard * δ ^ (2 * η) * δ / (320 * Kr * V₀)) * δ ^ (3 * η) /
        (153600 * L1r * Tcard) = θ * δ ^ (1 + 5 * η) / (49152000 * Kr * L1r * V₀) := by
      rw [show (θ * Tcard * δ ^ (2 * η) * δ / (320 * Kr * V₀)) * δ ^ (3 * η) /
            (153600 * L1r * Tcard) =
            θ * (δ ^ (2 * η) * δ * δ ^ (3 * η)) / (49152000 * Kr * L1r * V₀) by
          field_simp [hTcard_pos.ne', hKr_pos.ne', hL1r_pos.ne', hV₀_pos.ne']; ring]
      rw [hexp]
    linarith
  have hlb2 : θ * δ ^ (1 + 5 * η) ≤ 157433856000 * Kr * L1r * δ ^ (-η) * V₀ ^ 2 := by
    have h1 : θ * δ ^ (1 + 5 * η) / (49152000 * Kr * L1r * V₀) ≤ 3203 * δ ^ (-η) * V₀ :=
      hlb1.trans hreal_final
    have hden_pos : 0 < 49152000 * Kr * L1r * V₀ := by positivity
    have h2 := (div_le_iff₀ hden_pos).mp h1
    linarith
  have hKL_ub : Kr * L1r ≤ cK * cL * δ ^ (-2 * η) := by
    have h1 := mul_le_mul hK_bd hL_bd (by positivity) (by positivity)
    have hexp : δ ^ (-η) * δ ^ (-η) = δ ^ (-2 * η) := by
      rw [← Real.rpow_add hδpos]; congr 1; ring
    calc Kr * L1r
        ≤ (cK * δ ^ (-η)) * (cL * δ ^ (-η)) := h1
      _ = cK * cL * (δ ^ (-η) * δ ^ (-η)) := by ring
      _ = cK * cL * δ ^ (-2 * η) := by rw [hexp]
  have hV₀_sq_eq : V₀ ^ 2 = C ^ 2 * δ ^ (1 + α + 2 * γ) := by
    dsimp [V₀]
    rw [mul_pow, ← Real.rpow_natCast (δ ^ _) 2, ← Real.rpow_mul hδpos.le]
    congr 2; push_cast; ring
  have hrhs_ub :
      157433856000 * Kr * L1r * δ ^ (-η) * V₀ ^ 2 ≤
        157433856000 * cK * cL * C ^ 2 * δ ^ (1 + α + 2 * γ - 3 * η) := by
    have h1 : 157433856000 * (Kr * L1r) * (δ ^ (-η) * V₀ ^ 2) ≤
        157433856000 * (cK * cL * δ ^ (-2 * η)) * (δ ^ (-η) * V₀ ^ 2) := by gcongr
    have hexp : δ ^ (-2 * η) * δ ^ (-η) * δ ^ (1 + α + 2 * γ) = δ ^ (1 + α + 2 * γ - 3 * η) := by
      rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]
      congr 1; ring
    have heq1 : 157433856000 * Kr * L1r * δ ^ (-η) * V₀ ^ 2 =
        157433856000 * (Kr * L1r) * (δ ^ (-η) * V₀ ^ 2) := by ring
    have heq2 : 157433856000 * (cK * cL * δ ^ (-2 * η)) * (δ ^ (-η) * V₀ ^ 2) =
        157433856000 * cK * cL * C ^ 2 * δ ^ (1 + α + 2 * γ - 3 * η) := by
      rw [hV₀_sq_eq]
      calc 157433856000 * (cK * cL * δ ^ (-2 * η)) * (δ ^ (-η) * (C ^ 2 * δ ^ (1 + α + 2 * γ)))
          = 157433856000 * cK * cL * C ^ 2 * (δ ^ (-2 * η) * δ ^ (-η) * δ ^ (1 + α + 2 * γ)) := by ring
        _ = 157433856000 * cK * cL * C ^ 2 * δ ^ (1 + α + 2 * γ - 3 * η) := by rw [hexp]
    linarith
  have hlhs_lb : δ ^ (1 + α + 5 * η) ≤ θ * δ ^ (1 + 5 * η) := by
    calc δ ^ (1 + α + 5 * η)
        = δ ^ α * δ ^ (1 + 5 * η) := by rw [← Real.rpow_add hδpos]; congr 1; ring
      _ ≤ θ * δ ^ (1 + 5 * η) := mul_le_mul_of_nonneg_right hθ_ge_da (by positivity)
  have hpow_cmp : δ ^ (1 + α + 2 * γ - 3 * η) ≤ δ ^ (1 + α + 5 * η) :=
    Real.rpow_le_rpow_of_exponent_ge hδpos hδ1 (by linarith)
  have hconst_lt : 157433856000 * cK * cL * C ^ 2 < 1 := by
    have h4 : 4 * (cK * cL) ≤ (cK + cL) ^ 2 := by
      have hsq_id : (cK + cL) ^ 2 - 4 * (cK * cL) = (cK - cL) ^ 2 := by ring
      linarith [sq_nonneg (cK - cL)]
    have hden_pos : 0 < (1000000 * (cK + cL)) ^ 2 := by positivity
    have hprod_pos : 0 < cK * cL := mul_pos hcK hcL
    dsimp only [C]
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one hden_pos]
    have hsq : (1000000 * (cK + cL)) ^ 2 = 1000000000000 * (cK + cL) ^ 2 := by ring
    rw [hsq]
    linarith
  have hfinal_lt :
      157433856000 * cK * cL * C ^ 2 * δ ^ (1 + α + 2 * γ - 3 * η) < δ ^ (1 + α + 5 * η) := by
    calc 157433856000 * cK * cL * C ^ 2 * δ ^ (1 + α + 2 * γ - 3 * η)
        ≤ 157433856000 * cK * cL * C ^ 2 * δ ^ (1 + α + 5 * η) :=
          mul_le_mul_of_nonneg_left hpow_cmp (by positivity)
      _ < 1 * δ ^ (1 + α + 5 * η) :=
          mul_lt_mul_of_pos_right hconst_lt (Real.rpow_pos_of_pos hδpos _)
      _ = δ ^ (1 + α + 5 * η) := one_mul _
  linarith [hlhs_lb.trans (hlb2.trans hrhs_ub)]

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1

theorem result : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  open OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1 in
  classical
  intro α hα0 hα1 γ hγ
  let η : ℝ := min ((1 - α) / 2) (γ / 4)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hη_le_a : η ≤ (1 - α) / 2 := min_le_left _ _
  have hη_le_g : η ≤ γ / 4 := min_le_right _ _
  have h1aη : 0 < 1 - α - η := by linarith
  let bK : ℝ := (2 : ℝ) ^ (η / α)
  let bL : ℝ := (2 : ℝ) ^ η
  have hbK : 1 < bK := Real.one_lt_rpow (by norm_num) (div_pos hη hα0)
  have hbL : 1 < bL := Real.one_lt_rpow (by norm_num) hη
  let cK : ℝ := 1 + 1 / (bK - 1)
  let cL : ℝ := 2 + 1 / (bL - 1)
  have hcK : 0 < cK := by
    dsimp [cK]
    have : 0 < bK - 1 := by linarith
    positivity
  have hcL : 0 < cL := by
    dsimp [cL]
    have : 0 < bL - 1 := by linarith
    positivity
  let δ₀ : ℝ := min (1 / 4 : ℝ) (min ((1 / 2 : ℝ) ^ (1 / α)) ((1 / 96 : ℝ) ^ (1 / (1 - α - η))))
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · exact Real.rpow_pos_of_pos (by norm_num) _
    · exact Real.rpow_pos_of_pos (by norm_num) _
  let C : ℝ := 1 / (1000000 * (cK + cL))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨η, hη, δ₀, hδ₀, C, hC, ?_⟩
  intro δ hδpos hδle T V hVmeas hTne _hTbd hWolff hShade hBroad
  have hδ4 : δ ≤ 1 / 4 := hδle.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := by linarith
  have hδ_a : δ ≤ (1 / 2 : ℝ) ^ (1 / α) := (hδle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_rem : δ ≤ (1 / 96 : ℝ) ^ (1 / (1 - α - η)) :=
    (hδle.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδα_le : δ ^ α ≤ 1 / 2 := by
    calc δ ^ α
        ≤ ((1 / 2 : ℝ) ^ (1 / α)) ^ α := Real.rpow_le_rpow hδpos.le hδ_a hα0.le
      _ = (1 / 2 : ℝ) ^ ((1 / α) * α) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = (1 / 2 : ℝ) ^ (1 : ℝ) := by congr 1; field_simp [hα0.ne']
      _ = 1 / 2 := Real.rpow_one _
  have hδrem_le : δ ^ (1 - α - η) ≤ 1 / 96 := by
    calc δ ^ (1 - α - η)
        ≤ ((1 / 96 : ℝ) ^ (1 / (1 - α - η))) ^ (1 - α - η) :=
          Real.rpow_le_rpow hδpos.le hδ_rem h1aη.le
      _ = (1 / 96 : ℝ) ^ ((1 / (1 - α - η)) * (1 - α - η)) :=
          (Real.rpow_mul (by norm_num) _ _).symm
      _ = (1 / 96 : ℝ) ^ (1 : ℝ) := by congr 1; field_simp [h1aη.ne']
      _ = 1 / 96 := Real.rpow_one _
  by_contra hlt_vol
  push Not at hlt_vol
  let V₀ : ℝ := C * δ ^ (1 / 2 + α / 2 + γ)
  have hV₀_pos : 0 < V₀ := by dsimp [V₀]; positivity
  have hvol_le : volume V ≤ ENNReal.ofReal V₀ := hlt_vol.le
  obtain ⟨p₀, K, θ, Hθ, hK_pos, hK_lt_all, hθ_ge_da, hθ_lt1, hHθ_sub, hHθ_spec, hHθ_card_lb⟩ :=
    extract_stem_and_dyadic hδpos hα0 hδα_le hV₀_pos T V hVmeas hTne hvol_le hBroad
  have hθ_pos : 0 < θ := lt_of_lt_of_le (Real.rpow_pos_of_pos hδpos α) hθ_ge_da
  have hδ_le_θ : δ ≤ θ * δ ^ η / 96 := by
    have h1 : δ = δ ^ (1 - α - η) * (δ ^ α * δ ^ η) := by
      rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]
      have : (1 - α - η) + (α + η) = 1 := by ring
      rw [this, Real.rpow_one]
    have h2 : δ ^ α * δ ^ η ≤ θ * δ ^ η :=
      mul_le_mul_of_nonneg_right hθ_ge_da (Real.rpow_pos_of_pos hδpos η).le
    calc δ = δ ^ (1 - α - η) * (δ ^ α * δ ^ η) := h1
      _ ≤ (1 / 96 : ℝ) * (θ * δ ^ η) :=
          mul_le_mul hδrem_le h2 (by positivity) (by norm_num)
      _ = θ * δ ^ η / 96 := by ring
  obtain ⟨L, _hL_pos, hL_lt_all, hplate_bound⟩ :=
    plate_volume_bound hδpos hδ4 hη hθ_pos hθ_lt1 hδ_le_θ T V hTne hWolff hShade
      p₀ Hθ hHθ_sub hHθ_spec
  have hK_bd : (K : ℝ) ≤ cK * δ ^ (-η) :=
    dyadic_count_bernoulli hδpos hδ1 hα0 hη hK_lt_all
  have hL_bd : (L : ℝ) + 1 ≤ cL * δ ^ (-η) := by
    have h1 := dyadic_count_bernoulli hδpos hδ1 one_pos hη hL_lt_all
    rw [div_one] at h1
    have h1_le : (1 : ℝ) ≤ δ ^ (-η) := by
      rw [Real.rpow_neg hδpos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδpos η)]
      exact Real.rpow_le_one hδpos.le hδ1 hη.le
    dsimp [cL, bL] at h1 ⊢
    linarith
  have hchain :
      ENNReal.ofReal ((Hθ.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ))) ≤
        ENNReal.ofReal (3203 * δ ^ (-η) * V₀) := by
    calc ENNReal.ofReal ((Hθ.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ)))
        ≤ ENNReal.ofReal (3203 * δ ^ (-η)) * volume V := hplate_bound
      _ ≤ ENNReal.ofReal (3203 * δ ^ (-η)) * ENNReal.ofReal V₀ := by gcongr
      _ = ENNReal.ofReal (3203 * δ ^ (-η) * V₀) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  have hreal_final :
      (Hθ.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ)) ≤
        3203 * δ ^ (-η) * V₀ :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  exact final_algebra_contradiction hδpos hδ1 hη_le_g hcK hcL hθ_ge_da
    (Nat.cast_pos.mpr hK_pos) (by positivity) (Nat.cast_pos.mpr hTne.card_pos)
    hK_bd hL_bd hHθ_card_lb hreal_final

end Child0

namespace Child1

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal

private abbrev tube (d : ℝ) (p : Direction 3 × Space 3) : Set (Space 3) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ d}

private abbrev prism (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ) : Set (Space 3) :=
  (fun z : Space 3 => U z + x₀) ''
    {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}

private lemma image_add_right_eq_preimage (v : Space 3) (S : Set (Space 3)) :
    (fun x : Space 3 => x + v) '' S = (fun x : Space 3 => x + (-v)) ⁻¹' S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [add_assoc] using hy
  · intro hx
    refine ⟨x + (-v), hx, ?_⟩
    simp [add_assoc]

private lemma measurableSet_image_add_right (v : Space 3) {S : Set (Space 3)}
    (hS : MeasurableSet S) : MeasurableSet ((fun x : Space 3 => x + v) '' S) := by
  rw [image_add_right_eq_preimage]
  exact hS.preimage (measurable_id.add_const (-v))

private lemma volume_image_add_right (v : Space 3) (S : Set (Space 3)) :
    volume ((fun x : Space 3 => x + v) '' S) = volume S := by
  rw [image_add_right_eq_preimage]
  have hmp : MeasurePreserving (MeasurableEquiv.addRight (-v)) volume volume :=
    measurePreserving_add_right volume (-v)
  exact hmp.measure_preimage_equiv S

private lemma volume_image_linearIsometryEquiv (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (S : Set (Space 3)) :
    volume (U '' S) = volume S := by
  have heq : U '' S = U.symm.toHomeomorph.toMeasurableEquiv ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨U.symm x, hx, U.apply_symm_apply x⟩
  rw [heq]
  have hmp : MeasurePreserving U.symm.toHomeomorph.toMeasurableEquiv volume volume :=
    U.symm.measurePreserving
  exact hmp.measure_preimage_equiv S

private lemma volume_box_Icc (a₀ a₁ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    volume ({z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) =
      ENNReal.ofReal (a₀ * a₁ * a₂) := by
  let a : Fin 3 → ℝ := fun i => match i with | 0 => a₀ | 1 => a₁ | 2 => a₂
  have hset :
      ({z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) =
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' (Icc (0 : Fin 3 → ℝ) a) := by
    ext z
    constructor
    · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
      constructor
      · intro i; fin_cases i <;> assumption
      · intro i; fin_cases i <;> assumption
    · rintro ⟨hl, hu⟩
      exact ⟨⟨hl 0, hu 0⟩, ⟨hl 1, hu 1⟩, ⟨hl 2, hu 2⟩⟩
  rw [hset]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  rw [hmp.measure_preimage_equiv, Real.volume_Icc_pi, Fin.prod_univ_three]
  simp only [Pi.zero_apply, sub_zero, a]
  rw [← ENNReal.ofReal_mul ha₀, ← ENNReal.ofReal_mul (mul_nonneg ha₀ ha₁)]

private lemma volume_prism (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3)
    (a₀ a₁ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    volume (prism U x₀ a₀ a₁ a₂) = ENNReal.ofReal (a₀ * a₁ * a₂) := by
  have heq : prism U x₀ a₀ a₁ a₂ =
      (fun y : Space 3 => y + x₀) '' (U '' {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨U z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
  rw [heq, volume_image_add_right, volume_image_linearIsometryEquiv,
    volume_box_Icc a₀ a₁ a₂ ha₀ ha₁ ha₂]

private lemma volume_cube_Ico (c : Space 3) (r : ℝ) (hr : 0 ≤ r) :
    volume {x : Space 3 | ∀ i : Fin 3, x i ∈ Ico (c i - r) (c i + r)} =
      ENNReal.ofReal ((2 * r) ^ 3) := by
  have hset :
      ({x : Space 3 | ∀ i : Fin 3, x i ∈ Ico (c i - r) (c i + r)}) =
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
          (Set.univ.pi fun i : Fin 3 => Ico (c i - r) (c i + r)) := by
    ext x
    simp [Set.mem_pi]
  rw [hset]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  rw [hmp.measure_preimage_equiv, Real.volume_pi_Ico, Fin.prod_univ_three]
  have hsub : ∀ i : Fin 3, c i + r - (c i - r) = 2 * r := fun i => by ring
  simp only [hsub]
  have h2r : 0 ≤ 2 * r := by linarith
  rw [← ENNReal.ofReal_mul h2r, ← ENNReal.ofReal_mul (mul_nonneg h2r h2r)]
  congr 1
  ring

private lemma measurableSet_cube_Ico (c : Space 3) (r : ℝ) :
    MeasurableSet {x : Space 3 | ∀ i : Fin 3, x i ∈ Ico (c i - r) (c i + r)} := by
  have hset :
      ({x : Space 3 | ∀ i : Fin 3, x i ∈ Ico (c i - r) (c i + r)}) =
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
          (Set.univ.pi fun i : Fin 3 => Ico (c i - r) (c i + r)) := by
    ext x
    simp [Set.mem_pi]
  rw [hset]
  refine (MeasurableSet.univ_pi fun i => measurableSet_Ico).preimage ?_
  exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable

private lemma tube_translate (δ : ℝ) (p : Direction 3 × Space 3) (v : Space 3) :
    tube δ (p.1, p.2 + v) = (fun x : Space 3 => x + v) '' tube δ p := by
  ext x
  constructor
  · rintro ⟨t, ht, hdist⟩
    refine ⟨x - v, ⟨t, ht, ?_⟩, sub_add_cancel x v⟩
    have h1 : x - v - (p.2 + t • (p.1 : Space 3)) = x - (p.2 + v + t • (p.1 : Space 3)) := by abel
    simpa [dist_eq_norm, h1] using hdist
  · rintro ⟨y, ⟨t, ht, hdist⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    have h1 : y + v - (p.2 + v + t • (p.1 : Space 3)) = y - (p.2 + t • (p.1 : Space 3)) := by abel
    simpa [dist_eq_norm, h1] using hdist

private lemma tube_translate_subset_prism_iff (δ : ℝ) (p : Direction 3 × Space 3) (v : Space 3)
    (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ) :
    tube δ (p.1, p.2 + v) ⊆ prism U x₀ a₀ a₁ a₂ ↔
      tube δ p ⊆ prism U (x₀ - v) a₀ a₁ a₂ := by
  rw [tube_translate]
  constructor
  · intro h y hy
    have hy' : y + v ∈ prism U x₀ a₀ a₁ a₂ := h ⟨y, hy, rfl⟩
    rcases hy' with ⟨z, hz, hzeq⟩
    refine ⟨z, hz, ?_⟩
    have := congrArg (fun w : Space 3 => w - v) hzeq
    simpa [sub_eq_add_neg, add_assoc] using this
  · rintro h _ ⟨y, hy, rfl⟩
    rcases h hy with ⟨z, hz, hzeq⟩
    refine ⟨z, hz, ?_⟩
    have := congrArg (fun w : Space 3 => w + v) hzeq
    simpa [sub_eq_add_neg, add_assoc] using this

private lemma mem_prism_iff (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3)
    (a₀ a₁ a₂ : ℝ) (x : Space 3) :
    x ∈ prism U x₀ a₀ a₁ a₂ ↔
      U.symm (x - x₀) 0 ∈ Icc 0 a₀ ∧
      U.symm (x - x₀) 1 ∈ Icc 0 a₁ ∧
      U.symm (x - x₀) 2 ∈ Icc 0 a₂ := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h : U.symm (U z + x₀ - x₀) = z := by simp
    rwa [h]
  · intro h
    refine ⟨U.symm (x - x₀), h, ?_⟩
    simp

private lemma norm_sq_space3 (x : Space 3) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma abs_coord_le_norm (x : Space 3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private noncomputable def gridPt (N : ℕ) (k : Fin 3 → Fin N) : Space 3 :=
  WithLp.toLp 2 fun i : Fin 3 => -(1 / 2 : ℝ) + ((k i : ℝ) + 1 / 2) / (N : ℝ)

private lemma gridPt_apply (N : ℕ) (k : Fin 3 → Fin N) (i : Fin 3) :
    gridPt N k i = -(1 / 2 : ℝ) + ((k i : ℝ) + 1 / 2) / (N : ℝ) := rfl

private lemma norm_gridPt_le_one {N : ℕ} (hN : 0 < N) (k : Fin 3 → Fin N) :
    ‖gridPt N k‖ ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcoord : ∀ i : Fin 3, (gridPt N k i) ^ 2 ≤ 1 / 4 := by
    intro i
    have hk_lt : (k i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (k i).isLt
    have hk_ge : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
    have hlow : -(1 / 2 : ℝ) ≤ gridPt N k i := by
      rw [gridPt_apply]
      have : (0 : ℝ) ≤ ((k i : ℝ) + 1 / 2) / (N : ℝ) := by positivity
      linarith
    have hhigh : gridPt N k i ≤ 1 / 2 := by
      rw [gridPt_apply]
      have : ((k i : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]
        linarith
      linarith
    nlinarith
  have hsq : ‖gridPt N k‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_sq_space3]
    linarith [hcoord 0, hcoord 1, hcoord 2]
  nlinarith [norm_nonneg (gridPt N k)]

private lemma gridPt_injective {N : ℕ} (hN : 0 < N) :
    Function.Injective (gridPt N) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  intro k₁ k₂ heq
  funext i
  have hi := congrArg (fun x : Space 3 => x i) heq
  simp only [gridPt_apply] at hi
  have hcast : (k₁ i : ℝ) = (k₂ i : ℝ) := by
    have h1 : ((k₁ i : ℝ) + 1 / 2) / (N : ℝ) = ((k₂ i : ℝ) + 1 / 2) / (N : ℝ) := by linarith
    have h2 : (k₁ i : ℝ) + 1 / 2 = (k₂ i : ℝ) + 1 / 2 := (div_left_inj' hNne).mp h1
    linarith
  exact Fin.ext (Nat.cast_injective hcast)

private lemma grid_count_in_prism {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hNδ : 2 / (N : ℝ) ≤ δ)
    (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ p₀ : Space 3) (a₀ a₁ a₂ : ℝ)
    (ha₀ : 2 * δ ≤ a₀) (ha₁ : 2 * δ ≤ a₁) (ha₂ : 2 * δ ≤ a₂) :
    ((open Classical in Finset.univ.filter fun k : Fin 3 → Fin N =>
        gridPt N k + p₀ ∈ prism U x₀ a₀ a₁ a₂).card : ℝ) / (N : ℝ) ^ 3 ≤
      4 * (a₀ * a₁ * a₂) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let r : ℝ := 1 / (2 * (N : ℝ))
  have hr : 0 ≤ r := by positivity
  let S : Finset (Fin 3 → Fin N) :=
    Finset.univ.filter fun k : Fin 3 → Fin N => gridPt N k + p₀ ∈ prism U x₀ a₀ a₁ a₂
  let C : (Fin 3 → Fin N) → Set (Space 3) := fun k =>
    {x : Space 3 | ∀ i : Fin 3, x i ∈ Ico (gridPt N k i - r) (gridPt N k i + r)}
  have hdisj : (S : Set (Fin 3 → Fin N)).PairwiseDisjoint C := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    funext i
    have h1 := hx₁ i
    have h2 := hx₂ i
    simp only [mem_Ico, gridPt_apply, r] at h1 h2
    by_contra hki
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hki) with hlt | hgt
    · have hle : (k₁ i : ℝ) + 1 ≤ (k₂ i : ℝ) := by exact_mod_cast hlt
      have : -(1 / 2 : ℝ) + ((k₁ i : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ)) ≤
          -(1 / 2 : ℝ) + ((k₂ i : ℝ) + 1 / 2) / (N : ℝ) - 1 / (2 * (N : ℝ)) := by
        have hrewrite :
            (-(1 / 2 : ℝ) + ((k₂ i : ℝ) + 1 / 2) / (N : ℝ) - 1 / (2 * (N : ℝ))) -
            (-(1 / 2 : ℝ) + ((k₁ i : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ))) =
            ((k₂ i : ℝ) - (k₁ i : ℝ) - 1) / (N : ℝ) := by
          field_simp [hNpos.ne']
          ring
        have hnn : 0 ≤ ((k₂ i : ℝ) - (k₁ i : ℝ) - 1) / (N : ℝ) := by
          apply div_nonneg _ hNpos.le
          linarith
        linarith
      linarith [h1.2, h2.1]
    · have hle : (k₂ i : ℝ) + 1 ≤ (k₁ i : ℝ) := by exact_mod_cast hgt
      have : -(1 / 2 : ℝ) + ((k₂ i : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ)) ≤
          -(1 / 2 : ℝ) + ((k₁ i : ℝ) + 1 / 2) / (N : ℝ) - 1 / (2 * (N : ℝ)) := by
        have hrewrite :
            (-(1 / 2 : ℝ) + ((k₁ i : ℝ) + 1 / 2) / (N : ℝ) - 1 / (2 * (N : ℝ))) -
            (-(1 / 2 : ℝ) + ((k₂ i : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ))) =
            ((k₁ i : ℝ) - (k₂ i : ℝ) - 1) / (N : ℝ) := by
          field_simp [hNpos.ne']
          ring
        have hnn : 0 ≤ ((k₁ i : ℝ) - (k₂ i : ℝ) - 1) / (N : ℝ) := by
          apply div_nonneg _ hNpos.le
          linarith
        linarith
      linarith [h2.2, h1.1]
  let ones : Space 3 := WithLp.toLp 2 fun _ : Fin 3 => (1 : ℝ)
  let x_ext : Space 3 := x₀ - p₀ - (1 / (N : ℝ)) • U ones
  let R_ext : Set (Space 3) :=
    prism U x_ext (a₀ + 2 / (N : ℝ)) (a₁ + 2 / (N : ℝ)) (a₂ + 2 / (N : ℝ))
  have hsub : (⋃ k ∈ S, C k) ⊆ R_ext := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    rcases hx with ⟨k, hkS, hxk⟩
    have hgk : gridPt N k + p₀ ∈ prism U x₀ a₀ a₁ a₂ := (Finset.mem_filter.mp hkS).2
    rw [mem_prism_iff] at hgk
    rw [mem_prism_iff]
    have hnorm : ‖x - gridPt N k‖ ≤ 1 / (N : ℝ) := by
      have hc : ∀ i : Fin 3, (x i - gridPt N k i) ^ 2 ≤ r ^ 2 := by
        intro i
        have hi := hxk i
        simp only [mem_Ico] at hi
        nlinarith [hi.1, hi.2]
      have hsq : ‖x - gridPt N k‖ ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
        rw [norm_sq_space3]
        have hr4 : 4 * r ^ 2 = (1 / (N : ℝ)) ^ 2 := by
          dsimp [r]
          field_simp [hNpos.ne']
          ring
        have h3 : 3 * r ^ 2 ≤ 4 * r ^ 2 := by nlinarith [sq_nonneg r]
        have hsum : (x 0 - gridPt N k 0) ^ 2 + (x 1 - gridPt N k 1) ^ 2 +
            (x 2 - gridPt N k 2) ^ 2 ≤ 3 * r ^ 2 := by
          linarith [hc 0, hc 1, hc 2]
        simpa [PiLp.sub_apply] using hsum.trans (h3.trans hr4.le)
      nlinarith [norm_nonneg (x - gridPt N k), show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
    have hdiff : ∀ i : Fin 3, |U.symm (x - gridPt N k) i| ≤ 1 / (N : ℝ) := by
      intro i
      calc |U.symm (x - gridPt N k) i|
          ≤ ‖U.symm (x - gridPt N k)‖ := abs_coord_le_norm _ i
        _ = ‖x - gridPt N k‖ := U.symm.norm_map _
        _ ≤ 1 / (N : ℝ) := hnorm
    have hdecomp : U.symm (x - x_ext) =
        U.symm (gridPt N k + p₀ - x₀) + U.symm (x - gridPt N k) + (1 / (N : ℝ)) • ones := by
      have hvec : x - x_ext = (gridPt N k + p₀ - x₀) + (x - gridPt N k) + (1 / (N : ℝ)) • U ones := by
        dsimp [x_ext]
        abel
      rw [hvec, map_add, map_add, map_smul, U.symm_apply_apply]
    have hcoord_ok : ∀ i : Fin 3, ∀ a : ℝ,
        U.symm (gridPt N k + p₀ - x₀) i ∈ Icc 0 a →
        U.symm (x - x_ext) i ∈ Icc 0 (a + 2 / (N : ℝ)) := by
      intro i a ha
      rw [hdecomp]
      have hval : (U.symm (gridPt N k + p₀ - x₀) + U.symm (x - gridPt N k) +
          (1 / (N : ℝ)) • ones) i =
          U.symm (gridPt N k + p₀ - x₀) i + U.symm (x - gridPt N k) i + 1 / (N : ℝ) := by
        simp [ones]
      rw [hval]
      have hd := abs_le.mp (hdiff i)
      have h2N : 1 / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) := by ring
      constructor <;> linarith [ha.1, ha.2, hd.1, hd.2, h2N]
    exact ⟨hcoord_ok 0 a₀ hgk.1, hcoord_ok 1 a₁ hgk.2.1, hcoord_ok 2 a₂ hgk.2.2⟩
  have hvol_lhs : volume (⋃ k ∈ S, C k) =
      ENNReal.ofReal ((S.card : ℝ) * (1 / (N : ℝ)) ^ 3) := by
    rw [measure_biUnion_finset hdisj (fun k _ => measurableSet_cube_Ico _ _)]
    have hterm : ∀ k ∈ S, volume (C k) = ENNReal.ofReal ((1 / (N : ℝ)) ^ 3) := by
      intro k _
      rw [volume_cube_Ico _ r hr]
      congr 2
      dsimp [r]
      field_simp [hNpos.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have h2N_nn : 0 ≤ 2 / (N : ℝ) := by positivity
  have hvol_rhs : volume R_ext =
      ENNReal.ofReal ((a₀ + 2 / (N : ℝ)) * (a₁ + 2 / (N : ℝ)) * (a₂ + 2 / (N : ℝ))) :=
    volume_prism U x_ext _ _ _ (by linarith) (by linarith) (by linarith)
  have hle_enn : ENNReal.ofReal ((S.card : ℝ) * (1 / (N : ℝ)) ^ 3) ≤
      ENNReal.ofReal ((a₀ + 2 / (N : ℝ)) * (a₁ + 2 / (N : ℝ)) * (a₂ + 2 / (N : ℝ))) := by
    rw [← hvol_lhs, ← hvol_rhs]
    exact measure_mono hsub
  have hle_real : (S.card : ℝ) * (1 / (N : ℝ)) ^ 3 ≤
      (a₀ + 2 / (N : ℝ)) * (a₁ + 2 / (N : ℝ)) * (a₂ + 2 / (N : ℝ)) := by
    have hnn : 0 ≤ (a₀ + 2 / (N : ℝ)) * (a₁ + 2 / (N : ℝ)) * (a₂ + 2 / (N : ℝ)) := by
      have ha₀' : 0 ≤ a₀ + 2 / (N : ℝ) := by linarith
      have ha₁' : 0 ≤ a₁ + 2 / (N : ℝ) := by linarith
      have ha₂' : 0 ≤ a₂ + 2 / (N : ℝ) := by linarith
      positivity
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hle_enn
  have hb0 : a₀ + 2 / (N : ℝ) ≤ (3 / 2 : ℝ) * a₀ := by linarith
  have hb1 : a₁ + 2 / (N : ℝ) ≤ (3 / 2 : ℝ) * a₁ := by linarith
  have hb2 : a₂ + 2 / (N : ℝ) ≤ (3 / 2 : ℝ) * a₂ := by linarith
  have hprod : (a₀ + 2 / (N : ℝ)) * (a₁ + 2 / (N : ℝ)) * (a₂ + 2 / (N : ℝ)) ≤
      4 * (a₀ * a₁ * a₂) := by
    have h3 : (a₀ + 2 / (N : ℝ)) * (a₁ + 2 / (N : ℝ)) * (a₂ + 2 / (N : ℝ)) ≤
        ((3 / 2 : ℝ) * a₀) * ((3 / 2 : ℝ) * a₁) * ((3 / 2 : ℝ) * a₂) := by
      have h0nn : 0 ≤ a₀ + 2 / (N : ℝ) := by linarith
      have h1nn : 0 ≤ a₁ + 2 / (N : ℝ) := by linarith
      have h2nn : 0 ≤ a₂ + 2 / (N : ℝ) := by linarith
      have ha0nn : 0 ≤ (3 / 2 : ℝ) * a₀ := by linarith
      have ha1nn : 0 ≤ (3 / 2 : ℝ) * a₁ := by linarith
      exact mul_le_mul (mul_le_mul hb0 hb1 h1nn ha0nn) hb2 h2nn (mul_nonneg ha0nn ha1nn)
    have hvolnn : 0 ≤ a₀ * a₁ * a₂ := by
      have : 0 ≤ a₀ := by linarith
      have : 0 ≤ a₁ := by linarith
      have : 0 ≤ a₂ := by linarith
      positivity
    linarith
  have hdiv : (S.card : ℝ) / (N : ℝ) ^ 3 = (S.card : ℝ) * (1 / (N : ℝ)) ^ 3 := by
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [hdiv]
  exact hle_real.trans hprod

private noncomputable def qIdx (lo hi : ℝ) (L : ℕ) (hL : 0 < L) (y : ℝ) : Fin L :=
  ⟨min (L - 1) (Nat.floor ((y - lo) / (hi - lo) * (L : ℝ))), by omega⟩

private lemma qIdx_bounds {lo hi : ℝ} (hlh : lo < hi) {L : ℕ} (hL : 0 < L)
    {y : ℝ} (hlo : lo ≤ y) (hhi : y ≤ hi) :
    lo + (hi - lo) * ((qIdx lo hi L hL y : ℕ) : ℝ) / (L : ℝ) ≤ y ∧
      y ≤ lo + (hi - lo) * (((qIdx lo hi L hL y : ℕ) : ℝ) + 1) / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hlen : 0 < hi - lo := sub_pos.mpr hlh
  set u : ℝ := (y - lo) / (hi - lo) * (L : ℝ)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have huL : u ≤ (L : ℝ) := by
    dsimp [u]
    have : (y - lo) / (hi - lo) ≤ 1 := (div_le_one hlen).mpr (by linarith)
    nlinarith
  have hq_val : (qIdx lo hi L hL y : ℕ) = min (L - 1) (Nat.floor u) := rfl
  rw [hq_val]
  by_cases hcase : Nat.floor u ≤ L - 1
  · rw [min_eq_right hcase]
    have hf1 : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu0
    have hf2 : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
    constructor
    · have : (hi - lo) * (Nat.floor u : ℝ) / (L : ℝ) ≤ y - lo := by
        rw [div_le_iff₀ hLpos]
        have := mul_le_mul_of_nonneg_left hf1 hlen.le
        have hmul : (hi - lo) * u = (y - lo) * (L : ℝ) := by
          dsimp [u]; field_simp [hlen.ne']
        linarith
      linarith
    · have : y - lo ≤ (hi - lo) * ((Nat.floor u : ℝ) + 1) / (L : ℝ) := by
        rw [le_div_iff₀ hLpos]
        have := mul_le_mul_of_nonneg_left hf2.le hlen.le
        have hmul : (hi - lo) * u = (y - lo) * (L : ℝ) := by
          dsimp [u]; field_simp [hlen.ne']
        linarith
      linarith
  · have hge : L - 1 ≤ Nat.floor u := by omega
    rw [min_eq_left hge]
    have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub hL, Nat.cast_one]
    rw [hL1]
    have hfge : (L : ℝ) - 1 ≤ u := by
      have h1 : (L - 1 : ℕ) ≤ Nat.floor u := hge
      have h2 : ((L - 1 : ℕ) : ℝ) ≤ (Nat.floor u : ℝ) := Nat.cast_le.mpr h1
      rw [hL1] at h2
      exact h2.trans (Nat.floor_le hu0)
    constructor
    · have : (hi - lo) * ((L : ℝ) - 1) / (L : ℝ) ≤ y - lo := by
        rw [div_le_iff₀ hLpos]
        have := mul_le_mul_of_nonneg_left hfge hlen.le
        have hmul : (hi - lo) * u = (y - lo) * (L : ℝ) := by
          dsimp [u]; field_simp [hlen.ne']
        linarith
      linarith
    · have htop : lo + (hi - lo) * ((L : ℝ) - 1 + 1) / (L : ℝ) = hi := by
        field_simp [hLpos.ne']
        ring
      linarith

private lemma qIdx_dist_le {lo hi : ℝ} (hlh : lo < hi) {L : ℕ} (hL : 0 < L)
    {y₁ y₂ : ℝ} (h1l : lo ≤ y₁) (h1h : y₁ ≤ hi) (h2l : lo ≤ y₂) (h2h : y₂ ≤ hi)
    (heq : qIdx lo hi L hL y₁ = qIdx lo hi L hL y₂) :
    |y₁ - y₂| ≤ (hi - lo) / (L : ℝ) := by
  have hb1 := qIdx_bounds hlh hL h1l h1h
  have hb2 := qIdx_bounds hlh hL h2l h2h
  rw [heq] at hb1
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hstep : lo + (hi - lo) * (((qIdx lo hi L hL y₂ : ℕ) : ℝ) + 1) / (L : ℝ) -
      (lo + (hi - lo) * ((qIdx lo hi L hL y₂ : ℕ) : ℝ) / (L : ℝ)) = (hi - lo) / (L : ℝ) := by
    field_simp [hLpos.ne']
    ring
  rw [abs_le]
  constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2, hstep]

private lemma space3_eq_sum_single (v : Space 3) :
    v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

private lemma linearIsometryEquiv_symm_diff_le
    (U₁ U₂ : Space 3 ≃ₗᵢ[ℝ] Space 3) {ε : ℝ} (hε : 0 ≤ ε)
    (hmat : ∀ i j : Fin 3,
      |U₁ (EuclideanSpace.single j (1 : ℝ)) i - U₂ (EuclideanSpace.single j (1 : ℝ)) i| ≤ ε)
    (v : Space 3) :
    ‖U₁.symm v - U₂.symm v‖ ≤ 6 * ε * ‖v‖ := by
  have hfwd : ∀ w : Space 3, ‖U₁ w - U₂ w‖ ≤ 6 * ε * ‖w‖ := by
    intro w
    have hcoord : ∀ i : Fin 3, |(U₁ w - U₂ w) i| ≤ 3 * ε * ‖w‖ := by
      intro i
      have hw := space3_eq_sum_single w
      have hlin : (U₁ w - U₂ w) i =
          w 0 * (U₁ (EuclideanSpace.single 0 1) i - U₂ (EuclideanSpace.single 0 1) i) +
          w 1 * (U₁ (EuclideanSpace.single 1 1) i - U₂ (EuclideanSpace.single 1 1) i) +
          w 2 * (U₁ (EuclideanSpace.single 2 1) i - U₂ (EuclideanSpace.single 2 1) i) := by
        conv_lhs => rw [hw]
        simp only [map_add, map_smul, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hlin]
      have h0 : |w 0 * (U₁ (EuclideanSpace.single 0 1) i - U₂ (EuclideanSpace.single 0 1) i)| ≤
          ‖w‖ * ε := by
        rw [abs_mul]
        exact mul_le_mul (abs_coord_le_norm w 0) (hmat i 0) (abs_nonneg _) (norm_nonneg w)
      have h1 : |w 1 * (U₁ (EuclideanSpace.single 1 1) i - U₂ (EuclideanSpace.single 1 1) i)| ≤
          ‖w‖ * ε := by
        rw [abs_mul]
        exact mul_le_mul (abs_coord_le_norm w 1) (hmat i 1) (abs_nonneg _) (norm_nonneg w)
      have h2 : |w 2 * (U₁ (EuclideanSpace.single 2 1) i - U₂ (EuclideanSpace.single 2 1) i)| ≤
          ‖w‖ * ε := by
        rw [abs_mul]
        exact mul_le_mul (abs_coord_le_norm w 2) (hmat i 2) (abs_nonneg _) (norm_nonneg w)
      have htri := abs_add_le
        (w 0 * (U₁ (EuclideanSpace.single 0 1) i - U₂ (EuclideanSpace.single 0 1) i) +
         w 1 * (U₁ (EuclideanSpace.single 1 1) i - U₂ (EuclideanSpace.single 1 1) i))
        (w 2 * (U₁ (EuclideanSpace.single 2 1) i - U₂ (EuclideanSpace.single 2 1) i))
      have htri2 := abs_add_le
        (w 0 * (U₁ (EuclideanSpace.single 0 1) i - U₂ (EuclideanSpace.single 0 1) i))
        (w 1 * (U₁ (EuclideanSpace.single 1 1) i - U₂ (EuclideanSpace.single 1 1) i))
      linarith
    have hsq : ‖U₁ w - U₂ w‖ ^ 2 ≤ (6 * ε * ‖w‖) ^ 2 := by
      rw [norm_sq_space3]
      have hc0 : ((U₁ w - U₂ w) 0) ^ 2 ≤ (3 * ε * ‖w‖) ^ 2 := by
        have := hcoord 0; rw [← sq_abs]; nlinarith [abs_nonneg ((U₁ w - U₂ w) 0)]
      have hc1 : ((U₁ w - U₂ w) 1) ^ 2 ≤ (3 * ε * ‖w‖) ^ 2 := by
        have := hcoord 1; rw [← sq_abs]; nlinarith [abs_nonneg ((U₁ w - U₂ w) 1)]
      have hc2 : ((U₁ w - U₂ w) 2) ^ 2 ≤ (3 * ε * ‖w‖) ^ 2 := by
        have := hcoord 2; rw [← sq_abs]; nlinarith [abs_nonneg ((U₁ w - U₂ w) 2)]
      nlinarith [sq_nonneg (ε * ‖w‖)]
    nlinarith [norm_nonneg (U₁ w - U₂ w), mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hε) (norm_nonneg w)]
  calc ‖U₁.symm v - U₂.symm v‖
      = ‖U₁ (U₁.symm v - U₂.symm v)‖ := (U₁.norm_map _).symm
    _ = ‖U₂ (U₂.symm v) - U₁ (U₂.symm v)‖ := by
        rw [map_sub, U₁.apply_symm_apply, U₂.apply_symm_apply]
    _ = ‖U₁ (U₂.symm v) - U₂ (U₂.symm v)‖ := norm_sub_rev _ _
    _ ≤ 6 * ε * ‖U₂.symm v‖ := hfwd (U₂.symm v)
    _ = 6 * ε * ‖v‖ := by rw [U₂.symm.norm_map]

private lemma exp_le_one_add_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ 1 + 2 * y := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : 0 ≤ 1 - y) hy0 (by ring : (1 - y) + y = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  nlinarith

private lemma exp_neg_four_le_inv_five : Real.exp (-4) ≤ 1 / 5 := by
  rw [Real.exp_neg, one_div]
  have h4 : (5 : ℝ) ≤ Real.exp 4 := by
    have := Real.add_one_le_exp (4 : ℝ)
    linarith
  exact inv_anti₀ (by norm_num : (0 : ℝ) < 5) h4

private lemma exists_delta0_for_eta {η' : ℝ} (hη' : 0 < η') :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        8 * (20 + 15 * Real.log (2001 / δ)) ≤ δ ^ (-η') := by
  let α : ℝ := η' / 2
  have hα : 0 < α := by dsimp [α]; linarith
  let Cη : ℝ := 160 + (120 / α) * (2001 : ℝ) ^ α
  have hCη : 0 < Cη := by dsimp [Cη]; positivity
  let δ₀ : ℝ := min 1 ((1 / Cη) ^ (1 / α))
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨δ₀, hδ₀_pos, min_le_left _ _, ?_⟩
  intro δ hδpos hδle
  have hδ1 : δ ≤ 1 := hδle.trans (min_le_left _ _)
  have hδC : δ ≤ (1 / Cη) ^ (1 / α) := hδle.trans (min_le_right _ _)
  have hlog : Real.log (2001 / δ) ≤ (2001 / δ) ^ α / α := by
    have hpos : 0 < (2001 / δ) ^ α := Real.rpow_pos_of_pos (by positivity) α
    have h1 : Real.log ((2001 / δ) ^ α) ≤ (2001 / δ) ^ α - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have h2 : Real.log ((2001 / δ) ^ α) = α * Real.log (2001 / δ) :=
      Real.log_rpow (by positivity) α
    rw [le_div_iff₀ hα]
    linarith
  have hpow_split : (2001 / δ) ^ α = (2001 : ℝ) ^ α * δ ^ (-α) := by
    rw [Real.div_rpow (by norm_num) hδpos.le, Real.rpow_neg hδpos.le, div_eq_mul_inv]
  have h1_le : (1 : ℝ) ≤ δ ^ (-α) := by
    rw [Real.rpow_neg hδpos.le]
    have hda : δ ^ α ≤ 1 := Real.rpow_le_one hδpos.le hδ1 hα.le
    exact one_le_inv₀ (Real.rpow_pos_of_pos hδpos α) |>.mpr hda
  have hstep1 : 8 * (20 + 15 * Real.log (2001 / δ)) ≤ Cη * δ ^ (-α) := by
    have hmul : 120 * Real.log (2001 / δ) ≤ (120 / α) * (2001 : ℝ) ^ α * δ ^ (-α) := by
      calc 120 * Real.log (2001 / δ)
          ≤ 120 * ((2001 / δ) ^ α / α) := by gcongr
        _ = (120 / α) * (2001 / δ) ^ α := by ring
        _ = (120 / α) * (2001 : ℝ) ^ α * δ ^ (-α) := by rw [hpow_split]; ring
    dsimp [Cη]
    nlinarith
  have hC_le : Cη ≤ δ ^ (-α) := by
    have hda : δ ^ α ≤ 1 / Cη := by
      calc δ ^ α
          ≤ ((1 / Cη) ^ (1 / α)) ^ α := Real.rpow_le_rpow hδpos.le hδC hα.le
        _ = (1 / Cη) ^ ((1 / α) * α) := (Real.rpow_mul (by positivity) _ _).symm
        _ = (1 / Cη) ^ (1 : ℝ) := by congr 1; field_simp [hα.ne']
        _ = 1 / Cη := Real.rpow_one _
    rw [Real.rpow_neg hδpos.le, le_inv_comm₀ hCη (Real.rpow_pos_of_pos hδpos α)]
    simpa [one_div] using hda
  calc 8 * (20 + 15 * Real.log (2001 / δ))
      ≤ Cη * δ ^ (-α) := hstep1
    _ ≤ δ ^ (-α) * δ ^ (-α) := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hδpos.le _)
    _ = δ ^ (-α + -α) := (Real.rpow_add hδpos (-α) (-α)).symm
    _ = δ ^ (-η') := by congr 1; dsimp [α]; ring

private lemma card_collision_pair_mul_le {M N : ℕ} (hN : 0 < N)
    {j₁ j₂ : Fin M} (hjne : j₁ ≠ j₂) (p₁ p₂ : Direction 3 × Space 3) :
    ((Finset.univ.filter fun v : Fin M → (Fin 3 → Fin N) =>
        p₁.2 + gridPt N (v j₁) = p₂.2 + gridPt N (v j₂)).card : ℝ) *
      (Fintype.card (Fin 3 → Fin N) : ℝ) ≤
    (Fintype.card (Fin M → (Fin 3 → Fin N)) : ℝ) := by
  classical
  let G := Fin 3 → Fin N
  let g₀ : G := fun _ => ⟨0, hN⟩
  let S : Finset (Fin M → G) :=
    Finset.univ.filter fun v : Fin M → G => p₁.2 + gridPt N (v j₁) = p₂.2 + gridPt N (v j₂)
  let ψ : (Fin M → G) → (Fin M → G) := fun v => Function.update v j₁ g₀
  have hψ_inj : Set.InjOn ψ (S : Set (Fin M → G)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 : p₁.2 + gridPt N (v₁ j₁) = p₂.2 + gridPt N (v₁ j₂) :=
      (Finset.mem_filter.mp hv₁).2
    have h2 : p₁.2 + gridPt N (v₂ j₁) = p₂.2 + gridPt N (v₂ j₂) :=
      (Finset.mem_filter.mp hv₂).2
    have hne_eq : ∀ j : Fin M, j ≠ j₁ → v₁ j = v₂ j := by
      intro j hj
      have := congrFun heq j
      simpa [ψ, Function.update_of_ne hj] using this
    have hj2_eq : v₁ j₂ = v₂ j₂ := hne_eq j₂ hjne.symm
    have hgrid : gridPt N (v₁ j₁) = gridPt N (v₂ j₁) := by
      have : p₁.2 + gridPt N (v₁ j₁) = p₁.2 + gridPt N (v₂ j₁) := by rw [h1, hj2_eq, h2]
      exact add_left_cancel this
    have hj1_eq : v₁ j₁ = v₂ j₁ := gridPt_injective hN hgrid
    funext j
    by_cases hj : j = j₁
    · subst hj; exact hj1_eq
    · exact hne_eq j hj
  let φ : (Fin M → G) × G → (Fin M → G) := fun wg => Function.update wg.1 j₁ wg.2
  have hφ_inj : Set.InjOn φ ((((S.image ψ) ×ˢ (Finset.univ : Finset G) :
      Finset ((Fin M → G) × G)) : Set ((Fin M → G) × G))) := by
    intro a ha b hb heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp ha) with ⟨ha1, _⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hb) with ⟨hb1, _⟩
    rcases Finset.mem_image.mp ha1 with ⟨va, _, hva⟩
    rcases Finset.mem_image.mp hb1 with ⟨vb, _, hvb⟩
    have hg : a.2 = b.2 := by
      have := congrFun heq j₁
      simpa [φ] using this
    have hw : a.1 = b.1 := by
      funext j
      by_cases hj : j = j₁
      · subst hj
        rw [← hva, ← hvb]
        simp [ψ]
      · have := congrFun heq j
        simpa [φ, Function.update_of_ne hj] using this
    exact Prod.ext hw hg
  have hcard_nat : S.card * Fintype.card G ≤ Fintype.card (Fin M → G) := by
    calc S.card * Fintype.card G
        = (S.image ψ).card * (Finset.univ : Finset G).card := by
            rw [Finset.card_image_of_injOn hψ_inj, Finset.card_univ]
      _ = ((S.image ψ) ×ˢ (Finset.univ : Finset G)).card := (Finset.card_product _ _).symm
      _ = (((S.image ψ) ×ˢ (Finset.univ : Finset G)).image φ).card :=
            (Finset.card_image_of_injOn hφ_inj).symm
      _ ≤ (Finset.univ : Finset (Fin M → G)).card :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Fin M → G) := Finset.card_univ
  exact_mod_cast hcard_nat

private lemma exists_good_shifts
    {Idx : Type*} [Fintype Idx]
    {δ K : ℝ} (hδpos : 0 < δ) (hK : 1 ≤ K)
    {M N : ℕ} (_hM_pos : 0 < M) (hM_le_2K : (M : ℝ) ≤ 2 * K)
    (hN_pos : 0 < N) (hNδ : 2 / (N : ℝ) ≤ δ)
    (T : Finset (Direction 3 × Space 3)) (hTne : T.Nonempty)
    (hN_coll : ((M : ℝ) ^ 2 * (T.card : ℝ) ^ 2) / (N : ℝ) ^ 3 ≤ 1 / 4)
    (hIdx_card : (Fintype.card Idx : ℝ) ≤ (2001 / δ) ^ 15)
    (netU : Idx → (Space 3 ≃ₗᵢ[ℝ] Space 3))
    (netX : Idx → Space 3)
    (netA : Idx → Fin 3 → ℝ)
    (hnetA_ge : ∀ idx i, 2 * δ ≤ netA idx i)
    (hCWA : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' ⊆ T, (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
        (T'.card : ℝ) ≤ K * (a₀ * a₁ * a₂) * (T.card : ℝ)) :
    ∃ v : Fin M → (Fin 3 → Fin N),
      (∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → ∀ p₁ ∈ T, ∀ p₂ ∈ T,
        p₁.2 + gridPt N (v j₁) ≠ p₂.2 + gridPt N (v j₂)) ∧
      (∀ idx : Idx,
        (∑ j : Fin M, ((open Classical in T.filter fun p : Direction 3 × Space 3 =>
          tube δ (p.1, p.2 + gridPt N (v j)) ⊆
            prism (netU idx) (netX idx) (netA idx 0) (netA idx 1) (netA idx 2)).card : ℝ)) ≤
          (20 + 15 * Real.log (2001 / δ)) *
            (K * (netA idx 0 * netA idx 1 * netA idx 2) * (T.card : ℝ))) := by
  classical
  have hKpos : 0 < K := lt_of_lt_of_le one_pos hK
  have hTcard_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
  have hNpos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let netPrism : Idx → Set (Space 3) :=
    fun idx => prism (netU idx) (netX idx) (netA idx 0) (netA idx 1) (netA idx 2)
  let netVol : Idx → ℝ :=
    fun idx => netA idx 0 * netA idx 1 * netA idx 2
  have hnetVol_pos : ∀ idx : Idx, 0 < netVol idx := by
    intro idx
    dsimp [netVol]
    have h0 : 0 < netA idx 0 := by linarith [hnetA_ge idx 0]
    have h1 : 0 < netA idx 1 := by linarith [hnetA_ge idx 1]
    have h2 : 0 < netA idx 2 := by linarith [hnetA_ge idx 2]
    positivity
  let G := Fin 3 → Fin N
  have hG_card : (Fintype.card G : ℝ) = (N : ℝ) ^ 3 := by
    dsimp [G]
    simp [Fintype.card_pi, Fintype.card_fin]
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by rw [hG_card]; positivity
  let Ωp := Fin M → G
  have hΩp_card : (Fintype.card Ωp : ℝ) = (Fintype.card G : ℝ) ^ M := by
    dsimp [Ωp]
    simp [Fintype.card_pi]
  have hΩp_pos : (0 : ℝ) < (Fintype.card Ωp : ℝ) := by rw [hΩp_card]; positivity
  let X : Idx → G → ℝ := fun idx g =>
    ((T.filter fun p => tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx).card : ℝ)
  let Y : Idx → G → ℝ := fun idx g =>
    X idx g / (K * netVol idx * (T.card : ℝ))
  have hY_nonneg : ∀ idx g, 0 ≤ Y idx g := by
    intro idx g
    dsimp [Y, X]
    have := hnetVol_pos idx
    positivity
  have hY_le_one : ∀ idx g, Y idx g ≤ 1 := by
    intro idx g
    dsimp [Y, X]
    have hden : 0 < K * netVol idx * (T.card : ℝ) := by
      have := hnetVol_pos idx
      positivity
    rw [div_le_one hden]
    let T' : Finset (Direction 3 × Space 3) :=
      T.filter fun p => tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx
    have hT'sub : T' ⊆ T := Finset.filter_subset _ _
    have hT'in : ∀ p ∈ T', tube δ p ⊆
        prism (netU idx) (netX idx - gridPt N g)
          (netA idx 0) (netA idx 1) (netA idx 2) := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact (tube_translate_subset_prism_iff δ p (gridPt N g) _ _ _ _ _).mp hp'
    exact hCWA (netU idx) (netX idx - gridPt N g)
      (netA idx 0) (netA idx 1) (netA idx 2)
      (by linarith [hnetA_ge idx 0])
      (by linarith [hnetA_ge idx 1])
      (by linarith [hnetA_ge idx 2])
      T' hT'sub hT'in
  have hY_sum_le : ∀ idx : Idx,
      ∑ g : G, Y idx g ≤ (Fintype.card G : ℝ) * (4 / K) := by
    intro idx
    have hden : 0 < K * netVol idx * (T.card : ℝ) := by
      have := hnetVol_pos idx
      positivity
    have hXsum : ∑ g : G, X idx g ≤ (Fintype.card G : ℝ) * (4 * netVol idx * (T.card : ℝ)) := by
      have hswap : ∑ g : G, X idx g =
          ∑ p ∈ T, ((Finset.univ.filter fun g : G =>
            tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx).card : ℝ) := by
        dsimp [X]
        trans ∑ g : G, ∑ p ∈ T,
            if tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx then (1 : ℝ) else 0
        · refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.card_filter, Nat.cast_sum]
          simp
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter, Nat.cast_sum]
          simp
      rw [hswap]
      have hterm : ∀ p ∈ T,
          ((Finset.univ.filter fun g : G =>
              tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx).card : ℝ) ≤
            (Fintype.card G : ℝ) * (4 * netVol idx) := by
        intro p _
        have hfilt : (Finset.univ.filter fun g : G =>
              tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx) ⊆
            (Finset.univ.filter fun g : G => gridPt N g + p.2 ∈ netPrism idx) := by
          intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          have hmem : p.2 + gridPt N g ∈ tube δ (p.1, p.2 + gridPt N g) := by
            refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
            simp [hδpos.le]
          simpa [add_comm] using hg hmem
        have hcard_le :
            ((Finset.univ.filter fun g : G =>
                tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx).card : ℝ) ≤
            ((Finset.univ.filter fun g : G =>
                gridPt N g + p.2 ∈ netPrism idx).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hfilt)
        have hgrid := grid_count_in_prism hN_pos hδpos hNδ (netU idx)
          (netX idx) p.2 (netA idx 0) (netA idx 1) (netA idx 2)
          (hnetA_ge idx 0) (hnetA_ge idx 1) (hnetA_ge idx 2)
        rw [hG_card]
        have hmul := (div_le_iff₀ (pow_pos hNpos_real 3)).mp hgrid
        calc ((Finset.univ.filter fun g : G =>
                tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx).card : ℝ)
            ≤ ((Finset.univ.filter fun g : G =>
                gridPt N g + p.2 ∈ netPrism idx).card : ℝ) := hcard_le
          _ ≤ 4 * netVol idx * (N : ℝ) ^ 3 := hmul
          _ = (N : ℝ) ^ 3 * (4 * netVol idx) := by ring
      calc ∑ p ∈ T, ((Finset.univ.filter fun g : G =>
              tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx).card : ℝ)
          ≤ ∑ _p ∈ T, ((Fintype.card G : ℝ) * (4 * netVol idx)) := Finset.sum_le_sum hterm
        _ = (T.card : ℝ) * ((Fintype.card G : ℝ) * (4 * netVol idx)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Fintype.card G : ℝ) * (4 * netVol idx * (T.card : ℝ)) := by ring
    dsimp [Y]
    rw [← Finset.sum_div, div_le_iff₀ hden]
    calc ∑ g : G, X idx g
        ≤ (Fintype.card G : ℝ) * (4 * netVol idx * (T.card : ℝ)) := hXsum
      _ = (Fintype.card G : ℝ) * (4 / K) * (K * netVol idx * (T.card : ℝ)) := by
            field_simp [hKpos.ne']
  let thresh : ℝ := 20 + 15 * Real.log (2001 / δ)
  let collPairs : Finset (Fin M × Fin M) :=
    Finset.univ.filter fun jj : Fin M × Fin M => jj.1 ≠ jj.2
  let collCount : Ωp → ℕ := fun v =>
    collPairs.sum fun jj =>
      (T ×ˢ T).sum fun pp =>
        if pp.1.2 + gridPt N (v jj.1) = pp.2.2 + gridPt N (v jj.2) then 1 else 0
  let Phi : Ωp → ℝ := fun v =>
    (collCount v : ℝ) + ∑ idx : Idx, Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh)
  have hcoll_sum : ∑ v : Ωp, (collCount v : ℝ) ≤ (Fintype.card Ωp : ℝ) * (1 / 4) := by
    have hswap1 : ∑ v : Ωp, (collCount v : ℝ) =
        ∑ jj ∈ collPairs, ∑ pp ∈ T ×ˢ T,
          ((Finset.univ.filter fun v : Ωp =>
              pp.1.2 + gridPt N (v jj.1) = pp.2.2 + gridPt N (v jj.2)).card : ℝ) := by
      dsimp [collCount]
      simp_rw [Nat.cast_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun jj _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pp _ => ?_
      rw [Finset.card_filter, Nat.cast_sum]
    have hterm : ∀ jj ∈ collPairs, ∀ pp ∈ T ×ˢ T,
        ((Finset.univ.filter fun v : Ωp =>
            pp.1.2 + gridPt N (v jj.1) = pp.2.2 + gridPt N (v jj.2)).card : ℝ) ≤
          (Fintype.card Ωp : ℝ) / (N : ℝ) ^ 3 := by
      intro jj hjj pp _
      have hjne : jj.1 ≠ jj.2 := (Finset.mem_filter.mp hjj).2
      have hmul := card_collision_pair_mul_le hN_pos hjne pp.1 pp.2
      rw [hG_card] at hmul
      exact (le_div_iff₀ (pow_pos hNpos_real 3)).mpr hmul
    have hle1 : ∑ jj ∈ collPairs, ∑ pp ∈ T ×ˢ T,
          ((Finset.univ.filter fun v : Ωp =>
              pp.1.2 + gridPt N (v jj.1) = pp.2.2 + gridPt N (v jj.2)).card : ℝ) ≤
        (collPairs.card : ℝ) * ((T ×ˢ T).card : ℝ) * ((Fintype.card Ωp : ℝ) / (N : ℝ) ^ 3) := by
      calc ∑ jj ∈ collPairs, ∑ pp ∈ T ×ˢ T,
              ((Finset.univ.filter fun v : Ωp =>
                  pp.1.2 + gridPt N (v jj.1) = pp.2.2 + gridPt N (v jj.2)).card : ℝ)
          ≤ ∑ jj ∈ collPairs, ∑ _pp ∈ T ×ˢ T, ((Fintype.card Ωp : ℝ) / (N : ℝ) ^ 3) :=
              Finset.sum_le_sum fun jj hjj => Finset.sum_le_sum fun pp hpp => hterm jj hjj pp hpp
        _ = (collPairs.card : ℝ) * ((T ×ˢ T).card : ℝ) * ((Fintype.card Ωp : ℝ) / (N : ℝ) ^ 3) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hcp_le : (collPairs.card : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hsub : collPairs.card ≤ (Finset.univ : Finset (Fin M × Fin M)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      have hcast : (collPairs.card : ℝ) ≤ ((Finset.univ : Finset (Fin M × Fin M)).card : ℝ) :=
        Nat.cast_le.mpr hsub
      simpa [Fintype.card_prod, Fintype.card_fin, sq] using hcast
    have hTT_eq : ((T ×ˢ T).card : ℝ) = (T.card : ℝ) ^ 2 := by
      rw [Finset.card_product]
      push_cast
      ring
    calc ∑ v : Ωp, (collCount v : ℝ)
        ≤ (collPairs.card : ℝ) * ((T ×ˢ T).card : ℝ) * ((Fintype.card Ωp : ℝ) / (N : ℝ) ^ 3) := by
            rw [hswap1]; exact hle1
      _ ≤ (M : ℝ) ^ 2 * (T.card : ℝ) ^ 2 * ((Fintype.card Ωp : ℝ) / (N : ℝ) ^ 3) := by
            rw [hTT_eq]
            gcongr
      _ = (Fintype.card Ωp : ℝ) * (((M : ℝ) ^ 2 * (T.card : ℝ) ^ 2) / (N : ℝ) ^ 3) := by ring
      _ ≤ (Fintype.card Ωp : ℝ) * (1 / 4) :=
            mul_le_mul_of_nonneg_left hN_coll hΩp_pos.le
  have hmgf_sum : ∑ v : Ωp, ∑ idx : Idx, Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh) ≤
      (Fintype.card Ωp : ℝ) * (1 / 5) := by
    rw [Finset.sum_comm]
    have hidx_term : ∀ idx : Idx,
        ∑ v : Ωp, Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh) ≤
          (Fintype.card Ωp : ℝ) * Real.exp (16 - thresh) := by
      intro idx
      have hfactor : ∑ v : Ωp, Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh) =
          Real.exp (-thresh) * ∏ _j : Fin M, ∑ g : G, Real.exp (Y idx g) := by
        have hstep : ∀ v : Ωp,
            Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh) =
              Real.exp (-thresh) * ∏ j : Fin M, Real.exp (Y idx (v j)) := by
          intro v
          rw [sub_eq_add_neg, Real.exp_add, mul_comm, Real.exp_sum]
        simp_rw [hstep, ← Finset.mul_sum]
        congr 1
        exact (Fintype.prod_sum (fun (_ : Fin M) (g : G) => Real.exp (Y idx g))).symm
      rw [hfactor]
      have hsingle : ∑ g : G, Real.exp (Y idx g) ≤ (Fintype.card G : ℝ) * Real.exp (8 / K) := by
        calc ∑ g : G, Real.exp (Y idx g)
            ≤ ∑ g : G, (1 + 2 * Y idx g) :=
                Finset.sum_le_sum fun g _ => exp_le_one_add_two_mul (hY_nonneg idx g) (hY_le_one idx g)
          _ = (Fintype.card G : ℝ) + 2 * ∑ g : G, Y idx g := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                  mul_one, ← Finset.mul_sum]
          _ ≤ (Fintype.card G : ℝ) + 2 * ((Fintype.card G : ℝ) * (4 / K)) := by
                linarith [hY_sum_le idx]
          _ = (Fintype.card G : ℝ) * (8 / K + 1) := by ring
          _ ≤ (Fintype.card G : ℝ) * Real.exp (8 / K) :=
                mul_le_mul_of_nonneg_left (Real.add_one_le_exp (8 / K)) hG_pos.le
      have hprod_le : ∏ _j : Fin M, ∑ g : G, Real.exp (Y idx g) ≤
          (Fintype.card Ωp : ℝ) * Real.exp 16 := by
        have hsum_nn : 0 ≤ ∑ g : G, Real.exp (Y idx g) :=
          Finset.sum_nonneg fun g _ => (Real.exp_pos _).le
        calc ∏ _j : Fin M, ∑ g : G, Real.exp (Y idx g)
            = (∑ g : G, Real.exp (Y idx g)) ^ M := by simp
          _ ≤ ((Fintype.card G : ℝ) * Real.exp (8 / K)) ^ M :=
                pow_le_pow_left₀ hsum_nn hsingle M
          _ = (Fintype.card G : ℝ) ^ M * (Real.exp (8 / K)) ^ M := mul_pow _ _ _
          _ = (Fintype.card Ωp : ℝ) * Real.exp ((M : ℝ) * (8 / K)) := by
                rw [hΩp_card, ← Real.exp_nat_mul]
          _ ≤ (Fintype.card Ωp : ℝ) * Real.exp 16 := by
                apply mul_le_mul_of_nonneg_left _ hΩp_pos.le
                apply Real.exp_le_exp.mpr
                have : (M : ℝ) * (8 / K) ≤ (2 * K) * (8 / K) :=
                  mul_le_mul_of_nonneg_right hM_le_2K (by positivity)
                have h2K : (2 * K) * (8 / K) = 16 := by field_simp [hKpos.ne']; ring
                linarith
      calc Real.exp (-thresh) * ∏ _j : Fin M, ∑ g : G, Real.exp (Y idx g)
          ≤ Real.exp (-thresh) * ((Fintype.card Ωp : ℝ) * Real.exp 16) :=
              mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
        _ = (Fintype.card Ωp : ℝ) * (Real.exp 16 * Real.exp (-thresh)) := by ring
        _ = (Fintype.card Ωp : ℝ) * Real.exp (16 - thresh) := by
              rw [← Real.exp_add, sub_eq_add_neg]
    have hexp_thresh : Real.exp (16 - thresh) = Real.exp (-4) * ((2001 / δ) ^ 15)⁻¹ := by
      have hpos : 0 < 2001 / δ := by positivity
      have h1 : 16 - thresh = -4 + -(15 * Real.log (2001 / δ)) := by dsimp [thresh]; ring
      rw [h1, Real.exp_add]
      congr 1
      rw [Real.exp_neg]
      congr 1
      have hnat : (15 : ℝ) * Real.log (2001 / δ) = ((15 : ℕ) : ℝ) * Real.log (2001 / δ) := by
        norm_num
      rw [hnat, Real.exp_nat_mul, Real.exp_log hpos]
    have hexp_mul_card : (Fintype.card Idx : ℝ) * Real.exp (16 - thresh) ≤ 1 / 5 := by
      rw [hexp_thresh]
      have hpos : 0 < 2001 / δ := by positivity
      have hcancel : (Fintype.card Idx : ℝ) * ((2001 / δ) ^ 15)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (pow_pos hpos 15)]
        exact hIdx_card
      calc (Fintype.card Idx : ℝ) * (Real.exp (-4) * ((2001 / δ) ^ 15)⁻¹)
          = Real.exp (-4) * ((Fintype.card Idx : ℝ) * ((2001 / δ) ^ 15)⁻¹) := by ring
        _ ≤ Real.exp (-4) * 1 := mul_le_mul_of_nonneg_left hcancel (Real.exp_pos _).le
        _ = Real.exp (-4) := mul_one _
        _ ≤ 1 / 5 := exp_neg_four_le_inv_five
    calc ∑ idx : Idx, ∑ v : Ωp, Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh)
        ≤ ∑ _idx : Idx, ((Fintype.card Ωp : ℝ) * Real.exp (16 - thresh)) :=
            Finset.sum_le_sum fun idx _ => hidx_term idx
      _ = (Fintype.card Ωp : ℝ) * ((Fintype.card Idx : ℝ) * Real.exp (16 - thresh)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (Fintype.card Ωp : ℝ) * (1 / 5) :=
            mul_le_mul_of_nonneg_left hexp_mul_card hΩp_pos.le
  have hPhi_sum : ∑ v : Ωp, Phi v < ∑ _v : Ωp, (1 : ℝ) := by
    have hsum_eq : ∑ v : Ωp, Phi v =
        (∑ v : Ωp, (collCount v : ℝ)) +
        (∑ v : Ωp, ∑ idx : Idx, Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh)) :=
      Finset.sum_add_distrib
    have hrhs : ∑ _v : Ωp, (1 : ℝ) = (Fintype.card Ωp : ℝ) := by simp
    rw [hsum_eq, hrhs]
    linarith
  obtain ⟨v, _, hv_lt⟩ := Finset.exists_lt_of_sum_lt hPhi_sum
  have hv_coll : collCount v = 0 := by
    have hsum_nn : 0 ≤ ∑ idx : Idx, Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh) :=
      Finset.sum_nonneg fun idx _ => (Real.exp_pos _).le
    have hlt1 : (collCount v : ℝ) < 1 := by dsimp [Phi] at hv_lt; linarith
    have hnat : collCount v < 1 := by exact_mod_cast hlt1
    omega
  refine ⟨v, ?_, ?_⟩
  · intro j₁ j₂ hjne p₁ hp₁ p₂ hp₂ heq
    have hmem_cp : (j₁, j₂) ∈ collPairs := by simp [collPairs, hjne]
    have hmem_TT : (p₁, p₂) ∈ T ×ˢ T := Finset.mem_product.mpr ⟨hp₁, hp₂⟩
    have hpos1 : 1 ≤
        (T ×ˢ T).sum fun pp =>
          if pp.1.2 + gridPt N (v j₁) = pp.2.2 + gridPt N (v j₂) then 1 else 0 := by
      have hsingle := Finset.single_le_sum
        (f := fun pp : (Direction 3 × Space 3) × (Direction 3 × Space 3) =>
          if pp.1.2 + gridPt N (v j₁) = pp.2.2 + gridPt N (v j₂) then 1 else 0)
        (fun _ _ => Nat.zero_le _) hmem_TT
      simpa [heq] using hsingle
    have hpos2 : 1 ≤ collCount v := by
      have hsingle := Finset.single_le_sum
        (f := fun jj : Fin M × Fin M =>
          (T ×ˢ T).sum fun pp =>
            if pp.1.2 + gridPt N (v jj.1) = pp.2.2 + gridPt N (v jj.2) then 1 else 0)
        (fun _ _ => Nat.zero_le _) hmem_cp
      exact hpos1.trans hsingle
    omega
  · intro idx
    have hterm_le : Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh) ≤
        ∑ idx' : Idx, Real.exp ((∑ j : Fin M, Y idx' (v j)) - thresh) :=
      Finset.single_le_sum
        (f := fun idx' : Idx => Real.exp ((∑ j : Fin M, Y idx' (v j)) - thresh))
        (fun idx' _ => (Real.exp_pos _).le) (Finset.mem_univ idx)
    have hlt1 : Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh) < 1 := by
      have hc_nn : (0 : ℝ) ≤ (collCount v : ℝ) := Nat.cast_nonneg _
      dsimp [Phi] at hv_lt
      linarith
    have hneg : (∑ j : Fin M, Y idx (v j)) - thresh < 0 := Real.exp_lt_one_iff.mp hlt1
    have hYle : ∑ j : Fin M, Y idx (v j) ≤ thresh := by linarith
    have hden : 0 < K * netVol idx * (T.card : ℝ) := by
      have := hnetVol_pos idx; positivity
    have hsum_eq : ∑ j : Fin M, Y idx (v j) =
        (∑ j : Fin M, X idx (v j)) / (K * netVol idx * (T.card : ℝ)) := by
      dsimp [Y]
      rw [Finset.sum_div]
    rw [hsum_eq, div_le_iff₀ hden] at hYle
    exact hYle

private abbrev NetIdx (LU Lx La : ℕ) :=
  (Fin 3 → Fin 3 → Fin LU) × (Fin 3 → Fin Lx) × (Fin 3 → Fin La)

private noncomputable def matBox (LU : ℕ) (hLU : 0 < LU) (U : Space 3 ≃ₗᵢ[ℝ] Space 3) :
    Fin 3 → Fin 3 → Fin LU :=
  fun i j => qIdx (-1) 1 LU hLU (U (EuclideanSpace.single j (1 : ℝ)) i)

private noncomputable def netUOf (LU : ℕ) (hLU : 0 < LU)
    (b : Fin 3 → Fin 3 → Fin LU) : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  open Classical in
  if h : ∃ U : Space 3 ≃ₗᵢ[ℝ] Space 3, matBox LU hLU U = b
  then Classical.choose h else LinearIsometryEquiv.refl ℝ (Space 3)

private noncomputable def netXOf (δ : ℝ) (LU Lx : ℕ) (hLU : 0 < LU)
    (b : Fin 3 → Fin 3 → Fin LU) (qx : Fin 3 → Fin Lx) : Space 3 :=
  (WithLp.toLp 2 fun i : Fin 3 => -7 + 14 * ((qx i : ℕ) : ℝ) / (Lx : ℝ)) -
    (δ / 2) • (netUOf LU hLU b (WithLp.toLp 2 fun _ : Fin 3 => (1 : ℝ)))

private noncomputable def netAOf (δ : ℝ) (La : ℕ) (qa : Fin 3 → Fin La) (i : Fin 3) : ℝ :=
  (((qa i : ℕ) : ℝ) + 2) * δ

private lemma exists_covering_net_prism
    {δ : ℝ} (hδpos : 0 < δ) (hδ1 : δ ≤ 1)
    {LU Lx La : ℕ} (hLU_pos : 0 < LU) (hLx_pos : 0 < Lx)
    (hLU_ge : 2000 / δ ≤ (LU : ℝ)) (hLx_ge : 140 / δ ≤ (Lx : ℝ)) (hLa_ge : 9 / δ ≤ (La : ℝ))
    (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (_ha₂ : 0 < a₂)
    (T' : Finset (Direction 3 × Space 3)) (hT'ne : T'.Nonempty)
    (hT'bd : ∀ p ∈ T', ‖p.2‖ ≤ 2)
    (hT'in : ∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) :
    ∃ idx : NetIdx LU Lx La,
      (∀ p ∈ T', tube δ p ⊆
        prism (netUOf LU hLU_pos idx.1) (netXOf δ LU Lx hLU_pos idx.1 idx.2.1)
          (netAOf δ La idx.2.2 0) (netAOf δ La idx.2.2 1) (netAOf δ La idx.2.2 2)) ∧
      netAOf δ La idx.2.2 0 * netAOf δ La idx.2.2 1 * netAOf δ La idx.2.2 2 ≤
        8 * (a₀ * a₁ * a₂) := by
  classical
  obtain ⟨p₀, hp₀T'⟩ := hT'ne
  have htube_ball : ∀ p ∈ T', ∀ x ∈ tube δ p, ‖x‖ ≤ 4 := by
    intro p hp x ⟨t, ht, hdist⟩
    have hp2 : ‖p.2‖ ≤ 2 := hT'bd p hp
    have hp1 : ‖(p.1 : Space 3)‖ = 1 := by
      have h := p.1.2
      simp only [Metric.mem_sphere, dist_zero_right] at h
      exact h
    have htri : ‖x‖ ≤ ‖x - (p.2 + t • (p.1 : Space 3))‖ + ‖p.2 + t • (p.1 : Space 3)‖ := by
      have := norm_add_le (x - (p.2 + t • (p.1 : Space 3))) (p.2 + t • (p.1 : Space 3))
      simp at this
      exact this
    have htri2 : ‖p.2 + t • (p.1 : Space 3)‖ ≤ ‖p.2‖ + ‖t • (p.1 : Space 3)‖ := norm_add_le _ _
    have hsmul : ‖t • (p.1 : Space 3)‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht.1, hp1, mul_one]
    rw [dist_eq_norm] at hdist
    linarith [ht.2, hδ1]
  let aVec : Fin 3 → ℝ := ![a₀, a₁, a₂]
  let l : Fin 3 → ℝ := fun i => max (U.symm x₀ i) (-4)
  let u : Fin 3 → ℝ := fun i => min (U.symm x₀ i + aVec i) 4
  let a' : Fin 3 → ℝ := fun i => u i - l i
  let x'₀ : Space 3 := U (WithLp.toLp 2 l)
  have hcoord_in_lu : ∀ p ∈ T', ∀ x ∈ tube δ p, ∀ i : Fin 3,
      l i ≤ U.symm x i ∧ U.symm x i ≤ u i := by
    intro p hp x hx i
    have hball : |U.symm x i| ≤ 4 := by
      calc |U.symm x i|
          ≤ ‖U.symm x‖ := abs_coord_le_norm _ i
        _ = ‖x‖ := U.symm.norm_map x
        _ ≤ 4 := htube_ball p hp x hx
    have hpr := (mem_prism_iff U x₀ a₀ a₁ a₂ x).mp (hT'in p hp hx)
    have hsub_eq : U.symm (x - x₀) i = U.symm x i - U.symm x₀ i := by
      rw [map_sub, PiLp.sub_apply]
    have hIcc : U.symm x i - U.symm x₀ i ∈ Icc 0 (aVec i) := by
      fin_cases i
      · simpa [aVec, hsub_eq] using hpr.1
      · simpa [aVec, hsub_eq] using hpr.2.1
      · simpa [aVec, hsub_eq] using hpr.2.2
    have hb := abs_le.mp hball
    constructor
    · exact max_le (by linarith [hIcc.1]) hb.1
    · exact le_min (by linarith [hIcc.2]) hb.2
  have ha'_ge : ∀ i : Fin 3, 2 * δ ≤ a' i := by
    intro i
    let ei : Space 3 := EuclideanSpace.single i (1 : ℝ)
    have hei_norm : ‖ei‖ = 1 := by simp [ei]
    let xplus : Space 3 := p₀.2 + δ • U ei
    let xminus : Space 3 := p₀.2 - δ • U ei
    have hxplus : xplus ∈ tube δ p₀ := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [xplus, dist_eq_norm, norm_smul, Real.norm_of_nonneg hδpos.le, hei_norm]
    have hxminus : xminus ∈ tube δ p₀ := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have : xminus - (p₀.2 + (0 : ℝ) • (p₀.1 : Space 3)) = -(δ • U ei) := by
        dsimp [xminus]; simp
      rw [dist_eq_norm, this, norm_neg, norm_smul, Real.norm_of_nonneg hδpos.le,
        U.norm_map, hei_norm, mul_one]
    have h1 := (hcoord_in_lu p₀ hp₀T' xminus hxminus i).1
    have h2 := (hcoord_in_lu p₀ hp₀T' xplus hxplus i).2
    have hdiff : U.symm xplus i - U.symm xminus i = 2 * δ := by
      have : U.symm xplus - U.symm xminus = (2 * δ) • ei := by
        rw [← map_sub]
        have hsub : xplus - xminus = (2 * δ) • U ei := by
          dsimp [xplus, xminus]
          rw [two_mul, add_smul]
          abel
        rw [hsub, map_smul, U.symm_apply_apply]
      have hval := congrArg (fun w : Space 3 => w i) this
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ei,
        PiLp.single_apply, ↓reduceIte, mul_one] at hval
      exact hval
    dsimp [a']
    linarith
  have ha'_le_a : ∀ i : Fin 3, a' i ≤ aVec i := by
    intro i
    dsimp [a', u, l]
    have h1 : min (U.symm x₀ i + aVec i) 4 ≤ U.symm x₀ i + aVec i := min_le_left _ _
    have h2 : U.symm x₀ i ≤ max (U.symm x₀ i) (-4) := le_max_left _ _
    linarith
  have ha'_le_8 : ∀ i : Fin 3, a' i ≤ 8 := by
    intro i
    dsimp [a', u, l]
    have h1 : min (U.symm x₀ i + aVec i) 4 ≤ 4 := min_le_right _ _
    have h2 : (-4 : ℝ) ≤ max (U.symm x₀ i) (-4) := le_max_right _ _
    linarith
  have hx'₀_norm : ‖x'₀‖ ≤ 7 := by
    have hl_abs : ∀ i : Fin 3, (l i) ^ 2 ≤ 16 := by
      intro i
      have hlow : -4 ≤ l i := le_max_right _ _
      have hhigh : l i ≤ 4 := by
        have := ha'_ge i
        have hu : u i ≤ 4 := min_le_right _ _
        dsimp [a'] at this
        linarith
      nlinarith
    have hsq : ‖x'₀‖ ^ 2 ≤ 7 ^ 2 := by
      dsimp [x'₀]
      rw [U.norm_map, norm_sq_space3]
      linarith [hl_abs 0, hl_abs 1, hl_abs 2]
    nlinarith [norm_nonneg x'₀]
  let b : Fin 3 → Fin 3 → Fin LU := matBox LU hLU_pos U
  let qx : Fin 3 → Fin Lx := fun i => qIdx (-7) 7 Lx hLx_pos (x'₀ i)
  let qa : Fin 3 → Fin La := fun i =>
    ⟨Nat.floor (a' i / δ), by
      have h1 : (Nat.floor (a' i / δ) : ℝ) ≤ a' i / δ :=
        Nat.floor_le (div_nonneg (by linarith [ha'_ge i]) hδpos.le)
      have h2 : a' i / δ ≤ 8 / δ := div_le_div_of_nonneg_right (ha'_le_8 i) hδpos.le
      have h3 : 8 / δ < 9 / δ := div_lt_div_of_pos_right (by norm_num) hδpos
      exact_mod_cast (lt_of_le_of_lt (h1.trans h2) (lt_of_lt_of_le h3 hLa_ge))⟩
  let idx : NetIdx LU Lx La := (b, qx, qa)
  have hU_match : matBox LU hLU_pos (netUOf LU hLU_pos b) = b := by
    have hex : ∃ U' : Space 3 ≃ₗᵢ[ℝ] Space 3, matBox LU hLU_pos U' = b := ⟨U, rfl⟩
    dsimp [netUOf]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hU_diff : ∀ w : Space 3, ‖(netUOf LU hLU_pos b).symm w - U.symm w‖ ≤ (δ / 100) * ‖w‖ := by
    intro w
    have hmat : ∀ i j : Fin 3,
        |(netUOf LU hLU_pos b) (EuclideanSpace.single j (1 : ℝ)) i -
          U (EuclideanSpace.single j (1 : ℝ)) i| ≤ 2 / (LU : ℝ) := by
      intro i j
      have hqeq : qIdx (-1) 1 LU hLU_pos ((netUOf LU hLU_pos b) (EuclideanSpace.single j 1) i) =
          qIdx (-1) 1 LU hLU_pos (U (EuclideanSpace.single j 1) i) :=
        congrFun (congrFun hU_match i) j
      have hbd : ∀ (W : Space 3 ≃ₗᵢ[ℝ] Space 3),
          -1 ≤ W (EuclideanSpace.single j 1) i ∧ W (EuclideanSpace.single j 1) i ≤ 1 := by
        intro W
        have h1 : |W (EuclideanSpace.single j 1) i| ≤ 1 := by
          calc |W (EuclideanSpace.single j 1) i|
              ≤ ‖W (EuclideanSpace.single j 1)‖ := abs_coord_le_norm _ i
            _ = ‖EuclideanSpace.single j (1 : ℝ)‖ := W.norm_map _
            _ = 1 := by simp
        exact abs_le.mp h1
      have := qIdx_dist_le (by norm_num : (-1 : ℝ) < 1) hLU_pos
        (hbd (netUOf LU hLU_pos b)).1 (hbd (netUOf LU hLU_pos b)).2 (hbd U).1 (hbd U).2 hqeq
      simpa [show (1 : ℝ) - (-1) = 2 by norm_num] using this
    have hbase := linearIsometryEquiv_symm_diff_le (netUOf LU hLU_pos b) U (by positivity) hmat w
    have h6 : 6 * (2 / (LU : ℝ)) ≤ δ / 100 := by
      have hLUpos : (0 : ℝ) < (LU : ℝ) := Nat.cast_pos.mpr hLU_pos
      have h1 : 2000 ≤ (LU : ℝ) * δ := (div_le_iff₀ hδpos).mp hLU_ge
      rw [show 6 * (2 / (LU : ℝ)) = 12 / (LU : ℝ) by ring, div_le_div_iff₀ hLUpos (by norm_num)]
      linarith
    exact hbase.trans (mul_le_mul_of_nonneg_right h6 (norm_nonneg w))
  let xtilde : Space 3 :=
    WithLp.toLp 2 fun i : Fin 3 => -7 + 14 * ((qx i : ℕ) : ℝ) / (Lx : ℝ)
  have hx_diff : ‖x'₀ - xtilde‖ ≤ δ / 4 := by
    have hLxpos : (0 : ℝ) < (Lx : ℝ) := Nat.cast_pos.mpr hLx_pos
    have hstep : 14 / (Lx : ℝ) ≤ δ / 10 := by
      have h1 : 140 ≤ (Lx : ℝ) * δ := (div_le_iff₀ hδpos).mp hLx_ge
      rw [div_le_div_iff₀ hLxpos (by norm_num)]
      linarith
    have hcoord : ∀ i : Fin 3, (x'₀ i - xtilde i) ^ 2 ≤ (δ / 10) ^ 2 := by
      intro i
      have hxi : -7 ≤ x'₀ i ∧ x'₀ i ≤ 7 := abs_le.mp ((abs_coord_le_norm x'₀ i).trans hx'₀_norm)
      have hb := qIdx_bounds (by norm_num : (-7 : ℝ) < 7) hLx_pos hxi.1 hxi.2
      have hxt : xtilde i = -7 + 14 * ((qx i : ℕ) : ℝ) / (Lx : ℝ) := rfl
      have h1 : 0 ≤ x'₀ i - xtilde i := by
        rw [hxt]
        have := hb.1
        norm_num at this
        linarith
      have h2 : x'₀ i - xtilde i ≤ 14 / (Lx : ℝ) := by
        rw [hxt]
        have := hb.2
        have htop : (-7 : ℝ) + (7 - -7) * (((qx i : ℕ) : ℝ) + 1) / (Lx : ℝ) =
            (-7 + 14 * ((qx i : ℕ) : ℝ) / (Lx : ℝ)) + 14 / (Lx : ℝ) := by
          field_simp [hLxpos.ne']
          ring
        linarith
      have h3 : x'₀ i - xtilde i ≤ δ / 10 := h2.trans hstep
      nlinarith
    have hsq : ‖x'₀ - xtilde‖ ^ 2 ≤ (δ / 4) ^ 2 := by
      rw [norm_sq_space3]
      simp only [PiLp.sub_apply]
      nlinarith [hcoord 0, hcoord 1, hcoord 2, sq_nonneg δ]
    nlinarith [norm_nonneg (x'₀ - xtilde)]
  refine ⟨idx, ?_, ?_⟩
  · intro p hp x hx
    rw [mem_prism_iff]
    have hzx : ∀ i : Fin 3, 0 ≤ U.symm (x - x'₀) i ∧ U.symm (x - x'₀) i ≤ a' i := by
      intro i
      have hlu := hcoord_in_lu p hp x hx i
      have hval : U.symm (x - x'₀) i = U.symm x i - l i := by
        dsimp [x'₀]
        rw [map_sub, U.symm_apply_apply, PiLp.sub_apply, WithLp.ofLp_toLp]
      rw [hval]
      dsimp [a']
      exact ⟨by linarith [hlu.1], by linarith [hlu.2]⟩
    have hnorm_zx : ‖x - x'₀‖ ≤ 14 := by
      have hsq : ‖U.symm (x - x'₀)‖ ^ 2 ≤ 14 ^ 2 := by
        rw [norm_sq_space3]
        have h0 : (U.symm (x - x'₀) 0) ^ 2 ≤ 64 := by
          have := hzx 0; have := ha'_le_8 0; nlinarith
        have h1 : (U.symm (x - x'₀) 1) ^ 2 ≤ 64 := by
          have := hzx 1; have := ha'_le_8 1; nlinarith
        have h2 : (U.symm (x - x'₀) 2) ^ 2 ≤ 64 := by
          have := hzx 2; have := ha'_le_8 2; nlinarith
        linarith
      have hnorm_eq : ‖x - x'₀‖ = ‖U.symm (x - x'₀)‖ := (U.symm.norm_map _).symm
      rw [hnorm_eq]
      nlinarith [norm_nonneg (U.symm (x - x'₀))]
    have herr : ‖(netUOf LU hLU_pos b).symm (x - xtilde) - U.symm (x - x'₀)‖ ≤ δ / 2 := by
      have hsplit : (netUOf LU hLU_pos b).symm (x - xtilde) - U.symm (x - x'₀) =
          ((netUOf LU hLU_pos b).symm (x - x'₀) - U.symm (x - x'₀)) +
            (netUOf LU hLU_pos b).symm (x'₀ - xtilde) := by
        have : x - xtilde = (x - x'₀) + (x'₀ - xtilde) := by abel
        rw [this, map_add]
        abel
      rw [hsplit]
      calc ‖((netUOf LU hLU_pos b).symm (x - x'₀) - U.symm (x - x'₀)) +
              (netUOf LU hLU_pos b).symm (x'₀ - xtilde)‖
          ≤ ‖(netUOf LU hLU_pos b).symm (x - x'₀) - U.symm (x - x'₀)‖ +
              ‖(netUOf LU hLU_pos b).symm (x'₀ - xtilde)‖ := norm_add_le _ _
        _ ≤ (δ / 100) * ‖x - x'₀‖ + ‖x'₀ - xtilde‖ := by
              rw [(netUOf LU hLU_pos b).symm.norm_map]
              linarith [hU_diff (x - x'₀)]
        _ ≤ (δ / 100) * 14 + δ / 4 := by
              linarith [mul_le_mul_of_nonneg_left hnorm_zx (show (0 : ℝ) ≤ δ / 100 by positivity)]
        _ ≤ δ / 2 := by linarith
    have hcoord_ok : ∀ i : Fin 3,
        (netUOf LU hLU_pos b).symm (x - netXOf δ LU Lx hLU_pos b qx) i ∈ Icc 0 (netAOf δ La qa i) := by
      intro i
      let ones : Space 3 := WithLp.toLp 2 fun _ : Fin 3 => (1 : ℝ)
      have hshift : (netUOf LU hLU_pos b).symm (x - netXOf δ LU Lx hLU_pos b qx) =
          (netUOf LU hLU_pos b).symm (x - xtilde) + (δ / 2) • ones := by
        have : x - netXOf δ LU Lx hLU_pos b qx =
            (x - xtilde) + (δ / 2) • (netUOf LU hLU_pos b ones) := by
          dsimp [netXOf, xtilde, ones]; abel
        rw [this, map_add, map_smul, (netUOf LU hLU_pos b).symm_apply_apply]
      rw [hshift]
      have hval : ((netUOf LU hLU_pos b).symm (x - xtilde) + (δ / 2) • ones) i =
          (netUOf LU hLU_pos b).symm (x - xtilde) i + δ / 2 := by simp [ones]
      rw [hval]
      have hd : |(netUOf LU hLU_pos b).symm (x - xtilde) i - U.symm (x - x'₀) i| ≤ δ / 2 := by
        have h1 : |(netUOf LU hLU_pos b).symm (x - xtilde) i - U.symm (x - x'₀) i| ≤
            ‖(netUOf LU hLU_pos b).symm (x - xtilde) - U.symm (x - x'₀)‖ := by
          simpa [PiLp.sub_apply] using
            abs_coord_le_norm ((netUOf LU hLU_pos b).symm (x - xtilde) - U.symm (x - x'₀)) i
        exact h1.trans herr
      have hdb := abs_le.mp hd
      have ha_up : a' i + δ ≤ netAOf δ La qa i := by
        dsimp [netAOf, qa]
        have hlt : a' i / δ < (Nat.floor (a' i / δ) : ℝ) + 1 := Nat.lt_floor_add_one _
        have hmul := (div_lt_iff₀ hδpos).mp hlt
        linarith
      constructor
      · linarith [(hzx i).1, hdb.1]
      · linarith [(hzx i).2, hdb.2, ha_up]
    exact ⟨hcoord_ok 0, hcoord_ok 1, hcoord_ok 2⟩
  · have ha_2 : ∀ i : Fin 3, netAOf δ La qa i ≤ 2 * aVec i := by
      intro i
      dsimp [netAOf, qa]
      have hfl : (Nat.floor (a' i / δ) : ℝ) ≤ a' i / δ :=
        Nat.floor_le (div_nonneg (by linarith [ha'_ge i]) hδpos.le)
      have hmul : (Nat.floor (a' i / δ) : ℝ) * δ ≤ a' i := (le_div_iff₀ hδpos).mp hfl
      have hle1 : (((Nat.floor (a' i / δ) : ℝ) + 2) * δ) ≤ 2 * a' i := by
        linarith [ha'_ge i]
      linarith [ha'_le_a i]
    have h0 := ha_2 0
    have h1 := ha_2 1
    have h2 := ha_2 2
    simp only [aVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
    have hnn0 : 0 ≤ netAOf δ La qa 0 := by dsimp [netAOf]; positivity
    have hnn1 : 0 ≤ netAOf δ La qa 1 := by dsimp [netAOf]; positivity
    have hnn2 : 0 ≤ netAOf δ La qa 2 := by dsimp [netAOf]; positivity
    dsimp [idx]
    calc netAOf δ La qa 0 * netAOf δ La qa 1 * netAOf δ La qa 2
        ≤ (2 * a₀) * (2 * a₁) * (2 * a₂) :=
          mul_le_mul (mul_le_mul h0 h1 hnn1 (by positivity)) h2 hnn2 (by positivity)
      _ = 8 * (a₀ * a₁ * a₂) := by ring

private lemma h2_proof : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  classical
  intro η' hη'
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le1, hδ₀_asymp⟩ := exists_delta0_for_eta hη'
  refine ⟨δ₀, hδ₀_pos, ?_⟩
  intro δ hδpos hδle K hK T V hVmeas hTne hTbd hCWA hShade
  have hδ1 : δ ≤ 1 := hδle.trans hδ₀_le1
  have hKpos : 0 < K := lt_of_lt_of_le one_pos hK
  let M : ℕ := Nat.ceil K
  have hM_ge_K : K ≤ (M : ℝ) := Nat.le_ceil K
  have hM_pos : 0 < M := Nat.ceil_pos.mpr hKpos
  have hM_le_2K : (M : ℝ) ≤ 2 * K := by
    have hlt : (M : ℝ) < K + 1 := Nat.ceil_lt_add_one hKpos.le
    linarith
  let N : ℕ := max (Nat.ceil (2 / δ)) (4 * M * T.card + 1)
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  have hNpos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hNδ : 2 / (N : ℝ) ≤ δ := by
    have h1 : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil (2 / δ)
    have h2 : (Nat.ceil (2 / δ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    rw [div_le_iff₀ hNpos_real]
    have := (div_le_iff₀ hδpos).mp (h1.trans h2)
    linarith
  have hN_coll : ((M : ℝ) ^ 2 * (T.card : ℝ) ^ 2) / (N : ℝ) ^ 3 ≤ 1 / 4 := by
    have hge : (4 * (M : ℝ) * (T.card : ℝ) : ℝ) ≤ (N : ℝ) := by
      have : 4 * M * T.card ≤ N := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact_mod_cast this
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have hT1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hTne.card_pos
    rw [div_le_iff₀ (pow_pos hNpos_real 3)]
    have hcube : (4 * (M : ℝ) * (T.card : ℝ)) ^ 3 ≤ (N : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hge 3
    have hMT1 : (1 : ℝ) ≤ (M : ℝ) * (T.card : ℝ) := one_le_mul_of_one_le_of_one_le hM1 hT1
    have hMT3 : (M : ℝ) ^ 2 * (T.card : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 * (T.card : ℝ) ^ 3 := by
      have h1 : ((M : ℝ) * (T.card : ℝ)) ^ 2 ≤
          ((M : ℝ) * (T.card : ℝ)) ^ 2 * ((M : ℝ) * (T.card : ℝ)) :=
        le_mul_of_one_le_right (sq_nonneg _) hMT1
      linarith [show ((M : ℝ) * (T.card : ℝ)) ^ 2 = (M : ℝ) ^ 2 * (T.card : ℝ) ^ 2 by ring,
        show ((M : ℝ) * (T.card : ℝ)) ^ 2 * ((M : ℝ) * (T.card : ℝ)) =
          (M : ℝ) ^ 3 * (T.card : ℝ) ^ 3 by ring]
    have h64 : (4 * (M : ℝ) * (T.card : ℝ)) ^ 3 = 64 * ((M : ℝ) ^ 3 * (T.card : ℝ) ^ 3) := by ring
    have hMT3_nn : (0 : ℝ) ≤ (M : ℝ) ^ 3 * (T.card : ℝ) ^ 3 := by positivity
    linarith
  let LU : ℕ := Nat.ceil (2000 / δ)
  let Lx : ℕ := Nat.ceil (140 / δ)
  let La : ℕ := Nat.ceil (9 / δ)
  have hLU_pos : 0 < LU := Nat.ceil_pos.mpr (by positivity)
  have hLx_pos : 0 < Lx := Nat.ceil_pos.mpr (by positivity)
  have hLU_ge : 2000 / δ ≤ (LU : ℝ) := Nat.le_ceil (2000 / δ)
  have hLx_ge : 140 / δ ≤ (Lx : ℝ) := Nat.le_ceil (140 / δ)
  have hLa_ge : 9 / δ ≤ (La : ℝ) := Nat.le_ceil (9 / δ)
  have hLU_le : (LU : ℝ) ≤ 2001 / δ := by
    have hlt : (LU : ℝ) < 2000 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδpos).mpr hδ1
    linarith [show 2000 / δ + 1 / δ = 2001 / δ by ring]
  have hLx_le : (Lx : ℝ) ≤ 2001 / δ := by
    have hlt : (Lx : ℝ) < 140 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδpos).mpr hδ1
    have h2 : 140 / δ ≤ 2000 / δ := by gcongr; norm_num
    linarith [show 2000 / δ + 1 / δ = 2001 / δ by ring]
  have hLa_le : (La : ℝ) ≤ 2001 / δ := by
    have hlt : (La : ℝ) < 9 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδpos).mpr hδ1
    have h2 : 9 / δ ≤ 2000 / δ := by gcongr; norm_num
    linarith [show 2000 / δ + 1 / δ = 2001 / δ by ring]
  have hIdx_card : (Fintype.card (NetIdx LU Lx La) : ℝ) ≤ (2001 / δ) ^ 15 := by
    have hc : Fintype.card (NetIdx LU Lx La) = LU ^ 9 * Lx ^ 3 * La ^ 3 := by
      dsimp [NetIdx]
      simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
      ring
    rw [hc]
    push_cast
    have h1 : (LU : ℝ) ^ 9 ≤ (2001 / δ) ^ 9 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLU_le 9
    have h2 : (Lx : ℝ) ^ 3 ≤ (2001 / δ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLx_le 3
    have h3 : (La : ℝ) ^ 3 ≤ (2001 / δ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLa_le 3
    calc (LU : ℝ) ^ 9 * (Lx : ℝ) ^ 3 * (La : ℝ) ^ 3
        ≤ (2001 / δ) ^ 9 * (2001 / δ) ^ 3 * (2001 / δ) ^ 3 := by gcongr
      _ = (2001 / δ) ^ 15 := by ring
  obtain ⟨v, hv_inj, hv_net⟩ := exists_good_shifts (Idx := NetIdx LU Lx La)
    hδpos hK hM_pos hM_le_2K hN_pos hNδ T hTne hN_coll hIdx_card
    (fun idx => netUOf LU hLU_pos idx.1)
    (fun idx => netXOf δ LU Lx hLU_pos idx.1 idx.2.1)
    (fun idx => netAOf δ La idx.2.2)
    (fun idx i => by dsimp [netAOf]; nlinarith [Nat.cast_nonneg (α := ℝ) (idx.2.2 i : ℕ)])
    hCWA
  let shiftMap : Fin M × (Direction 3 × Space 3) → Direction 3 × Space 3 :=
    fun jp => (jp.2.1, jp.2.2 + gridPt N (v jp.1))
  have hshift_inj : Set.InjOn shiftMap ((((Finset.univ : Finset (Fin M)) ×ˢ T :
      Finset (Fin M × (Direction 3 × Space 3))) : Set (Fin M × (Direction 3 × Space 3)))) := by
    intro a ha b hb heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp ha) with ⟨_, haT⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hb) with ⟨_, hbT⟩
    have hfst : a.2.1 = b.2.1 := (Prod.mk.inj heq).1
    have hsnd : a.2.2 + gridPt N (v a.1) = b.2.2 + gridPt N (v b.1) := (Prod.mk.inj heq).2
    by_cases hj : a.1 = b.1
    · have hp2 : a.2.2 = b.2.2 := by rw [hj] at hsnd; exact add_right_cancel hsnd
      exact Prod.ext hj (Prod.ext hfst hp2)
    · exact absurd hsnd (hv_inj a.1 b.1 hj a.2 haT b.2 hbT)
  let Tb : Finset (Direction 3 × Space 3) := ((Finset.univ : Finset (Fin M)) ×ˢ T).image shiftMap
  let Vb : Set (Space 3) := ⋃ j : Fin M, (fun x : Space 3 => x + gridPt N (v j)) '' V
  have hTb_card : Tb.card = M * T.card := by
    rw [Finset.card_image_of_injOn hshift_inj, Finset.card_product, Finset.card_univ,
      Fintype.card_fin]
  have hTb_ne : Tb.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hTne
    exact ⟨shiftMap (⟨0, hM_pos⟩, p₀),
      Finset.mem_image.mpr ⟨(⟨0, hM_pos⟩, p₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hp₀⟩, rfl⟩⟩
  have hVb_meas : MeasurableSet Vb :=
    MeasurableSet.iUnion fun j => measurableSet_image_add_right _ hVmeas
  have hTb_bd : ∀ p ∈ Tb, ‖p.2‖ ≤ 2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨j, q⟩, hmem, rfl⟩
    have hqT : q ∈ T := (Finset.mem_product.mp hmem).2
    calc ‖q.2 + gridPt N (v j)‖
        ≤ ‖q.2‖ + ‖gridPt N (v j)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (hTbd q hqT) (norm_gridPt_le_one hN_pos _)
      _ = 2 := by norm_num
  have hTb_shade : ∀ p ∈ Tb, ENNReal.ofReal (δ ^ η' * δ ^ 2) ≤ volume (tube δ p ∩ Vb) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨j, q⟩, hmem, rfl⟩
    have hqT : q ∈ T := (Finset.mem_product.mp hmem).2
    have hsub : (fun x : Space 3 => x + gridPt N (v j)) '' (tube δ q ∩ V) ⊆
        tube δ (q.1, q.2 + gridPt N (v j)) ∩ Vb := by
      rintro _ ⟨x, ⟨hxt, hxV⟩, rfl⟩
      refine ⟨?_, Set.mem_iUnion.mpr ⟨j, ⟨x, hxV, rfl⟩⟩⟩
      rw [tube_translate]
      exact ⟨x, hxt, rfl⟩
    calc ENNReal.ofReal (δ ^ η' * δ ^ 2)
        ≤ volume (tube δ q ∩ V) := hShade q hqT
      _ = volume ((fun x : Space 3 => x + gridPt N (v j)) '' (tube δ q ∩ V)) :=
            (volume_image_add_right _ _).symm
      _ ≤ volume (tube δ (q.1, q.2 + gridPt N (v j)) ∩ Vb) := measure_mono hsub
  have hVb_vol : volume Vb ≤ ENNReal.ofReal (2 * K) * volume V := by
    calc volume Vb
        ≤ ∑' j : Fin M, volume ((fun x : Space 3 => x + gridPt N (v j)) '' V) :=
            measure_iUnion_le _
      _ = ∑ j : Fin M, volume ((fun x : Space 3 => x + gridPt N (v j)) '' V) := tsum_fintype _
      _ = ∑ _j : Fin M, volume V :=
            Finset.sum_congr rfl fun j _ => volume_image_add_right _ V
      _ = (M : ℝ≥0∞) * volume V := by simp
      _ ≤ ENNReal.ofReal (2 * K) * volume V := by
            gcongr
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hM_le_2K
  have hTb_cwa : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' ⊆ Tb, (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
        (T'.card : ℝ) ≤ δ ^ (-η') * (a₀ * a₁ * a₂) * (Tb.card : ℝ) := by
    intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in
    by_cases hT'empty : T' = ∅
    · subst hT'empty
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · have hT'ne : T'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT'empty
      obtain ⟨idx, hT'_in_net, hvol_ratio⟩ :=
        exists_covering_net_prism hδpos hδ1 hLU_pos hLx_pos hLU_ge hLx_ge hLa_ge
          U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'ne (fun p hp => hTb_bd p (hT'sub hp)) hT'in
      let Rnet : Set (Space 3) :=
        prism (netUOf LU hLU_pos idx.1) (netXOf δ LU Lx hLU_pos idx.1 idx.2.1)
          (netAOf δ La idx.2.2 0) (netAOf δ La idx.2.2 1) (netAOf δ La idx.2.2 2)
      let Vnet : ℝ := netAOf δ La idx.2.2 0 * netAOf δ La idx.2.2 1 * netAOf δ La idx.2.2 2
      have hVnet_nn : 0 ≤ Vnet := by
        dsimp [Vnet, netAOf]; positivity
      have hT'_card_le : (T'.card : ℝ) ≤
          ∑ j : Fin M, ((T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).card : ℝ) := by
        have hsub_img : T' ⊆
            (Finset.univ : Finset (Fin M)).biUnion fun j =>
              (T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).image
                (fun q => (q.1, q.2 + gridPt N (v j))) := by
          intro p hp
          rcases Finset.mem_image.mp (hT'sub hp) with ⟨⟨j, q⟩, hmem, rfl⟩
          have hqT : q ∈ T := (Finset.mem_product.mp hmem).2
          refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
          exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqT, hT'_in_net _ hp⟩, rfl⟩
        have hnat : T'.card ≤
            ∑ j : Fin M, (T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).card := by
          calc T'.card
              ≤ ((Finset.univ : Finset (Fin M)).biUnion fun j =>
                  (T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).image
                    (fun q => (q.1, q.2 + gridPt N (v j)))).card := Finset.card_le_card hsub_img
            _ ≤ ∑ j : Fin M,
                  ((T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).image
                    (fun q => (q.1, q.2 + gridPt N (v j)))).card := Finset.card_biUnion_le
            _ ≤ ∑ j : Fin M,
                  (T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).card :=
                  Finset.sum_le_sum fun j _ => Finset.card_image_le
        have hcast : (T'.card : ℝ) ≤
            ((∑ j : Fin M, (T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        rwa [Nat.cast_sum] at hcast
      let thresh : ℝ := 20 + 15 * Real.log (2001 / δ)
      have hthresh_nn : 0 ≤ thresh := by
        dsimp [thresh]
        have hlog_nn : 0 ≤ Real.log (2001 / δ) :=
          Real.log_nonneg (by rw [one_le_div hδpos]; linarith)
        linarith
      have hTb_real : (Tb.card : ℝ) = (M : ℝ) * (T.card : ℝ) := by
        rw [hTb_card]; push_cast; rfl
      calc (T'.card : ℝ)
          ≤ ∑ j : Fin M, ((T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).card : ℝ) :=
              hT'_card_le
        _ ≤ thresh * (K * Vnet * (T.card : ℝ)) := hv_net idx
        _ ≤ thresh * ((M : ℝ) * Vnet * (T.card : ℝ)) := by gcongr
        _ = thresh * Vnet * (Tb.card : ℝ) := by rw [hTb_real]; ring
        _ ≤ thresh * (8 * (a₀ * a₁ * a₂)) * (Tb.card : ℝ) := by gcongr
        _ = (8 * thresh) * (a₀ * a₁ * a₂) * (Tb.card : ℝ) := by ring
        _ ≤ δ ^ (-η') * (a₀ * a₁ * a₂) * (Tb.card : ℝ) := by
              have h8t : 8 * thresh ≤ δ ^ (-η') := hδ₀_asymp δ hδpos hδle
              have hvol_nn : 0 ≤ a₀ * a₁ * a₂ := by positivity
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h8t hvol_nn) (Nat.cast_nonneg _)
  exact ⟨Tb, Vb, hVb_meas, hTb_ne, hTb_bd, hTb_cwa, hTb_shade, hVb_vol⟩

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2

theorem result : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2.h2_proof

end Child1

namespace Child2

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

private def tube (d : ℝ) (p : Direction 3 × Space 3) : Set (Space 3) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ d}

private lemma measurableSet_myTube (d : ℝ) (p : Direction 3 × Space 3) :
    MeasurableSet (tube d p) := measurableSet_tube d p

private def prism (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ) : Set (Space 3) :=
  (fun z : Space 3 => U z + x₀) ''
    {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}

private def cwa (d K : ℝ) (T : Finset (Direction 3 × Space 3)) : Prop :=
  ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
    ∀ T' ⊆ T, (∀ p ∈ T', tube d p ⊆ prism U x₀ a₀ a₁ a₂) →
      (T'.card : ℝ) ≤ K * (a₀ * a₁ * a₂) * (T.card : ℝ)

private noncomputable def sPerp (ω₁ ω₂ : Direction 3) : ℝ :=
  ‖(ω₂ : Space 3) - ⟪(ω₂ : Space 3), (ω₁ : Space 3)⟫ • (ω₁ : Space 3)‖

private lemma dir_norm (ω : Direction 3) : ‖(ω : Space 3)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp ω.2

private lemma sPerp_sq (ω₁ ω₂ : Direction 3) :
    sPerp ω₁ ω₂ ^ 2 = 1 - ⟪(ω₁ : Space 3), (ω₂ : Space 3)⟫ ^ 2 := by
  dsimp [sPerp]
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, dir_norm ω₁, dir_norm ω₂,
    real_inner_smul_right, real_inner_comm (ω₁ : Space 3) (ω₂ : Space 3)]
  ring_nf
  rw [sq_abs]
  ring

private lemma sPerp_nonneg (ω₁ ω₂ : Direction 3) : 0 ≤ sPerp ω₁ ω₂ := norm_nonneg _

private lemma sPerp_symm (ω₁ ω₂ : Direction 3) : sPerp ω₁ ω₂ = sPerp ω₂ ω₁ := by
  have hsq : sPerp ω₁ ω₂ ^ 2 = sPerp ω₂ ω₁ ^ 2 := by
    rw [sPerp_sq, sPerp_sq, real_inner_comm]
  nlinarith [sPerp_nonneg ω₁ ω₂, sPerp_nonneg ω₂ ω₁]

private lemma sPerp_le_norm_sub_smul (ω₁ ω₂ : Direction 3) (t : ℝ) :
    sPerp ω₁ ω₂ ≤ ‖(ω₂ : Space 3) - t • (ω₁ : Space 3)‖ := by
  have h1 : 0 ≤ ‖(ω₂ : Space 3) - t • (ω₁ : Space 3)‖ := norm_nonneg _
  have h2 : sPerp ω₁ ω₂ ^ 2 ≤ ‖(ω₂ : Space 3) - t • (ω₁ : Space 3)‖ ^ 2 := by
    rw [sPerp_sq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, dir_norm ω₁, dir_norm ω₂,
      mul_one, sq_abs, real_inner_smul_right, real_inner_comm (ω₂ : Space 3) (ω₁ : Space 3)]
    nlinarith [sq_nonneg (t - ⟪(ω₂ : Space 3), (ω₁ : Space 3)⟫)]
  nlinarith [sPerp_nonneg ω₁ ω₂]

private lemma sPerp_le_one (ω₁ ω₂ : Direction 3) : sPerp ω₁ ω₂ ≤ 1 := by
  have h := sPerp_le_norm_sub_smul ω₁ ω₂ 0
  simpa [dir_norm] using h

private lemma sPerp_triangle (a b c : Direction 3) : sPerp a c ≤ sPerp a b + sPerp b c := by
  have haux : ∀ (x y z : Direction 3),
      |⟪(x : Space 3), (y : Space 3)⟫| ≤ |⟪(y : Space 3), (z : Space 3)⟫| →
      sPerp x z ≤ sPerp x y + sPerp y z := by
    intro x y z hle
    by_cases hβ : |⟪(y : Space 3), (z : Space 3)⟫| = 0
    · have hα : |⟪(x : Space 3), (y : Space 3)⟫| = 0 :=
        le_antisymm (hle.trans hβ.le) (abs_nonneg _)
      have hα0 : ⟪(x : Space 3), (y : Space 3)⟫ = 0 := abs_eq_zero.mp hα
      have hβ0 : ⟪(y : Space 3), (z : Space 3)⟫ = 0 := abs_eq_zero.mp hβ
      have h1 : sPerp x y = 1 := by
        have hsq := sPerp_sq x y
        rw [hα0] at hsq
        nlinarith [sPerp_nonneg x y]
      have h2 : sPerp y z = 1 := by
        have hsq := sPerp_sq y z
        rw [hβ0] at hsq
        nlinarith [sPerp_nonneg y z]
      linarith [sPerp_le_one x z]
    · have hβpos : 0 < |⟪(y : Space 3), (z : Space 3)⟫| :=
        lt_of_le_of_ne (abs_nonneg _) (Ne.symm hβ)
      let t : ℝ := ⟪(x : Space 3), (y : Space 3)⟫ / ⟪(y : Space 3), (z : Space 3)⟫
      have ht_le : |t| ≤ 1 := by
        dsimp [t]
        rw [abs_div, div_le_one hβpos]
        exact hle
      have hβne : ⟪(y : Space 3), (z : Space 3)⟫ ≠ 0 := abs_ne_zero.mp hβ
      have hid : (x : Space 3) - t • (z : Space 3) =
          ((x : Space 3) - ⟪(x : Space 3), (y : Space 3)⟫ • (y : Space 3)) -
          t • ((z : Space 3) - ⟪(z : Space 3), (y : Space 3)⟫ • (y : Space 3)) := by
        have hcomm : ⟪(z : Space 3), (y : Space 3)⟫ = ⟪(y : Space 3), (z : Space 3)⟫ :=
          real_inner_comm _ _
        rw [smul_sub, smul_smul, hcomm]
        have hmul : t * ⟪(y : Space 3), (z : Space 3)⟫ = ⟪(x : Space 3), (y : Space 3)⟫ := by
          dsimp [t]; exact div_mul_cancel₀ _ hβne
        rw [hmul]
        abel
      calc sPerp x z = sPerp z x := sPerp_symm x z
        _ ≤ ‖(x : Space 3) - t • (z : Space 3)‖ := sPerp_le_norm_sub_smul z x t
        _ = ‖((x : Space 3) - ⟪(x : Space 3), (y : Space 3)⟫ • (y : Space 3)) -
              t • ((z : Space 3) - ⟪(z : Space 3), (y : Space 3)⟫ • (y : Space 3))‖ := by rw [hid]
        _ ≤ ‖(x : Space 3) - ⟪(x : Space 3), (y : Space 3)⟫ • (y : Space 3)‖ +
              ‖t • ((z : Space 3) - ⟪(z : Space 3), (y : Space 3)⟫ • (y : Space 3))‖ := norm_sub_le _ _
        _ = sPerp y x + |t| * sPerp y z := by
              rw [norm_smul, Real.norm_eq_abs]; rfl
        _ ≤ sPerp x y + 1 * sPerp y z := by
              rw [sPerp_symm y x]
              linarith [mul_le_mul_of_nonneg_right ht_le (sPerp_nonneg y z)]
        _ = sPerp x y + sPerp y z := by ring
  rcases le_total |⟪(a : Space 3), (b : Space 3)⟫| |⟪(b : Space 3), (c : Space 3)⟫| with h | h
  · exact haux a b c h
  · rw [sPerp_symm a c, add_comm, sPerp_symm a b, sPerp_symm b c]
    exact haux c b a (by simpa [real_inner_comm] using h)

private noncomputable def cubePt (N : ℕ) (f : Fin 3) (a b : Fin (N + 1)) : Space 3 :=
  WithLp.toLp 2 fun j : Fin 3 =>
    if j = f then (1 : ℝ)
    else if (j.val + 3 - f.val) % 3 = 1 then -1 + (a.val : ℝ) * (2 / (N : ℝ))
    else -1 + (b.val : ℝ) * (2 / (N : ℝ))

private lemma cubePt_face (N : ℕ) (f : Fin 3) (a b : Fin (N + 1)) :
    cubePt N f a b f = 1 := by
  simp [cubePt]

private lemma cubePt_norm_ge_one (N : ℕ) (f : Fin 3) (a b : Fin (N + 1)) :
    1 ≤ ‖cubePt N f a b‖ := by
  have h := PiLp.norm_apply_le (cubePt N f a b) f
  rw [cubePt_face] at h
  simpa using h

private lemma cubePt_norm_le_sqrt3 (N : ℕ) (hN : 0 < N) (f : Fin 3) (a b : Fin (N + 1)) :
    ‖cubePt N f a b‖ ≤ Real.sqrt 3 := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  have hcoord : ∀ j : Fin 3, ‖cubePt N f a b j‖ ^ 2 ≤ 1 := by
    intro j
    rw [Real.norm_eq_abs, sq_abs]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have ha : (a.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp a.2
    have hb : (b.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp b.2
    have ha0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
    have ha_mul : (a.val : ℝ) * (2 / (N : ℝ)) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hNpos]; linarith
    have hb_mul : (b.val : ℝ) * (2 / (N : ℝ)) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hNpos]; linarith
    dsimp [cubePt]
    split_ifs
    · norm_num
    · nlinarith [mul_nonneg ha0 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hNpos.le)]
    · nlinarith [mul_nonneg hb0 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hNpos.le)]
  calc ∑ j : Fin 3, ‖cubePt N f a b j‖ ^ 2
      ≤ ∑ _j : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun j _ => hcoord j
    _ = 3 := by norm_num

private noncomputable def cubeDir (N : ℕ) (k : Fin 3 × Fin (N + 1) × Fin (N + 1)) : Direction 3 :=
  let q := cubePt N k.1 k.2.1 k.2.2
  ⟨‖q‖⁻¹ • q, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    have hpos : 0 < ‖q‖ := lt_of_lt_of_le one_pos (cubePt_norm_ge_one N k.1 k.2.1 k.2.2)
    exact inv_mul_cancel₀ hpos.ne'⟩

private lemma exists_direction_net (θ : ℝ) (hθ : 0 < θ) (hθ_le : θ ≤ 1 / 50) :
    ∃ (M : ℕ) (u : Fin M → Direction 3),
      (∀ ω : Direction 3, ∃ k : Fin M, sPerp ω (u k) ≤ θ) ∧
      (∀ ω : Direction 3, (Finset.univ.filter fun k : Fin M => sPerp ω (u k) ≤ 2 * θ).card ≤ 31000) := by
  classical
  let N : ℕ := Nat.ceil (4 / θ)
  have hN_ge : 4 / θ ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
    exact_mod_cast this
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_lt : (N : ℝ) < 4 / θ + 1 := Nat.ceil_lt_add_one (by positivity)
  let h : ℝ := 2 / (N : ℝ)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le : h ≤ θ / 2 := by
    dsimp [h]
    rw [div_le_iff₀ hN_posR]
    have : 4 ≤ (N : ℝ) * θ := (div_le_iff₀ hθ).mp hN_ge
    linarith
  have hh_ge : 2 * θ / 5 ≤ h := by
    dsimp [h]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hN_posR]
    have : θ * (N : ℝ) < 5 := by
      have h1 : θ * (N : ℝ) < θ * (4 / θ + 1) := mul_lt_mul_of_pos_left hN_lt hθ
      have h2 : θ * (4 / θ + 1) = 4 + θ := by field_simp [hθ.ne']
      linarith
    linarith
  let ι := Fin 3 × Fin (N + 1) × Fin (N + 1)
  have hcov_ι : ∀ ω : Direction 3, ∃ k : ι, sPerp ω (cubeDir N k) ≤ θ := by
    intro ω
    have hnorm : ‖(ω : Space 3)‖ = 1 := dir_norm ω
    have hsum1 : ((ω : Space 3) 0) ^ 2 + ((ω : Space 3) 1) ^ 2 + ((ω : Space 3) 2) ^ 2 = 1 := by
      have := congrArg (· ^ 2) hnorm
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    obtain ⟨f, hf_max⟩ : ∃ f : Fin 3, ∀ j : Fin 3, |(ω : Space 3) j| ≤ |(ω : Space 3) f| := by
      obtain ⟨f, _, hf⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 => |(ω : Space 3) j|)
        Finset.univ_nonempty
      exact ⟨f, fun j => hf j (Finset.mem_univ j)⟩
    have hf_ne : (ω : Space 3) f ≠ 0 := by
      intro h0
      have h00 : (ω : Space 3) 0 = 0 := abs_eq_zero.mp (le_antisymm ((hf_max 0).trans (by simp [h0])) (abs_nonneg _))
      have h01 : (ω : Space 3) 1 = 0 := abs_eq_zero.mp (le_antisymm ((hf_max 1).trans (by simp [h0])) (abs_nonneg _))
      have h02 : (ω : Space 3) 2 = 0 := abs_eq_zero.mp (le_antisymm ((hf_max 2).trans (by simp [h0])) (abs_nonneg _))
      rw [h00, h01, h02] at hsum1
      norm_num at hsum1
    let v : Space 3 := ((ω : Space 3) f)⁻¹ • (ω : Space 3)
    have hv_le1 : ∀ j : Fin 3, |v j| ≤ 1 := by
      intro j
      change |((ω : Space 3) f)⁻¹ * (ω : Space 3) j| ≤ 1
      rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hf_ne), mul_one]
      exact hf_max j
    have hgrid : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → ∃ idx : Fin (N + 1), |y - (-1 + (idx.val : ℝ) * h)| ≤ h := by
      intro y hy1 hy2
      let m : ℕ := Nat.floor ((y + 1) / h)
      have hm_le : m ≤ N := by
        apply Nat.floor_le_of_le
        dsimp [h]
        rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      refine ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, ?_⟩
      have h1 : (m : ℝ) ≤ (y + 1) / h := Nat.floor_le (div_nonneg (by linarith) hh_pos.le)
      have h2 : (y + 1) / h < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hh_pos] at h1
      rw [div_lt_iff₀ hh_pos] at h2
      rw [abs_le]
      constructor <;> linarith
    let j1 : Fin 3 := ⟨(f.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    let j2 : Fin 3 := ⟨(f.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
    obtain ⟨a, ha⟩ := hgrid (v j1) (neg_le_of_abs_le (hv_le1 j1)) (le_of_abs_le (hv_le1 j1))
    obtain ⟨b, hb⟩ := hgrid (v j2) (neg_le_of_abs_le (hv_le1 j2)) (le_of_abs_le (hv_le1 j2))
    refine ⟨(f, a, b), ?_⟩
    let q := cubePt N f a b
    have hdiff_coord : ∀ j : Fin 3, |v j - q j| ≤ if j = f then 0 else h := by
      intro j
      by_cases h1 : j = f
      · subst h1
        have hvf : v j = 1 := by
          change ((ω : Space 3) j)⁻¹ * (ω : Space 3) j = 1
          exact inv_mul_cancel₀ hf_ne
        rw [hvf, cubePt_face, sub_self, abs_zero, if_pos rfl]
      · rw [if_neg h1]
        by_cases h2 : j = j1
        · subst h2
          have hq1 : q j1 = -1 + (a.val : ℝ) * h := by
            have hne : j1 ≠ f := h1
            have hmod : (j1.val + 3 - f.val) % 3 = 1 := by dsimp [j1]; omega
            dsimp [q, cubePt, h]; rw [if_neg hne, if_pos hmod]
          rw [hq1]; exact ha
        · have h3 : j = j2 := by
            ext; dsimp [j2]
            have h1' : j.val ≠ f.val := fun e => h1 (Fin.ext e)
            have h2' : j.val ≠ (f.val + 1) % 3 := fun e => h2 (Fin.ext e)
            omega
          subst h3
          have hq2 : q j2 = -1 + (b.val : ℝ) * h := by
            have hne : j2 ≠ f := h1
            have hmod : (j2.val + 3 - f.val) % 3 ≠ 1 := by dsimp [j2]; omega
            dsimp [q, cubePt, h]; rw [if_neg hne, if_neg hmod]
          rw [hq2]; exact hb
    have hvq_norm : ‖v - q‖ ≤ Real.sqrt 2 * h := by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ j : Fin 3, ‖(v - q) j‖ ^ 2 ≤ 2 * h ^ 2 := by
        have h1 : ∀ j : Fin 3, ‖(v - q) j‖ ^ 2 ≤ if j = f then 0 else h ^ 2 := by
          intro j
          have hd := hdiff_coord j
          change |v j - q j| ^ 2 ≤ _
          split_ifs at hd ⊢
          · nlinarith [abs_nonneg (v j - q j)]
          · nlinarith [abs_nonneg (v j - q j)]
        calc ∑ j : Fin 3, ‖(v - q) j‖ ^ 2
            ≤ ∑ j : Fin 3, (if j = f then (0 : ℝ) else h ^ 2) := Finset.sum_le_sum fun j _ => h1 j
          _ = 2 * h ^ 2 := by fin_cases f <;> simp [Fin.sum_univ_three] <;> ring
      calc Real.sqrt (∑ j : Fin 3, ‖(v - q) j‖ ^ 2)
          ≤ Real.sqrt (2 * h ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * h := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hh_pos.le]
    have hq_pos : 0 < ‖q‖ := lt_of_lt_of_le one_pos (cubePt_norm_ge_one N f a b)
    have hid : (ω : Space 3) - (((ω : Space 3) f) * ‖q‖) • (cubeDir N (f, a, b) : Space 3) =
        ((ω : Space 3) f) • (v - q) := by
      dsimp [cubeDir, v, q]
      rw [smul_smul, smul_sub, smul_smul, mul_inv_cancel₀ hf_ne, one_smul]
      congr 1
      rw [mul_assoc, mul_inv_cancel₀ hq_pos.ne', mul_one]
    have hwf_le : |(ω : Space 3) f| ≤ 1 := by
      have := PiLp.norm_apply_le (ω : Space 3) f
      simpa [hnorm] using this
    calc sPerp ω (cubeDir N (f, a, b))
        = sPerp (cubeDir N (f, a, b)) ω := sPerp_symm _ _
      _ ≤ ‖(ω : Space 3) - (((ω : Space 3) f) * ‖q‖) • (cubeDir N (f, a, b) : Space 3)‖ :=
            sPerp_le_norm_sub_smul _ _ _
      _ = ‖((ω : Space 3) f) • (v - q)‖ := by rw [hid]
      _ = |(ω : Space 3) f| * ‖v - q‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (Real.sqrt 2 * h) := mul_le_mul hwf_le hvq_norm (norm_nonneg _) zero_le_one
      _ ≤ 2 * (θ / 2) := by
            have hrt2 : Real.sqrt 2 ≤ 2 := by
              rw [Real.sqrt_le_left (by norm_num)]; norm_num
            nlinarith
      _ = θ := by ring
  have hov_ι : ∀ ω : Direction 3, (Finset.univ.filter fun k : ι => sPerp ω (cubeDir N k) ≤ 2 * θ).card ≤ 31000 := by
    intro ω
    have hface : ∀ f : Fin 3,
        ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
          fun ab => sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ).card ≤ 10201 := by
      intro f
      by_cases hwf : |(ω : Space 3) f| < 1 / 4
      · have hempty : ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
            fun ab => sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ab _
          push Not
          let u : Direction 3 := cubeDir N (f, ab.1, ab.2)
          let q := cubePt N f ab.1 ab.2
          have hq_le : ‖q‖ ≤ Real.sqrt 3 := cubePt_norm_le_sqrt3 N hN_pos f ab.1 ab.2
          have hq_pos : 0 < ‖q‖ := lt_of_lt_of_le one_pos (cubePt_norm_ge_one N f ab.1 ab.2)
          have hu_f : (u : Space 3) f = ‖q‖⁻¹ := by
            change ‖q‖⁻¹ * q f = ‖q‖⁻¹
            rw [cubePt_face, mul_one]
          have hrt3 : Real.sqrt 3 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have huf_ge : 1 / 2 ≤ (u : Space 3) f := by
            rw [hu_f, one_div, inv_le_inv₀ (by norm_num) hq_pos]
            exact hq_le.trans hrt3
          have hinner_le : |⟪(u : Space 3), (ω : Space 3)⟫| ≤ 1 := by
            have := abs_real_inner_le_norm (u : Space 3) (ω : Space 3)
            simpa [dir_norm] using this
          have hcoord_le : |(u : Space 3) f - ⟪(u : Space 3), (ω : Space 3)⟫ * (ω : Space 3) f| ≤ sPerp ω u := by
            have := PiLp.norm_apply_le ((u : Space 3) - ⟪(u : Space 3), (ω : Space 3)⟫ • (ω : Space 3)) f
            simpa [sPerp, Real.norm_eq_abs] using this
          have hprod_lt : |⟪(u : Space 3), (ω : Space 3)⟫ * (ω : Space 3) f| < 1 / 4 := by
            rw [abs_mul]
            nlinarith [abs_nonneg ((ω : Space 3) f)]
          have hdiff_gt : 1 / 4 < |(u : Space 3) f - ⟪(u : Space 3), (ω : Space 3)⟫ * (ω : Space 3) f| := by
            have h1 := le_abs_self ((u : Space 3) f - ⟪(u : Space 3), (ω : Space 3)⟫ * (ω : Space 3) f)
            have h2 := le_abs_self (⟪(u : Space 3), (ω : Space 3)⟫ * (ω : Space 3) f)
            linarith
          linarith
        rw [hempty, Finset.card_empty]
        omega
      · push Not at hwf
        have hwf_ne : (ω : Space 3) f ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hwf; linarith
        let v : Space 3 := ((ω : Space 3) f)⁻¹ • (ω : Space 3)
        have hv_norm : ‖v‖ ≤ 4 := by
          dsimp [v]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, dir_norm, mul_one,
            inv_le_comm₀ (abs_pos.mpr hwf_ne) (by norm_num : (0 : ℝ) < 4)]
          linarith
        have hv_f : v f = 1 := by
          change ((ω : Space 3) f)⁻¹ * (ω : Space 3) f = 1
          exact inv_mul_cancel₀ hwf_ne
        let j1 : Fin 3 := ⟨(f.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
        let j2 : Fin 3 := ⟨(f.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
        have hbound_ab : ∀ ab : Fin (N + 1) × Fin (N + 1),
            sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ →
            |(-1 + (ab.1.val : ℝ) * h) - v j1| ≤ 20 * θ ∧
            |(-1 + (ab.2.val : ℝ) * h) - v j2| ≤ 20 * θ := by
          intro ab hsp
          let u : Direction 3 := cubeDir N (f, ab.1, ab.2)
          let q := cubePt N f ab.1 ab.2
          have hq_le : ‖q‖ ≤ 2 := (cubePt_norm_le_sqrt3 N hN_pos f ab.1 ab.2).trans (by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          have hq_pos : 0 < ‖q‖ := lt_of_lt_of_le one_pos (cubePt_norm_ge_one N f ab.1 ab.2)
          let lam : ℝ := ⟪(u : Space 3), (ω : Space 3)⟫
          have hdiff : ‖(u : Space 3) - lam • (ω : Space 3)‖ ≤ 2 * θ := hsp
          have hqu : ‖q‖ • (u : Space 3) = q := by
            dsimp [u, cubeDir]
            rw [smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul]
          have hqv : q - v = ‖q‖ • ((u : Space 3) - lam • (ω : Space 3)) +
              (‖q‖ * lam * (ω : Space 3) f - 1) • v := by
            dsimp [v]
            rw [smul_sub, hqu, smul_smul, sub_smul, one_smul, smul_smul]
            have h1 : (‖q‖ * lam * (ω : Space 3) f) * ((ω : Space 3) f)⁻¹ = ‖q‖ * lam := by
              rw [mul_assoc, mul_inv_cancel₀ hwf_ne, mul_one]
            rw [h1]
            abel
          have hcoef : |‖q‖ * lam * (ω : Space 3) f - 1| ≤ ‖q‖ * (2 * θ) := by
            have hf0 : (q - v) f = 0 := by
              change q f - v f = 0
              rw [cubePt_face, hv_f, sub_self]
            have hfeq := congrArg (fun z : Space 3 => z f) hqv
            rw [hf0] at hfeq
            change 0 = ‖q‖ * ((u : Space 3) - lam • (ω : Space 3)) f +
                (‖q‖ * lam * (ω : Space 3) f - 1) * v f at hfeq
            rw [hv_f, mul_one] at hfeq
            have hneg : ‖q‖ * lam * (ω : Space 3) f - 1 = -(‖q‖ * ((u : Space 3) - lam • (ω : Space 3)) f) := by
              linarith
            rw [hneg, abs_neg, abs_mul, abs_of_pos hq_pos]
            have hcf := PiLp.norm_apply_le ((u : Space 3) - lam • (ω : Space 3)) f
            rw [Real.norm_eq_abs] at hcf
            exact mul_le_mul_of_nonneg_left (hcf.trans hdiff) hq_pos.le
          have hqv_norm : ‖q - v‖ ≤ 20 * θ := by
            calc ‖q - v‖
                ≤ ‖‖q‖ • ((u : Space 3) - lam • (ω : Space 3))‖ +
                  ‖(‖q‖ * lam * (ω : Space 3) f - 1) • v‖ := by rw [hqv]; exact norm_add_le _ _
              _ = ‖q‖ * ‖(u : Space 3) - lam • (ω : Space 3)‖ +
                  |‖q‖ * lam * (ω : Space 3) f - 1| * ‖v‖ := by
                    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq_pos]
              _ ≤ ‖q‖ * (2 * θ) + (‖q‖ * (2 * θ)) * 4 := by
                    gcongr
              _ = 10 * ‖q‖ * θ := by ring
              _ ≤ 10 * 2 * θ := by nlinarith
              _ = 20 * θ := by ring
          have hq1 : q j1 = -1 + (ab.1.val : ℝ) * h := by
            have hne : j1 ≠ f := fun e => by have := congrArg Fin.val e; dsimp [j1] at this; omega
            have hmod : (j1.val + 3 - f.val) % 3 = 1 := by dsimp [j1]; omega
            dsimp [q, cubePt, h]; rw [if_neg hne, if_pos hmod]
          have hq2 : q j2 = -1 + (ab.2.val : ℝ) * h := by
            have hne : j2 ≠ f := fun e => by have := congrArg Fin.val e; dsimp [j2] at this; omega
            have hmod : (j2.val + 3 - f.val) % 3 ≠ 1 := by dsimp [j2]; omega
            dsimp [q, cubePt, h]; rw [if_neg hne, if_neg hmod]
          constructor
          · have := PiLp.norm_apply_le (q - v) j1
            rw [Real.norm_eq_abs] at this
            simpa [hq1] using this.trans hqv_norm
          · have := PiLp.norm_apply_le (q - v) j2
            rw [Real.norm_eq_abs] at this
            simpa [hq2] using this.trans hqv_norm
        have h1d : ∀ y : ℝ,
            ((Finset.univ : Finset (Fin (N + 1))).filter
              fun a => |(-1 + (a.val : ℝ) * h) - y| ≤ 20 * θ).card ≤ 101 := by
          intro y
          let S := (Finset.univ : Finset (Fin (N + 1))).filter
            fun a => |(-1 + (a.val : ℝ) * h) - y| ≤ 20 * θ
          by_cases hS : S.Nonempty
          · obtain ⟨a₀, ha₀, hmin⟩ := S.exists_min_image (fun a => a.val) hS
            have hsub : S.image (fun a => a.val) ⊆ Finset.Icc a₀.val (a₀.val + 100) := by
              intro m hm
              rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
              rw [Finset.mem_Icc]
              refine ⟨hmin a ha, ?_⟩
              have ha_bd := (Finset.mem_filter.mp ha).2
              have ha₀_bd := (Finset.mem_filter.mp ha₀).2
              have hdiff_le : ((a.val : ℝ) - (a₀.val : ℝ)) * h ≤ 40 * θ := by
                have h1 := (abs_le.mp ha_bd).2
                have h2 := (abs_le.mp ha₀_bd).1
                linarith
              have hnn : 0 ≤ (a.val : ℝ) - (a₀.val : ℝ) := by
                have hle_nat := hmin a ha
                have : (a₀.val : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast hle_nat
                linarith
              have hmul : ((a.val : ℝ) - (a₀.val : ℝ)) * (2 * θ / 5) ≤ 40 * θ :=
                (mul_le_mul_of_nonneg_left hh_ge hnn).trans hdiff_le
              have hreal : (a.val : ℝ) - (a₀.val : ℝ) ≤ 100 := by nlinarith
              have hcast : (a.val : ℝ) ≤ ((a₀.val + 100 : ℕ) : ℝ) := by
                push_cast; linarith
              exact_mod_cast hcast
            have hcard_eq : (S.image (fun a => a.val)).card = S.card :=
              Finset.card_image_of_injective S Fin.val_injective
            rw [← hcard_eq]
            calc (S.image (fun a => a.val)).card
                ≤ (Finset.Icc a₀.val (a₀.val + 100)).card := Finset.card_le_card hsub
              _ = 101 := by rw [Nat.card_Icc]; omega
          · change S.card ≤ 101
            rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]; omega
        let S1 := (Finset.univ : Finset (Fin (N + 1))).filter fun a => |(-1 + (a.val : ℝ) * h) - v j1| ≤ 20 * θ
        let S2 := (Finset.univ : Finset (Fin (N + 1))).filter fun b => |(-1 + (b.val : ℝ) * h) - v j2| ≤ 20 * θ
        have hsub : ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
            fun ab => sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ) ⊆ S1 ×ˢ S2 := by
          intro ab hab
          have hsp := (Finset.mem_filter.mp hab).2
          obtain ⟨h1, h2⟩ := hbound_ab ab hsp
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
        calc ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
              fun ab => sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ).card
            ≤ (S1 ×ˢ S2).card := Finset.card_le_card hsub
          _ = S1.card * S2.card := Finset.card_product S1 S2
          _ ≤ 101 * 101 := Nat.mul_le_mul (h1d (v j1)) (h1d (v j2))
          _ = 10201 := by norm_num
    let F : Finset ι := Finset.univ.filter fun k => sPerp ω (cubeDir N k) ≤ 2 * θ
    have hF_eq : F = (Finset.univ : Finset (Fin 3)).biUnion (fun f =>
        ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
          fun ab => sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ).map
            ⟨fun ab => (f, ab), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨f, a, b⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro hsp
        exact ⟨f, (a, b), hsp, rfl⟩
      · rintro ⟨f', ⟨a', b'⟩, hsp, heq⟩
        change (f', a', b') = (f, a, b) at heq
        have hf : f' = f := (Prod.mk.inj heq).1
        have ha : a' = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hb : b' = b := (Prod.mk.inj (Prod.mk.inj heq).2).2
        subst hf; subst ha; subst hb
        exact hsp
    calc F.card
        ≤ ∑ f : Fin 3, (((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
            fun ab => sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ).map
              ⟨fun ab => (f, ab), fun _ _ h => (Prod.mk.inj h).2⟩).card := by
          rw [hF_eq]; exact Finset.card_biUnion_le
      _ = ∑ f : Fin 3, ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
            fun ab => sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ).card := by
          refine Finset.sum_congr rfl fun f _ => Finset.card_map _
      _ ≤ ∑ _f : Fin 3, 10201 := Finset.sum_le_sum fun f _ => hface f
      _ = 30603 := by norm_num
      _ ≤ 31000 := by omega
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun k => cubeDir N (e k), ?_, ?_⟩
  · intro ω
    obtain ⟨k, hk⟩ := hcov_ι ω
    exact ⟨e.symm k, by simpa using hk⟩
  · intro ω
    have hbij : (Finset.univ.filter fun k : Fin (Fintype.card ι) => sPerp ω (cubeDir N (e k)) ≤ 2 * θ).card =
        (Finset.univ.filter fun k : ι => sPerp ω (cubeDir N k) ≤ 2 * θ).card := by
      refine Finset.card_bij (fun k _ => e k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk
      · intro k₁ _ k₂ _ heq; exact e.injective heq
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨e.symm k, by simp [hk], by simp⟩
    rw [hbij]
    exact hov_ι ω

private lemma exists_frame_with_e2 (u : Direction 3) :
    ∃ U : Space 3 ≃ₗᵢ[ℝ] Space 3,
      U (EuclideanSpace.single (2 : Fin 3) 1) = (u : Space 3) := by
  have hcard : Module.finrank ℝ (Space 3) = Fintype.card (Fin 3) := by
    simp [Space]
  let v : Fin 3 → Space 3 := fun _ => (u : Space 3)
  have horth : Orthonormal ℝ (({(2 : Fin 3)} : Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hi2 : i = 2 := by simpa using hi
    have hj2 : j = 2 := by simpa using hj
    have heq : (⟨i, hi⟩ : ({(2 : Fin 3)} : Set (Fin 3))) = ⟨j, hj⟩ := Subtype.ext (hi2.trans hj2.symm)
    simp only [Set.domRestrict_apply, v, heq, ↓reduceIte, real_inner_self_eq_norm_sq, dir_norm, one_pow]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨b.repr.symm, ?_⟩
  have h1 : b.repr (b 2) = EuclideanSpace.single (2 : Fin 3) 1 := b.repr_self 2
  calc b.repr.symm (EuclideanSpace.single (2 : Fin 3) 1)
      = b.repr.symm (b.repr (b 2)) := by rw [h1]
    _ = b 2 := b.repr.symm_apply_apply _
    _ = (u : Space 3) := hb 2 (by simp)

private lemma volume_box (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (_h2 : a₂ ≤ b₂) :
    volume {z : Space 3 | z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Icc a₁ b₁ ∧ z 2 ∈ Icc a₂ b₂} =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁) * (b₂ - a₂)) := by
  let S : Set (Fin 3 → ℝ) := Set.univ.pi ![Icc a₀ b₀, Icc a₁ b₁, Icc a₂ b₂]
  have hpre : {z : Space 3 | z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Icc a₁ b₁ ∧ z 2 ∈ Icc a₂ b₂} =
      (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' S := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, S, mem_univ_pi]
    constructor
    · rintro ⟨h0', h1', h2'⟩ i
      fin_cases i
      · exact h0'
      · exact h1'
      · exact h2'
    · intro hz
      exact ⟨hz 0, hz 1, hz 2⟩
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Icc).nullMeasurableSet]
  rw [volume_pi_pi, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h0), ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1))]

private lemma volume_tube_le (δ : ℝ) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) (p : Direction 3 × Space 3) :
    volume (tube δ p) ≤ ENNReal.ofReal (8 * δ ^ 2) := by
  obtain ⟨U, hU⟩ := exists_frame_with_e2 p.1
  let B : Set (Space 3) :=
    {z : Space 3 | z 0 ∈ Icc (-δ) δ ∧ z 1 ∈ Icc (-δ) δ ∧ z 2 ∈ Icc (-δ) (1 + δ)}
  have hsub : tube δ p ⊆ (fun z : Space 3 => U z + p.2) '' B := by
    intro x hx
    rcases hx with ⟨t, ht, hdist⟩
    refine ⟨U.symm (x - p.2), ?_, ?_⟩
    · let w : Space 3 := U.symm (x - (p.2 + t • (p.1 : Space 3)))
      have hw_norm : ‖w‖ ≤ δ := by
        dsimp [w]
        rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm]
        exact hdist
      have hUsym_p : U.symm (p.1 : Space 3) = EuclideanSpace.single (2 : Fin 3) 1 := by
        rw [← hU, LinearIsometryEquiv.symm_apply_apply]
      have hcoord : U.symm (x - p.2) = w + t • EuclideanSpace.single (2 : Fin 3) 1 := by
        dsimp [w]
        rw [← hUsym_p, ← map_smul, ← map_add]
        congr 1; abel
      have hw0 : |w 0| ≤ δ := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w 0).trans hw_norm
      have hw1 : |w 1| ≤ δ := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w 1).trans hw_norm
      have hw2 : |w 2| ≤ δ := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w 2).trans hw_norm
      have hs0 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = 0 := by simp [PiLp.single_apply]
      have hs1 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = 0 := by simp [PiLp.single_apply]
      have hs2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 1 := by simp [PiLp.single_apply]
      rw [hcoord]
      refine ⟨?_, ?_, ?_⟩
      · have h0' : (w + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = w 0 := by
          change w 0 + t * (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = w 0
          rw [hs0, mul_zero, add_zero]
        rw [h0']; exact abs_le.mp hw0
      · have h1' : (w + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = w 1 := by
          change w 1 + t * (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = w 1
          rw [hs1, mul_zero, add_zero]
        rw [h1']; exact abs_le.mp hw1
      · have h2' : (w + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = w 2 + t := by
          change w 2 + t * (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = w 2 + t
          rw [hs2, mul_one]
        rw [h2']
        have h2 := abs_le.mp hw2
        constructor <;> linarith [ht.1, ht.2]
    · simp
  have hU_vol : volume ((fun z : Space 3 => U z + p.2) '' B) = volume B := by
    have heq : (fun z : Space 3 => U z + p.2) '' B = (fun y => y + p.2) '' (U '' B) := by
      rw [Set.image_image]
    rw [heq, Set.image_add_right, measure_preimage_add_right]
    have hdet : |LinearMap.det (U.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3)| = 1 := by
      have h1 := U.toLinearIsometry.normDet_eq_one
      rw [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs] at h1
      exact h1
    change volume ((U.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3) '' B) = volume B
    rw [Measure.addHaar_image_linearMap, hdet, ENNReal.ofReal_one, one_mul]
  calc volume (tube δ p)
      ≤ volume ((fun z : Space 3 => U z + p.2) '' B) := measure_mono hsub
    _ = volume B := hU_vol
    _ = ENNReal.ofReal ((δ - -δ) * (δ - -δ) * ((1 + δ) - -δ)) :=
          volume_box (-δ) δ (-δ) δ (-δ) (1 + δ) (by linarith) (by linarith) (by linarith)
    _ ≤ ENNReal.ofReal (8 * δ ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith

private lemma linear_image_prism_subset (L : Space 3 ≃ₗ[ℝ] Space 3)
    (Ut : Space 3 ≃ₗᵢ[ℝ] Space 3) (y₀ : Space 3) (b₀ b₁ b₂ : ℝ)
    (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ∃ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧
      (L '' prism Ut y₀ b₀ b₁ b₂) ⊆ prism U x₀ a₀ a₁ a₂ ∧
      a₀ * a₁ * a₂ ≤ 6 * |LinearMap.det (L : Space 3 →ₗ[ℝ] Space 3)| * (b₀ * b₁ * b₂) := by
  let bvec : Fin 3 → ℝ := ![b₀, b₁, b₂]
  let D : Space 3 →ₗ[ℝ] Space 3 :=
    { toFun := fun y => WithLp.toLp 2 fun i => bvec i * y i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun r x => by ext i; simp [mul_left_comm] }
  let M : Space 3 →ₗ[ℝ] Space 3 := (L : Space 3 →ₗ[ℝ] Space 3) ∘ₗ (Ut.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3) ∘ₗ D
  let S : Space 3 →ₗ[ℝ] Space 3 := M ∘ₗ M.adjoint
  have hS_symm : S.IsSymmetric := by
    intro x y
    calc ⟪S x, y⟫ = ⟪M (M.adjoint x), y⟫ := rfl
      _ = ⟪M.adjoint x, M.adjoint y⟫ := (LinearMap.adjoint_inner_right M _ _).symm
      _ = ⟪x, M (M.adjoint y)⟫ := LinearMap.adjoint_inner_left M _ _
      _ = ⟪x, S y⟫ := rfl
  have hrank : Module.finrank ℝ (Space 3) = 3 := by simp [Space]
  let e : OrthonormalBasis (Fin 3) ℝ (Space 3) := hS_symm.eigenvectorBasis hrank
  let ev : Fin 3 → ℝ := hS_symm.eigenvalues hrank
  have hev_eq : ∀ i : Fin 3, ev i = ‖M.adjoint (e i)‖ ^ 2 := by
    intro i
    have h1 : S (e i) = ev i • e i := hS_symm.apply_eigenvectorBasis hrank i
    have h2 : ⟪S (e i), e i⟫ = ev i := by
      rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
    have h3 : ⟪S (e i), e i⟫ = ‖M.adjoint (e i)‖ ^ 2 := by
      dsimp only [S]
      rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact h2.symm.trans h3
  have hD_det : LinearMap.det D = b₀ * b₁ * b₂ := by
    let bstd := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [← LinearMap.det_toMatrix bstd.toBasis]
    have hmat : LinearMap.toMatrix bstd.toBasis bstd.toBasis D = Matrix.diagonal bvec := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      change (D (bstd j)) i = _
      simp only [D, bstd, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.basisFun_apply,
        PiLp.toLp_apply, PiLp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
    simp [bvec]
  have hUt_det : |LinearMap.det (Ut.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3)| = 1 := by
    have h1 := Ut.toLinearIsometry.normDet_eq_one
    rw [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs] at h1
    exact h1
  have hM_det : |LinearMap.det M| = |LinearMap.det (L : Space 3 →ₗ[ℝ] Space 3)| * (b₀ * b₁ * b₂) := by
    dsimp [M]
    rw [LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul, hUt_det, one_mul, hD_det,
      abs_of_pos (mul_pos (mul_pos hb₀ hb₁) hb₂)]
  have hL_det_ne : LinearMap.det (L : Space 3 →ₗ[ℝ] Space 3) ≠ 0 :=
    (LinearEquiv.isUnit_det' L).ne_zero
  have hM_det_ne : LinearMap.det M ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hM_det
    have hpos : 0 < |LinearMap.det (L : Space 3 →ₗ[ℝ] Space 3)| * (b₀ * b₁ * b₂) :=
      mul_pos (abs_pos.mpr hL_det_ne) (by positivity)
    linarith
  have hS_det : LinearMap.det S = (LinearMap.det M) ^ 2 := by
    have h1 := M.adjoint.normDet_sq
    rw [LinearMap.adjoint_adjoint] at h1
    have h2 : M.adjoint.normDet = |LinearMap.det M| := by
      rw [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs]
      have h3 : (M.adjoint).det = M.det := by
        let bstd := EuclideanSpace.basisFun (Fin 3) ℝ
        rw [← LinearMap.det_toMatrix bstd.toBasis, ← LinearMap.det_toMatrix bstd.toBasis,
          LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose]
        simp
      rw [h3]
    change (M.adjoint.normDet ^ 2) = LinearMap.det S at h1
    rw [h2, sq_abs] at h1
    exact h1.symm
  have hS_det_prod : LinearMap.det S = ev 0 * ev 1 * ev 2 := by
    rw [← LinearMap.det_toMatrix e.toBasis]
    have hmat : LinearMap.toMatrix e.toBasis e.toBasis S = Matrix.diagonal ev := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply, OrthonormalBasis.coe_toBasis]
      have h1 : S (e j) = ev j • e j := hS_symm.apply_eigenvectorBasis hrank j
      rw [h1, map_smul, Finsupp.smul_apply, ← OrthonormalBasis.coe_toBasis, Module.Basis.repr_self,
        Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
  have hev_pos : ∀ i : Fin 3, 0 < ev i := by
    intro i
    have hnn : 0 ≤ ev i := by rw [hev_eq i]; positivity
    have hne : ev i ≠ 0 := by
      intro h0
      have hprod0 : ev 0 * ev 1 * ev 2 = 0 := by
        match i with
        | ⟨0, _⟩ => change ev 0 = 0 at h0; simp [h0]
        | ⟨1, _⟩ => change ev 1 = 0 at h0; simp [h0]
        | ⟨2, _⟩ => change ev 2 = 0 at h0; simp [h0]
      rw [← hS_det_prod, hS_det] at hprod0
      exact hM_det_ne (sq_eq_zero_iff.mp hprod0)
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  let σ : Fin 3 → ℝ := fun i => Real.sqrt (ev i)
  have hσ_pos : ∀ i : Fin 3, 0 < σ i := fun i => Real.sqrt_pos.mpr (hev_pos i)
  have hσ_eq : ∀ i : Fin 3, σ i = ‖M.adjoint (e i)‖ := fun i => by
    dsimp [σ]; rw [hev_eq i, Real.sqrt_sq (norm_nonneg _)]
  let a : Fin 3 → ℝ := fun i => Real.sqrt 3 * σ i
  have ha_pos : ∀ i : Fin 3, 0 < a i := fun i => mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hσ_pos i)
  let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := e.repr.symm
  let mid_b : Space 3 := WithLp.toLp 2 fun i => bvec i / 2
  let mid_a : Space 3 := WithLp.toLp 2 fun i => a i / 2
  let y_c : Space 3 := Ut mid_b + y₀
  let x₀ : Space 3 := L y_c - U mid_a
  refine ⟨U, x₀, a 0, a 1, a 2, ha_pos 0, ha_pos 1, ha_pos 2, ?_, ?_⟩
  · rintro w ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    let y : Space 3 := WithLp.toLp 2 fun i => (z i - bvec i / 2) / bvec i
    have hy_coord : ∀ i : Fin 3, |y i| ≤ 1 / 2 := by
      intro i
      change |(z i - bvec i / 2) / bvec i| ≤ 1 / 2
      have hbi : 0 < bvec i := by fin_cases i <;> simpa [bvec]
      rw [abs_div, abs_of_pos hbi, div_le_iff₀ hbi, abs_le]
      match i with
      | ⟨0, _⟩ => dsimp [bvec]; constructor <;> linarith [hz.1.1, hz.1.2]
      | ⟨1, _⟩ => dsimp [bvec]; constructor <;> linarith [hz.2.1.1, hz.2.1.2]
      | ⟨2, _⟩ => dsimp [bvec]; constructor <;> linarith [hz.2.2.1, hz.2.2.2]
    have hy_norm : ‖y‖ ≤ Real.sqrt 3 / 2 := by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin 3, ‖y i‖ ^ 2 ≤ 3 / 4 := by
        have h1 : ∀ i : Fin 3, ‖y i‖ ^ 2 ≤ 1 / 4 := by
          intro i
          rw [Real.norm_eq_abs, sq_abs]
          have h := hy_coord i
          nlinarith [sq_abs (y i), abs_nonneg (y i)]
        calc ∑ i : Fin 3, ‖y i‖ ^ 2
            ≤ ∑ _i : Fin 3, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => h1 i
          _ = 3 / 4 := by norm_num
      calc Real.sqrt (∑ i : Fin 3, ‖y i‖ ^ 2)
          ≤ Real.sqrt (3 / 4) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 3 / 2 := by
            rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hz_eq : z = mid_b + D y := by
      ext i
      have hbi : bvec i ≠ 0 := by fin_cases i <;> simp [bvec] <;> positivity
      change z i = bvec i / 2 + bvec i * ((z i - bvec i / 2) / bvec i)
      rw [mul_div_cancel₀ _ hbi]
      ring
    have hL_diff : L (Ut z + y₀) - L y_c = M y := by
      rw [hz_eq]
      dsimp only [y_c, M, LinearMap.comp_apply]
      rw [map_add, map_add, map_add, map_add]
      change L (Ut mid_b) + L (Ut (D y)) + L y₀ - (L (Ut mid_b) + L y₀) = L (Ut (D y))
      abel
    let q : Space 3 := e.repr (M y) + mid_a
    refine ⟨q, ?_, ?_⟩
    · have hq_coord : ∀ i : Fin 3, q i ∈ Icc 0 (a i) := by
        intro i
        change (e.repr (M y)) i + a i / 2 ∈ Icc 0 (a i)
        rw [OrthonormalBasis.repr_apply_apply]
        have hinner : |⟪e i, M y⟫| ≤ a i / 2 := by
          rw [real_inner_comm, ← LinearMap.adjoint_inner_right]
          calc |⟪y, M.adjoint (e i)⟫|
              ≤ ‖y‖ * ‖M.adjoint (e i)‖ := abs_real_inner_le_norm _ _
            _ ≤ (Real.sqrt 3 / 2) * σ i := by rw [← hσ_eq i]; gcongr
            _ = a i / 2 := by dsimp [a]; ring
        have h := abs_le.mp hinner
        exact ⟨by linarith, by linarith⟩
      exact ⟨hq_coord 0, hq_coord 1, hq_coord 2⟩
    · dsimp [q, U, x₀]
      rw [map_add, LinearIsometryEquiv.symm_apply_apply]
      have : M y + e.repr.symm mid_a + (L y_c - e.repr.symm mid_a) = M y + L y_c := by abel
      rw [this, ← hL_diff]
      abel
  · have hprod_sq : (a 0 * a 1 * a 2) ^ 2 = 27 * (LinearMap.det M) ^ 2 := by
      dsimp [a, σ]
      have h0 : 0 ≤ ev 0 := (hev_pos 0).le
      have h1 : 0 ≤ ev 1 := (hev_pos 1).le
      have h2 : 0 ≤ ev 2 := (hev_pos 2).le
      calc (Real.sqrt 3 * Real.sqrt (ev 0) * (Real.sqrt 3 * Real.sqrt (ev 1)) * (Real.sqrt 3 * Real.sqrt (ev 2))) ^ 2
          = (Real.sqrt 3 ^ 2) ^ 3 * (Real.sqrt (ev 0) ^ 2 * Real.sqrt (ev 1) ^ 2 * Real.sqrt (ev 2) ^ 2) := by ring
        _ = 27 * (ev 0 * ev 1 * ev 2) := by
            rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt h0, Real.sq_sqrt h1, Real.sq_sqrt h2]
            norm_num
        _ = 27 * (LinearMap.det M) ^ 2 := by rw [← hS_det_prod, hS_det]
    have hprod_le : (a 0 * a 1 * a 2) ^ 2 ≤ (6 * |LinearMap.det M|) ^ 2 := by
      rw [hprod_sq, mul_pow, sq_abs]
      nlinarith [sq_nonneg (LinearMap.det M)]
    have hnn1 : 0 ≤ a 0 * a 1 * a 2 := by positivity
    have hnn2 : 0 ≤ 6 * |LinearMap.det M| := by positivity
    have hle : a 0 * a 1 * a 2 ≤ 6 * |LinearMap.det M| := by nlinarith
    rw [hM_det] at hle
    linarith

private lemma rescale_cell
    (δ θ η η' : ℝ) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hθ : 0 < θ) (hθ_le : θ ≤ 1 / 50)
    (T : Finset (Direction 3 × Space 3)) (hTne : T.Nonempty)
    (hcwaT : cwa δ (δ ^ (-η)) T)
    (u : Direction 3) (U : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (hUe2 : U (EuclideanSpace.single (2 : Fin 3) 1) = (u : Space 3))
    (lo₀ lo₁ : ℝ)
    (T_cell : Finset (Direction 3 × Space 3)) (hTsub : T_cell ⊆ T) (hTcne : T_cell.Nonempty)
    (V_cell : Set (Space 3)) (hVm : MeasurableSet V_cell)
    (hbd : ∀ p ∈ T_cell, ‖p.2‖ ≤ 2)
    (hdir : ∀ p ∈ T_cell, sPerp p.1 u ≤ 2 * θ)
    (hcol : ∀ p ∈ T_cell, tube δ p ⊆ U '' {z : Space 3 |
      z 0 ∈ Ico lo₀ (lo₀ + 12 * θ) ∧ z 1 ∈ Ico lo₁ (lo₁ + 12 * θ)})
    (hshade : ∀ p ∈ T_cell,
      ENNReal.ofReal (6 * (δ / (50 * θ)) ^ η' * δ ^ 2) ≤ volume (tube δ p ∩ V_cell)) :
    let δt := δ / (50 * θ)
    let K := 36 * (50 * θ) ^ 2 * δ ^ (-η) * (T.card : ℝ) / (T_cell.card : ℝ)
    ∃ (Ts : Finset (Direction 3 × Space 3)) (Vs : Set (Space 3)),
      MeasurableSet Vs ∧ Ts.Nonempty ∧ 1 ≤ K ∧
      (∀ p ∈ Ts, ‖p.2‖ ≤ 1) ∧ cwa δt K Ts ∧
      (∀ p ∈ Ts, ENNReal.ofReal (δt ^ η' * δt ^ 2) ≤ volume (tube δt p ∩ Vs)) ∧
      ENNReal.ofReal ((50 * θ) ^ 2) * volume Vs ≤ volume V_cell ∧
      (50 * θ) ^ 2 / K = (T_cell.card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) := by
  classical
  let δt : ℝ := δ / (50 * θ)
  let r : ℝ := 50 * θ
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_le1 : r ≤ 1 := by dsimp [r]; linarith
  let K : ℝ := 36 * r ^ 2 * δ ^ (-η) * (T.card : ℝ) / (T_cell.card : ℝ)
  let svec : Fin 3 → ℝ := ![r⁻¹, r⁻¹, (6 : ℝ)⁻¹]
  let svecInv : Fin 3 → ℝ := ![r, r, 6]
  let Alin : Space 3 ≃ₗ[ℝ] Space 3 :=
    { toFun := fun z => WithLp.toLp 2 fun i => svec i * z i
      invFun := fun z => WithLp.toLp 2 fun i => svecInv i * z i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm]
      left_inv := fun z => by
        ext i
        match i with
        | ⟨0, _⟩ => change r * (r⁻¹ * z 0) = z 0; rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
        | ⟨1, _⟩ => change r * (r⁻¹ * z 1) = z 1; rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
        | ⟨2, _⟩ => change (6 : ℝ) * ((6 : ℝ)⁻¹ * z 2) = z 2; ring
      right_inv := fun z => by
        ext i
        match i with
        | ⟨0, _⟩ => change r⁻¹ * (r * z 0) = z 0; rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
        | ⟨1, _⟩ => change r⁻¹ * (r * z 1) = z 1; rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
        | ⟨2, _⟩ => change (6 : ℝ)⁻¹ * ((6 : ℝ) * z 2) = z 2; ring }
  have hAlin_det : LinearMap.det (Alin : Space 3 →ₗ[ℝ] Space 3) = (6 * r ^ 2)⁻¹ := by
    let bstd := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [← LinearMap.det_toMatrix bstd.toBasis]
    have hmat : LinearMap.toMatrix bstd.toBasis bstd.toBasis (Alin : Space 3 →ₗ[ℝ] Space 3) =
        Matrix.diagonal svec := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      change (Alin (bstd j)) i = _
      simp only [Alin, bstd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        EuclideanSpace.basisFun_apply, PiLp.toLp_apply, PiLp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
    dsimp [svec]
    field_simp [hr_pos.ne']
  have hAlin_symm_det : LinearMap.det (Alin.symm : Space 3 →ₗ[ℝ] Space 3) = 6 * r ^ 2 := by
    have hmul := LinearEquiv.det_symm_mul_det Alin
    rw [hAlin_det] at hmul
    have hne : (6 * r ^ 2 : ℝ) ≠ 0 := by positivity
    calc LinearMap.det (Alin.symm : Space 3 →ₗ[ℝ] Space 3)
        = LinearMap.det (Alin.symm : Space 3 →ₗ[ℝ] Space 3) * (6 * r ^ 2)⁻¹ * (6 * r ^ 2) := by
          rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
      _ = 1 * (6 * r ^ 2) := by rw [hmul]
      _ = 6 * r ^ 2 := one_mul _
  let xc : Space 3 := WithLp.toLp 2 ![lo₀ + 6 * θ, lo₁ + 6 * θ, 0]
  let φ : Space 3 → Space 3 := fun x => Alin (U.symm x - xc)
  let φ_inv : Space 3 → Space 3 := fun y => U (Alin.symm y + xc)
  have hφ_left : ∀ x, φ_inv (φ x) = x := fun x => by
    dsimp [φ, φ_inv]
    rw [LinearEquiv.symm_apply_apply, sub_add_cancel, LinearIsometryEquiv.apply_symm_apply]
  have hφ_right : ∀ y, φ (φ_inv y) = y := fun y => by
    dsimp [φ, φ_inv]
    rw [LinearIsometryEquiv.symm_apply_apply, add_sub_cancel_right, LinearEquiv.apply_symm_apply]
  have hφ_inj : Function.Injective φ := Function.LeftInverse.injective hφ_left
  have hφ_vol : ∀ S : Set (Space 3),
      volume (φ '' S) = ENNReal.ofReal ((6 * r ^ 2)⁻¹) * volume S := by
    intro S
    have heq : φ '' S = (Alin : Space 3 →ₗ[ℝ] Space 3) ''
        ((fun z => z + (-xc)) '' ((U.symm.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3) '' S)) := by
      ext y
      simp only [mem_image, φ]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨U.symm x - xc, ⟨U.symm x, ⟨x, hx, rfl⟩, sub_eq_add_neg _ _⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, by simp [sub_eq_add_neg]⟩
    rw [heq, Measure.addHaar_image_linearMap, hAlin_det, abs_of_pos (by positivity),
      Set.image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap]
    have hUsym_det : |LinearMap.det (U.symm.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3)| = 1 := by
      have h1 := U.symm.toLinearIsometry.normDet_eq_one
      rw [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs] at h1
      exact h1
    rw [hUsym_det, ENNReal.ofReal_one, one_mul]
  let dirVec : Direction 3 → Space 3 := fun ω => Alin (U.symm (ω : Space 3))
  have hdirVec_bounds : ∀ p ∈ T_cell, 0 < ‖dirVec p.1‖ ∧ ‖dirVec p.1‖ ≤ 1 := by
    intro p hp
    let w : Space 3 := U.symm (p.1 : Space 3)
    have hw_norm : ‖w‖ = 1 := by dsimp [w]; rw [LinearIsometryEquiv.norm_map, dir_norm]
    have hw2_eq : w 2 = ⟪(p.1 : Space 3), (u : Space 3)⟫ := by
      have h1 : w 2 = ⟪w, EuclideanSpace.single (2 : Fin 3) 1⟫ := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [h1]
      dsimp [w]
      rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply, hUe2]
    have hsp := hdir p hp
    have hsq_sum : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1 := by
      have := congrArg (· ^ 2) hw_norm
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hperp_sq : (w 0) ^ 2 + (w 1) ^ 2 ≤ (2 * θ) ^ 2 := by
      have h1 : (w 0) ^ 2 + (w 1) ^ 2 = sPerp p.1 u ^ 2 := by
        rw [sPerp_sq, ← hw2_eq]; linarith
      rw [h1]
      exact pow_le_pow_left₀ (sPerp_nonneg _ _) hsp 2
    have hv_sq : ‖dirVec p.1‖ ^ 2 = ((w 0) ^ 2 + (w 1) ^ 2) / r ^ 2 + (w 2) ^ 2 / 36 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three]
      change |r⁻¹ * w 0| ^ 2 + |r⁻¹ * w 1| ^ 2 + |(6 : ℝ)⁻¹ * w 2| ^ 2 = _
      rw [sq_abs, sq_abs, sq_abs]
      ring
    have hw2_sq : 1 - (2 * θ) ^ 2 ≤ (w 2) ^ 2 := by linarith
    have hv_pos_sq : 0 < ‖dirVec p.1‖ ^ 2 := by
      rw [hv_sq]
      have h1 : 0 ≤ ((w 0) ^ 2 + (w 1) ^ 2) / r ^ 2 := by positivity
      have h2 : 0 < (w 2) ^ 2 / 36 := by nlinarith
      linarith
    have hv_le1_sq : ‖dirVec p.1‖ ^ 2 ≤ 1 := by
      rw [hv_sq]
      have h1 : ((w 0) ^ 2 + (w 1) ^ 2) / r ^ 2 ≤ (2 * θ) ^ 2 / (50 * θ) ^ 2 :=
        div_le_div_of_nonneg_right hperp_sq (sq_nonneg r)
      have h2 : (2 * θ) ^ 2 / (50 * θ) ^ 2 = 4 / 2500 := by field_simp [hθ.ne']; ring
      have h3 : (w 2) ^ 2 ≤ 1 := by nlinarith
      linarith
    exact ⟨by nlinarith [norm_nonneg (dirVec p.1)], by nlinarith [norm_nonneg (dirVec p.1)]⟩
  let mapDir : Direction 3 → Direction 3 := fun ω =>
    if h : dirVec ω ≠ 0 then
      ⟨‖dirVec ω‖⁻¹ • dirVec ω, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    else u
  let mapTube : Direction 3 × Space 3 → Direction 3 × Space 3 := fun p => (mapDir p.1, φ p.2)
  have hmap_inj : Set.InjOn mapTube (T_cell : Set (Direction 3 × Space 3)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    have hc : p₁.2 = p₂.2 := hφ_inj h2
    have hv1 : dirVec p₁.1 ≠ 0 := norm_ne_zero_iff.mp (hdirVec_bounds p₁ hp₁).1.ne'
    have hv2 : dirVec p₂.1 ≠ 0 := norm_ne_zero_iff.mp (hdirVec_bounds p₂ hp₂).1.ne'
    have hval := congrArg Subtype.val h1
    dsimp [mapDir] at hval
    rw [dif_pos hv1, dif_pos hv2] at hval
    have hback := congrArg (fun y => U (Alin.symm y)) hval
    dsimp [dirVec] at hback
    rw [map_smul, map_smul, map_smul, map_smul, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply] at hback
    have hnorm_eq := congrArg norm hback
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
      abs_norm, abs_norm, dir_norm, dir_norm, mul_one, mul_one] at hnorm_eq
    rw [hnorm_eq] at hback
    have hne : (‖dirVec p₂.1‖⁻¹ : ℝ) ≠ 0 := inv_ne_zero (hdirVec_bounds p₂ hp₂).1.ne'
    have hd_val : (p₁.1 : Space 3) = (p₂.1 : Space 3) := smul_right_injective (Space 3) hne hback
    exact Prod.ext (Subtype.ext hd_val) hc
  let Ts : Finset (Direction 3 × Space 3) := T_cell.image mapTube
  let Vs : Set (Space 3) := φ '' V_cell
  have hTs_card : Ts.card = T_cell.card := Finset.card_image_of_injOn hmap_inj
  have hφ_tube : ∀ p ∈ T_cell, φ '' (tube δ p) ⊆ tube δt (mapTube p) := by
    rintro p hp y ⟨x, ⟨t, ht, hdist⟩, rfl⟩
    have hv_bds := hdirVec_bounds p hp
    have hv_ne : dirVec p.1 ≠ 0 := norm_ne_zero_iff.mp hv_bds.1.ne'
    refine ⟨t * ‖dirVec p.1‖, ⟨mul_nonneg ht.1 hv_bds.1.le, by nlinarith [ht.2, hv_bds.2]⟩, ?_⟩
    let err : Space 3 := U.symm (x - (p.2 + t • (p.1 : Space 3)))
    have herr_norm : ‖err‖ ≤ δ := by
      dsimp [err]
      rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm]
      exact hdist
    have hdiff : φ x - ((mapTube p).2 + (t * ‖dirVec p.1‖) • ((mapTube p).1 : Space 3)) = Alin err := by
      dsimp [mapTube, mapDir]
      rw [dif_pos hv_ne]
      dsimp [φ, dirVec, err]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hv_bds.1.ne', mul_one,
        ← map_smul, ← map_add, ← map_sub]
      congr 1
      rw [map_sub, map_add, map_smul]
      abel
    rw [dist_eq_norm, hdiff]
    have hAlin_err : ‖Alin err‖ ^ 2 ≤ (‖err‖ / r) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three]
      change |r⁻¹ * err 0| ^ 2 + |r⁻¹ * err 1| ^ 2 + |(6 : ℝ)⁻¹ * err 2| ^ 2 ≤ _
      rw [sq_abs, sq_abs, sq_abs]
      have herr_sq : (err 0) ^ 2 + (err 1) ^ 2 + (err 2) ^ 2 = ‖err‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
      have hinv_le : ((6 : ℝ)⁻¹) ^ 2 ≤ (r⁻¹) ^ 2 := by
        have h1 : (6 : ℝ)⁻¹ ≤ r⁻¹ := by
          rw [inv_le_inv₀ (by norm_num : (0 : ℝ) < 6) hr_pos]; linarith
        exact pow_le_pow_left₀ (by positivity) h1 2
      have hterm : ((6 : ℝ)⁻¹ * err 2) ^ 2 ≤ (r⁻¹ * err 2) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
      calc (r⁻¹ * err 0) ^ 2 + (r⁻¹ * err 1) ^ 2 + ((6 : ℝ)⁻¹ * err 2) ^ 2
          ≤ (r⁻¹ * err 0) ^ 2 + (r⁻¹ * err 1) ^ 2 + (r⁻¹ * err 2) ^ 2 := by linarith
        _ = (r⁻¹) ^ 2 * ((err 0) ^ 2 + (err 1) ^ 2 + (err 2) ^ 2) := by ring
        _ = (r⁻¹) ^ 2 * ‖err‖ ^ 2 := by rw [herr_sq]
        _ = (‖err‖ / r) ^ 2 := by ring
    have hnorm_le : ‖Alin err‖ ≤ ‖err‖ / r := by
      have hrt := Real.sqrt_le_sqrt hAlin_err
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (div_nonneg (norm_nonneg _) hr_pos.le)] using hrt
    exact hnorm_le.trans (div_le_div_of_nonneg_right herr_norm hr_pos.le)
  refine ⟨Ts, Vs, ?_, hTcne.image _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpre : Vs = φ_inv ⁻¹' V_cell := by
      ext y
      simp only [Vs, mem_image, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; rwa [hφ_left]
      · intro hy; exact ⟨φ_inv y, hy, hφ_right y⟩
    rw [hpre]
    have hcont : Continuous φ_inv := by
      dsimp [φ_inv]
      exact U.continuous.comp ((Alin.symm.toContinuousLinearMap.continuous).add continuous_const)
    exact hVm.preimage hcont.measurable
  · let base : Space 3 := WithLp.toLp 2 ![lo₀, lo₁, -4]
    have hsub_P : ∀ p ∈ T_cell, tube δ p ⊆ prism U (U base) (12 * θ) (12 * θ) 8 := by
      intro p hp x hx
      have hcol_x := hcol p hp hx
      rcases hcol_x with ⟨z, ⟨hz0, hz1⟩, rfl⟩
      have hx_norm : ‖U z‖ ≤ 4 := by
        rcases hx with ⟨t, ht, hdist⟩
        have h1 : ‖U z‖ ≤ ‖p.2 + t • (p.1 : Space 3)‖ + ‖U z - (p.2 + t • (p.1 : Space 3))‖ :=
          norm_le_insert' _ _
        have h2 : ‖p.2 + t • (p.1 : Space 3)‖ ≤ ‖p.2‖ + ‖t • (p.1 : Space 3)‖ := norm_add_le _ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, dir_norm, mul_one] at h2
        rw [← dist_eq_norm] at h1
        linarith [hbd p hp, ht.2]
      have hz2 : |z 2| ≤ 4 := by
        have := (PiLp.norm_apply_le z 2).trans (by simpa [LinearIsometryEquiv.norm_map] using hx_norm)
        simpa [Real.norm_eq_abs] using this
      refine ⟨z - base, ?_, by simp only [map_sub, sub_add_cancel]⟩
      have hz2' := abs_le.mp hz2
      refine ⟨?_, ?_, ?_⟩
      · have hb0 : base 0 = lo₀ := rfl
        change z 0 - base 0 ∈ Icc 0 (12 * θ)
        rw [hb0]; exact ⟨by linarith [hz0.1], by linarith [hz0.2]⟩
      · have hb1 : base 1 = lo₁ := rfl
        change z 1 - base 1 ∈ Icc 0 (12 * θ)
        rw [hb1]; exact ⟨by linarith [hz1.1], by linarith [hz1.2]⟩
      · have hb2 : base 2 = -4 := rfl
        change z 2 - base 2 ∈ Icc 0 8
        rw [hb2]; exact ⟨by linarith [hz2'.1], by linarith [hz2'.2]⟩
    have hc := hcwaT U (U base) (12 * θ) (12 * θ) 8
      (mul_pos (by norm_num) hθ) (mul_pos (by norm_num) hθ) (by norm_num)
      T_cell hTsub hsub_P
    have hTc_pos : (0 : ℝ) < (T_cell.card : ℝ) := Nat.cast_pos.mpr hTcne.card_pos
    rw [one_le_div hTc_pos]
    have hvol_le : 12 * θ * (12 * θ) * 8 ≤ 36 * r ^ 2 := by
      dsimp [r]; have hsq : 0 ≤ θ ^ 2 := sq_nonneg θ; linarith
    calc (T_cell.card : ℝ)
        ≤ δ ^ (-η) * (12 * θ * (12 * θ) * 8) * (T.card : ℝ) := hc
      _ ≤ δ ^ (-η) * (36 * r ^ 2) * (T.card : ℝ) := by
            have h1 : 0 ≤ δ ^ (-η) := Real.rpow_nonneg hδ.le _
            have h2 : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_le h1) h2
      _ = 36 * (50 * θ) ^ 2 * δ ^ (-η) * (T.card : ℝ) := by dsimp [r]; ring
  · intro pt hpt
    rcases Finset.mem_image.mp hpt with ⟨p, hp, rfl⟩
    have hp2_mem : p.2 ∈ tube δ p := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hδ.le]⟩
    rcases hcol p hp hp2_mem with ⟨z, ⟨hz0, hz1⟩, hUz⟩
    have hzp : U.symm p.2 = z := by rw [← hUz, LinearIsometryEquiv.symm_apply_apply]
    have hz_norm : ‖z‖ ≤ 2 := by
      rw [← hzp, LinearIsometryEquiv.norm_map]; exact hbd p hp
    have hz2_le : |z 2| ≤ 2 := by
      have := (PiLp.norm_apply_le z 2).trans hz_norm
      simpa [Real.norm_eq_abs] using this
    let w : Space 3 := φ p.2
    have hw_eq : w = Alin (z - xc) := by dsimp [w, φ]; rw [hzp]
    have hxc0 : xc 0 = lo₀ + 6 * θ := rfl
    have hxc1 : xc 1 = lo₁ + 6 * θ := rfl
    have hxc2 : xc 2 = 0 := rfl
    have hw0 : w 0 = r⁻¹ * (z 0 - (lo₀ + 6 * θ)) := by rw [hw_eq]; change svec 0 * (z 0 - xc 0) = _; rw [hxc0]; rfl
    have hw1 : w 1 = r⁻¹ * (z 1 - (lo₁ + 6 * θ)) := by rw [hw_eq]; change svec 1 * (z 1 - xc 1) = _; rw [hxc1]; rfl
    have hw2 : w 2 = (6 : ℝ)⁻¹ * z 2 := by rw [hw_eq]; change svec 2 * (z 2 - xc 2) = _; rw [hxc2, sub_zero]; rfl
    have h0 : |z 0 - (lo₀ + 6 * θ)| ≤ 6 * θ := abs_le.mpr ⟨by linarith [hz0.1], by linarith [hz0.2]⟩
    have h1 : |z 1 - (lo₁ + 6 * θ)| ≤ 6 * θ := abs_le.mpr ⟨by linarith [hz1.1], by linarith [hz1.2]⟩
    have h0abs : |w 0| ≤ 6 / 50 := by
      rw [hw0, abs_mul, abs_inv, abs_of_pos hr_pos, inv_mul_eq_div, div_le_iff₀ hr_pos]
      dsimp [r]; linarith
    have h1abs : |w 1| ≤ 6 / 50 := by
      rw [hw1, abs_mul, abs_inv, abs_of_pos hr_pos, inv_mul_eq_div, div_le_iff₀ hr_pos]
      dsimp [r]; linarith
    have h2abs : |w 2| ≤ 2 / 6 := by
      rw [hw2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6⁻¹)]; linarith
    have h0sq : |w 0| ^ 2 ≤ (6 / 50 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0abs 2
    have h1sq : |w 1| ^ 2 ≤ (6 / 50 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1abs 2
    have h2sq : |w 2| ^ 2 ≤ (2 / 6 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2abs 2
    have hnorm_sq : ‖w‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three]
      simp only [Real.norm_eq_abs]
      linarith
    change ‖w‖ ≤ 1
    have hrt := Real.sqrt_le_sqrt hnorm_sq
    simpa [Real.sqrt_sq (norm_nonneg w)] using hrt
  · intro Ut y₀ b₀ b₁ b₂ hb₀ hb₁ hb₂ Ts' hTs'sub hTs'in
    let T' : Finset (Direction 3 × Space 3) := T_cell.filter (fun p => mapTube p ∈ Ts')
    have hT'_card : T'.card = Ts'.card := by
      have himg : T'.image mapTube = Ts' := by
        ext pt
        simp only [Finset.mem_image, T', Finset.mem_filter]
        constructor
        · rintro ⟨p, ⟨_, hp'⟩, rfl⟩; exact hp'
        · intro hpt
          rcases Finset.mem_image.mp (hTs'sub hpt) with ⟨p, hp, rfl⟩
          exact ⟨p, ⟨hp, hpt⟩, rfl⟩
      rw [← himg]
      exact (Finset.card_image_of_injOn (hmap_inj.mono (Finset.filter_subset _ _))).symm
    let L : Space 3 ≃ₗ[ℝ] Space 3 := Alin.symm.trans U.toLinearEquiv
    obtain ⟨U', x₀', a₀, a₁, a₂, ha₀, ha₁, ha₂, hLsub, hLvol⟩ :=
      linear_image_prism_subset L Ut y₀ b₀ b₁ b₂ hb₀ hb₁ hb₂
    have hLdet : |LinearMap.det (L : Space 3 →ₗ[ℝ] Space 3)| = 6 * r ^ 2 := by
      have hcomp : (L : Space 3 →ₗ[ℝ] Space 3) =
          (U.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3) ∘ₗ (Alin.symm : Space 3 →ₗ[ℝ] Space 3) := rfl
      rw [hcomp, LinearMap.det_comp, abs_mul]
      have hUdet : |LinearMap.det (U.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3)| = 1 := by
        have h1 := U.toLinearIsometry.normDet_eq_one
        rw [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs] at h1
        exact h1
      rw [hUdet, one_mul, hAlin_symm_det, abs_of_pos (mul_pos (by norm_num) (sq_pos_of_pos hr_pos))]
    have hT'_in : ∀ p ∈ T', tube δ p ⊆ prism U' (x₀' + U xc) a₀ a₁ a₂ := by
      intro p hp x hx
      have hp_cell : p ∈ T_cell := (Finset.mem_filter.mp hp).1
      have hp_in : mapTube p ∈ Ts' := (Finset.mem_filter.mp hp).2
      have hφx : φ x ∈ prism Ut y₀ b₀ b₁ b₂ := hTs'in (mapTube p) hp_in (hφ_tube p hp_cell ⟨x, hx, rfl⟩)
      have hLx : L (φ x) ∈ prism U' x₀' a₀ a₁ a₂ := hLsub ⟨φ x, hφx, rfl⟩
      rcases hLx with ⟨z, hz, hzx⟩
      refine ⟨z, hz, ?_⟩
      have hxeq : x = L (φ x) + U xc := by
        have := hφ_left x
        dsimp [φ_inv, L] at this ⊢
        rw [map_add] at this
        exact this.symm
      dsimp only at hzx ⊢
      rw [hxeq, ← hzx, add_assoc]
    have hc := hcwaT U' (x₀' + U xc) a₀ a₁ a₂ ha₀ ha₁ ha₂ T'
      ((Finset.filter_subset _ _).trans hTsub) hT'_in
    rw [hT'_card] at hc
    rw [hLdet] at hLvol
    have hTc_pos : (0 : ℝ) < (T_cell.card : ℝ) := Nat.cast_pos.mpr hTcne.card_pos
    calc (Ts'.card : ℝ)
        ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ) := hc
      _ ≤ δ ^ (-η) * (6 * (6 * r ^ 2) * (b₀ * b₁ * b₂)) * (T.card : ℝ) := by
            have h1 : 0 ≤ δ ^ (-η) := Real.rpow_nonneg hδ.le _
            have h2 : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLvol h1) h2
      _ = (36 * (50 * θ) ^ 2 * δ ^ (-η) * (T.card : ℝ) / (T_cell.card : ℝ)) * (b₀ * b₁ * b₂) * (Ts.card : ℝ) := by
            rw [hTs_card]; dsimp [r]
            have hne : (T_cell.card : ℝ) ≠ 0 := hTc_pos.ne'
            rw [show 36 * (50 * θ) ^ 2 * δ ^ (-η) * (T.card : ℝ) / (T_cell.card : ℝ) * (b₀ * b₁ * b₂) * (T_cell.card : ℝ) =
              ((T_cell.card : ℝ) / (T_cell.card : ℝ)) *
                (δ ^ (-η) * (6 * (6 * (50 * θ) ^ 2) * (b₀ * b₁ * b₂)) * (T.card : ℝ)) by ring,
              div_self hne, one_mul]
  · intro pt hpt
    rcases Finset.mem_image.mp hpt with ⟨p, hp, rfl⟩
    have hsub : φ '' (tube δ p ∩ V_cell) ⊆ tube δt (mapTube p) ∩ Vs := by
      rintro y ⟨x, ⟨hxt, hxv⟩, rfl⟩
      exact ⟨hφ_tube p hp ⟨x, hxt, rfl⟩, ⟨x, hxv, rfl⟩⟩
    have h6r_nn : 0 ≤ (6 * r ^ 2)⁻¹ := inv_nonneg.mpr (mul_nonneg (by norm_num) (sq_nonneg _))
    calc ENNReal.ofReal ((δ / (50 * θ)) ^ η' * (δ / (50 * θ)) ^ 2)
        = ENNReal.ofReal ((6 * r ^ 2)⁻¹ * (6 * (δ / (50 * θ)) ^ η' * δ ^ 2)) := by
            congr 1; dsimp [r]; ring
      _ = ENNReal.ofReal ((6 * r ^ 2)⁻¹) * ENNReal.ofReal (6 * (δ / (50 * θ)) ^ η' * δ ^ 2) :=
            ENNReal.ofReal_mul h6r_nn
      _ ≤ ENNReal.ofReal ((6 * r ^ 2)⁻¹) * volume (tube δ p ∩ V_cell) := by
            gcongr; exact hshade p hp
      _ = volume (φ '' (tube δ p ∩ V_cell)) := (hφ_vol _).symm
      _ ≤ volume (tube δt (mapTube p) ∩ Vs) := measure_mono hsub
  · rw [hφ_vol V_cell, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
    have hfac : (50 * θ) ^ 2 * (6 * r ^ 2)⁻¹ = 1 / 6 := by
      dsimp [r]
      have hne : (50 * θ) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hθ.ne')
      rw [show (50 * θ) ^ 2 * (6 * (50 * θ) ^ 2)⁻¹ = ((50 * θ) ^ 2 / (50 * θ) ^ 2) * (1 / 6) by ring,
        div_self hne, one_mul]
    rw [hfac]
    calc ENNReal.ofReal (1 / 6) * volume V_cell
        ≤ 1 * volume V_cell := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
      _ = volume V_cell := one_mul _
  · have hTc_pos : (0 : ℝ) < (T_cell.card : ℝ) := Nat.cast_pos.mpr hTcne.card_pos
    have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
    have hrpow : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδ.le η
    have hd_pos : 0 < δ ^ η := Real.rpow_pos_of_pos hδ η
    have hne_r : (50 * θ) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hθ.ne')
    have hne_tc : (T_cell.card : ℝ) ≠ 0 := hTc_pos.ne'
    have hne_t : (T.card : ℝ) ≠ 0 := hT_pos.ne'
    have hne_d : δ ^ η ≠ 0 := hd_pos.ne'
    have hden_ne : 36 * (50 * θ) ^ 2 * (δ ^ η)⁻¹ * (T.card : ℝ) / (T_cell.card : ℝ) ≠ 0 := by
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hne_r) (inv_ne_zero hne_d)) hne_t) hne_tc
    rw [hrpow, div_eq_div_iff hden_ne (mul_ne_zero (by norm_num) hne_t)]
    rw [show (T_cell.card : ℝ) * δ ^ η * (36 * (50 * θ) ^ 2 * (δ ^ η)⁻¹ * (T.card : ℝ) / (T_cell.card : ℝ)) =
      ((T_cell.card : ℝ) / (T_cell.card : ℝ)) * (δ ^ η * (δ ^ η)⁻¹) * ((50 * θ) ^ 2 * (36 * (T.card : ℝ))) by ring,
      div_self hne_tc, mul_inv_cancel₀ hne_d, one_mul, one_mul]

-- 1D 2-shift covering lemma
private lemma exists_shift_1d (W r c : ℝ) (hW : 0 < W) (_hr : 0 ≤ r) (hrW : r < W / 4) :
    ∃ (s : Fin 2) (a : ℤ),
      Icc (c - r) (c + r) ⊆
        Ico ((s.val : ℝ) * (W / 2) + (a : ℝ) * W) ((s.val : ℝ) * (W / 2) + (a : ℝ) * W + W) := by
  let b : ℤ := Int.floor ((c + W / 4) / (W / 2))
  have hb1 : (b : ℝ) ≤ (c + W / 4) / (W / 2) := Int.floor_le _
  have hb2 : (c + W / 4) / (W / 2) < (b : ℝ) + 1 := Int.lt_floor_add_one _
  have hW2 : 0 < W / 2 := by linarith
  rw [le_div_iff₀ hW2] at hb1
  rw [div_lt_iff₀ hW2] at hb2
  let a : ℤ := b / 2
  by_cases hrem : b % 2 = 0
  · have hbeq : b = 2 * a := by omega
    have hbeqR : (b : ℝ) = 2 * (a : ℝ) := by exact_mod_cast hbeq
    rw [hbeqR] at hb1 hb2
    refine ⟨1, a - 1, fun x hx => ?_⟩
    simp only [Fin.val_one, Nat.cast_one, one_mul, Int.cast_sub, Int.cast_one, mem_Ico]
    constructor <;> linarith [hx.1, hx.2]
  · have hbeq : b = 2 * a + 1 := by omega
    have hbeqR : (b : ℝ) = 2 * (a : ℝ) + 1 := by exact_mod_cast hbeq
    rw [hbeqR] at hb1 hb2
    refine ⟨0, a, fun x hx => ?_⟩
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, mem_Ico]
    constructor <;> linarith [hx.1, hx.2]

-- Measurability of narrow cap set
private lemma measurableSet_capSet (δ θ : ℝ) (T : Finset (Direction 3 × Space 3))
    (u : Direction 3) {Nset : Set (Space 3)} (hN : MeasurableSet Nset) :
    MeasurableSet (open Classical in
      {x ∈ Nset | (T.filter fun p => x ∈ tube δ p).card <
        2 * ((T.filter fun p => sPerp p.1 u ≤ 2 * θ).filter fun p => x ∈ tube δ p).card}) := by
  classical
  let Tk : Finset (Direction 3 × Space 3) := T.filter fun p => sPerp p.1 u ≤ 2 * θ
  let good : Finset (Finset (Direction 3 × Space 3)) :=
    T.powerset.filter fun A => A.card < 2 * (A.filter fun p => sPerp p.1 u ≤ 2 * θ).card
  let cell : Finset (Direction 3 × Space 3) → Set (Space 3) := fun A =>
    (⋂ p ∈ A, tube δ p) ∩ (⋂ p ∈ T \ A, (tube δ p)ᶜ)
  have heq : {x ∈ Nset | (T.filter fun p => x ∈ tube δ p).card <
      2 * (Tk.filter fun p => x ∈ tube δ p).card} = Nset ∩ ⋃ A ∈ good, cell A := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, exists_prop]
    have hfilt : (Tk.filter fun p => x ∈ tube δ p) =
        (T.filter fun p => x ∈ tube δ p).filter (fun p => sPerp p.1 u ≤ 2 * θ) := by
      ext p; simp only [Tk, Finset.mem_filter]; tauto
    constructor
    · rintro ⟨hxN, hlt⟩
      refine ⟨hxN, T.filter (fun p => x ∈ tube δ p), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        rwa [← hfilt]
      · refine ⟨?_, ?_⟩
        · simp only [mem_iInter]
          intro p hp; exact (Finset.mem_filter.mp hp).2
        · simp only [mem_iInter, mem_compl_iff]
          intro p hp hxp
          have hmem := Finset.mem_sdiff.mp hp
          exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hxp⟩)
    · rintro ⟨hxN, A, hAgood, hxA, hxNA⟩
      have hAeq : A = T.filter (fun p => x ∈ tube δ p) := by
        have hAsub : A ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hAgood).1
        ext p
        simp only [Finset.mem_filter]
        constructor
        · intro hpA; exact ⟨hAsub hpA, (mem_iInter₂.mp hxA) p hpA⟩
        · rintro ⟨hpT, hpx⟩
          by_contra hpNA
          exact (mem_iInter₂.mp hxNA) p (Finset.mem_sdiff.mpr ⟨hpT, hpNA⟩) hpx
      refine ⟨hxN, ?_⟩
      have hprop := (Finset.mem_filter.mp hAgood).2
      rw [hAeq, ← hfilt] at hprop
      exact hprop
  change MeasurableSet {x ∈ Nset | (T.filter fun p => x ∈ tube δ p).card <
      2 * (Tk.filter fun p => x ∈ tube δ p).card}
  rw [heq]
  refine hN.inter (Finset.measurableSet_biUnion good fun A _ => ?_)
  refine (Finset.measurableSet_biInter A fun p _ => measurableSet_tube δ p).inter ?_
  exact Finset.measurableSet_biInter (T \ A) fun p _ => (measurableSet_tube δ p).compl

private lemma ennreal_le_of_mul_le {c : ℝ} {a b : ℝ≥0∞} (hc : 0 < c)
    (h : ENNReal.ofReal c * a ≤ ENNReal.ofReal c * b) : a ≤ b := by
  have h1 : ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * a) ≤
      ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * b) := by gcongr
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
    inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul, one_mul] at h1
  exact h1

-- Step A: Disjoint measurable partition of Nset across direction caps
private lemma narrow_cap_step
    (δ θ η : ℝ) (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3))
    (hVmeas : MeasurableSet V)
    (hN_int : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤
      ∫⁻ x in V \ (open Classical in {x ∈ V | ∀ p₀ ∈ T, x ∈ tube δ p₀ →
        2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ θ).card ≤
          (T.filter fun p => x ∈ tube δ p).card}),
        ∑ p ∈ T, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x)
    (M : ℕ) (u : Fin M → Direction 3)
    (hcov : ∀ ω : Direction 3, ∃ k : Fin M, sPerp ω (u k) ≤ θ) :
    ∃ Vk : Fin M → Set (Space 3),
      (∀ k, MeasurableSet (Vk k)) ∧
      (∀ k, Vk k ⊆ V) ∧
      Pairwise (Function.onFun Disjoint Vk) ∧
      ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 4) ≤
        ∑ k : Fin M, ∑ p ∈ (open Classical in T.filter fun p => sPerp p.1 (u k) ≤ 2 * θ),
          volume (tube δ p ∩ Vk k) := by
  classical
  let Bset : Set (Space 3) :=
    {x ∈ V | ∀ p₀ ∈ T, x ∈ tube δ p₀ →
      2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ θ).card ≤
        (T.filter fun p => x ∈ tube δ p).card}
  let Nset : Set (Space 3) := V \ Bset
  have hBmeas : MeasurableSet Bset := measurableSet_broadSet δ θ T hVmeas
  have hNmeas : MeasurableSet Nset := hVmeas.diff hBmeas
  let Tk : Fin M → Finset (Direction 3 × Space 3) :=
    fun k => T.filter fun p => sPerp p.1 (u k) ≤ 2 * θ
  let Ek : Fin M → Set (Space 3) := fun k =>
    {x ∈ Nset | (T.filter fun p => x ∈ tube δ p).card <
      2 * ((Tk k).filter fun p => x ∈ tube δ p).card}
  have hEk_meas : ∀ k, MeasurableSet (Ek k) := fun k =>
    measurableSet_capSet δ θ T (u k) hNmeas
  have hEk_cover : Nset ⊆ ⋃ k : Fin M, Ek k := by
    intro x hxN
    have hxV : x ∈ V := hxN.1
    have hxNB : x ∉ Bset := hxN.2
    have hnot : ¬ (∀ p₀ ∈ T, x ∈ tube δ p₀ →
        2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ θ).card ≤
          (T.filter fun p => x ∈ tube δ p).card) := fun h => hxNB ⟨hxV, h⟩
    push Not at hnot
    obtain ⟨p₀, hp₀T, hp₀x, hlt⟩ := hnot
    obtain ⟨k, hk⟩ := hcov p₀.1
    refine mem_iUnion.mpr ⟨k, hxN, ?_⟩
    have hsub : (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ θ) ⊆
        (Tk k).filter fun p => x ∈ tube δ p := by
      intro p hp
      obtain ⟨hpT, hpx, hsp⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, ?_⟩, hpx⟩
      calc sPerp p.1 (u k)
          ≤ sPerp p.1 p₀.1 + sPerp p₀.1 (u k) := sPerp_triangle p.1 p₀.1 (u k)
        _ = sPerp p₀.1 p.1 + sPerp p₀.1 (u k) := by rw [sPerp_symm p.1 p₀.1]
        _ ≤ θ + θ := add_le_add hsp hk
        _ = 2 * θ := by ring
    have hcard_le := Finset.card_le_card hsub
    omega
  let Vk : Fin M → Set (Space 3) := fun k => Ek k \ ⋃ (j : Fin M) (_ : j < k), Ek j
  have hVk_meas : ∀ k, MeasurableSet (Vk k) := fun k =>
    (hEk_meas k).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hEk_meas j)
  have hVk_sub_Ek : ∀ k, Vk k ⊆ Ek k := fun k => sdiff_subset
  have hVk_sub_V : ∀ k, Vk k ⊆ V := fun k _ hx => (hx.1.1).1
  have hVk_disj : Pairwise (Function.onFun Disjoint Vk) := by
    intro i j hij
    change Disjoint (Vk i) (Vk j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact hxi.2 (mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  have hVk_union : (⋃ k : Fin M, Vk k) = Nset := by
    apply Subset.antisymm
    · exact iUnion_subset fun k _ hx => hx.1.1
    · intro x hxN
      have hne : (Finset.univ.filter fun k : Fin M => x ∈ Ek k).Nonempty := by
        obtain ⟨k, hk⟩ := mem_iUnion.mp (hEk_cover hxN)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      obtain ⟨k₀, hk₀, hmin⟩ := (Finset.univ.filter fun k : Fin M => x ∈ Ek k).exists_min_image
        (fun k => k.val) hne
      refine mem_iUnion.mpr ⟨k₀, (Finset.mem_filter.mp hk₀).2, ?_⟩
      intro hmem
      obtain ⟨j, hjlt, hxj⟩ := mem_iUnion₂.mp hmem
      have hle := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩)
      exact not_lt_of_ge hle hjlt
  let mult : Space 3 → ℝ≥0∞ := fun x =>
    ∑ p ∈ T, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x
  refine ⟨Vk, hVk_meas, hVk_sub_V, hVk_disj, ?_⟩
  have hsplit : ∫⁻ x in Nset, mult x = ∑ k : Fin M, ∫⁻ x in Vk k, mult x := by
    rw [← hVk_union, lintegral_iUnion hVk_meas hVk_disj, tsum_fintype]
  have hterm : ∀ k : Fin M,
      ∫⁻ x in Vk k, mult x ≤ 2 * ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) := by
    intro k
    have hpt : ∀ x ∈ Vk k,
        mult x ≤ 2 * ∑ p ∈ Tk k, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x := by
      intro x hx
      have hlt : (T.filter fun p => x ∈ tube δ p).card <
          2 * ((Tk k).filter fun p => x ∈ tube δ p).card := (hVk_sub_Ek k hx).2
      have hsum_card : ∀ (A : Finset (Direction 3 × Space 3)),
          ∑ p ∈ A, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x =
            ((A.filter fun p => x ∈ tube δ p).card : ℝ≥0∞) := by
        intro A
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hxp : x ∈ tube δ p
        · simp [hxp]
        · simp [hxp]
      dsimp [mult]
      rw [hsum_card T, hsum_card (Tk k)]
      have hle_nat : (T.filter fun p => x ∈ tube δ p).card ≤
          2 * ((Tk k).filter fun p => x ∈ tube δ p).card := hlt.le
      exact_mod_cast hle_nat
    calc ∫⁻ x in Vk k, mult x
        ≤ ∫⁻ x in Vk k, (2 * ∑ p ∈ Tk k, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x) :=
          setLIntegral_mono' (hVk_meas k) hpt
      _ = 2 * ∫⁻ x in Vk k, ∑ p ∈ Tk k, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x :=
          lintegral_const_mul 2 (Finset.measurable_sum _ fun p _ =>
            measurable_const.indicator (measurableSet_myTube δ p))
      _ = 2 * ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) := by
          congr 1
          rw [lintegral_finsetSum (Tk k)
            (f := fun p x => (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x)
            (fun p _ => measurable_const.indicator (measurableSet_myTube δ p))]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [lintegral_indicator_one (measurableSet_myTube δ p),
            Measure.restrict_apply (measurableSet_myTube δ p)]
  have h2S : ENNReal.ofReal 2 * ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 4) ≤
      ENNReal.ofReal 2 * ∑ k : Fin M, ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) := by
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 4) =
        (T.card : ℝ) * (δ ^ η * δ ^ 2) / 2 by ring, ← h2eq]
    calc ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2)
        ≤ ∫⁻ x in Nset, mult x := hN_int
      _ = ∑ k : Fin M, ∫⁻ x in Vk k, mult x := hsplit
      _ ≤ ∑ k : Fin M, 2 * ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = 2 * ∑ k : Fin M, ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) := (Finset.mul_sum _ _ _).symm
  exact ennreal_le_of_mul_le (by norm_num : (0 : ℝ) < 2) h2S

-- Step B: 4-shift grid pigeonholing for each direction k
private lemma grid_shift_step
    (δ θ : ℝ) (hδ : 0 < δ) (hθ : 0 < θ) (hδ_lt_θ : δ < θ)
    (u : Direction 3) (Tk : Finset (Direction 3 × Space 3)) (Vk : Set (Space 3))
    (hTk_dir : ∀ p ∈ Tk, sPerp p.1 u ≤ 2 * θ) :
    ∃ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (s : Fin 2 × Fin 2),
      U (EuclideanSpace.single (2 : Fin 3) 1) = (u : Space 3) ∧
      let W : ℝ := 12 * θ
      let lo : Fin 2 → ℤ → ℝ := fun si a => (si.val : ℝ) * (W / 2) + (a : ℝ) * W
      let col : (ℤ × ℤ) → Set (Space 3) := fun ab =>
        U '' {z : Space 3 | z 0 ∈ Ico (lo s.1 ab.1) (lo s.1 ab.1 + W) ∧
          z 1 ∈ Ico (lo s.2 ab.2) (lo s.2 ab.2 + W)}
      (∀ ab, MeasurableSet (col ab)) ∧
      Pairwise (Function.onFun Disjoint col) ∧
      ∑ p ∈ Tk, volume (tube δ p ∩ Vk) ≤
        4 * ∑ p ∈ (open Classical in Tk.filter fun p => ∃ ab : ℤ × ℤ, tube δ p ⊆ col ab),
          volume (tube δ p ∩ Vk) := by
  classical
  let W : ℝ := 12 * θ
  have hW_pos : 0 < W := by dsimp [W]; positivity
  obtain ⟨U, hUe2⟩ := exists_frame_with_e2 u
  let lo : Fin 2 → ℤ → ℝ := fun si a => (si.val : ℝ) * (W / 2) + (a : ℝ) * W
  let colS : (Fin 2 × Fin 2) → (ℤ × ℤ) → Set (Space 3) := fun s ab =>
    U '' {z : Space 3 | z 0 ∈ Ico (lo s.1 ab.1) (lo s.1 ab.1 + W) ∧
      z 1 ∈ Ico (lo s.2 ab.2) (lo s.2 ab.2 + W)}
  have hcol_meas : ∀ s ab, MeasurableSet (colS s ab) := by
    intro s ab
    have hpre : colS s ab = U.symm ⁻¹'
        {z : Space 3 | z 0 ∈ Ico (lo s.1 ab.1) (lo s.1 ab.1 + W) ∧
          z 1 ∈ Ico (lo s.2 ab.2) (lo s.2 ab.2 + W)} := by
      ext x
      simp only [colS, mem_image, mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩; simpa using hz
      · intro hx; exact ⟨U.symm x, hx, by simp⟩
    rw [hpre]
    have hset : MeasurableSet {z : Space 3 | z 0 ∈ Ico (lo s.1 ab.1) (lo s.1 ab.1 + W) ∧
        z 1 ∈ Ico (lo s.2 ab.2) (lo s.2 ab.2 + W)} := by
      have hm0 : Measurable (fun z : Space 3 => z 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3)).measurable
      have hm1 : Measurable (fun z : Space 3 => z 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (1 : Fin 3)).measurable
      exact (measurableSet_Ico.preimage hm0).inter (measurableSet_Ico.preimage hm1)
    exact hset.preimage U.symm.continuous.measurable
  have hcol_disj : ∀ s, Pairwise (Function.onFun Disjoint (colS s)) := by
    intro s ab₁ ab₂ hne
    change Disjoint (colS s ab₁) (colS s ab₂)
    rw [Set.disjoint_left]
    rintro x ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hzeq⟩
    have hz : z₁ = z₂ := U.injective hzeq.symm
    subst hz
    have h1d : ∀ (si : Fin 2) (a₁ a₂ : ℤ) (y : ℝ),
        y ∈ Ico (lo si a₁) (lo si a₁ + W) → y ∈ Ico (lo si a₂) (lo si a₂ + W) → a₁ = a₂ := by
      intro si a₁ a₂ y h₁ h₂
      have hlt1 : (a₁ : ℝ) < (a₂ : ℝ) + 1 := by
        have hmul : (a₁ : ℝ) * W < ((a₂ : ℝ) + 1) * W := by
          dsimp [lo] at h₁ h₂; linarith [h₁.1, h₂.2]
        exact lt_of_mul_lt_mul_right hmul hW_pos.le
      have hlt2 : (a₂ : ℝ) < (a₁ : ℝ) + 1 := by
        have hmul : (a₂ : ℝ) * W < ((a₁ : ℝ) + 1) * W := by
          dsimp [lo] at h₁ h₂; linarith [h₂.1, h₁.2]
        exact lt_of_mul_lt_mul_right hmul hW_pos.le
      have hle1 : a₁ ≤ a₂ := Int.lt_add_one_iff.mp (by exact_mod_cast hlt1)
      have hle2 : a₂ ≤ a₁ := Int.lt_add_one_iff.mp (by exact_mod_cast hlt2)
      omega
    exact hne (Prod.ext (h1d s.1 ab₁.1 ab₂.1 (z₁ 0) hz₁.1 hz₂.1)
      (h1d s.2 ab₁.2 ab₂.2 (z₁ 1) hz₁.2 hz₂.2))
  have htube_shift : ∀ p ∈ Tk, ∃ (s : Fin 2 × Fin 2) (ab : ℤ × ℤ), tube δ p ⊆ colS s ab := by
    intro p hp
    have hsp : sPerp p.1 u ≤ 2 * θ := hTk_dir p hp
    let w : Space 3 := U.symm (p.1 : Space 3)
    have hw_norm : ‖w‖ = 1 := by dsimp [w]; rw [LinearIsometryEquiv.norm_map, dir_norm]
    have hw2_eq : w 2 = ⟪(p.1 : Space 3), (u : Space 3)⟫ := by
      have h1 : w 2 = ⟪w, EuclideanSpace.single (2 : Fin 3) 1⟫ := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [h1]; dsimp [w]
      rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply, hUe2]
    have hsq_sum : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1 := by
      have := congrArg (· ^ 2) hw_norm
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hperp_sq : (w 0) ^ 2 + (w 1) ^ 2 ≤ (2 * θ) ^ 2 := by
      have h1 : (w 0) ^ 2 + (w 1) ^ 2 = sPerp p.1 u ^ 2 := by
        rw [sPerp_sq, ← hw2_eq]; linarith
      rw [h1]; exact pow_le_pow_left₀ (sPerp_nonneg _ _) hsp 2
    have hw0 : |w 0| ≤ 2 * θ := by
      have hsq0 : (w 0) ^ 2 ≤ (2 * θ) ^ 2 := by linarith [sq_nonneg (w 1)]
      have hrt := Real.sqrt_le_sqrt hsq0
      simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * θ)] using hrt
    have hw1 : |w 1| ≤ 2 * θ := by
      have hsq1 : (w 1) ^ 2 ≤ (2 * θ) ^ 2 := by linarith [sq_nonneg (w 0)]
      have hrt := Real.sqrt_le_sqrt hsq1
      simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * θ)] using hrt
    let c : Space 3 := U.symm p.2
    have hr_lt : 2 * θ + δ < W / 4 := by dsimp [W]; linarith
    obtain ⟨s0, a0, h0⟩ := exists_shift_1d W (2 * θ + δ) (c 0) hW_pos (by positivity) hr_lt
    obtain ⟨s1, a1, h1⟩ := exists_shift_1d W (2 * θ + δ) (c 1) hW_pos (by positivity) hr_lt
    refine ⟨(s0, s1), (a0, a1), fun x hx => ?_⟩
    rcases hx with ⟨t, ht, hdist⟩
    let z : Space 3 := U.symm x
    have hz_err : ‖z - (c + t • w)‖ ≤ δ := by
      dsimp [z, c, w]
      rw [← map_smul, ← map_add, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
      exact hdist
    have hz0 : z 0 ∈ Icc (c 0 - (2 * θ + δ)) (c 0 + (2 * θ + δ)) := by
      have hdiff0 : |z 0 - (c 0 + t * w 0)| ≤ δ := by
        have := (PiLp.norm_apply_le (z - (c + t • w)) 0).trans hz_err
        simpa [Real.norm_eq_abs] using this
      have htw0 : |t * w 0| ≤ 2 * θ := by
        rw [abs_mul, abs_of_nonneg ht.1]
        calc t * |w 0| ≤ 1 * (2 * θ) := mul_le_mul ht.2 hw0 (abs_nonneg _) zero_le_one
          _ = 2 * θ := one_mul _
      have h1' := abs_le.mp hdiff0
      have h2' := abs_le.mp htw0
      exact ⟨by linarith, by linarith⟩
    have hz1 : z 1 ∈ Icc (c 1 - (2 * θ + δ)) (c 1 + (2 * θ + δ)) := by
      have hdiff1 : |z 1 - (c 1 + t * w 1)| ≤ δ := by
        have := (PiLp.norm_apply_le (z - (c + t • w)) 1).trans hz_err
        simpa [Real.norm_eq_abs] using this
      have htw1 : |t * w 1| ≤ 2 * θ := by
        rw [abs_mul, abs_of_nonneg ht.1]
        calc t * |w 1| ≤ 1 * (2 * θ) := mul_le_mul ht.2 hw1 (abs_nonneg _) zero_le_one
          _ = 2 * θ := one_mul _
      have h1' := abs_le.mp hdiff1
      have h2' := abs_le.mp htw1
      exact ⟨by linarith, by linarith⟩
    exact ⟨z, ⟨h0 hz0, h1 hz1⟩, by dsimp [z]; simp⟩
  let Tks : (Fin 2 × Fin 2) → Finset (Direction 3 × Space 3) := fun s =>
    Tk.filter fun p => ∃ ab : ℤ × ℤ, tube δ p ⊆ colS s ab
  obtain ⟨s_best, _, hs_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 2))
    (fun s => ∑ p ∈ Tks s, volume (tube δ p ∩ Vk)) Finset.univ_nonempty
  refine ⟨U, s_best, hUe2, hcol_meas s_best, hcol_disj s_best, ?_⟩
  calc ∑ p ∈ Tk, volume (tube δ p ∩ Vk)
      ≤ ∑ p ∈ Tk, ∑ s : Fin 2 × Fin 2, if p ∈ Tks s then volume (tube δ p ∩ Vk) else 0 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨s, ab, hab⟩ := htube_shift p hp
        have hps : p ∈ Tks s := Finset.mem_filter.mpr ⟨hp, ab, hab⟩
        calc volume (tube δ p ∩ Vk)
            = if p ∈ Tks s then volume (tube δ p ∩ Vk) else 0 := (if_pos hps).symm
          _ ≤ ∑ s' : Fin 2 × Fin 2, if p ∈ Tks s' then volume (tube δ p ∩ Vk) else 0 :=
              Finset.single_le_sum (f := fun s' => if p ∈ Tks s' then volume (tube δ p ∩ Vk) else 0)
                (fun _ _ => bot_le) (Finset.mem_univ s)
    _ = ∑ s : Fin 2 × Fin 2, ∑ p ∈ Tk, if p ∈ Tks s then volume (tube δ p ∩ Vk) else 0 :=
        Finset.sum_comm
    _ = ∑ s : Fin 2 × Fin 2, ∑ p ∈ Tks s, volume (tube δ p ∩ Vk) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext p
        simp only [Finset.mem_filter, Tks]
        tauto
    _ ≤ ∑ _s : Fin 2 × Fin 2, ∑ p ∈ Tks s_best, volume (tube δ p ∩ Vk) :=
        Finset.sum_le_sum fun s _ => hs_max s (Finset.mem_univ s)
    _ = 4 * ∑ p ∈ Tks s_best, volume (tube δ p ∩ Vk) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        norm_num

-- Main proof of H3
private theorem main_H3 : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  classical
  intro α hα0 hα1 η' hη' ηₘ hηₘ
  let η : ℝ := min ηₘ ((1 - α) * η' / 2)
  have hη_pos : 0 < η := lt_min hηₘ (by positivity)
  have hη_le : η ≤ ηₘ := min_le_left _ _
  have hη_half : η ≤ (1 - α) * η' / 2 := min_le_right _ _
  let β : ℝ := (1 - α) * η' - η
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  obtain ⟨d₁, hd₁, hd₁_le⟩ := exists_rpow_le_pos hα0 (show (0 : ℝ) < 1 / 50 by norm_num)
  obtain ⟨d₂, hd₂, hd₂_le⟩ := exists_rpow_le_pos hβ_pos (show (0 : ℝ) < 1 / (6 * 31000 * 32) by norm_num)
  let δ₀ : ℝ := min (1 / 2) (min d₁ d₂)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (lt_min hd₁ hd₂)
  refine ⟨η, hη_pos, hη_le, δ₀, hδ₀_pos, 1 / 18432, by norm_num, ?_⟩
  intro δ hδpos hδle T V hVmeas hTne hTbd hWolff _hShade hN_int
  have hδ_half : δ ≤ 1 / 2 := hδle.trans (min_le_left _ _)
  have hδ_d1 : δ ≤ d₁ := (hδle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_d2 : δ ≤ d₂ := (hδle.trans (min_le_right _ _)).trans (min_le_right _ _)
  let θ : ℝ := δ ^ α
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hδpos α
  have hθ_le : θ ≤ 1 / 50 := hd₁_le δ hδpos hδ_d1
  have hδ_lt_θ : δ < θ := by
    have h1 : δ < 1 := by linarith
    have := Real.rpow_lt_rpow_of_exponent_gt hδpos h1 hα1
    simpa [Real.rpow_one, θ] using this
  let δt : ℝ := δ / (50 * θ)
  have hδt_pos : 0 < δt := by dsimp [δt]; positivity
  have hδt_le_pow : δt ≤ δ ^ (1 - α) := by
    dsimp [δt, θ]
    rw [Real.rpow_sub hδpos, Real.rpow_one, div_le_div_iff₀ (by positivity) hθ_pos]
    nlinarith
  have hδt_rpow_le : δt ^ η' ≤ δ ^ η / (6 * 31000 * 32) := by
    calc δt ^ η'
        ≤ (δ ^ (1 - α)) ^ η' := Real.rpow_le_rpow hδt_pos.le hδt_le_pow hη'.le
      _ = δ ^ ((1 - α) * η') := (Real.rpow_mul hδpos.le _ _).symm
      _ = δ ^ (η + β) := by congr 1; dsimp [β]; ring
      _ = δ ^ η * δ ^ β := Real.rpow_add hδpos η β
      _ ≤ δ ^ η * (1 / (6 * 31000 * 32)) :=
            mul_le_mul_of_nonneg_left (hd₂_le δ hδpos hδ_d2) (Real.rpow_nonneg hδpos.le _)
      _ = δ ^ η / (6 * 31000 * 32) := by ring
  -- Step A: Direction net and disjoint measurable partition of Nset
  obtain ⟨M, u, hcov, hov⟩ := exists_direction_net θ hθ_pos hθ_le
  let Tk : Fin M → Finset (Direction 3 × Space 3) :=
    fun k => T.filter fun p => sPerp p.1 (u k) ≤ 2 * θ
  obtain ⟨Vk, hVk_meas, hVk_sub_V, hVk_disj, hStepA⟩ :=
    narrow_cap_step δ θ η T V hVmeas hN_int M u hcov
  -- Step B: 4-shift grid pigeonholing for each direction k
  let W : ℝ := 12 * θ
  let lo : Fin 2 → ℤ → ℝ := fun si a => (si.val : ℝ) * (W / 2) + (a : ℝ) * W
  have hGrid : ∀ k : Fin M,
      ∃ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (s : Fin 2 × Fin 2),
        U (EuclideanSpace.single (2 : Fin 3) 1) = (u k : Space 3) ∧
        (∀ ab : ℤ × ℤ, MeasurableSet (U '' {z : Space 3 |
          z 0 ∈ Ico (lo s.1 ab.1) (lo s.1 ab.1 + W) ∧
          z 1 ∈ Ico (lo s.2 ab.2) (lo s.2 ab.2 + W)})) ∧
        Pairwise (Function.onFun Disjoint fun ab : ℤ × ℤ =>
          U '' {z : Space 3 | z 0 ∈ Ico (lo s.1 ab.1) (lo s.1 ab.1 + W) ∧
            z 1 ∈ Ico (lo s.2 ab.2) (lo s.2 ab.2 + W)}) ∧
        ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) ≤
          4 * ∑ p ∈ (Tk k).filter (fun p => ∃ ab : ℤ × ℤ,
            tube δ p ⊆ U '' {z : Space 3 | z 0 ∈ Ico (lo s.1 ab.1) (lo s.1 ab.1 + W) ∧
              z 1 ∈ Ico (lo s.2 ab.2) (lo s.2 ab.2 + W)}),
            volume (tube δ p ∩ Vk k) := fun k =>
    grid_shift_step δ θ hδpos hθ_pos hδ_lt_θ (u k) (Tk k) (Vk k)
      (fun p hp => (Finset.mem_filter.mp hp).2)
  let Uk : Fin M → (Space 3 ≃ₗᵢ[ℝ] Space 3) := fun k => (hGrid k).choose
  let sk : Fin M → (Fin 2 × Fin 2) := fun k => (hGrid k).choose_spec.choose
  let col : Fin M → (ℤ × ℤ) → Set (Space 3) := fun k ab =>
    Uk k '' {z : Space 3 | z 0 ∈ Ico (lo (sk k).1 ab.1) (lo (sk k).1 ab.1 + W) ∧
      z 1 ∈ Ico (lo (sk k).2 ab.2) (lo (sk k).2 ab.2 + W)}
  have hUk_e2 : ∀ k, Uk k (EuclideanSpace.single (2 : Fin 3) 1) = (u k : Space 3) :=
    fun k => (hGrid k).choose_spec.choose_spec.1
  have hcol_meas : ∀ k ab, MeasurableSet (col k ab) :=
    fun k => (hGrid k).choose_spec.choose_spec.2.1
  have hcol_disj : ∀ k, Pairwise (Function.onFun Disjoint (col k)) :=
    fun k => (hGrid k).choose_spec.choose_spec.2.2.1
  have hStepB_k : ∀ k : Fin M,
      ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) ≤
        4 * ∑ p ∈ (Tk k).filter (fun p => ∃ ab : ℤ × ℤ, tube δ p ⊆ col k ab),
          volume (tube δ p ∩ Vk k) :=
    fun k => (hGrid k).choose_spec.choose_spec.2.2.2
  let Tks : Fin M → Finset (Direction 3 × Space 3) := fun k =>
    (Tk k).filter fun p => ∃ ab : ℤ × ℤ, tube δ p ⊆ col k ab
  have hStepB : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16) ≤
      ∑ k : Fin M, ∑ p ∈ Tks k, volume (tube δ p ∩ Vk k) := by
    have h4S : ENNReal.ofReal 4 * ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16) ≤
        ENNReal.ofReal 4 * ∑ k : Fin M, ∑ p ∈ Tks k, volume (tube δ p ∩ Vk k) := by
      have h4eq : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) * ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16) =
          (T.card : ℝ) * (δ ^ η * δ ^ 2) / 4 by ring, ← h4eq]
      calc ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 4)
          ≤ ∑ k : Fin M, ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) := hStepA
        _ ≤ ∑ k : Fin M, 4 * ∑ p ∈ Tks k, volume (tube δ p ∩ Vk k) :=
            Finset.sum_le_sum fun k _ => hStepB_k k
        _ = 4 * ∑ k : Fin M, ∑ p ∈ Tks k, volume (tube δ p ∩ Vk k) :=
            (Finset.mul_sum _ _ _).symm
    exact ennreal_le_of_mul_le (by norm_num : (0 : ℝ) < 4) h4S
  -- Step C: Heavy-tube pruning and double-counting
  let thresh : ℝ := 6 * δt ^ η' * δ ^ 2
  let Theavy : Fin M → Finset (Direction 3 × Space 3) := fun k =>
    (Tks k).filter fun p => ENNReal.ofReal thresh ≤ volume (tube δ p ∩ Vk k)
  let Tlight : Fin M → Finset (Direction 3 × Space 3) := fun k =>
    (Tks k).filter fun p => ¬ (ENNReal.ofReal thresh ≤ volume (tube δ p ∩ Vk k))
  have hcard_Tk_sum : (∑ k : Fin M, (Tk k).card) ≤ 31000 * T.card := by
    have hswap : ∑ k : Fin M, (Tk k).card =
        ∑ p ∈ T, (Finset.univ.filter fun k : Fin M => sPerp p.1 (u k) ≤ 2 * θ).card := by
      simp only [Tk, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc ∑ p ∈ T, (Finset.univ.filter fun k : Fin M => sPerp p.1 (u k) ≤ 2 * θ).card
        ≤ ∑ _p ∈ T, 31000 := Finset.sum_le_sum fun p _ => hov p.1
      _ = 31000 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hlight_le : ∑ k : Fin M, ∑ p ∈ Tlight k, volume (tube δ p ∩ Vk k) ≤
      ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) := by
    have h1 : ∑ k : Fin M, ∑ p ∈ Tlight k, volume (tube δ p ∩ Vk k) ≤
        ∑ k : Fin M, ((Tlight k).card : ℝ≥0∞) * ENNReal.ofReal thresh := by
      refine Finset.sum_le_sum fun k _ => ?_
      calc ∑ p ∈ Tlight k, volume (tube δ p ∩ Vk k)
          ≤ ∑ _p ∈ Tlight k, ENNReal.ofReal thresh := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hlt : volume (tube δ p ∩ Vk k) < ENNReal.ofReal thresh :=
              lt_of_not_ge (Finset.mem_filter.mp hp).2
            exact hlt.le
        _ = ((Tlight k).card : ℝ≥0∞) * ENNReal.ofReal thresh := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ k : Fin M, (Tlight k).card ≤ 31000 * T.card := by
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) hcard_Tk_sum
      exact Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    calc ∑ k : Fin M, ∑ p ∈ Tlight k, volume (tube δ p ∩ Vk k)
        ≤ (∑ k : Fin M, ((Tlight k).card : ℝ≥0∞)) * ENNReal.ofReal thresh := by
          rw [Finset.sum_mul]; exact h1
      _ = ((∑ k : Fin M, (Tlight k).card : ℕ) : ℝ≥0∞) * ENNReal.ofReal thresh := by
          rw [Nat.cast_sum]
      _ ≤ ((31000 * T.card : ℕ) : ℝ≥0∞) * ENNReal.ofReal thresh := by
          gcongr
      _ = ENNReal.ofReal (((31000 * T.card : ℕ) : ℝ) * thresh) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) := by
          apply ENNReal.ofReal_le_ofReal
          push_cast
          dsimp [thresh]
          have hTnn : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
          have hd2nn : 0 ≤ δ ^ 2 := sq_nonneg δ
          have hstep : 31000 * (6 * δt ^ η') ≤ δ ^ η / 32 := by linarith [hδt_rpow_le]
          calc (31000 : ℝ) * (T.card : ℝ) * (6 * δt ^ η' * δ ^ 2)
              = (T.card : ℝ) * ((31000 * (6 * δt ^ η')) * δ ^ 2) := by ring
            _ ≤ (T.card : ℝ) * ((δ ^ η / 32) * δ ^ 2) := by gcongr
            _ = (T.card : ℝ) * (δ ^ η * δ ^ 2) / 32 := by ring
  have hsplit_hl : ∑ k : Fin M, ∑ p ∈ Tks k, volume (tube δ p ∩ Vk k) =
      (∑ k : Fin M, ∑ p ∈ Theavy k, volume (tube δ p ∩ Vk k)) +
      (∑ k : Fin M, ∑ p ∈ Tlight k, volume (tube δ p ∩ Vk k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hheavy_int : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) ≤
      ∑ k : Fin M, ∑ p ∈ Theavy k, volume (tube δ p ∩ Vk k) := by
    have hsum_le : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) +
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) ≤
        (∑ k : Fin M, ∑ p ∈ Theavy k, volume (tube δ p ∩ Vk k)) +
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) := by
      have hnn32 : 0 ≤ (T.card : ℝ) * (δ ^ η * δ ^ 2) / 32 :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (Real.rpow_nonneg hδpos.le _) (sq_nonneg _))) (by norm_num)
      have h2x : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) +
          ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) =
          ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16) := by
        rw [← ENNReal.ofReal_add hnn32 hnn32]; congr 1; ring
      rw [h2x]
      calc ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16)
          ≤ ∑ k : Fin M, ∑ p ∈ Tks k, volume (tube δ p ∩ Vk k) := hStepB
        _ = (∑ k : Fin M, ∑ p ∈ Theavy k, volume (tube δ p ∩ Vk k)) +
            (∑ k : Fin M, ∑ p ∈ Tlight k, volume (tube δ p ∩ Vk k)) := hsplit_hl
        _ ≤ _ := by gcongr
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum_le
  have hheavy_card : (T.card : ℝ) * δ ^ η / 256 ≤ ∑ k : Fin M, ((Theavy k).card : ℝ) := by
    have hvol_ub : ∑ k : Fin M, ∑ p ∈ Theavy k, volume (tube δ p ∩ Vk k) ≤
        ENNReal.ofReal ((∑ k : Fin M, ((Theavy k).card : ℝ)) * (8 * δ ^ 2)) := by
      calc ∑ k : Fin M, ∑ p ∈ Theavy k, volume (tube δ p ∩ Vk k)
          ≤ ∑ k : Fin M, ∑ _p ∈ Theavy k, ENNReal.ofReal (8 * δ ^ 2) := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun p _ => ?_
            exact (measure_mono inter_subset_left).trans (volume_tube_le δ hδpos hδ_half p)
        _ = ∑ k : Fin M, ((Theavy k).card : ℝ≥0∞) * ENNReal.ofReal (8 * δ ^ 2) := by
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (∑ k : Fin M, ((Theavy k).card : ℝ≥0∞)) * ENNReal.ofReal (8 * δ ^ 2) :=
            (Finset.sum_mul _ _ _).symm
        _ = (∑ k : Fin M, ENNReal.ofReal ((Theavy k).card : ℝ)) * ENNReal.ofReal (8 * δ ^ 2) := by
            congr 1; exact Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_natCast _).symm
        _ = ENNReal.ofReal (∑ k : Fin M, ((Theavy k).card : ℝ)) * ENNReal.ofReal (8 * δ ^ 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Nat.cast_nonneg _)]
        _ = ENNReal.ofReal ((∑ k : Fin M, ((Theavy k).card : ℝ)) * (8 * δ ^ 2)) :=
            (ENNReal.ofReal_mul (Finset.sum_nonneg fun k _ => Nat.cast_nonneg _)).symm
    have hd2_pos : 0 < 8 * δ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hδpos)
    have hrhs_nn : 0 ≤ (∑ k : Fin M, ((Theavy k).card : ℝ)) * (8 * δ ^ 2) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hd2_pos.le
    have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp (hheavy_int.trans hvol_ub)
    have hlhs_eq : (T.card : ℝ) * (δ ^ η * δ ^ 2) / 32 =
        ((T.card : ℝ) * δ ^ η / 256) * (8 * δ ^ 2) := by ring
    rw [hlhs_eq] at hreal
    exact le_of_mul_le_mul_right hreal hd2_pos
  -- Step D: Partition Theavy k by cell and rescale each active cell
  let cellOf : Fin M → (Direction 3 × Space 3) → (ℤ × ℤ) := fun k p =>
    if h : ∃ ab : ℤ × ℤ, tube δ p ⊆ col k ab then h.choose else (0, 0)
  have hcellOf_spec : ∀ k (p : Direction 3 × Space 3), p ∈ Theavy k →
      tube δ p ⊆ col k (cellOf k p) := by
    intro k p hp
    have hex : ∃ ab : ℤ × ℤ, tube δ p ⊆ col k ab :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    dsimp [cellOf]
    rw [dif_pos hex]
    exact hex.choose_spec
  let Cells : Fin M → Finset (ℤ × ℤ) := fun k => (Theavy k).image (cellOf k)
  let Tcell : Fin M → (ℤ × ℤ) → Finset (Direction 3 × Space 3) := fun k ab =>
    (Theavy k).filter fun p => cellOf k p = ab
  have hTcell_sum : ∀ k, ∑ ab ∈ Cells k, (Tcell k ab).card = (Theavy k).card := by
    intro k
    have hpart : Theavy k = (Cells k).biUnion (Tcell k) := by
      ext p
      simp only [Finset.mem_biUnion, Cells, Tcell, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hp; exact ⟨cellOf k p, ⟨p, hp, rfl⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    conv_rhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro ab₁ _ ab₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  let Active : Finset (Fin M × (ℤ × ℤ)) :=
    Finset.univ.biUnion fun k : Fin M => (Cells k).image fun ab => (k, ab)
  have hActive_mem : ∀ k ab, (k, ab) ∈ Active ↔ ab ∈ Cells k := by
    intro k ab
    simp only [Active, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨k', ab', hab', heq⟩
      have hk : k' = k := (Prod.mk.inj heq).1
      have hab : ab' = ab := (Prod.mk.inj heq).2
      subst hk; subst hab; exact hab'
    · intro hab; exact ⟨k, ab, hab, rfl⟩
  have hcell_res : ∀ (x : Active),
      ∃ (Ts_x : Finset (Direction 3 × Space 3)) (Vs_x : Set (Space 3)) (K_x : ℝ),
        MeasurableSet Vs_x ∧ Ts_x.Nonempty ∧ 1 ≤ K_x ∧
        (∀ p ∈ Ts_x, ‖p.2‖ ≤ 1) ∧ cwa δt K_x Ts_x ∧
        (∀ p ∈ Ts_x, ENNReal.ofReal (δt ^ η' * δt ^ 2) ≤ volume (tube δt p ∩ Vs_x)) ∧
        ENNReal.ofReal ((50 * θ) ^ 2) * volume Vs_x ≤ volume (Vk x.1.1 ∩ col x.1.1 x.1.2) ∧
        ((Tcell x.1.1 x.1.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) = (50 * θ) ^ 2 / K_x := by
    rintro ⟨⟨k, ab⟩, hx⟩
    have hab : ab ∈ Cells k := (hActive_mem k ab).mp hx
    have hTc_ne : (Tcell k ab).Nonempty := by
      rcases Finset.mem_image.mp hab with ⟨p, hp, rfl⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have hTc_sub : Tcell k ab ⊆ T :=
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    have hVcell_meas : MeasurableSet (Vk k ∩ col k ab) :=
      (hVk_meas k).inter (hcol_meas k ab)
    have hbd_c : ∀ p ∈ Tcell k ab, ‖p.2‖ ≤ 2 := fun p hp => hTbd p (hTc_sub hp)
    have hdir_c : ∀ p ∈ Tcell k ab, sPerp p.1 (u k) ≤ 2 * θ := fun p hp => by
      have hp1 : p ∈ Theavy k := (Finset.mem_filter.mp hp).1
      have hp2 : p ∈ Tks k := (Finset.mem_filter.mp hp1).1
      have hp3 : p ∈ Tk k := (Finset.mem_filter.mp hp2).1
      exact (Finset.mem_filter.mp hp3).2
    have hcol_c : ∀ p ∈ Tcell k ab, tube δ p ⊆ Uk k '' {z : Space 3 |
        z 0 ∈ Ico (lo (sk k).1 ab.1) (lo (sk k).1 ab.1 + 12 * θ) ∧
        z 1 ∈ Ico (lo (sk k).2 ab.2) (lo (sk k).2 ab.2 + 12 * θ)} := by
      intro p hp
      have hp1 : p ∈ Theavy k := (Finset.mem_filter.mp hp).1
      have hp_eq : cellOf k p = ab := (Finset.mem_filter.mp hp).2
      have hsub := hcellOf_spec k p hp1
      rw [hp_eq] at hsub
      exact hsub
    have hshade_c : ∀ p ∈ Tcell k ab,
        ENNReal.ofReal (6 * (δ / (50 * θ)) ^ η' * δ ^ 2) ≤
          volume (tube δ p ∩ (Vk k ∩ col k ab)) := by
      intro p hp
      have hp1 : p ∈ Theavy k := (Finset.mem_filter.mp hp).1
      have hsh : ENNReal.ofReal thresh ≤ volume (tube δ p ∩ Vk k) := (Finset.mem_filter.mp hp1).2
      have hinter : tube δ p ∩ (Vk k ∩ col k ab) = tube δ p ∩ Vk k := by
        ext x
        simp only [mem_inter_iff]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hcol_c p hp h1⟩⟩
      rw [hinter]
      exact hsh
    obtain ⟨Ts_x, Vs_x, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      rescale_cell δ θ η η' hδpos hδ_half hθ_pos hθ_le T hTne hWolff
        (u k) (Uk k) (hUk_e2 k) (lo (sk k).1 ab.1) (lo (sk k).2 ab.2)
        (Tcell k ab) hTc_sub hTc_ne (Vk k ∩ col k ab) hVcell_meas
        hbd_c hdir_c hcol_c hshade_c
    exact ⟨Ts_x, Vs_x, 36 * (50 * θ) ^ 2 * δ ^ (-η) * (T.card : ℝ) / ((Tcell k ab).card : ℝ),
      h1, h2, h3, h4, h5, h6, h7, h8.symm⟩
  let m : ℕ := Fintype.card Active
  let eA : Fin m ≃ Active := (Fintype.equivFin Active).symm
  let Ts : Fin m → Finset (Direction 3 × Space 3) := fun j => (hcell_res (eA j)).choose
  let Vs : Fin m → Set (Space 3) := fun j => (hcell_res (eA j)).choose_spec.choose
  let Ks : Fin m → ℝ := fun j => (hcell_res (eA j)).choose_spec.choose_spec.choose
  have hspec : ∀ j : Fin m,
      MeasurableSet (Vs j) ∧ (Ts j).Nonempty ∧ 1 ≤ Ks j ∧
      (∀ p ∈ Ts j, ‖p.2‖ ≤ 1) ∧ cwa δt (Ks j) (Ts j) ∧
      (∀ p ∈ Ts j, ENNReal.ofReal (δt ^ η' * δt ^ 2) ≤ volume (tube δt p ∩ Vs j)) ∧
      ENNReal.ofReal ((50 * θ) ^ 2) * volume (Vs j) ≤
        volume (Vk (eA j).1.1 ∩ col (eA j).1.1 (eA j).1.2) ∧
      ((Tcell (eA j).1.1 (eA j).1.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) =
        (50 * θ) ^ 2 / Ks j :=
    fun j => (hcell_res (eA j)).choose_spec.choose_spec.choose_spec
  refine ⟨m, Ts, Vs, Ks, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := hspec j
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · have hdisj_j : Pairwise (Function.onFun Disjoint fun j : Fin m =>
        Vk (eA j).1.1 ∩ col (eA j).1.1 (eA j).1.2) := by
      intro j₁ j₂ hne
      change Disjoint (Vk (eA j₁).1.1 ∩ col (eA j₁).1.1 (eA j₁).1.2)
        (Vk (eA j₂).1.1 ∩ col (eA j₂).1.1 (eA j₂).1.2)
      have hneA : (eA j₁).1 ≠ (eA j₂).1 := fun h => hne (eA.injective (Subtype.ext h))
      by_cases hk : (eA j₁).1.1 = (eA j₂).1.1
      · have hab : (eA j₁).1.2 ≠ (eA j₂).1.2 := fun h => hneA (Prod.ext hk h)
        rw [hk]
        exact (hcol_disj (eA j₂).1.1 hab).mono inter_subset_right inter_subset_right
      · exact (hVk_disj hk).mono inter_subset_left inter_subset_left
    have hmeas_j : ∀ j : Fin m, MeasurableSet (Vk (eA j).1.1 ∩ col (eA j).1.1 (eA j).1.2) :=
      fun j => (hVk_meas _).inter (hcol_meas _ _)
    calc ∑ j : Fin m, ENNReal.ofReal ((50 * θ) ^ 2) * volume (Vs j)
        ≤ ∑ j : Fin m, volume (Vk (eA j).1.1 ∩ col (eA j).1.1 (eA j).1.2) :=
          Finset.sum_le_sum fun j _ => (hspec j).2.2.2.2.2.2.1
      _ = volume (⋃ j : Fin m, (Vk (eA j).1.1 ∩ col (eA j).1.1 (eA j).1.2)) := by
          rw [measure_iUnion hdisj_j hmeas_j, tsum_fintype]
      _ ≤ volume V := measure_mono (iUnion_subset fun j => inter_subset_left.trans (hVk_sub_V _))
  · have hsum_eq : ∑ j : Fin m, (50 * θ) ^ 2 / Ks j =
        ∑ x ∈ Active, ((Tcell x.1 x.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) := by
      calc ∑ j : Fin m, (50 * θ) ^ 2 / Ks j
          = ∑ j : Fin m, ((Tcell (eA j).1.1 (eA j).1.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) :=
            Finset.sum_congr rfl fun j _ => (hspec j).2.2.2.2.2.2.2.symm
        _ = ∑ x : Active, ((Tcell x.1.1 x.1.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) :=
            Fintype.sum_equiv eA _ _ (fun _ => rfl)
        _ = ∑ x ∈ Active, ((Tcell x.1 x.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) :=
            Finset.sum_coe_sort Active (fun x => ((Tcell x.1 x.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)))
    have hActive_sum : ∑ x ∈ Active, ((Tcell x.1 x.2).card : ℝ) =
        ∑ k : Fin M, ((Theavy k).card : ℝ) := by
      rw [show Active = Finset.univ.biUnion (fun k : Fin M => (Cells k).image fun ab => (k, ab)) from rfl]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_image (fun ab₁ _ ab₂ _ h => (Prod.mk.inj h).2)]
        exact_mod_cast hTcell_sum k
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
    rw [hsum_eq]
    have hfactor : ∑ x ∈ Active, ((Tcell x.1 x.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) =
        (∑ x ∈ Active, ((Tcell x.1 x.2).card : ℝ)) * (δ ^ η / (36 * (T.card : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfactor, hActive_sum]
    have h2eta : δ ^ (2 * η) = δ ^ η * δ ^ η := by
      rw [← Real.rpow_add hδpos]; congr 1; ring
    rw [h2eta]
    have hfac_nn : 0 ≤ δ ^ η / (36 * (T.card : ℝ)) :=
      div_nonneg (Real.rpow_nonneg hδpos.le _) (mul_nonneg (by norm_num) hT_pos.le)
    calc (1 / 18432 : ℝ) * (δ ^ η * δ ^ η)
        ≤ (1 / 9216 : ℝ) * (δ ^ η * δ ^ η) := by
          have : 0 ≤ δ ^ η * δ ^ η :=
            mul_nonneg (Real.rpow_nonneg hδpos.le _) (Real.rpow_nonneg hδpos.le _)
          linarith
      _ = ((T.card : ℝ) * δ ^ η / 256) * (δ ^ η / (36 * (T.card : ℝ))) := by
          rw [show ((T.card : ℝ) * δ ^ η / 256) * (δ ^ η / (36 * (T.card : ℝ))) =
            ((T.card : ℝ) / (T.card : ℝ)) * ((1 / 9216 : ℝ) * (δ ^ η * δ ^ η)) by ring,
            div_self hT_pos.ne', one_mul]
      _ ≤ (∑ k : Fin M, ((Theavy k).card : ℝ)) * (δ ^ η / (36 * (T.card : ℝ))) :=
          mul_le_mul_of_nonneg_right hheavy_card hfac_nn

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3

theorem result : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 :=
  OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3.main_H3

end Child2

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1.H2 :=
  OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1.main Child0.result Child1.result Child2.result
