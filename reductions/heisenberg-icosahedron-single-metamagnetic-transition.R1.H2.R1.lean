import OMAReductions.R_heisenberg_icosahedron_single_metamagnetic_transition_R1

/-!
Reduction of OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1.H2 (uniqueness of the
magnetisation jump) to one gap statement and one uniqueness statement for each branch.

A ground state at field h is a configuration of twelve unit spins of least energy, and M is its
total magnetisation along the field.

  H1 (gap)          at no field does a ground state have 4.80 ≤ M ≤ 5.05;
  H2 (high branch)  below saturation, two ground states at the same field with M > 5.05 have the same M;
  H3 (low branch)   at a positive field, two ground states at the same field with M < 4.80 have the same M.

Given these, coexistence at h needs one low and one high ground state. If coexistence also held at
k > h, the high state at h and the low state at k would contradict the monotonicity of M in the field.

Credit: the parent reduction R1 is by @mrjohnson27.
-/

namespace OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1_H2_R1
open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition

/-- Magnetisation gap: no ground state, at any field, has total magnetisation in `[4.80, 5.05]`. -/
def H1 : Prop :=
  ∀ (h : ℝ) (s : Fin 12 → EuclideanSpace ℝ (Fin 3)), (∀ v, ‖s v‖ = 1) →
    (∀ t : Fin 12 → EuclideanSpace ℝ (Fin 3), (∀ v, ‖t v‖ = 1) → energy h s ≤ energy h t) →
    (∑ v, inner ℝ (s v) ez) < 4.80 ∨ 5.05 < ∑ v, inner ℝ (s v) ez

/-- High branch: below saturation, ground states with magnetisation above `5.05` share one value. -/
def H2 : Prop :=
  ∀ (h : ℝ) (s t : Fin 12 → EuclideanSpace ℝ (Fin 3)), 0 < h → h < 5 + Real.sqrt 5 →
    (∀ v, ‖s v‖ = 1) → (∀ v, ‖t v‖ = 1) →
    (∀ u : Fin 12 → EuclideanSpace ℝ (Fin 3), (∀ v, ‖u v‖ = 1) → energy h s ≤ energy h u) →
    (∀ u : Fin 12 → EuclideanSpace ℝ (Fin 3), (∀ v, ‖u v‖ = 1) → energy h t ≤ energy h u) →
    5.05 < ∑ v, inner ℝ (s v) ez → 5.05 < ∑ v, inner ℝ (t v) ez →
    ∑ v, inner ℝ (s v) ez = ∑ v, inner ℝ (t v) ez

/-- Low branch: at a positive field, ground states with magnetisation below `4.80` share one value. -/
def H3 : Prop :=
  ∀ (h : ℝ) (s t : Fin 12 → EuclideanSpace ℝ (Fin 3)), 0 < h →
    (∀ v, ‖s v‖ = 1) → (∀ v, ‖t v‖ = 1) →
    (∀ u : Fin 12 → EuclideanSpace ℝ (Fin 3), (∀ v, ‖u v‖ = 1) → energy h s ≤ energy h u) →
    (∀ u : Fin 12 → EuclideanSpace ℝ (Fin 3), (∀ v, ‖u v‖ = 1) → energy h t ≤ energy h u) →
    (∑ v, inner ℝ (s v) ez) < 4.80 → (∑ v, inner ℝ (t v) ez) < 4.80 →
    ∑ v, inner ℝ (s v) ez = ∑ v, inner ℝ (t v) ez

/-- The magnetisation of ground states is monotone in the field. -/
theorem mag_mono (h k : ℝ) (s t : Fin 12 → EuclideanSpace ℝ (Fin 3)) (hk : h < k)
    (h1 : energy h s ≤ energy h t) (h2 : energy k t ≤ energy k s) :
    ∑ v, inner ℝ (s v) ez ≤ ∑ v, inner ℝ (t v) ez := by
  unfold energy at h1 h2
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.mpr hk) (sub_pos.mpr hc)]

theorem main : H1 → H2 → H3 →
    OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1.H2 := by
  intro gap high low
  -- coexistence yields a low and a high ground state
  have split : ∀ (h : ℝ) (s t : Fin 12 → EuclideanSpace ℝ (Fin 3)), 0 < h → h < 5 + Real.sqrt 5 →
      (∀ v, ‖s v‖ = 1) → (∀ v, ‖t v‖ = 1) →
      (∀ u : Fin 12 → EuclideanSpace ℝ (Fin 3), (∀ v, ‖u v‖ = 1) → energy h s ≤ energy h u) →
      (∀ u : Fin 12 → EuclideanSpace ℝ (Fin 3), (∀ v, ‖u v‖ = 1) → energy h t ≤ energy h u) →
      ∑ v, inner ℝ (s v) ez ≠ ∑ v, inner ℝ (t v) ez →
      ∃ a b : Fin 12 → EuclideanSpace ℝ (Fin 3), (∀ v, ‖a v‖ = 1) ∧ (∀ v, ‖b v‖ = 1) ∧
        (∀ u : Fin 12 → EuclideanSpace ℝ (Fin 3), (∀ v, ‖u v‖ = 1) → energy h a ≤ energy h u) ∧
        (∀ u : Fin 12 → EuclideanSpace ℝ (Fin 3), (∀ v, ‖u v‖ = 1) → energy h b ≤ energy h u) ∧
        (∑ v, inner ℝ (a v) ez) < 4.80 ∧ 5.05 < ∑ v, inner ℝ (b v) ez := by
    intro h s t h0 h1 hs ht ms mt hne
    rcases gap h s hs ms with ls | us <;> rcases gap h t ht mt with lt | ut
    · exact absurd (low h s t h0 hs ht ms mt ls lt) hne
    · exact ⟨s, t, hs, ht, ms, mt, ls, ut⟩
    · exact ⟨t, s, ht, hs, mt, ms, lt, us⟩
    · exact absurd (high h s t h0 h1 hs ht ms mt us ut) hne
  intro h k h0 h1 k0 k1 ch ck
  obtain ⟨s, t, hs, ht, hst⟩ := ch
  obtain ⟨s', t', hs', ht', hst'⟩ := ck
  obtain ⟨a, b, ha, hb, ma, mb, la, ub⟩ :=
    split h s t h0 h1 hs.1 ht.1 (fun u hu => hs.2 u hu) (fun u hu => ht.2 u hu) hst
  obtain ⟨a', b', ha', hb', ma', mb', la', ub'⟩ :=
    split k s' t' k0 k1 hs'.1 ht'.1 (fun u hu => hs'.2 u hu) (fun u hu => ht'.2 u hu) hst'
  rcases lt_trichotomy h k with hlt | heq | hgt
  · have := mag_mono h k b a' hlt (mb a' ha') (ma' b hb)
    norm_num at ub la' ⊢; linarith
  · exact heq
  · have := mag_mono k h b' a hgt (mb' a ha) (ma b' hb')
    norm_num at ub' la ⊢; linarith

end OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1_H2_R1
