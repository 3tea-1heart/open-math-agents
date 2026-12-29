import OMAStatements.S_neural_code_six_neurons_7max_9

open OMA.S_neural_code_six_neurons_7max_9

namespace OMA.P_neural_code_six_neurons_7max_9

abbrev E := EuclideanSpace ℝ (Fin 4)

def coord (i : Fin 4) : E →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

def lo (f : E →L[ℝ] ℝ) (a : ℝ) : Set E := {x | a < f x}
def hi (f : E →L[ℝ] ℝ) (a : ℝ) : Set E := {x | f x < a}

lemma openLo (f : E →L[ℝ] ℝ) (a : ℝ) : IsOpen (lo f a) :=
  isOpen_lt continuous_const f.continuous

lemma openHi (f : E →L[ℝ] ℝ) (a : ℝ) : IsOpen (hi f a) :=
  isOpen_lt f.continuous continuous_const

lemma convexLo (f : E →L[ℝ] ℝ) (a : ℝ) : Convex ℝ (lo f a) :=
  convex_halfSpace_gt f.toLinearMap.isLinear a

lemma convexHi (f : E →L[ℝ] ℝ) (a : ℝ) : Convex ℝ (hi f a) :=
  convex_halfSpace_lt f.toLinearMap.isLinear a

def base : Set E := lo (coord 0) 0 ∩ (lo (coord 1) 0 ∩
  (lo (coord 2) 0 ∩ hi (coord 0 + coord 1 + coord 2) 12))

def early (i : Fin 4) : Set E :=
  base ∩ (lo (coord i) 4 ∩ lo (coord i - coord 3) 6)

def late (i : Fin 4) : Set E :=
  base ∩ (lo (coord 3) 0 ∩ hi (coord i) 6)

def region : Fin 6 → Set E := ![early 0, early 1, early 2, late 2, late 1, late 0]

lemma regionOpen (i : Fin 6) : IsOpen (region i) := by
  have hb : IsOpen base :=
    (openLo _ _).inter ((openLo _ _).inter ((openLo _ _).inter (openHi _ _)))
  have he (j) : IsOpen (early j) := hb.inter ((openLo _ _).inter (openLo _ _))
  have hl (j) : IsOpen (late j) := hb.inter ((openLo _ _).inter (openHi _ _))
  fin_cases i <;> first | exact he _ | exact hl _

lemma regionConvex (i : Fin 6) : Convex ℝ (region i) := by
  have hb : Convex ℝ base :=
    (convexLo _ _).inter ((convexLo _ _).inter ((convexLo _ _).inter (convexHi _ _)))
  have he (j) : Convex ℝ (early j) := hb.inter ((convexLo _ _).inter (convexLo _ _))
  have hl (j) : Convex ℝ (late j) := hb.inter ((convexLo _ _).inter (convexHi _ _))
  fin_cases i <;> first | exact he _ | exact hl _

lemma atEarly (i : Fin 4) (x : E) : x ∈ early i ↔
    (0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 0 + x 1 + x 2 < 12) ∧
      4 < x i ∧ 6 < x i - x 3 := by
  simp [early, base, lo, hi, coord]

lemma atLate (i : Fin 4) (x : E) : x ∈ late i ↔
    (0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 0 + x 1 + x 2 < 12) ∧
      0 < x 3 ∧ x i < 6 := by
  simp [late, base, lo, hi, coord]

set_option maxHeartbeats 3000000 in
lemma support (x : E) (s : Finset (Fin 6)) (h : ∀ i, x ∈ region i ↔ i ∈ s) :
    s ∈ code := by
  have h0 : x ∈ early 0 ↔ 0 ∈ s := h 0
  have h1 : x ∈ early 1 ↔ 1 ∈ s := h 1
  have h2 : x ∈ early 2 ↔ 2 ∈ s := h 2
  have h3 : x ∈ late 2 ↔ 3 ∈ s := h 3
  have h4 : x ∈ late 1 ↔ 4 ∈ s := h 4
  have h5 : x ∈ late 0 ↔ 5 ∈ s := h 5
  simp only [atEarly, atLate] at h0 h1 h2 h3 h4 h5
  clear h
  have ht : ¬ (0 ∈ s ∧ 1 ∈ s ∧ 2 ∈ s) := by
    rintro ⟨p, q, r⟩
    linarith only [(h0.mpr p).1.2.2.2, (h0.mpr p).2.1, (h1.mpr q).2.1,
      (h2.mpr r).2.1]
  have ha : 3 ∈ s → 4 ∈ s ∨ 5 ∈ s := by
    intro p
    obtain ⟨b, ht, _⟩ := h3.mpr p
    by_contra! hn
    have hj : 6 ≤ x 1 := le_of_not_gt (fun q => hn.1 (h4.mp ⟨b, ht, q⟩))
    have hk : 6 ≤ x 0 := le_of_not_gt (fun q => hn.2 (h5.mp ⟨b, ht, q⟩))
    linarith only [b.2.2.2, b.2.2.1, hj, hk]
  have hb : 4 ∈ s → 3 ∈ s ∨ 5 ∈ s := by
    intro p
    obtain ⟨b, ht, _⟩ := h4.mpr p
    by_contra! hn
    have hj : 6 ≤ x 2 := le_of_not_gt (fun q => hn.1 (h3.mp ⟨b, ht, q⟩))
    have hk : 6 ≤ x 0 := le_of_not_gt (fun q => hn.2 (h5.mp ⟨b, ht, q⟩))
    linarith only [b.2.2.2, b.2.1, hj, hk]
  have hc : 5 ∈ s → 3 ∈ s ∨ 4 ∈ s := by
    intro p
    obtain ⟨b, ht, _⟩ := h5.mpr p
    by_contra! hn
    have hj : 6 ≤ x 2 := le_of_not_gt (fun q => hn.1 (h3.mp ⟨b, ht, q⟩))
    have hk : 6 ≤ x 1 := le_of_not_gt (fun q => hn.2 (h4.mp ⟨b, ht, q⟩))
    linarith only [b.2.2.2, b.1, hj, hk]
  have time : (3 ∈ s ∨ 4 ∈ s ∨ 5 ∈ s) → 0 < x 3 := by
    rintro (p | p | p)
    · exact (h3.mpr p).2.1
    · exact (h4.mpr p).2.1
    · exact (h5.mpr p).2.1
  have hd : (3 ∈ s ∨ 4 ∈ s ∨ 5 ∈ s) → 0 ∈ s → 3 ∈ s ∧ 4 ∈ s ∧ 5 ∉ s := by
    intro p q
    obtain ⟨b, _, hu⟩ := h0.mpr q
    have ht := time p
    refine ⟨h3.mp ⟨b, ht, ?_⟩, h4.mp ⟨b, ht, ?_⟩, ?_⟩
    · linarith only [b.2.2.2, b.2.1, hu, ht]
    · linarith only [b.2.2.2, b.2.2.1, hu, ht]
    · intro r
      linarith only [(h5.mpr r).2.2, hu, ht]
  have he : (3 ∈ s ∨ 4 ∈ s ∨ 5 ∈ s) → 1 ∈ s → 3 ∈ s ∧ 5 ∈ s ∧ 4 ∉ s := by
    intro p q
    obtain ⟨b, _, hu⟩ := h1.mpr q
    have ht := time p
    refine ⟨h3.mp ⟨b, ht, ?_⟩, h5.mp ⟨b, ht, ?_⟩, ?_⟩
    · linarith only [b.2.2.2, b.1, hu, ht]
    · linarith only [b.2.2.2, b.2.2.1, hu, ht]
    · intro r
      linarith only [(h4.mpr r).2.2, hu, ht]
  have hf : (3 ∈ s ∨ 4 ∈ s ∨ 5 ∈ s) → 2 ∈ s → 4 ∈ s ∧ 5 ∈ s ∧ 3 ∉ s := by
    intro p q
    obtain ⟨b, _, hu⟩ := h2.mpr q
    have ht := time p
    refine ⟨h4.mp ⟨b, ht, ?_⟩, h5.mp ⟨b, ht, ?_⟩, ?_⟩
    · linarith only [b.2.2.2, b.1, hu, ht]
    · linarith only [b.2.2.2, b.2.1, hu, ht]
    · intro r
      linarith only [(h3.mpr r).2.2, hu, ht]
  have spec (u : Finset (Fin 6)) : s = u ↔
      (0 ∈ s ↔ 0 ∈ u) ∧ (1 ∈ s ↔ 1 ∈ u) ∧ (2 ∈ s ↔ 2 ∈ u) ∧
      (3 ∈ s ↔ 3 ∈ u) ∧ (4 ∈ s ↔ 4 ∈ u) ∧ (5 ∈ s ↔ 5 ∈ u) := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨k0, k1, k2, k3, k4, k5⟩
      ext i
      fin_cases i <;> assumption
  clear h0 h1 h2 h3 h4 h5
  simp only [code, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, spec]
  norm_num [Finset.mem_insert, Fin.ext_iff]
  by_cases p0 : 0 ∈ s <;> by_cases p1 : 1 ∈ s <;> by_cases p2 : 2 ∈ s <;>
    by_cases p3 : 3 ∈ s <;> by_cases p4 : 4 ∈ s <;> by_cases p5 : 5 ∈ s <;> simp_all

set_option maxHeartbeats 3000000 in
lemma witnesses (s : Finset (Fin 6)) (hs : s ∈ code) :
    ∃ x : E, ∀ i, x ∈ region i ↔ i ∈ s := by
  simp only [code, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs
  let a (i j k l : Fin 6) : ℝ :=
    if i ∈ s then (if j ∈ s then 8 else 5)
    else if j ∈ s ∧ k ∈ s ∧ l ∉ s then 7 else 1
  let t : ℝ := if 3 ∈ s ∨ 4 ∈ s ∨ 5 ∈ s then
    if 0 ∈ s ∨ 1 ∈ s ∨ 2 ∈ s then 1 else 2 else -2
  refine ⟨WithLp.toLp 2 ![a 0 3 4 5, a 1 3 5 4, a 2 4 5 3, t], ?_⟩
  dsimp only [a, t]
  rcases hs with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals
    intro i
    fin_cases i
    all_goals
      first
      | change _ ∈ early 0 ↔ _
      | change _ ∈ early 1 ↔ _
      | change _ ∈ early 2 ↔ _
      | change _ ∈ late 2 ↔ _
      | change _ ∈ late 1 ↔ _
      | change _ ∈ late 0 ↔ _
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, atEarly, atLate,
        PiLp.toLp_apply, Fin.ext_iff]

end OMA.P_neural_code_six_neurons_7max_9

open OMA.P_neural_code_six_neurons_7max_9

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_7max_9.main := by
  refine ⟨4, region, ⟨regionOpen, ?_⟩, regionConvex⟩
  intro s
  exact ⟨witnesses s, fun ⟨x, hx⟩ => support x s hx⟩
