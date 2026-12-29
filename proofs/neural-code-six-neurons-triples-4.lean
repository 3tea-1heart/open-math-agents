import OMAStatements.S_neural_code_six_neurons_triples_4

open OMA.S_neural_code_six_neurons_triples_4

namespace ThreeDimensional

private abbrev V := EuclideanSpace ℝ (Fin 3)
private noncomputable def X : V →L[ℝ] ℝ := EuclideanSpace.proj 0
private noncomputable def Y : V →L[ℝ] ℝ := EuclideanSpace.proj 1
private noncomputable def Z : V →L[ℝ] ℝ := EuclideanSpace.proj 2

private def below (f : V →L[ℝ] ℝ) (r : ℝ) : Set V := {p | f p < r}
private def above (f : V →L[ℝ] ℝ) (r : ℝ) : Set V := {p | r < f p}

/- 在开单纯形 x,y,z > 0, x+y+z < 100 内用半空间切出六个区域。
   最后两个区域共用斜面 x-y = 5，使它们在第三个区域内重合。 -/
private def simplex : Set V :=
  above X 0 ∩ above Y 0 ∩ above Z 0 ∩ below (X + Y + Z) 100

private def slices : Fin 6 → Set V :=
  ![below X 90 ∩ above (X + Z) 30 ∩ above (X + (5 : ℝ) • (Y + Z)) 100,
    above (X + Z) 75,
    below (Y + Z) 5,
    above (X + Y) 95,
    below (X + Z) 50 ∩ below (X - Y) 5,
    below X 15 ∩ below (X - Y) 5]

private def U (i : Fin 6) : Set V := simplex ∩ slices i

private def Good (s : Set V) : Prop := IsOpen s ∧ Convex ℝ s

private theorem good_inter {s t : Set V} (hs : Good s) (ht : Good t) : Good (s ∩ t) :=
  ⟨hs.1.inter ht.1, hs.2.inter ht.2⟩

private theorem good_below (f : V →L[ℝ] ℝ) (r : ℝ) : Good (below f r) :=
  ⟨isOpen_lt f.continuous continuous_const, convex_halfSpace_lt f.toLinearMap.isLinear r⟩

private theorem good_above (f : V →L[ℝ] ℝ) (r : ℝ) : Good (above f r) :=
  ⟨isOpen_lt continuous_const f.continuous, convex_halfSpace_gt f.toLinearMap.isLinear r⟩

private theorem good_U (i : Fin 6) : Good (U i) := by
  apply good_inter
  · unfold simplex
    repeat' first | apply good_inter | apply good_below | apply good_above
  · fin_cases i <;> simp [slices] <;>
      repeat' first | apply good_inter | apply good_below | apply good_above

-- 只用六个指标的有限组合检验，将七条几何约束转化为码字表。
set_option synthInstance.maxSize 1024 in
private theorem allowed : ∀ s : Finset (Fin 6),
    (0 ∈ s → 2 ∈ s → 1 ∈ s) →
    (1 ∈ s → 4 ∉ s) →
    (2 ∈ s → 3 ∈ s → 1 ∈ s ∧ 0 ∉ s) →
    (2 ∈ s → (4 ∈ s ↔ 5 ∈ s)) →
    (3 ∈ s → 5 ∈ s → 0 ∉ s) →
    (3 ∈ s → 0 ∈ s ∨ 1 ∈ s ∨ 4 ∈ s) →
    (5 ∈ s → 0 ∈ s ∨ 4 ∈ s) → s ∈ code := by
  simp only [code, Finset.mem_coe]
  decide +kernel

private theorem mem_simplex (p : V) :
    p ∈ simplex ↔ ((0 < p 0 ∧ 0 < p 1) ∧ 0 < p 2) ∧ p 0 + p 1 + p 2 < 100 := Iff.rfl

private def tests (x y z : ℝ) : Fin 6 → Prop :=
  ![(x < 90 ∧ 30 < x + z) ∧ 100 < x + 5 * (y + z),
    75 < x + z,
    y + z < 5,
    95 < x + y,
    x + z < 50 ∧ x - y < 5,
    x < 15 ∧ x - y < 5]

private theorem mem_slices (p : V) (i : Fin 6) :
    p ∈ slices i ↔ tests (p 0) (p 1) (p 2) i := by
  fin_cases i <;> rfl

private theorem no_extra (s : Finset (Fin 6)) (p : V)
    (hp : ∀ i, p ∈ U i ↔ i ∈ s) : s ∈ code := by
  by_cases h : p ∈ simplex
  · have spec (i : Fin 6) : i ∈ s ↔ tests (p 0) (p 1) (p 2) i := by
      rw [← hp i, U, Set.mem_inter_iff, mem_slices, and_iff_right h]
    obtain ⟨⟨⟨hx, hy⟩, hz⟩, hsum⟩ := (mem_simplex p).mp h
    apply allowed
    all_goals simp only [spec, tests, Matrix.cons_val]
    · rintro ⟨⟨_, _⟩, h₁⟩ h₃
      linarith
    · rintro h₂ ⟨h₅, _⟩
      linarith
    · intro h₃ h₄
      exact ⟨by linarith, fun h₁ => by linarith [h₁.1.1]⟩
    · intro h₃
      constructor
      · rintro ⟨_, hxy⟩
        exact ⟨by linarith, hxy⟩
      · rintro ⟨hx', hxy⟩
        exact ⟨by linarith, hxy⟩
    · rintro h₄ ⟨hx', _⟩ ⟨⟨_, hxz⟩, _⟩
      linarith
    · intro h₄
      by_cases hb : 75 < p 0 + p 2
      · exact Or.inr (Or.inl hb)
      by_cases he : p 0 + p 2 < 50
      · exact Or.inr (Or.inr ⟨he, by linarith⟩)
      exact Or.inl ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨hx', hxy⟩
      by_cases he : p 0 + p 2 < 50
      · exact Or.inr ⟨he, hxy⟩
      exact Or.inl ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · have hs : s = ∅ := by
      ext i
      simp [← hp i, U, h]
    rw [hs]
    simp [code]

-- 用自然数计算见证点的归属，再将各个不等式转到实数域。
private theorem point (s : Finset (Fin 6)) (x y z : ℕ)
    (h : (((0 < x ∧ 0 < y) ∧ 0 < z) ∧ x + y + z < 100) ∧
      (((x < 90 ∧ 30 < x + z) ∧ 100 < x + 5 * (y + z)) ↔ 0 ∈ s) ∧
      (75 < x + z ↔ 1 ∈ s) ∧
      (y + z < 5 ↔ 2 ∈ s) ∧
      (95 < x + y ↔ 3 ∈ s) ∧
      ((x + z < 50 ∧ x < 5 + y) ↔ 4 ∈ s) ∧
      ((x < 15 ∧ x < 5 + y) ↔ 5 ∈ s)) :
    ∃ p : V, ∀ i, p ∈ U i ↔ i ∈ s := by
  obtain ⟨ht, h₀, h₁, h₂, h₃, h₄, h₅⟩ := h
  have hs : !₂[(x : ℝ), (y : ℝ), (z : ℝ)] ∈ simplex := by
    rw [mem_simplex]
    change ((0 < (x : ℝ) ∧ 0 < (y : ℝ)) ∧ 0 < (z : ℝ)) ∧ (x : ℝ) + y + z < 100
    exact_mod_cast ht
  refine ⟨!₂[(x : ℝ), (y : ℝ), (z : ℝ)], fun i => ?_⟩
  rw [U, Set.mem_inter_iff, and_iff_right hs, mem_slices]
  change tests x y z i ↔ i ∈ s
  fin_cases i <;> simp only [tests, sub_lt_iff_lt_add]
  · exact_mod_cast h₀
  · exact_mod_cast h₁
  · exact_mod_cast h₂
  · exact_mod_cast h₃
  · exact_mod_cast h₄
  · exact_mod_cast h₅

-- 按码字表的顺序给出内点，每个点同时检查六个区域的归属。
set_option synthInstance.maxSize 1024 in
private theorem witnesses (s : Finset (Fin 6)) (hs : s ∈ code) :
    ∃ p : V, ∀ i, p ∈ U i ↔ i ∈ s := by
  simp only [code, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact point _ 85 2 2 (by decide)
  · exact point _ 76 20 2 (by decide)
  · exact point _ 8 10 75 (by decide)
  · exact point _ 30 66 2 (by decide)
  · exact point _ 8 10 30 (by decide)
  · exact point _ 95 2 2 (by decide)
  · exact point _ 5 2 2 (by decide)
  · exact point _ 6 90 2 (by decide)
  · exact point _ 24 8 60 (by decide)
  · exact point _ 50 46 2 (by decide)
  · exact point _ 30 40 10 (by decide)
  · exact point _ 8 10 50 (by decide)
  · exact point _ 75 2 2 (by decide)
  · exact point _ 92 5 2 (by decide)
  · exact point _ 16 80 2 (by decide)
  · exact point _ 8 10 10 (by decide)
  · exact point _ 40 18 18 (by decide)
  · exact point _ 92 2 5 (by decide)
  · exact point _ 10 2 2 (by decide)
  · exact point _ 20 20 5 (by decide)
  · exact point _ 20 7 7 (by decide)

end ThreeDimensional

open ThreeDimensional

theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_triples_4.main := by
  refine ⟨3, U, ⟨fun i => (good_U i).1, ?_⟩, fun i => (good_U i).2⟩
  intro s
  exact ⟨witnesses s, fun ⟨p, hp⟩ => no_extra s p hp⟩
