import OMAStatements.S_neural_code_obstructions_and_wheels_suffice
import Mathlib

/-!
# Local obstructions and wheels do not explain every non-convex neural code

We refute the statement with an explicit code on 8 neurons with 16 codewords and 5 maximal codewords. The neurons are four
petals `0, 1, 2, 3`, a rim `4` and three covering neurons `5, 6, 7`. The maximal codewords are `0123`, `04567`, `1467`,
`2457`, `3456`.

* Not convex (`not_convex`). In a convex open realization take points `p₁, p₂, p₃` in the atoms of `1467`, `2457`, `3456`.
  Their triangle lies in `U₄`, hence is covered by `U₅, U₆, U₇`, and each two of these contain a common vertex, so some
  point `q` of the triangle lies in all three (`common_point`) and therefore in `U₀`. The four petals meet pairwise exactly
  in the atom `E` of `0123`, which misses `U₄`. But a point of one petal that is a convex combination of points of the other
  petals forces the convex hull of those points to meet `E` (`sunflower`), a contradiction.
* No local obstruction (`no_local_obstruction`). Every nonempty face outside the code has a link that is a cone, except the
  rim `{4}`, whose link folds onto a simplex.
* No wheel (`no_wheel`). W(i) and W(ii) leave only wheels whose spokes are three different petals. There is a realization
  in the plane in which the petals, seen inside the rim, are a small triangle in the middle of a triangle and three small
  corners; the rim and the covering neurons are convex and no line meets three petals inside the rim. When the rim of the
  wheel consists of petals only, a realization on a line is used.

So a configuration with four spokes can obstruct convexity although no three of its spokes form a wheel.
-/

namespace OMA.FourSpokes

open OMA.S_neural_code_obstructions_and_wheels_suffice

/-- The code: petals `0,1,2,3`, rim `4`, cover `5,6,7`. -/
def words : Finset (Finset (Fin 8)) :=
  {∅, {0, 1, 2, 3}, {0}, {1}, {2}, {3}, {0, 4, 5, 6, 7}, {1, 4, 6, 7}, {2, 4, 5, 7}, {3, 4, 5, 6},
    {4, 6, 7}, {4, 5, 7}, {4, 5, 6}, {4, 5}, {4, 6}, {4, 7}}

/-- The code as a set. -/
def code : Set (Finset (Fin 8)) := {w | w ∈ words}

lemma exists_pattern {d : ℕ} {U : Fin 8 → Set (EuclideanSpace ℝ (Fin d))} (hU : Realizes code U)
    (x : EuclideanSpace ℝ (Fin d)) : ∃ w ∈ words, ∀ i, x ∈ U i ↔ i ∈ w := by
  classical
  exact ⟨Finset.univ.filter (fun i => x ∈ U i), (hU.2 _).mpr ⟨x, fun i => by simp⟩, fun i => by simp⟩

section Sunflower

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weights of a convex combination of the points indexed by `T`. -/
def IsW (T : Finset ι) (w : ι → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ i, i ∉ T → w i = 0

lemma IsW.combo {T : Finset ι} {w w' : ι → ℝ} (h : IsW T w) (h' : IsW T w') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : IsW T (fun i => a * w i + b * w' i) := by
  refine ⟨fun i => add_nonneg (mul_nonneg ha (h.1 i)) (mul_nonneg hb (h'.1 i)), ?_, fun i hi => ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h.2.1, h'.2.1]; linarith
  · show a * w i + b * w' i = 0
    rw [h.2.2 i hi, h'.2.2 i hi]; ring

lemma IsW.single {T : Finset ι} {i : ι} (hi : i ∈ T) : IsW T (Pi.single i (1 : ℝ)) := by
  refine ⟨fun j => ?_, by simp, fun j hj => ?_⟩
  · by_cases h : j = i
    · subst h; simp
    · simp [h]
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]

lemma sum_combo (w w' : ι → ℝ) (x : ι → V) (a b : ℝ) :
    ∑ i, (a * w i + b * w' i) • x i = a • ∑ i, w i • x i + b • ∑ i, w' i • x i := by
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

lemma isCompact_IsW (T : Finset ι) : IsCompact {w : ι → ℝ | IsW T w} := by
  have hc : IsClosed {w : ι → ℝ | IsW T w} := by
    have : {w : ι → ℝ | IsW T w} =
        (⋂ i, {w | 0 ≤ w i}) ∩ ({w | ∑ i, w i = 1} ∩ ⋂ i, ⋂ (_ : i ∉ T), {w | w i = 0}) := by
      ext w; simp [IsW]
    rw [this]
    refine (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)))
  refine (isCompact_stdSimplex ℝ ι).of_isClosed_subset hc fun w hw => ⟨hw.1, hw.2.1⟩

/-- Points of an open convex set and of its closure. -/
lemma combo_mem {S : Set V} (hS : IsOpen S) (hc : Convex ℝ S) {z y : V} (hz : z ∈ closure S) (hy : y ∈ S) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 1) : a • z + b • y ∈ S := by
  have := hc.combo_closure_interior_mem_interior hz (by rwa [hS.interior_eq]) ha hb hab
  rwa [hS.interior_eq] at this

/-- If convex open sets `S i` meet pairwise exactly in `E` and a point of `S o` is a convex combination of points
`x i ∈ S i` with `i ≠ o`, then some convex combination of the `x i` lies in `E`. -/
theorem sunflower {S : ι → Set V} {E : Set V} (hE : IsOpen E) (hS : ∀ i, IsOpen (S i)) (hc : ∀ i, Convex ℝ (S i))
    (hsub : ∀ i, E ⊆ S i) (hint : ∀ i j, i ≠ j → S i ∩ S j ⊆ E) {c : V} (hcE : c ∈ E) (o : ι) (T : Finset ι) :
    o ∉ T → ∀ x : ι → V, (∀ i ∈ T, x i ∈ S i) → ∀ l : ι → ℝ, IsW T l → ∑ i, l i • x i ∈ S o →
      ∃ w, IsW T w ∧ ∑ i, w i • x i ∈ E := by
  induction T using Finset.strongInduction with
  | H T ih =>
  intro ho x hx l hl hq
  by_contra hno
  push Not at hno
  -- slide the simplex towards `c` until it touches the closure of `E`
  let K : Set (ℝ × (ι → ℝ)) := (Set.Icc 0 1 ×ˢ {w | IsW T w}) ∩
    {p | (1 - p.1) • ∑ i, p.2 i • x i + p.1 • c ∈ closure E}
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_IsW T)).inter_right
    (isClosed_closure.preimage (by fun_prop))
  have hKne : K.Nonempty := ⟨(1, l), ⟨⟨by simp, hl⟩, by simpa using subset_closure hcE⟩⟩
  obtain ⟨⟨t, w⟩, ⟨⟨ht, hw⟩, hz⟩, hmin⟩ := hK.exists_isMinOn hKne continuous_fst.continuousOn
  simp only [Set.mem_ofPred_eq] at hw hz
  obtain ⟨ht0, ht1⟩ := ht
  simp only at ht0 ht1
  let y : ι → V := fun i => (1 - t) • x i + t • c
  have hP : ∀ v, IsW T v → ∑ i, v i • y i = (1 - t) • ∑ i, v i • x i + t • c := by
    intro v hv
    simp only [y, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hv.2.1, one_smul, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have hy : ∀ i ∈ T, y i ∈ S i := fun i hi =>
    hc i (hx i hi) (hsub i hcE) (by linarith) ht0 (by ring)
  have hq' : ∑ i, l i • y i ∈ S o := by
    rw [hP l hl]; exact hc o hq (hsub o hcE) (by linarith) ht0 (by ring)
  have hD : ∀ v, IsW T v → ∑ i, v i • y i ∉ E := by
    intro v hv hvE
    rw [hP v hv] at hvE
    rcases ht0.eq_or_lt with h | h
    · rw [← h] at hvE
      exact hno v hv (by simpa using hvE)
    · have hcont : Continuous fun s : ℝ => (1 - s) • ∑ i, v i • x i + s • c := by fun_prop
      have hopen := (hE.preimage hcont).mem_nhds hvE
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hopen
      have hs : max 0 (t - ε / 2) ∈ Metric.ball t ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor
        · linarith [le_max_right 0 (t - ε / 2)]
        · have : max 0 (t - ε / 2) < t + ε := max_lt (by linarith) (by linarith)
          linarith
      have hlt : max 0 (t - ε / 2) < t := max_lt h (by linarith)
      have hmem : ((max 0 (t - ε / 2), v) : ℝ × (ι → ℝ)) ∈ K :=
        ⟨⟨⟨le_max_left _ _, hlt.le.trans ht1⟩, hv⟩, subset_closure (hb hs)⟩
      have := hmin hmem
      simp only [Set.mem_ofPred_eq] at this
      linarith
  rw [← hP w hw] at hz
  set z := ∑ i, w i • y i with hzdef
  set q := ∑ i, l i • y i with hqdef
  have hzS : ∀ i, z ∈ closure (S i) := fun i => closure_mono (hsub i) hz
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have := hl.2.1
    rw [Finset.sum_eq_zero fun i _ => hl.2.2 i (by simp)] at this
    exact zero_ne_one this
  have hne : q ≠ z := by
    intro hqz
    obtain ⟨i, hi⟩ := hTne
    have hoi : o ≠ i := fun h => ho (h ▸ hi)
    have hcont : Continuous fun s : ℝ => (1 - s) • z + s • y i := by fun_prop
    have h0 : (fun s : ℝ => (1 - s) • z + s • y i) 0 ∈ S o := by simpa [← hqz] using hq'
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (((hS o).preimage hcont).mem_nhds h0)
    have hs0 : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
    have hs1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
    have hsb : min (ε / 2) 1 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
      exact (min_le_left _ _).trans_lt (by linarith)
    have m1 : (1 - min (ε / 2) 1) • z + min (ε / 2) 1 • y i ∈ S o := hb hsb
    have m2 := combo_mem (hS i) (hc i) (hzS i) (hy i hi) (a := 1 - min (ε / 2) 1) (by linarith) hs0 (by ring)
    refine hD _ (hw.combo (IsW.single hi) (a := 1 - min (ε / 2) 1) (b := min (ε / 2) 1) (by linarith) hs0.le (by ring)) ?_
    rw [sum_combo]
    have : ∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j • y j = y i := by
      rw [Finset.sum_eq_single i] <;> simp +contextual
    rw [this]
    exact hint o i hoi ⟨m1, m2⟩
  -- the smallest ratio of weights
  have hpos : (Finset.univ.filter fun i => 0 < w i).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (not_lt.mp (h (Finset.mem_univ i))) (hw.1 i)
    rw [hw.2.1] at this
    exact one_ne_zero this
  obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image _ (fun i => l i / w i) hpos
  have hwk : 0 < w k := (Finset.mem_filter.mp hk).2
  have hkT : k ∈ T := by
    by_contra h
    exact hwk.ne' (hw.2.2 k h)
  set μ := l k / w k with hμ
  have hμ0 : 0 ≤ μ := div_nonneg (hl.1 k) hwk.le
  have hcoef : ∀ i, 0 ≤ l i - μ * w i := by
    intro i
    rcases (hw.1 i).eq_or_lt with h | h
    · rw [← h]; simpa using hl.1 i
    · have := hkmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have := (le_div_iff₀ h).mp this
      linarith
  have hk0 : l k - μ * w k = 0 := by rw [hμ]; field_simp; ring
  have hsum : ∑ i, (l i - μ * w i) = 1 - μ := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hl.2.1, hw.2.1, mul_one]
  have hvec : ∑ i, (l i - μ * w i) • y i = q - μ • z := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hzdef, hqdef]
  have hs0 : 0 < 1 - μ := by
    rcases (hsum ▸ Finset.sum_nonneg fun i _ => hcoef i : (0 : ℝ) ≤ 1 - μ).eq_or_lt with h | h
    · exfalso
      rw [← h] at hsum
      have hz0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hcoef i).mp hsum
      rw [Finset.sum_eq_zero fun i hi => by rw [hz0 i hi, zero_smul]] at hvec
      have : μ = 1 := by linarith
      rw [this, one_smul] at hvec
      exact hne (sub_eq_zero.mp hvec.symm)
    · exact h
  set s := 1 - μ with hs
  have hs1 : s ≤ 1 := by linarith
  have hlast : ∑ i, ((l i - μ * w i) / s) • ((1 - s / 2) • z + (s / 2) • y i) = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • q := by
    have e1 : ∀ i, ((l i - μ * w i) / s) • ((1 - s / 2) • z + (s / 2) • y i) =
        (l i - μ * w i) • (((1 - s / 2) / s) • z) + (1 / 2 : ℝ) • ((l i - μ * w i) • y i) := by
      intro i
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 2 <;> field_simp
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib, ← Finset.sum_smul, hsum, ← Finset.smul_sum, hvec,
      smul_smul, smul_sub, smul_smul]
    have : s * ((1 - s / 2) / s) = 1 - s / 2 := by field_simp
    rw [this]
    have h2 : (1 - s / 2) • z = (1 / 2 : ℝ) • z + (1 / 2 * μ) • z := by
      rw [← add_smul]; congr 1; rw [hs]; ring
    rw [h2]
    abel
  obtain ⟨w', hw', hw'E⟩ := ih (T.erase k) (Finset.erase_ssubset hkT) (fun h => ho (Finset.mem_of_mem_erase h))
    (fun i => (1 - s / 2) • z + (s / 2) • y i)
    (fun i hi => combo_mem (hS i) (hc i) (hzS i) (hy i (Finset.mem_of_mem_erase hi)) (by linarith) (by linarith) (by ring))
    (fun i => (l i - μ * w i) / s)
    ⟨fun i => div_nonneg (hcoef i) hs0.le, by rw [← Finset.sum_div, hsum, div_self hs0.ne'], fun i hi => by
      show (l i - μ * w i) / s = 0
      by_cases h : i = k
      · rw [h, hk0, zero_div]
      · have hiT : i ∉ T := fun h' => hi (Finset.mem_erase.mpr ⟨h, h'⟩)
        rw [hl.2.2 i hiT, hw.2.2 i hiT]; simp⟩
    (by rw [hlast]; exact combo_mem (hS o) (hc o) (hzS o) hq' (by norm_num) (by norm_num) (by norm_num))
  have hw'T : IsW T w' := ⟨hw'.1, hw'.2.1, fun i hi => hw'.2.2 i fun h => hi (Finset.mem_of_mem_erase h)⟩
  refine hD _ (hw.combo hw'T (a := 1 - s / 2) (b := s / 2) (by linarith) (by linarith) (by ring)) ?_
  rw [sum_combo]
  have : ∑ i, w' i • ((1 - s / 2) • z + (s / 2) • y i) = (1 - s / 2) • z + (s / 2) • ∑ i, w' i • y i := by
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw'.2.1, one_smul, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [← this]
  exact hw'E

/-- Three convex open sets that cover a convex set `D` and contain the pairs of vertices of a triangle in `D` have a common
point in `D`. -/
lemma common_point {D O₁ O₂ O₃ : Set V} (hD : Convex ℝ D) (o₁ : IsOpen O₁) (o₂ : IsOpen O₂) (o₃ : IsOpen O₃)
    (c₁ : Convex ℝ O₁) (c₂ : Convex ℝ O₂) (c₃ : Convex ℝ O₃) {p₁ p₂ p₃ : V} (h₁ : p₁ ∈ D) (h₂ : p₂ ∈ D) (h₃ : p₃ ∈ D)
    (h12 : p₂ ∈ O₁) (h13 : p₃ ∈ O₁) (h21 : p₁ ∈ O₂) (h23 : p₃ ∈ O₂) (h31 : p₁ ∈ O₃) (h32 : p₂ ∈ O₃)
    (hcov : ∀ x ∈ D, x ∈ O₁ ∨ x ∈ O₂ ∨ x ∈ O₃) : ∃ x ∈ D, x ∈ O₁ ∧ x ∈ O₂ ∧ x ∈ O₃ := by
  by_contra hno
  push Not at hno
  have hdisj : Disjoint O₃ (O₁ ∩ O₂ ∩ D) := Set.disjoint_left.mpr fun x hx hx' => hno x hx'.2 hx'.1.1 hx'.1.2 hx
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_open c₃ o₃ ((c₁.inter c₂).inter hD) hdisj
  have hp3 : u ≤ f p₃ := hf2 p₃ ⟨⟨h13, h23⟩, h₃⟩
  -- a segment from a point with `f < u` to `p₃` meets the level `u`
  have cross : ∀ (p : V) (O : Set V), Convex ℝ O → p ∈ D → p ∈ O → p₃ ∈ O → f p < u →
      ((D ∩ {x | f x = u}) ∩ O).Nonempty := by
    intro p O hO hpD hpO hp3O hfp
    have hd : 0 < f p₃ - f p := by linarith
    have hr0 : 0 ≤ (u - f p) / (f p₃ - f p) := div_nonneg (by linarith) hd.le
    have hr1 : (u - f p) / (f p₃ - f p) ≤ 1 := (div_le_one hd).mpr (by linarith)
    refine ⟨(1 - (u - f p) / (f p₃ - f p)) • p + ((u - f p) / (f p₃ - f p)) • p₃,
      ⟨hD hpD h₃ (by linarith) hr0 (by ring), ?_⟩, hO hpO hp3O (by linarith) hr0 (by ring)⟩
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  have hL : Convex ℝ (D ∩ {x | f x = u}) := hD.inter (convex_hyperplane f.toLinearMap.isLinear u)
  obtain ⟨x, ⟨hxD, hxu⟩, hx1, hx2⟩ := hL.isPreconnected O₁ O₂ o₁ o₂
    (fun x hx => by
      rcases hcov x hx.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (hf1 x h) (by rw [hx.2]; exact lt_irrefl _))
    (cross p₂ O₁ c₁ h₂ h12 h13 (hf1 _ h32)) (cross p₁ O₂ c₂ h₁ h21 h23 (hf1 _ h31))
  have hcont : Continuous fun s : ℝ => (1 - s) • x + s • p₁ := by fun_prop
  have h0 : (fun s : ℝ => (1 - s) • x + s • p₁) 0 ∈ O₁ ∩ O₂ := by simpa using ⟨hx1, hx2⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (((o₁.inter o₂).preimage hcont).mem_nhds h0)
  have hs0 : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
  have hs1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
  have hsb : min (ε / 2) 1 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact (min_le_left _ _).trans_lt (by linarith)
  have := hf2 _ ⟨hb hsb, hD hxD h₁ (by linarith : 0 ≤ 1 - min (ε / 2) 1) hs0.le (by ring)⟩
  simp only [map_add, map_smul, smul_eq_mul] at this
  have hxu' : f x = u := hxu
  have := hf1 _ h31
  nlinarith

end Sunflower

set_option maxRecDepth 10000 in
/-- The code has no realization by convex open sets. -/
theorem not_convex : ¬ IsConvexCode code := by
  rintro ⟨d, U, hU, hconv⟩
  have hopen := hU.1
  have pt : ∀ w ∈ words, ∃ x, ∀ i, x ∈ U i ↔ i ∈ w := fun w hw => (hU.2 w).mp hw
  obtain ⟨c, hc⟩ := pt {0, 1, 2, 3} (by decide)
  obtain ⟨p₁, hp₁⟩ := pt {1, 4, 6, 7} (by decide)
  obtain ⟨p₂, hp₂⟩ := pt {2, 4, 5, 7} (by decide)
  obtain ⟨p₃, hp₃⟩ := pt {3, 4, 5, 6} (by decide)
  let em : Fin 4 → Fin 8 := fun i => Fin.castLE (by norm_num) i
  let x : Fin 4 → EuclideanSpace ℝ (Fin d) := ![c, p₁, p₂, p₃]
  let T : Finset (Fin 4) := {1, 2, 3}
  let D : Set (EuclideanSpace ℝ (Fin d)) := {v | ∃ w, IsW T w ∧ ∑ i, w i • x i = v}
  have hDc : Convex ℝ D := by
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ a b ha hb hab
    exact ⟨_, hw.combo hw' ha hb hab, sum_combo _ _ _ _ _⟩
  have hxD : ∀ i ∈ T, x i ∈ D := fun i hi => ⟨_, IsW.single hi, by
    rw [Finset.sum_eq_single i] <;> simp +contextual⟩
  have hD4 : D ⊆ U 4 := by
    rintro _ ⟨w, hw, rfl⟩
    have h0 : w 0 = 0 := hw.2.2 0 (by decide)
    have : ∑ i, w i • x i = ∑ i ∈ T, w i • x i := by
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      intro i _ hi
      rw [hw.2.2 i hi, zero_smul]
    rw [this]
    refine (hconv 4).sum_mem (fun i _ => hw.1 i) ?_ ?_
    · rw [← hw.2.1]
      exact Finset.sum_subset (Finset.subset_univ T) fun i _ hi => hw.2.2 i hi
    · intro i hi
      have : i = 1 ∨ i = 2 ∨ i = 3 := by simpa [T] using hi
      rcases this with rfl | rfl | rfl
      · exact (hp₁ 4).mpr (by decide)
      · exact (hp₂ 4).mpr (by decide)
      · exact (hp₃ 4).mpr (by decide)
  obtain ⟨q, hqD, q5, q6, q7⟩ := common_point hDc (hopen 5) (hopen 6) (hopen 7) (hconv 5) (hconv 6) (hconv 7)
    (hxD 1 (by decide)) (hxD 2 (by decide)) (hxD 3 (by decide))
    ((hp₂ 5).mpr (by decide)) ((hp₃ 5).mpr (by decide)) ((hp₁ 6).mpr (by decide)) ((hp₃ 6).mpr (by decide))
    ((hp₁ 7).mpr (by decide)) ((hp₂ 7).mpr (by decide)) (by
      intro v hv
      obtain ⟨w, hw, hvw⟩ := exists_pattern hU v
      have h4 : (4 : Fin 8) ∈ w := (hvw 4).mp (hD4 hv)
      have key : ∀ w ∈ words, 4 ∈ w → 5 ∈ w ∨ 6 ∈ w ∨ 7 ∈ w := by decide
      rcases key w hw h4 with h | h | h
      · exact Or.inl ((hvw 5).mpr h)
      · exact Or.inr (Or.inl ((hvw 6).mpr h))
      · exact Or.inr (Or.inr ((hvw 7).mpr h)))
  have q0 : q ∈ U 0 := by
    obtain ⟨w, hw, hvw⟩ := exists_pattern hU q
    have key : ∀ w ∈ words, 4 ∈ w → 5 ∈ w → 6 ∈ w → 7 ∈ w → 0 ∈ w := by decide
    exact (hvw 0).mpr (key w hw ((hvw 4).mp (hD4 hqD)) ((hvw 5).mp q5) ((hvw 6).mp q6) ((hvw 7).mp q7))
  obtain ⟨l, hl, hlq⟩ := hqD
  obtain ⟨w, hw, hwE⟩ := sunflower (S := fun i : Fin 4 => U (em i)) (E := U 0 ∩ U 1 ∩ U 2 ∩ U 3)
    ((((hopen 0).inter (hopen 1)).inter (hopen 2)).inter (hopen 3)) (fun i => hopen _) (fun i => hconv _)
    (by
      intro i v hv
      obtain ⟨⟨⟨v0, v1⟩, v2⟩, v3⟩ := hv
      fin_cases i
      exacts [v0, v1, v2, v3])
    (by
      rintro i j hij v ⟨hi, hj⟩
      obtain ⟨w, hw, hvw⟩ := exists_pattern hU v
      have key : ∀ i j : Fin 4, i ≠ j → ∀ w ∈ words, Fin.castLE (by norm_num : 4 ≤ 8) i ∈ w →
          Fin.castLE (by norm_num : 4 ≤ 8) j ∈ w → (0 : Fin 8) ∈ w ∧ (1 : Fin 8) ∈ w ∧ (2 : Fin 8) ∈ w ∧ (3 : Fin 8) ∈ w := by
        decide
      obtain ⟨k0, k1, k2, k3⟩ := key i j hij w hw ((hvw _).mp hi) ((hvw _).mp hj)
      exact ⟨⟨⟨(hvw 0).mpr k0, (hvw 1).mpr k1⟩, (hvw 2).mpr k2⟩, (hvw 3).mpr k3⟩)
    (c := c) ⟨⟨⟨(hc 0).mpr (by decide), (hc 1).mpr (by decide)⟩, (hc 2).mpr (by decide)⟩, (hc 3).mpr (by decide)⟩
    0 T (by decide) x
    (by
      intro i hi
      have : i = 1 ∨ i = 2 ∨ i = 3 := by simpa [T] using hi
      rcases this with rfl | rfl | rfl
      · exact (hp₁ 1).mpr (by decide)
      · exact (hp₂ 2).mpr (by decide)
      · exact (hp₃ 3).mpr (by decide))
    l hl (by rw [hlq]; exact q0)
  obtain ⟨w', hw', hv⟩ := exists_pattern hU (∑ i, w i • x i)
  have key : ∀ w ∈ words, 4 ∈ w → 0 ∈ w → 1 ∈ w → False := by decide
  exact key w' hw' ((hv 4).mp (hD4 ⟨w, hw, rfl⟩)) ((hv 0).mp hwE.1.1.1) ((hv 1).mp hwE.1.1.2)

section Links

/-- A link with a cone vertex is contractible. -/
lemma cone_contractible {σ : Finset (Fin 8)} {v : Fin 8} (hv : v ∉ σ) (hne : ∃ c ∈ words, σ ⊆ c)
    (hcone : ∀ c ∈ words, σ ⊆ c → ∃ c' ∈ words, c ⊆ c' ∧ v ∈ c') : ContractibleSpace (Link code σ) := by
  have hstar : StarConvex ℝ (Pi.single v (1 : ℝ) : Fin 8 → ℝ) (Link code σ) := by
    rintro x ⟨h0, h1, c, hc, hσ, hsupp⟩ a b ha hb hab
    obtain ⟨c', hc', hcc', hvc'⟩ := hcone c hc hσ
    refine ⟨fun i => ?_, ?_, c', hc', hσ.trans hcc', fun i hi => ?_⟩
    · have : 0 ≤ (Pi.single v (1 : ℝ) : Fin 8 → ℝ) i := by
        by_cases h : i = v
        · subst h; simp
        · simp [h]
      simpa using add_nonneg (mul_nonneg ha this) (mul_nonneg hb (h0 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
      simp [hab]
    · by_cases h : i = v
      · subst h; exact ⟨hvc', hv⟩
      · have hxi : x i ≠ 0 := by
          intro h'
          apply hi
          simp [h, h']
        exact ⟨hcc' (hsupp i hxi).1, (hsupp i hxi).2⟩
  refine hstar.contractibleSpace ?_
  obtain ⟨c, hc, hσ⟩ := hne
  obtain ⟨c', hc', hcc', hvc'⟩ := hcone c hc hσ
  refine ⟨Pi.single v 1, fun i => ?_, by simp, c', hc', hσ.trans hcc', fun i hi => ?_⟩
  · by_cases h : i = v
    · subst h; simp
    · simp [h]
  · have : i = v := by
      by_contra h
      exact hi (by simp [h])
    subst this
    exact ⟨hvc', hv⟩

/-- The folding map of the link of the rim: petals `1, 2, 3` move to `6, 5, 5`. -/
def fold (x : Fin 8 → ℝ) : Fin 8 → ℝ := ![x 0, 0, 0, 0, x 4, x 5 + x 2 + x 3, x 6 + x 1, x 7]

lemma continuous_fold : Continuous fold := by
  unfold fold
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

set_option maxRecDepth 10000 in
lemma fold_segment {x : Fin 8 → ℝ} (hx : x ∈ Link code {4}) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • fold x ∈ Link code {4} := by
  obtain ⟨h0, h1, c, hc, hσ, hsupp⟩ := hx
  rw [Fin.sum_univ_eight] at h1
  refine ⟨fun i => ?_, ?_, c, hc, hσ, fun i hi => ?_⟩
  · have : 0 ≤ fold x i := by
      fin_cases i <;> simp [fold] <;> linarith [h0 0, h0 1, h0 2, h0 3, h0 4, h0 5, h0 6, h0 7]
    simpa using add_nonneg (mul_nonneg ha (h0 i)) (mul_nonneg hb this)
  · rw [Fin.sum_univ_eight]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fold, Matrix.cons_val]
    have hb' : b = 1 - a := by linarith
    subst hb'
    linear_combination h1
  · have key : ∀ c ∈ words, 4 ∈ c → (1 ∈ c → 6 ∈ c) ∧ (2 ∈ c → 5 ∈ c) ∧ (3 ∈ c → 5 ∈ c) := by decide
    obtain ⟨k1, k2, k3⟩ := key c hc (hσ (by simp))
    have nz : ∀ j, j ∉ c → x j = 0 := fun j hj => by
      by_contra h
      exact hj (hsupp j h).1
    have x4 : x 4 = 0 := by
      by_contra h
      exact (hsupp 4 h).2 (by simp)
    by_contra hcon
    apply hi
    by_cases hi4 : i = 4
    · subst hi4; simp [fold, x4]
    have hic : i ∉ c := fun h => hcon ⟨h, by simpa using hi4⟩
    have hxi := nz i hic
    fin_cases i
    · simp [fold]; simp at hxi; simp [hxi]
    · simp [fold]; simp at hxi; simp [hxi]
    · simp [fold]; simp at hxi; simp [hxi]
    · simp [fold]; simp at hxi; simp [hxi]
    · exact absurd rfl hi4
    · have a2 := nz 2 fun h => hic (k2 h)
      have a3 := nz 3 fun h => hic (k3 h)
      simp [fold]; simp at hxi; simp [hxi, a2, a3]
    · have a1 := nz 1 fun h => hic (k1 h)
      simp [fold]; simp at hxi; simp [hxi, a1]
    · simp [fold]; simp at hxi; simp [hxi]

set_option maxRecDepth 10000 in
lemma fold_cone {x : Fin 8 → ℝ} (hx : x ∈ Link code {4}) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • fold x + b • (Pi.single 0 1 : Fin 8 → ℝ) ∈ Link code {4} := by
  obtain ⟨h0, h1, c, hc, hσ, hsupp⟩ := hx
  have x4 : x 4 = 0 := by
    by_contra h
    exact (hsupp 4 h).2 (by simp)
  rw [Fin.sum_univ_eight] at h1
  refine ⟨fun i => ?_, ?_, {0, 4, 5, 6, 7}, by show _ ∈ words; decide, by decide, fun i hi => ?_⟩
  · have h2 : 0 ≤ fold x i := by
      fin_cases i <;> simp [fold] <;> linarith [h0 0, h0 1, h0 2, h0 3, h0 4, h0 5, h0 6, h0 7]
    have h3 : 0 ≤ (Pi.single 0 (1 : ℝ) : Fin 8 → ℝ) i := by
      by_cases h : i = 0
      · subst h; simp
      · simp [h]
    simpa using add_nonneg (mul_nonneg ha h2) (mul_nonneg hb h3)
  · rw [Fin.sum_univ_eight]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fold, Matrix.cons_val]
    simp
    linear_combination a * h1 + hab
  · fin_cases i
    · decide
    · exact absurd (by simp [fold]) hi
    · exact absurd (by simp [fold]) hi
    · exact absurd (by simp [fold]) hi
    · exact absurd (by simp [fold, x4]) hi
    · decide
    · decide
    · decide

/-- The link of the rim is contractible. -/
lemma rim_contractible : ContractibleSpace (Link code {4}) := by
  have e0 : (Pi.single 0 1 : Fin 8 → ℝ) ∈ Link code {4} := by
    refine ⟨fun i => ?_, by simp, {0, 4, 5, 6, 7}, by show _ ∈ words; decide, by decide, fun i hi => ?_⟩
    · by_cases h : i = 0
      · subst h; simp
      · simp [h]
    · have : i = 0 := by
        by_contra h
        exact hi (by simp [h])
      subst this
      decide
  let f : C(Link code {4}, Link code {4}) :=
    ⟨fun x => ⟨fold x, by simpa using fold_segment x.2 le_rfl zero_le_one (by norm_num)⟩,
      (continuous_fold.comp continuous_subtype_val).subtype_mk fun x => by
        simpa using fold_segment x.2 le_rfl zero_le_one (by norm_num)⟩
  have H1 : ContinuousMap.Homotopic (ContinuousMap.id (Link code {4})) f := ⟨{
    toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (p.2 : Fin 8 → ℝ) + (p.1 : ℝ) • fold p.2,
      fold_segment p.2.2 (by linarith [p.1.2.2]) p.1.2.1 (by ring)⟩
    continuous_toFun := by
      have := continuous_fold
      exact Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun x => Subtype.ext (by simp)
    map_one_left := fun x => Subtype.ext (by simp [f]) }⟩
  have H2 : ContinuousMap.Homotopic f (ContinuousMap.const _ ⟨Pi.single 0 1, e0⟩) := ⟨{
    toFun := fun p => ⟨(1 - (p.1 : ℝ)) • fold p.2 + (p.1 : ℝ) • (Pi.single 0 1 : Fin 8 → ℝ),
      fold_cone p.2.2 (by linarith [p.1.2.2]) p.1.2.1 (by ring)⟩
    continuous_toFun := by
      have := continuous_fold
      exact Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun x => Subtype.ext (by simp [f])
    map_one_left := fun x => Subtype.ext (by simp) }⟩
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨_, H1.trans H2⟩

set_option maxRecDepth 100000 in
lemma faces : ∀ σ : Finset (Fin 8), σ ∈ words ∨ σ = {4} ∨ σ = ∅ ∨ (∀ c ∈ words, ¬ σ ⊆ c) ∨
    ∃ v, v ∉ σ ∧ ∀ c ∈ words, σ ⊆ c → ∃ c' ∈ words, c ⊆ c' ∧ v ∈ c' := by
  decide +kernel

/-- The code has no local obstruction. -/
theorem no_local_obstruction : NoLocalObstruction code := by
  intro σ hσ hface hnc
  rcases faces σ with h | rfl | rfl | h | ⟨v, hv, h⟩
  · exact h
  · exact absurd rim_contractible hnc
  · exact absurd hσ (by simp)
  · obtain ⟨c, hc, hσc⟩ := hface
    exact absurd hσc (h c hc)
  · exact absurd (cone_contractible hv hface h) hnc

end Links

section NoWheel

lemma mem_region {n d : ℕ} {U : Fin n → Set (EuclideanSpace ℝ (Fin d))} {σ : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ region U σ ↔ ∀ i ∈ σ, x ∈ U i := Iff.rfl

lemma region_union {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (s t : Finset (Fin n)) :
    region U s ∩ region U t = region U (s ∪ t) := by
  ext x
  simp only [Set.mem_inter_iff, mem_region, Finset.mem_union]
  exact ⟨fun h i hi => hi.elim (h.1 i) (h.2 i), fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩⟩

lemma pos_combo {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hu : 0 < u) (hv : 0 < v) :
    0 < a * u + b * v := by
  rcases ha.eq_or_lt with h | h
  · have : b = 1 := by linarith
    subst this; subst h; simpa using hv
  · have := mul_pos h hu
    have := mul_nonneg hb hv.le
    linarith

lemma isOpen_or {X : Type*} [TopologicalSpace X] {p q : X → Prop} (hp : IsOpen {x | p x}) (hq : IsOpen {x | q x}) :
    IsOpen {x | p x ∨ q x} := hp.union hq

/-! ### First realization: a triangle, with the words that avoid the rim put aside -/

/-- The open triangle. -/
def Tri (x y : ℝ) : Prop := 0 < x ∧ 0 < y ∧ 0 < 1 - x - y

/-- The receptive fields inside the triangle. -/
def Q (x y : ℝ) : Fin 8 → Prop :=
  ![x < 2 / 5 ∧ y < 2 / 5 ∧ 1 - x - y < 2 / 5, 9 / 10 < x, 9 / 10 < y, 9 / 10 < 1 - x - y, True,
    x < 2 / 5, y < 2 / 5, 1 - x - y < 2 / 5]

/-- The receptive fields outside the triangle. -/
def O (x y : ℝ) : Fin 8 → Prop :=
  ![x < -1 ∧ (-1 < y ∧ y < 0 ∨ 0 < y ∧ y < 1), x < -1 ∧ (-1 < y ∧ y < 0 ∨ 1 < y ∧ y < 2),
    x < -1 ∧ (-1 < y ∧ y < 0 ∨ 2 < y ∧ y < 3), x < -1 ∧ (-1 < y ∧ y < 0 ∨ 3 < y ∧ y < 4), False, False, False, False]

/-- The first realization. -/
def picU (i : Fin 8) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (Tri (p 0) (p 1) ∧ Q (p 0) (p 1) i) ∨ O (p 0) (p 1) i}

lemma O_left {x y : ℝ} {i : Fin 8} (h : O x y i) : x < -1 := by
  fin_cases i <;> simp [O] at h <;> exact h.1

lemma isOpen_picU (i : Fin 8) : IsOpen (picU i) := by
  have hT : IsOpen {p : EuclideanSpace ℝ (Fin 2) | Tri (p 0) (p 1)} :=
    IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop)))
  have hQ : IsOpen {p : EuclideanSpace ℝ (Fin 2) | Q (p 0) (p 1) i} := by
    fin_cases i
    · exact IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop)))
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact isOpen_univ
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact isOpen_lt (by fun_prop) (by fun_prop)
  have hO : IsOpen {p : EuclideanSpace ℝ (Fin 2) | O (p 0) (p 1) i} := by
    have aux : ∀ a b : ℝ, IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 0 < -1 ∧ (-1 < p 1 ∧ p 1 < 0 ∨ a < p 1 ∧ p 1 < b)} :=
      fun a b => IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop))
        (isOpen_or (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))) (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))))
    fin_cases i
    · exact aux 0 1
    · exact aux 1 2
    · exact aux 2 3
    · exact aux 3 4
    all_goals exact isOpen_empty
  exact (hT.inter hQ).union hO

lemma pattern_Q {x y : ℝ} (h : Tri x y) : ∃ w ∈ words, ∀ i, Q x y i ↔ i ∈ w := by
  obtain ⟨h1, h2, h3⟩ := h
  by_cases a1 : x < 2 / 5 <;> by_cases a2 : y < 2 / 5 <;> by_cases a3 : 1 - x - y < 2 / 5
  · have d1 : ¬ 9 / 10 < x := by linarith
    have d2 : ¬ 9 / 10 < y := by linarith
    have d3 : ¬ 9 / 10 < 1 - x - y := by linarith
    exact ⟨{0, 4, 5, 6, 7}, by decide, fun i => by fin_cases i <;> simp [Q, a1, a2, a3, d1, d2, d3]⟩
  · have d1 : ¬ 9 / 10 < x := by linarith
    have d2 : ¬ 9 / 10 < y := by linarith
    by_cases d3 : 9 / 10 < 1 - x - y
    · exact ⟨{3, 4, 5, 6}, by decide, fun i => by fin_cases i <;> simp [Q, a1, a2, a3, d1, d2, d3]⟩
    · exact ⟨{4, 5, 6}, by decide, fun i => by fin_cases i <;> simp [Q, a1, a2, a3, d1, d2, d3]⟩
  · have d1 : ¬ 9 / 10 < x := by linarith
    have d3 : ¬ 9 / 10 < 1 - x - y := by linarith
    by_cases d2 : 9 / 10 < y
    · exact ⟨{2, 4, 5, 7}, by decide, fun i => by fin_cases i <;> simp [Q, a1, a2, a3, d1, d2, d3]⟩
    · exact ⟨{4, 5, 7}, by decide, fun i => by fin_cases i <;> simp [Q, a1, a2, a3, d1, d2, d3]⟩
  · have d1 : ¬ 9 / 10 < x := by linarith
    have d2 : ¬ 9 / 10 < y := by linarith
    have d3 : ¬ 9 / 10 < 1 - x - y := by linarith
    exact ⟨{4, 5}, by decide, fun i => by fin_cases i <;> simp [Q, a1, a2, a3, d1, d2, d3]⟩
  · have d2 : ¬ 9 / 10 < y := by linarith
    have d3 : ¬ 9 / 10 < 1 - x - y := by linarith
    by_cases d1 : 9 / 10 < x
    · exact ⟨{1, 4, 6, 7}, by decide, fun i => by fin_cases i <;> simp [Q, a1, a2, a3, d1, d2, d3]⟩
    · exact ⟨{4, 6, 7}, by decide, fun i => by fin_cases i <;> simp [Q, a1, a2, a3, d1, d2, d3]⟩
  · have d1 : ¬ 9 / 10 < x := by linarith
    have d2 : ¬ 9 / 10 < y := by linarith
    have d3 : ¬ 9 / 10 < 1 - x - y := by linarith
    exact ⟨{4, 6}, by decide, fun i => by fin_cases i <;> simp [Q, a1, a2, a3, d1, d2, d3]⟩
  · have d1 : ¬ 9 / 10 < x := by linarith
    have d2 : ¬ 9 / 10 < y := by linarith
    have d3 : ¬ 9 / 10 < 1 - x - y := by linarith
    exact ⟨{4, 7}, by decide, fun i => by fin_cases i <;> simp [Q, a1, a2, a3, d1, d2, d3]⟩
  · exfalso; linarith

lemma pattern_O (x y : ℝ) : ∃ w ∈ words, ∀ i, O x y i ↔ i ∈ w := by
  by_cases hx : x < -1
  swap
  · exact ⟨∅, by decide, fun i => by fin_cases i <;> simp [O, hx]⟩
  by_cases h0 : -1 < y ∧ y < 0
  · exact ⟨{0, 1, 2, 3}, by decide, fun i => by fin_cases i <;> simp [O, hx, h0]⟩
  by_cases h1 : 0 < y ∧ y < 1
  · have k1 : ¬ (1 < y ∧ y < 2) := fun h => by linarith [h.1, h1.2]
    have k2 : ¬ (2 < y ∧ y < 3) := fun h => by linarith [h.1, h1.2]
    have k3 : ¬ (3 < y ∧ y < 4) := fun h => by linarith [h.1, h1.2]
    exact ⟨{0}, by decide, fun i => by fin_cases i <;> simp only [O] <;> simp [hx, h0, h1, k1, k2, k3]⟩
  by_cases h2 : 1 < y ∧ y < 2
  · have k2 : ¬ (2 < y ∧ y < 3) := fun h => by linarith [h.1, h2.2]
    have k3 : ¬ (3 < y ∧ y < 4) := fun h => by linarith [h.1, h2.2]
    exact ⟨{1}, by decide, fun i => by fin_cases i <;> simp only [O] <;> simp [hx, h0, h1, h2, k2, k3]⟩
  by_cases h3 : 2 < y ∧ y < 3
  · have k3 : ¬ (3 < y ∧ y < 4) := fun h => by linarith [h.1, h3.2]
    exact ⟨{2}, by decide, fun i => by fin_cases i <;> simp only [O] <;> simp [hx, h0, h1, h2, h3, k3]⟩
  by_cases h4 : 3 < y ∧ y < 4
  · exact ⟨{3}, by decide, fun i => by fin_cases i <;> simp only [O] <;> simp [hx, h0, h1, h2, h3, h4]⟩
  · exact ⟨∅, by decide, fun i => by fin_cases i <;> simp only [O] <;> simp [hx, h0, h1, h2, h3, h4]⟩

set_option maxHeartbeats 2000000 in
lemma picU_realizes : Realizes code picU := by
  refine ⟨isOpen_picU, fun σ => ⟨fun hσ => ?_, ?_⟩⟩
  · have mk : ∀ x y : ℝ, (∀ i, ((Tri x y ∧ Q x y i) ∨ O x y i) ↔ i ∈ σ) →
        ∃ p : EuclideanSpace ℝ (Fin 2), ∀ i, p ∈ picU i ↔ i ∈ σ := fun x y h => ⟨!₂[x, y], fun i => by simpa [picU] using h i⟩
    have hσ' : σ ∈ words := hσ
    simp only [words, Finset.mem_insert, Finset.mem_singleton] at hσ'
    rcases hσ' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mk 0 0 fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
    · exact mk (-2) (-1 / 2) fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
    · exact mk (-2) (1 / 2) fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
    · exact mk (-2) (3 / 2) fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
    · exact mk (-2) (5 / 2) fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
    · exact mk (-2) (7 / 2) fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
    · exact mk (1 / 3) (1 / 3) fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
    · exact mk (19 / 20) (1 / 40) fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
    · exact mk (1 / 40) (19 / 20) fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
    · exact mk (1 / 40) (1 / 40) fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
    · exact mk (1 / 2) (1 / 4) fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
    · exact mk (1 / 4) (1 / 2) fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
    · exact mk (1 / 4) (1 / 4) fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
    · exact mk (1 / 10) (9 / 20) fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
    · exact mk (9 / 20) (1 / 10) fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
    · exact mk (9 / 20) (9 / 20) fun i => by fin_cases i <;> simp [Tri, Q, O] <;> norm_num
  · rintro ⟨p, hp⟩
    show σ ∈ words
    by_cases hT : Tri (p 0) (p 1)
    · obtain ⟨w, hw, h⟩ := pattern_Q hT
      have : σ = w := by
        ext i
        rw [← hp i, ← h i]
        exact ⟨fun h => h.elim (fun h => h.2) fun h => absurd (O_left h) (by linarith [hT.1]), fun h => Or.inl ⟨hT, h⟩⟩
      rw [this]; exact hw
    · obtain ⟨w, hw, h⟩ := pattern_O (p 0) (p 1)
      have : σ = w := by
        ext i
        rw [← hp i, ← h i]
        exact ⟨fun h => h.elim (fun h => absurd h.1 hT) id, Or.inr⟩
      rw [this]; exact hw

lemma convex_TQ (i : Fin 8) : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | Tri (p 0) (p 1) ∧ Q (p 0) (p 1) i} := by
  rintro p ⟨⟨p1, p2, p3⟩, hp⟩ q ⟨⟨q1, q2, q3⟩, hq⟩ a b ha hb hab
  have hb' : b = 1 - a := by linarith
  have k := fun {u v : ℝ} => @pos_combo a b u v ha hb hab
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using k p1 q1
  · simpa using k p2 q2
  · have := k p3 q3
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    subst hb'; linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · obtain ⟨r1, r2, r3⟩ : p 0 < 2 / 5 ∧ p 1 < 2 / 5 ∧ 1 - p 0 - p 1 < 2 / 5 := hp
      obtain ⟨s1, s2, s3⟩ : q 0 < 2 / 5 ∧ q 1 < 2 / 5 ∧ 1 - q 0 - q 1 < 2 / 5 := hq
      have k1 := k (sub_pos.mpr r1) (sub_pos.mpr s1)
      have k2 := k (sub_pos.mpr r2) (sub_pos.mpr s2)
      have k3 := k (sub_pos.mpr r3) (sub_pos.mpr s3)
      subst hb'
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have k1 := k (sub_pos.mpr (show 9 / 10 < p 0 from hp)) (sub_pos.mpr (show 9 / 10 < q 0 from hq))
      show (9 / 10 : ℝ) < _
      subst hb'; linarith
    · have k1 := k (sub_pos.mpr (show 9 / 10 < p 1 from hp)) (sub_pos.mpr (show 9 / 10 < q 1 from hq))
      show (9 / 10 : ℝ) < _
      subst hb'; linarith
    · have k1 := k (sub_pos.mpr (show 9 / 10 < 1 - p 0 - p 1 from hp)) (sub_pos.mpr (show 9 / 10 < 1 - q 0 - q 1 from hq))
      show (9 / 10 : ℝ) < 1 - _ - _
      subst hb'; linarith
    · trivial
    · have k1 := k (sub_pos.mpr (show p 0 < 2 / 5 from hp)) (sub_pos.mpr (show q 0 < 2 / 5 from hq))
      show _ < (2 / 5 : ℝ)
      subst hb'; linarith
    · have k1 := k (sub_pos.mpr (show p 1 < 2 / 5 from hp)) (sub_pos.mpr (show q 1 < 2 / 5 from hq))
      show _ < (2 / 5 : ℝ)
      subst hb'; linarith
    · have k1 := k (sub_pos.mpr (show 1 - p 0 - p 1 < 2 / 5 from hp)) (sub_pos.mpr (show 1 - q 0 - q 1 < 2 / 5 from hq))
      show 1 - _ - _ < (2 / 5 : ℝ)
      subst hb'; linarith

lemma pic_tri {k : Fin 8} (hk : 4 ≤ k) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ picU k) : Tri (p 0) (p 1) := by
  rcases hp with h | h
  · exact h.1
  · exfalso
    fin_cases k <;> simp [O] at h hk

lemma convex_pic {k : Fin 8} (hk : 4 ≤ k) {u : Finset (Fin 8)} (hu : k ∈ u) : Convex ℝ (region picU u) := by
  have : region picU u = ⋂ i ∈ u, {p : EuclideanSpace ℝ (Fin 2) | Tri (p 0) (p 1) ∧ Q (p 0) (p 1) i} := by
    ext p
    simp only [mem_region, Set.mem_iInter]
    constructor
    · intro h i hi
      have hT := pic_tri hk (h k hu)
      exact ⟨hT, (h i hi).elim (fun h => h.2) fun h => absurd (O_left h) (by linarith [hT.1])⟩
    · exact fun h i hi => Or.inl (h i hi)
  rw [this]
  exact convex_iInter fun i => convex_iInter fun _ => convex_TQ i

/-- Barycentric form of a petal in the triangle. -/
def Petal (l : Fin 3 → ℝ) (i : Fin 4) : Prop :=
  (i = 0 → ∀ k, 1 / 5 < l k ∧ l k < 2 / 5) ∧ ∀ k : Fin 3, i = k.succ → 9 / 10 < l k

lemma no_line {x y z : Fin 3 → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k) (hx1 : x 0 + x 1 + x 2 = 1) (hy1 : y 0 + y 1 + y 2 = 1)
    (hz : ∀ k, z k = a * x k + b * y k) {i j m : Fin 4} (hij : i ≠ j) (_ : i ≠ m) (hjm : j ≠ m)
    (h1 : Petal x i) (h2 : Petal z j) (h3 : Petal y m) : False := by
  have other : ∀ (l : Fin 3 → ℝ), (∀ k, 0 < l k) → l 0 + l 1 + l 2 = 1 → ∀ r k : Fin 3, r ≠ k → 9 / 10 < l r →
      l k < 1 / 10 := by
    intro l hl hs r k hrk hr
    have a0 := hl 0; have a1 := hl 1; have a2 := hl 2
    fin_cases r <;> fin_cases k <;> simp at hrk hr ⊢ <;> linarith
  have small : ∀ (l : Fin 3 → ℝ), (∀ k, 0 < l k) → l 0 + l 1 + l 2 = 1 → ∀ (i : Fin 4) (k : Fin 3), i ≠ k.succ →
      Petal l i → l k < 1 / 2 := by
    intro l hl hs i k hik hp
    rcases Fin.eq_zero_or_eq_succ i with h | ⟨r, h⟩
    · linarith [(hp.1 h k).2]
    · have : r ≠ k := fun h' => hik (by rw [h, h'])
      linarith [other l hl hs r k this (hp.2 r h)]
  rcases Fin.eq_zero_or_eq_succ j with h | ⟨k, h⟩
  · obtain ⟨r, hr⟩ := Fin.exists_succ_eq_of_ne_zero (fun h' => hij (h'.trans h.symm) : i ≠ 0)
    obtain ⟨s, hs⟩ := Fin.exists_succ_eq_of_ne_zero (fun h' => hjm (h.trans h'.symm) : m ≠ 0)
    have : ∀ r s : Fin 3, ∃ k, r ≠ k ∧ s ≠ k := by decide
    obtain ⟨k, hk1, hk2⟩ := this r s
    have e1 := other x hx hx1 r k hk1 (h1.2 r hr.symm)
    have e2 := other y hy hy1 s k hk2 (h3.2 s hs.symm)
    have e3 := (h2.1 h k).1
    have e4 := pos_combo ha hb hab (sub_pos.mpr e1) (sub_pos.mpr e2)
    rw [hz k] at e3
    have hb' : b = 1 - a := by linarith
    subst hb'; linarith
  · have e1 := small x hx hx1 i k (fun h' => hij (h'.trans h.symm)) h1
    have e2 := small y hy hy1 m k (fun h' => hjm (h.trans h'.symm)) h3
    have e3 := h2.2 k h
    have e4 := pos_combo ha hb hab (sub_pos.mpr e1) (sub_pos.mpr e2)
    rw [hz k] at e3
    have hb' : b = 1 - a := by linarith
    subst hb'; linarith

set_option maxRecDepth 10000 in
lemma petal_of_mem {p : EuclideanSpace ℝ (Fin 2)} (hT : Tri (p 0) (p 1)) (i : Fin 4)
    (hp : p ∈ picU (Fin.castLE (by norm_num) i)) : Petal ![p 0, p 1, 1 - p 0 - p 1] i := by
  have hQ : Q (p 0) (p 1) (Fin.castLE (by norm_num) i) :=
    hp.elim (fun h => h.2) fun h => absurd (O_left h) (by linarith [hT.1])
  obtain ⟨h1, h2, h3⟩ := hT
  fin_cases i
  · obtain ⟨r1, r2, r3⟩ : p 0 < 2 / 5 ∧ p 1 < 2 / 5 ∧ 1 - p 0 - p 1 < 2 / 5 := hQ
    refine ⟨fun _ k => ?_, fun k hk => absurd hk (Fin.succ_ne_zero k).symm⟩
    fin_cases k <;> simp <;> constructor <;> linarith
  · have hQ : 9 / 10 < p 0 := hQ
    exact ⟨fun h => absurd h (by decide), fun k hk => by fin_cases k <;> first | exact hQ | exact absurd hk (by decide)⟩
  · have hQ : 9 / 10 < p 1 := hQ
    exact ⟨fun h => absurd h (by decide), fun k hk => by fin_cases k <;> first | exact hQ | exact absurd hk (by decide)⟩
  · have hQ : 9 / 10 < 1 - p 0 - p 1 := hQ
    exact ⟨fun h => absurd h (by decide), fun k hk => by fin_cases k <;> first | exact hQ | exact absurd hk (by decide)⟩

/-! ### Second realization: one petal is an interval -/

/-- Pairwise distinct positive integers attached to the sets of neurons. -/
noncomputable def rho (c : Finset (Fin 8)) : ℝ := ((((Fintype.equivFin (Finset (Fin 8))) c : ℕ) + 1 : ℕ) : ℝ)

lemma rho_pos (c : Finset (Fin 8)) : 1 ≤ rho c := by
  exact Nat.one_le_cast.mpr (Nat.le_add_left 1 _)

lemma rho_close {c c' : Finset (Fin 8)} {r : ℝ} (h : |r - rho c| < 1 / 4) (h' : |r - rho c'| < 1 / 4) : c = c' := by
  have h1 := abs_lt.mp h
  have h2 := abs_lt.mp h'
  unfold rho at h1 h2
  set p : ℕ := ((Fintype.equivFin (Finset (Fin 8))) c : ℕ) + 1 with hp
  set q : ℕ := ((Fintype.equivFin (Finset (Fin 8))) c' : ℕ) + 1 with hq
  have a1 : (p : ℝ) < (q : ℝ) + 1 := by linarith
  have a2 : (q : ℝ) < (p : ℝ) + 1 := by linarith
  have b1 : p < q + 1 := by exact_mod_cast a1
  have b2 : q < p + 1 := by exact_mod_cast a2
  have : ((Fintype.equivFin (Finset (Fin 8))) c : ℕ) = ((Fintype.equivFin (Finset (Fin 8))) c' : ℕ) := by omega
  exact (Fintype.equivFin (Finset (Fin 8))).injective (Fin.ext this)

/-- The words used on the interval `(-5, 0)`. -/
def seg (i : Fin 8) (F : Finset (Fin 8)) (x : ℝ) (j : Fin 8) : Prop :=
  j = i ∨ (-4 < x ∧ x < -3 ∧ j ∈ ({0, 1, 2, 3} : Finset (Fin 8))) ∨ (-2 < x ∧ x < -1 ∧ j ∈ F)

/-- The second realization, for the petal `i` with rim word `F`. -/
def lineU (i : Fin 8) (F : Finset (Fin 8)) (j : Fin 8) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {p | (-5 < p 0 ∧ p 0 < 0 ∧ seg i F (p 0) j) ∨ ∃ w ∈ words, i ∉ w ∧ j ∈ w ∧ |p 0 - rho w| < 1 / 4}

/-- `i` is a petal and `F` its word on the rim. -/
def Good (i : Fin 8) (F : Finset (Fin 8)) : Prop :=
  {i} ∈ words ∧ F ∈ words ∧ i ∈ F ∧ i ∈ ({0, 1, 2, 3} : Finset (Fin 8)) ∧ ({0, 1, 2, 3} : Finset (Fin 8)) ∩ F = {i} ∧
    ∀ w ∈ words, i ∈ w → w = {i} ∨ w = {0, 1, 2, 3} ∨ w = F

lemma seg_pattern {i : Fin 8} {F : Finset (Fin 8)} (h : Good i F) (x : ℝ) :
    ∃ w, (w = {i} ∨ w = {0, 1, 2, 3} ∨ w = F) ∧ ∀ j, seg i F x j ↔ j ∈ w := by
  obtain ⟨-, -, hF, hA, -, -⟩ := h
  by_cases h1 : -4 < x ∧ x < -3
  · refine ⟨{0, 1, 2, 3}, Or.inr (Or.inl rfl), fun j => ⟨?_, fun hj => Or.inr (Or.inl ⟨h1.1, h1.2, hj⟩)⟩⟩
    rintro (rfl | ⟨-, -, h⟩ | ⟨h, -, -⟩)
    · exact hA
    · exact h
    · linarith [h1.2]
  by_cases h2 : -2 < x ∧ x < -1
  · refine ⟨F, Or.inr (Or.inr rfl), fun j => ⟨?_, fun hj => Or.inr (Or.inr ⟨h2.1, h2.2, hj⟩)⟩⟩
    rintro (rfl | ⟨a, b, -⟩ | ⟨-, -, h⟩)
    · exact hF
    · exact absurd ⟨a, b⟩ h1
    · exact h
  · refine ⟨{i}, Or.inl rfl, fun j => ⟨?_, fun hj => Or.inl (by simpa using hj)⟩⟩
    rintro (rfl | ⟨a, b, -⟩ | ⟨a, b, -⟩)
    · simp
    · exact absurd ⟨a, b⟩ h1
    · exact absurd ⟨a, b⟩ h2

lemma words_mem {i : Fin 8} {F w : Finset (Fin 8)} (h : Good i F) (hw : w = {i} ∨ w = {0, 1, 2, 3} ∨ w = F) : w ∈ words := by
  rcases hw with rfl | rfl | rfl
  · exact h.1
  · decide
  · exact h.2.1

lemma isOpen_lineU (i : Fin 8) (F : Finset (Fin 8)) (j : Fin 8) : IsOpen (lineU i F j) := by
  have o1 : ∀ (P : Prop) (a b : ℝ), IsOpen {p : EuclideanSpace ℝ (Fin 1) | a < p 0 ∧ p 0 < b ∧ P} := fun P a b =>
    IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) isOpen_const)
  have o2 : IsOpen {p : EuclideanSpace ℝ (Fin 1) | ∃ w ∈ words, i ∉ w ∧ j ∈ w ∧ |p 0 - rho w| < 1 / 4} := by
    have : {p : EuclideanSpace ℝ (Fin 1) | ∃ w ∈ words, i ∉ w ∧ j ∈ w ∧ |p 0 - rho w| < 1 / 4} =
        ⋃ w, ⋃ (_ : w ∈ words ∧ i ∉ w ∧ j ∈ w), {p | |p 0 - rho w| < 1 / 4} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, and_assoc]
    rw [this]
    exact isOpen_iUnion fun c => isOpen_iUnion fun _ => isOpen_lt (by fun_prop) (by fun_prop)
  have o3 : IsOpen {p : EuclideanSpace ℝ (Fin 1) | -5 < p 0 ∧ p 0 < 0 ∧ seg i F (p 0) j} :=
    IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop))
      (isOpen_or isOpen_const (isOpen_or (o1 _ _ _) (o1 _ _ _))))
  exact o3.union o2

lemma line_pattern {i : Fin 8} {F : Finset (Fin 8)} (h : Good i F) {p : EuclideanSpace ℝ (Fin 1)} (h1 : -5 < p 0) (h2 : p 0 < 0)
    (j : Fin 8) : p ∈ lineU i F j ↔ seg i F (p 0) j := by
  refine ⟨?_, fun h => Or.inl ⟨h1, h2, h⟩⟩
  rintro (h | ⟨w, -, -, -, hw⟩)
  · exact h.2.2
  · have := (abs_lt.mp hw).1
    linarith [rho_pos w]

lemma lineU_realizes {i : Fin 8} {F : Finset (Fin 8)} (h : Good i F) : Realizes code (lineU i F) := by
  refine ⟨isOpen_lineU i F, fun σ => ⟨fun hσ => ?_, ?_⟩⟩
  · have hσ' : σ ∈ words := hσ
    by_cases hi : i ∈ σ
    · have pick : ∃ x : ℝ, -5 < x ∧ x < 0 ∧ ∀ j, seg i F x j ↔ j ∈ σ := by
        rcases h.2.2.2.2.2 σ hσ' hi with rfl | rfl | rfl
        · exact ⟨-5 / 2, by norm_num, by norm_num, fun j => by unfold seg; norm_num⟩
        · refine ⟨-7 / 2, by norm_num, by norm_num, fun j => ⟨?_, fun hj => Or.inr (Or.inl ⟨by norm_num, by norm_num, hj⟩)⟩⟩
          rintro (rfl | ⟨-, -, h⟩ | ⟨h, -, -⟩)
          · exact hi
          · exact h
          · norm_num at h
        · refine ⟨-3 / 2, by norm_num, by norm_num, fun j => ⟨?_, fun hj => Or.inr (Or.inr ⟨by norm_num, by norm_num, hj⟩)⟩⟩
          rintro (rfl | ⟨-, h, -⟩ | ⟨-, -, h⟩)
          · exact hi
          · norm_num at h
          · exact h
      obtain ⟨x, hx1, hx2, hx⟩ := pick
      refine ⟨EuclideanSpace.single 0 x, fun j => ?_⟩
      have e : (EuclideanSpace.single 0 x : EuclideanSpace ℝ (Fin 1)) 0 = x := by simp
      rw [line_pattern h (by rw [e]; exact hx1) (by rw [e]; exact hx2), e]
      exact hx j
    · refine ⟨EuclideanSpace.single 0 (rho σ), fun j => ?_⟩
      have e : (EuclideanSpace.single 0 (rho σ) : EuclideanSpace ℝ (Fin 1)) 0 = rho σ := by simp
      have hcl : |(EuclideanSpace.single 0 (rho σ) : EuclideanSpace ℝ (Fin 1)) 0 - rho σ| < 1 / 4 := by rw [e]; norm_num
      refine ⟨?_, fun hj => Or.inr ⟨σ, hσ', hi, hj, hcl⟩⟩
      rintro (⟨-, h2, -⟩ | ⟨w, -, -, hj, hw⟩)
      · rw [e] at h2; linarith [rho_pos σ]
      · exact rho_close hw hcl ▸ hj
  · rintro ⟨p, hp⟩
    show σ ∈ words
    by_cases hr : -5 < p 0 ∧ p 0 < 0
    · obtain ⟨w, hw, hwp⟩ := seg_pattern h (p 0)
      have : σ = w := by
        ext j
        rw [← hp j, line_pattern h hr.1 hr.2, hwp j]
      rw [this]; exact words_mem h hw
    · by_cases hex : ∃ w ∈ words, i ∉ w ∧ |p 0 - rho w| < 1 / 4
      · obtain ⟨w, hw, hiw, hcl⟩ := hex
        have : σ = w := by
          ext j
          rw [← hp j]
          refine ⟨?_, fun hj => Or.inr ⟨w, hw, hiw, hj, hcl⟩⟩
          rintro (⟨a, b, -⟩ | ⟨w', -, -, hj, hw'⟩)
          · exact absurd ⟨a, b⟩ hr
          · exact rho_close hw' hcl ▸ hj
        rw [this]; exact hw
      · have : σ = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
          rcases (hp j).mpr hj with ⟨a, b, -⟩ | ⟨w, hw, hiw, -, hcl⟩
          · exact hr ⟨a, b⟩
          · exact hex ⟨w, hw, hiw, hcl⟩
        rw [this]; decide

lemma line_range {i : Fin 8} {F : Finset (Fin 8)} {p : EuclideanSpace ℝ (Fin 1)} (hp : p ∈ lineU i F i) :
    -5 < p 0 ∧ p 0 < 0 := by
  rcases hp with h | ⟨w, -, h, h', -⟩
  · exact ⟨h.1, h.2.1⟩
  · exact absurd h' h

lemma convex_Ioo_coord (a b : ℝ) : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) | a < p 0 ∧ p 0 < b} :=
  (convex_Ioo a b).linear_preimage (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap

lemma convex_line {i : Fin 8} {F : Finset (Fin 8)} (h : Good i F) {u : Finset (Fin 8)} (hu : i ∈ u) :
    Convex ℝ (region (lineU i F) u) := by
  have mem : ∀ p, p ∈ region (lineU i F) u ↔ (-5 < p 0 ∧ p 0 < 0) ∧ ∀ j ∈ u, seg i F (p 0) j := by
    intro p
    refine ⟨fun hp => ?_, fun hp j hj => Or.inl ⟨hp.1.1, hp.1.2, hp.2 j hj⟩⟩
    have hr := line_range (hp i hu)
    exact ⟨hr, fun j hj => (line_pattern h hr.1 hr.2 j).mp (hp j hj)⟩
  by_cases h0 : ∀ j ∈ u, j = i
  · have : region (lineU i F) u = {p | -5 < p 0 ∧ p 0 < 0} := by
      ext p; rw [mem p]
      exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => Or.inl (h0 j hj)⟩⟩
    rw [this]; exact convex_Ioo_coord _ _
  push Not at h0
  obtain ⟨j, hj, hji⟩ := h0
  by_cases hA : j ∈ ({0, 1, 2, 3} : Finset (Fin 8))
  · have hjF : j ∉ F := fun hF => hji (by
      have : j ∈ ({0, 1, 2, 3} : Finset (Fin 8)) ∩ F := Finset.mem_inter.mpr ⟨hA, hF⟩
      rw [h.2.2.2.2.1] at this
      simpa using this)
    by_cases hall : ∀ j ∈ u, j ∈ ({0, 1, 2, 3} : Finset (Fin 8))
    · have : region (lineU i F) u = {p | -4 < p 0 ∧ p 0 < -3} := by
        ext p; rw [mem p]
        constructor
        · rintro ⟨-, hp⟩
          rcases hp j hj with h' | ⟨a, b, -⟩ | ⟨-, -, h'⟩
          · exact absurd h' hji
          · exact ⟨a, b⟩
          · exact absurd h' hjF
        · rintro ⟨a, b⟩
          exact ⟨⟨by linarith, by linarith⟩, fun j hj => Or.inr (Or.inl ⟨a, b, hall j hj⟩)⟩
      rw [this]; exact convex_Ioo_coord _ _
    · push Not at hall
      obtain ⟨m, hm, hmA⟩ := hall
      have : region (lineU i F) u = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun p hp => ?_
        have hp := ((mem p).mp hp).2
        rcases hp j hj with h' | ⟨a, b, -⟩ | ⟨-, -, h'⟩
        · exact hji h'
        · rcases hp m hm with h' | ⟨-, -, h'⟩ | ⟨a', -, -⟩
          · exact hmA (h' ▸ h.2.2.2.1)
          · exact hmA h'
          · linarith
        · exact hjF h'
      rw [this]; exact convex_empty
  · by_cases hall : ∀ j ∈ u, j ∈ F
    · have : region (lineU i F) u = {p | -2 < p 0 ∧ p 0 < -1} := by
        ext p; rw [mem p]
        constructor
        · rintro ⟨-, hp⟩
          rcases hp j hj with h' | ⟨-, -, h'⟩ | ⟨a, b, -⟩
          · exact absurd h' hji
          · exact absurd h' hA
          · exact ⟨a, b⟩
        · rintro ⟨a, b⟩
          exact ⟨⟨by linarith, by linarith⟩, fun j hj => Or.inr (Or.inr ⟨a, b, hall j hj⟩)⟩
      rw [this]; exact convex_Ioo_coord _ _
    · push Not at hall
      obtain ⟨m, hm, hmF⟩ := hall
      have : region (lineU i F) u = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun p hp => ?_
        have hp := ((mem p).mp hp).2
        rcases hp j hj with h' | ⟨-, -, h'⟩ | ⟨a, b, -⟩
        · exact hji h'
        · exact hA h'
        · rcases hp m hm with h' | ⟨-, b', -⟩ | ⟨-, -, h'⟩
          · exact hmF (h' ▸ h.2.2.1)
          · linarith
          · exact hmF h'
      rw [this]; exact convex_empty

/-- Every petal has a rim word. -/
lemma exists_good : ∀ i : Fin 8, i < 4 → ∃ F ∈ words, Good i F := by
  intro i hi
  have mk : ∀ F, F ∈ words ∧ {i} ∈ words ∧ i ∈ F ∧ i ∈ ({0, 1, 2, 3} : Finset (Fin 8)) ∧
      ({0, 1, 2, 3} : Finset (Fin 8)) ∩ F = {i} → (∀ w ∈ words, i ∈ w → w = {i} ∨ w = {0, 1, 2, 3} ∨ w = F) →
      ∃ F ∈ words, Good i F := fun F h h' => ⟨F, h.1, h.2.1, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h'⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact mk {0, 4, 5, 6, 7} (by decide +kernel) (by decide +kernel)
  · exact mk {1, 4, 6, 7} (by decide +kernel) (by decide +kernel)
  · exact mk {2, 4, 5, 7} (by decide +kernel) (by decide +kernel)
  · exact mk {3, 4, 5, 6} (by decide +kernel) (by decide +kernel)

/-! ### No wheel -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- The code has no wheel. -/
theorem no_wheel (a b c t : Finset (Fin 8)) : ¬ IsWheel code a b c t := by
  intro hw
  -- combinatorial consequences of W(i) and W(ii)
  obtain ⟨⟨e1, e2, e3, e4⟩, e5, e6⟩ := hw 2 picU picU_realizes
  have pt : ∀ w ∈ words, ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ picU i ↔ i ∈ w := fun w hw =>
    (picU_realizes.2 w).mp hw
  have reg : ∀ {w : Finset (Fin 8)} {x : EuclideanSpace ℝ (Fin 2)}, (∀ i, x ∈ picU i ↔ i ∈ w) →
      ∀ s : Finset (Fin 8), x ∈ region picU s ↔ s ⊆ w := fun hx s =>
    ⟨fun h i hi => (hx i).mp (h i hi), fun h i hi => (hx i).mpr (h hi)⟩
  have no : ∀ w ∈ words, a ⊆ w → b ⊆ w → c ⊆ w → t ⊆ w → False := by
    intro w hw ha hb hc ht
    obtain ⟨x, hx⟩ := pt w hw
    have : x ∈ region picU a ∩ region picU b ∩ region picU c ∩ region picU t :=
      ⟨⟨⟨(reg hx a).mpr ha, (reg hx b).mpr hb⟩, (reg hx c).mpr hc⟩, (reg hx t).mpr ht⟩
    rw [e5] at this
    exact this
  have nab : ∀ w ∈ words, a ⊆ w → b ⊆ w → t ⊆ w → False := by
    intro w hw ha hb ht
    obtain ⟨x, hx⟩ := pt w hw
    have : x ∈ region picU a ∩ region picU b := ⟨(reg hx a).mpr ha, (reg hx b).mpr hb⟩
    rw [e1] at this
    exact no w hw ha hb ((reg hx c).mp this.2) ht
  have nac : ∀ w ∈ words, a ⊆ w → c ⊆ w → t ⊆ w → False := by
    intro w hw ha hc ht
    obtain ⟨x, hx⟩ := pt w hw
    have : x ∈ region picU a ∩ region picU c := ⟨(reg hx a).mpr ha, (reg hx c).mpr hc⟩
    rw [e2] at this
    exact no w hw ha ((reg hx b).mp this.1.2) hc ht
  have nbc : ∀ w ∈ words, b ⊆ w → c ⊆ w → t ⊆ w → False := by
    intro w hw hb hc ht
    obtain ⟨x, hx⟩ := pt w hw
    have : x ∈ region picU b ∩ region picU c := ⟨(reg hx b).mpr hb, (reg hx c).mpr hc⟩
    rw [e3] at this
    exact no w hw ((reg hx a).mp this.1.1) hb hc ht
  obtain ⟨x0, ⟨h0a, h0b⟩, h0c⟩ := e4
  obtain ⟨w0, hw0, hx0⟩ := exists_pattern picU_realizes x0
  have ha0 := (reg hx0 a).mp h0a
  have hb0 := (reg hx0 b).mp h0b
  have hc0 := (reg hx0 c).mp h0c
  by_cases hk : ∃ k ∈ t, 4 ≤ k
  · -- the rim is in the triangle
    obtain ⟨k, hkt, hk4⟩ := hk
    have conv : ∀ s, Convex ℝ (region picU s ∩ region picU t) := fun s => by
      rw [region_union]; exact convex_pic hk4 (Finset.mem_union_right s hkt)
    obtain ⟨x, ⟨hxa, hxt⟩, y, ⟨hyc, hyt⟩, z, hz, hzb, hzt⟩ := e6 (convex_pic hk4 hkt) (conv a) (conv b) (conv c)
    obtain ⟨w1, hw1, hx⟩ := exists_pattern picU_realizes x
    obtain ⟨w2, hw2, hzw⟩ := exists_pattern picU_realizes z
    obtain ⟨w3, hw3, hy⟩ := exists_pattern picU_realizes y
    have a1 := (reg hx a).mp hxa
    have t1 := (reg hx t).mp hxt
    have b2 := (reg hzw b).mp hzb
    have t2 := (reg hzw t).mp hzt
    have c3 := (reg hy c).mp hyc
    have t3 := (reg hy t).mp hyt
    have k4 : ∀ w ∈ words, ∀ k ∈ w, 4 ≤ k → 4 ∈ w := by decide
    have f1 := k4 w1 hw1 k (t1 hkt) hk4
    have f2 := k4 w2 hw2 k (t2 hkt) hk4
    have f3 := k4 w3 hw3 k (t3 hkt) hk4
    -- words on the rim that share a petal are equal
    have same : ∀ w ∈ words, ∀ w' ∈ words, 4 ∈ w → 4 ∈ w' → ∀ i ∈ w, i ∈ w' → i < 4 → w = w' := by decide +kernel
    by_cases h40 : 4 ∈ w0
    · have pa : ∀ i ∈ a, ¬ i < 4 := fun i hi hlt => by
        have := same w0 hw0 w1 hw1 h40 f1 i (ha0 hi) (a1 hi) hlt
        exact no w0 hw0 ha0 hb0 hc0 (this ▸ t1)
      have pb : ∀ i ∈ b, ¬ i < 4 := fun i hi hlt => by
        have := same w0 hw0 w2 hw2 h40 f2 i (hb0 hi) (b2 hi) hlt
        exact no w0 hw0 ha0 hb0 hc0 (this ▸ t2)
      have pc : ∀ i ∈ c, ¬ i < 4 := fun i hi hlt => by
        have := same w0 hw0 w3 hw3 h40 f3 i (hc0 hi) (c3 hi) hlt
        exact no w0 hw0 ha0 hb0 hc0 (this ▸ t3)
      have ptt : ∀ i ∈ t, ¬ i < 4 := fun i hi hlt => by
        have := same w1 hw1 w2 hw2 f1 f2 i (t1 hi) (t2 hi) hlt
        exact nab w1 hw1 a1 (this ▸ b2) t1
      have big : ∀ i : Fin 8, ¬ i < 4 → i ∈ ({0, 4, 5, 6, 7} : Finset (Fin 8)) := by decide
      exact no {0, 4, 5, 6, 7} (by decide) (fun i hi => big i (pa i hi)) (fun i hi => big i (pb i hi))
        (fun i hi => big i (pc i hi)) (fun i hi => big i (ptt i hi))
    · have pet : ∀ w ∈ words, 4 ∉ w → ∀ i ∈ w, i < 4 := by decide
      have ne_a : a.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; rintro rfl
        exact nab w2 hw2 (by simp) b2 t2
      have ne_b : b.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; rintro rfl
        exact nab w1 hw1 a1 (by simp) t1
      have ne_c : c.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; rintro rfl
        exact nac w1 hw1 a1 (by simp) t1
      obtain ⟨i1, hi1⟩ := ne_a
      obtain ⟨i2, hi2⟩ := ne_b
      obtain ⟨i3, hi3⟩ := ne_c
      have l1 := pet w0 hw0 h40 i1 (ha0 hi1)
      have l2 := pet w0 hw0 h40 i2 (hb0 hi2)
      have l3 := pet w0 hw0 h40 i3 (hc0 hi3)
      have d12 : i1 ≠ i2 := by
        rintro rfl
        have := same w1 hw1 w2 hw2 f1 f2 i1 (a1 hi1) (b2 hi2) l1
        exact nab w1 hw1 a1 (this ▸ b2) t1
      have d13 : i1 ≠ i3 := by
        rintro rfl
        have := same w1 hw1 w3 hw3 f1 f3 i1 (a1 hi1) (c3 hi3) l1
        exact nac w1 hw1 a1 (this ▸ c3) t1
      have d23 : i2 ≠ i3 := by
        rintro rfl
        have := same w2 hw2 w3 hw3 f2 f3 i2 (b2 hi2) (c3 hi3) l2
        exact nbc w2 hw2 b2 (this ▸ c3) t2
      have lift : ∀ i : Fin 8, i < 4 → ∃ j : Fin 4, Fin.castLE (by norm_num) j = i := by decide
      obtain ⟨j1, rfl⟩ := lift i1 l1
      obtain ⟨j2, rfl⟩ := lift i2 l2
      obtain ⟨j3, rfl⟩ := lift i3 l3
      have tx := pic_tri hk4 (hxt k hkt)
      have ty := pic_tri hk4 (hyt k hkt)
      have tz := pic_tri hk4 (hzt k hkt)
      obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hz
      refine no_line (x := ![x 0, x 1, 1 - x 0 - x 1]) (y := ![y 0, y 1, 1 - y 0 - y 1]) hr hs hrs ?_ ?_ ?_ ?_ ?_
        (fun h => d12 (by rw [h])) (fun h => d13 (by rw [h])) (fun h => d23 (by rw [h]))
        (petal_of_mem tx j1 (hxa _ hi1)) (petal_of_mem tz j2 (hzb _ hi2)) (petal_of_mem ty j3 (hyc _ hi3))
      · intro m; fin_cases m
        exacts [tx.1, tx.2.1, tx.2.2]
      · intro m; fin_cases m
        exacts [ty.1, ty.2.1, ty.2.2]
      · simp
      · simp
      · have hs' : s = 1 - r := by linarith
        intro m; fin_cases m
        · simp
        · simp
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
          simp
          subst hs'; ring
  · -- the rim consists of petals
    push Not at hk
    have ht : t.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl
      exact no w0 hw0 ha0 hb0 hc0 (by simp)
    obtain ⟨i, hi⟩ := ht
    obtain ⟨F, -, hF⟩ := exists_good i (hk i hi)
    have hR := lineU_realizes hF
    obtain ⟨-, -, e6'⟩ := hw 1 _ hR
    have conv : ∀ s, Convex ℝ (region (lineU i F) s ∩ region (lineU i F) t) := fun s => by
      rw [region_union]; exact convex_line hF (Finset.mem_union_right s hi)
    obtain ⟨x, ⟨hxa, hxt⟩, y, ⟨hyc, hyt⟩, z, -, hzb, hzt⟩ := e6' (convex_line hF hi) (conv a) (conv b) (conv c)
    obtain ⟨w1, hw1, hx⟩ := exists_pattern hR x
    obtain ⟨w2, hw2, hzw⟩ := exists_pattern hR z
    obtain ⟨w3, hw3, hy⟩ := exists_pattern hR y
    have a1 : a ⊆ w1 := fun j hj => (hx j).mp (hxa j hj)
    have t1 : t ⊆ w1 := fun j hj => (hx j).mp (hxt j hj)
    have b2 : b ⊆ w2 := fun j hj => (hzw j).mp (hzb j hj)
    have t2 : t ⊆ w2 := fun j hj => (hzw j).mp (hzt j hj)
    have c3 : c ⊆ w3 := fun j hj => (hy j).mp (hyc j hj)
    have t3 : t ⊆ w3 := fun j hj => (hy j).mp (hyt j hj)
    have cls := hF.2.2.2.2.2
    have s1 : w1 ≠ {i} := by
      rintro rfl
      exact nab w2 hw2 (a1.trans (Finset.singleton_subset_iff.mpr (t2 hi))) b2 t2
    have s2 : w2 ≠ {i} := by
      rintro rfl
      exact nab w1 hw1 a1 (b2.trans (Finset.singleton_subset_iff.mpr (t1 hi))) t1
    have s3 : w3 ≠ {i} := by
      rintro rfl
      exact nac w1 hw1 a1 (c3.trans (Finset.singleton_subset_iff.mpr (t1 hi))) t1
    have n12 : w1 ≠ w2 := fun h => nab w1 hw1 a1 (h ▸ b2) t1
    have n13 : w1 ≠ w3 := fun h => nac w1 hw1 a1 (h ▸ c3) t1
    have n23 : w2 ≠ w3 := fun h => nbc w2 hw2 b2 (h ▸ c3) t2
    rcases (cls w1 hw1 (t1 hi)).resolve_left s1 with q1 | q1 <;>
    rcases (cls w2 hw2 (t2 hi)).resolve_left s2 with q2 | q2 <;>
    rcases (cls w3 hw3 (t3 hi)).resolve_left s3 with q3 | q3 <;>
    first
      | exact n12 (q1.trans q2.symm)
      | exact n13 (q1.trans q3.symm)
      | exact n23 (q2.trans q3.symm)

end NoWheel

/-- Local obstructions and wheels do not suffice. -/
theorem refutation : ¬ ∀ (n : ℕ) (C : Set (Finset (Fin n))), ∅ ∈ C → NoLocalObstruction C →
    (∀ a b c t : Finset (Fin n), ¬ IsWheel C a b c t) → IsConvexCode C := fun h =>
  not_convex (h 8 code (by show ∅ ∈ words; decide) no_local_obstruction no_wheel)

/-- The code has exactly five maximal codewords, so it is a case that Remark 2.33 of the source asks about. -/
theorem five_maximal : (words.filter fun w => ∀ v ∈ words, w ⊆ v → w = v).card = 5 := by
  decide +kernel

end OMA.FourSpokes

theorem OMA.disproof : ¬ (type_of% @OMA.S_neural_code_obstructions_and_wheels_suffice.main) :=
  OMA.FourSpokes.refutation
