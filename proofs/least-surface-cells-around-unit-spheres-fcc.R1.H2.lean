import OMAReductions.R_least_surface_cells_around_unit_spheres_fcc_R1

-- Credit: @GusEllerm
/-!
# Reference perimeter bound for the FCC lattice (`H2`)

We prove `leastArea fcc ≤ ENNReal.ofReal (12 * Real.sqrt 2)` using the closed rhombic dodecahedron
`RD = {x : E3 | |x 0| + |x 1| ≤ √2 ∧ |x 0| + |x 2| ≤ √2 ∧ |x 1| + |x 2| ≤ √2}`:
1. `Metric.ball 0 1 ⊆ RD` by Cauchy–Schwarz `(|x_i| + |x_j|)² ≤ 2 (x_i² + x_j²) < 2`.
2. `IsAddFundamentalDomain (lattice fcc) RD volume` by integer rounding with parity flip on the
   coordinate of largest rounding error, and disjointness of `RDint` from all nonzero FCC translates.
3. `perimeter RD ≤ ENNReal.ofReal (12 * √2)` via Fubini + 1D FTC on each coordinate slice,
   pairing the 24 boundary integrals into 12 rhombic faces via the measure-preserving involution
   `(a, b) ↦ (√2 - a, b)` on `T = {(a, b) | |b| ≤ a ∧ a + |b| ≤ √2}` (area `1`), where each paired
   face integrand satisfies `±φ_i ± φ_j ≤ √2 ‖φ‖ ≤ √2`.
-/

namespace FCC_H2

open OMA.S_least_surface_cells_around_unit_spheres_fcc
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

-- ============================================================
-- Step 0: The rhombic dodecahedron RD
-- ============================================================

noncomputable def r2 : ℝ := Real.sqrt 2

lemma r2_pos : 0 < r2 := Real.sqrt_pos.mpr (by norm_num)
lemma r2_sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

def RD : Set E3 :=
  {x : E3 | |x 0| + |x 1| ≤ r2 ∧ |x 0| + |x 2| ≤ r2 ∧ |x 1| + |x 2| ≤ r2}

def RDint : Set E3 :=
  {x : E3 | |x 0| + |x 1| < r2 ∧ |x 0| + |x 2| < r2 ∧ |x 1| + |x 2| < r2}

lemma isClosed_RD : IsClosed RD := by
  have hc (i : Fin 3) : Continuous (fun x : E3 => |x i|) :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i)
  refine ((isClosed_le ((hc 0).add (hc 1)) continuous_const).inter
    ((isClosed_le ((hc 0).add (hc 2)) continuous_const).inter
     (isClosed_le ((hc 1).add (hc 2)) continuous_const)))

lemma measurableSet_RD : MeasurableSet RD := isClosed_RD.measurableSet

-- ============================================================
-- Step 1: Metric.ball 0 1 ⊆ RD
-- ============================================================

lemma ball_subset_RD : Metric.ball (0 : E3) 1 ⊆ RD := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hnorm : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 < 1 := by
    have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three] at hsq
    exact hsq
  have pair : ∀ a b : ℝ, a ^ 2 + b ^ 2 < 1 → |a| + |b| ≤ r2 := by
    intro a b hab
    have h1 : (|a| + |b|) ^ 2 ≤ r2 ^ 2 := by
      rw [r2_sq]
      nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    nlinarith [r2_pos, abs_nonneg a, abs_nonneg b]
  exact ⟨pair (x 0) (x 1) (by nlinarith [sq_nonneg (x 2)]),
         pair (x 0) (x 2) (by nlinarith [sq_nonneg (x 1)]),
         pair (x 1) (x 2) (by nlinarith [sq_nonneg (x 0)])⟩

lemma volume_ball_diff_RD : volume (Metric.ball (0 : E3) 1 \ RD) = 0 := by
  rw [Set.sdiff_eq_empty.mpr ball_subset_RD, measure_empty]

-- ============================================================
-- Step 2: IsAddFundamentalDomain (lattice fcc) RD volume
-- ============================================================

lemma mem_lattice_fcc (v : E3) :
    v ∈ lattice fcc ↔ ∃ a b c : ℤ, Even (a + b + c) ∧
      v 0 = (a : ℝ) * r2 ∧ v 1 = (b : ℝ) * r2 ∧ v 2 = (c : ℝ) * r2 := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, 1, 0, ⟨1, by ring⟩, by simp [fcc, r2], by simp [fcc, r2], by simp [fcc, r2]⟩
      · exact ⟨1, 0, 1, ⟨1, by ring⟩, by simp [fcc, r2], by simp [fcc, r2], by simp [fcc, r2]⟩
      · exact ⟨0, 1, 1, ⟨1, by ring⟩, by simp [fcc, r2], by simp [fcc, r2], by simp [fcc, r2]⟩
    · exact ⟨0, 0, 0, ⟨0, by ring⟩, by simp, by simp, by simp⟩
    · rintro x y _ _ ⟨a₁, b₁, c₁, ⟨k₁, hk₁⟩, hx0, hx1, hx2⟩ ⟨a₂, b₂, c₂, ⟨k₂, hk₂⟩, hy0, hy1, hy2⟩
      refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, ⟨k₁ + k₂, by omega⟩, ?_, ?_, ?_⟩
      · simp [hx0, hy0]; ring
      · simp [hx1, hy1]; ring
      · simp [hx2, hy2]; ring
    · rintro z x _ ⟨a, b, c, ⟨k, hk⟩, hx0, hx1, hx2⟩
      refine ⟨z * a, z * b, z * c, ⟨z * k, by rw [← mul_add, ← mul_add, hk, mul_add]⟩, ?_, ?_, ?_⟩
      · simp [hx0]; ring
      · simp [hx1]; ring
      · simp [hx2]; ring
  · rintro ⟨a, b, c, ⟨k, hk⟩, hv0, hv1, hv2⟩
    have h0 : fcc 0 ∈ lattice fcc := Submodule.subset_span ⟨0, rfl⟩
    have h1 : fcc 1 ∈ lattice fcc := Submodule.subset_span ⟨1, rfl⟩
    have h2 : fcc 2 ∈ lattice fcc := Submodule.subset_span ⟨2, rfl⟩
    have heq : v = (k - c) • fcc 0 + (k - b) • fcc 1 + (k - a) • fcc 2 := by
      ext i
      fin_cases i
      · simp [fcc, r2, hv0]
        have : ((k : ℝ) - c) + ((k : ℝ) - b) = (a : ℝ) := by
          exact_mod_cast (show (k - c) + (k - b) = a by omega)
        rw [← add_mul, this]
      · simp [fcc, r2, hv1]
        have : ((k : ℝ) - c) + ((k : ℝ) - a) = (b : ℝ) := by
          exact_mod_cast (show (k - c) + (k - a) = b by omega)
        rw [← add_mul, this]
      · simp [fcc, r2, hv2]
        have : ((k : ℝ) - b) + ((k : ℝ) - a) = (c : ℝ) := by
          exact_mod_cast (show (k - b) + (k - a) = c by omega)
        rw [← add_mul, this]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h0)
      (Submodule.smul_mem _ _ h1)) (Submodule.smul_mem _ _ h2)

lemma exists_translate_mem_RD (x : E3) : ∃ g : lattice fcc, (g : E3) + x ∈ RD := by
  let u : Fin 3 → ℝ := fun i => x i / r2
  let n : Fin 3 → ℤ := fun i => round (u i)
  let e : Fin 3 → ℝ := fun i => u i - n i
  have he : ∀ i, |e i| ≤ 1 / 2 := fun i => abs_sub_round (u i)
  have hr2 : r2 ≠ 0 := r2_pos.ne'
  by_cases hev : Even (n 0 + n 1 + n 2)
  · let gvec : E3 := !₂[-(n 0 : ℝ) * r2, -(n 1 : ℝ) * r2, -(n 2 : ℝ) * r2]
    have hg : gvec ∈ lattice fcc := by
      rw [mem_lattice_fcc]
      refine ⟨-n 0, -n 1, -n 2, ?_, ?_, ?_, ?_⟩
      · obtain ⟨k, hk⟩ := hev; exact ⟨-k, by omega⟩
      · simp [gvec]
      · simp [gvec]
      · simp [gvec]
    refine ⟨⟨gvec, hg⟩, ?_⟩
    have hcoord : ∀ i : Fin 3, (gvec + x) i = e i * r2 := by
      intro i; fin_cases i <;>
        simp [gvec, e, u, sub_mul, div_mul_cancel₀ _ hr2, neg_mul] <;> ring
    have pair : ∀ i j : Fin 3, |(gvec + x) i| + |(gvec + x) j| ≤ r2 := by
      intro i j
      rw [hcoord i, hcoord j, abs_mul, abs_mul, abs_of_pos r2_pos]
      nlinarith [he i, he j, r2_pos]
    exact ⟨pair 0 1, pair 0 2, pair 1 2⟩
  · -- Pick k maximizing |e k|
    have hfin : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image Finset.univ (fun i => |e i|) hfin
    let δ : ℤ := if 0 ≤ e k then 1 else -1
    let n' : Fin 3 → ℤ := fun i => if i = k then n k + δ else n i
    have hev' : Even (n' 0 + n' 1 + n' 2) := by
      have hsum : n' 0 + n' 1 + n' 2 = n 0 + n 1 + n 2 + δ := by
        fin_cases k <;> simp [n'] <;> ring
      rw [hsum]
      rw [Int.not_even_iff_odd] at hev
      have hδ : Odd δ := by
        unfold δ; split_ifs
        · exact ⟨0, by ring⟩
        · exact ⟨-1, by ring⟩
      exact hev.add_odd hδ
    let gvec : E3 := !₂[-(n' 0 : ℝ) * r2, -(n' 1 : ℝ) * r2, -(n' 2 : ℝ) * r2]
    have hg : gvec ∈ lattice fcc := by
      rw [mem_lattice_fcc]
      refine ⟨-n' 0, -n' 1, -n' 2, ?_, ?_, ?_, ?_⟩
      · obtain ⟨m, hm⟩ := hev'; exact ⟨-m, by omega⟩
      · simp [gvec]
      · simp [gvec]
      · simp [gvec]
    refine ⟨⟨gvec, hg⟩, ?_⟩
    let e' : Fin 3 → ℝ := fun i => u i - n' i
    have hcoord : ∀ i : Fin 3, (gvec + x) i = e' i * r2 := by
      intro i; fin_cases i <;>
        simp [gvec, e', u, sub_mul, div_mul_cancel₀ _ hr2, neg_mul] <;> ring
    have he'k : |e' k| = 1 - |e k| := by
      have h1 : e' k = e k - δ := by simp [e', e, n']; ring
      rw [h1]
      have hle := he k
      unfold δ
      split_ifs with h0
      · rw [abs_of_nonneg h0, Int.cast_one, abs_of_nonpos (by linarith [abs_le.mp hle])]
        ring
      · have h0' : e k < 0 := lt_of_not_ge h0
        rw [abs_of_neg h0', Int.cast_neg, Int.cast_one, abs_of_nonneg (by linarith [abs_le.mp hle])]
        ring
    have he'ne : ∀ i, i ≠ k → |e' i| = |e i| := by
      intro i hi; simp [e', e, n', hi]
    have pair : ∀ i j : Fin 3, i ≠ j → |(gvec + x) i| + |(gvec + x) j| ≤ r2 := by
      intro i j hij
      rw [hcoord i, hcoord j, abs_mul, abs_mul, abs_of_pos r2_pos]
      have hsum1 : |e' i| + |e' j| ≤ 1 := by
        by_cases hik : i = k
        · subst hik
          rw [he'k, he'ne j hij.symm]
          linarith [hkmax j (Finset.mem_univ j)]
        · by_cases hjk : j = k
          · subst hjk
            rw [he'k, he'ne i hik]
            linarith [hkmax i (Finset.mem_univ i)]
          · rw [he'ne i hik, he'ne j hjk]
            linarith [he i, he j]
      nlinarith [r2_pos]
    exact ⟨pair 0 1 (by decide), pair 0 2 (by decide), pair 1 2 (by decide)⟩

lemma hyperplane_measure_zero (i j : Fin 3) (hij : i ≠ j) (s₁ s₂ c : ℝ) (hs : s₁ ≠ 0) :
    volume {x : E3 | s₁ * x i + s₂ * x j = c} = 0 := by
  let L : E3 →ₗ[ℝ] ℝ :=
    s₁ • EuclideanSpace.proj (𝕜 := ℝ) i + s₂ • EuclideanSpace.proj (𝕜 := ℝ) j
  let K : Submodule ℝ E3 := LinearMap.ker L
  have hK : K ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ K := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    simp [L, EuclideanSpace.proj, hij.symm] at hmem
    exact hs hmem
  let p : E3 := (c / s₁) • EuclideanSpace.single i (1 : ℝ)
  have hsub : {x : E3 | s₁ * x i + s₂ * x j = c} ⊆ (fun x => p + x) '' (K : Set E3) := by
    intro x hx
    refine ⟨x - p, ?_, add_sub_cancel p x⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change s₁ * (x - p) i + s₂ * (x - p) j = 0
    have hpi : p i = c / s₁ := by simp [p]
    have hpj : p j = 0 := by simp [p, hij.symm]
    simp only [PiLp.sub_apply, hpi, hpj, sub_zero]
    have hmul : s₁ * (c / s₁) = c := mul_div_cancel₀ c hs
    have hx' : s₁ * x i + s₂ * x j = c := hx
    nlinarith
  refine measure_mono_null hsub ?_
  rw [show ((fun x => p + x) '' (K : Set E3)) = p +ᵥ (K : Set E3) from rfl]
  rw [measure_vadd]
  exact Measure.addHaar_submodule volume K hK

lemma volume_RD_diff_RDint : volume (RD \ RDint) = 0 := by
  have hsub : RD \ RDint ⊆
      ({x : E3 | 1 * x 0 + 1 * x 1 = r2} ∪ {x : E3 | 1 * x 0 + (-1) * x 1 = r2} ∪
       {x : E3 | (-1) * x 0 + 1 * x 1 = r2} ∪ {x : E3 | (-1) * x 0 + (-1) * x 1 = r2}) ∪
      ({x : E3 | 1 * x 0 + 1 * x 2 = r2} ∪ {x : E3 | 1 * x 0 + (-1) * x 2 = r2} ∪
       {x : E3 | (-1) * x 0 + 1 * x 2 = r2} ∪ {x : E3 | (-1) * x 0 + (-1) * x 2 = r2}) ∪
      ({x : E3 | 1 * x 1 + 1 * x 2 = r2} ∪ {x : E3 | 1 * x 1 + (-1) * x 2 = r2} ∪
       {x : E3 | (-1) * x 1 + 1 * x 2 = r2} ∪ {x : E3 | (-1) * x 1 + (-1) * x 2 = r2}) := by
    intro x ⟨⟨h01, h02, h12⟩, hni⟩
    have hcases : |x 0| + |x 1| = r2 ∨ |x 0| + |x 2| = r2 ∨ |x 1| + |x 2| = r2 := by
      by_contra! h
      exact hni ⟨lt_of_le_of_ne h01 h.1, lt_of_le_of_ne h02 h.2.1, lt_of_le_of_ne h12 h.2.2⟩
    have abs_cases : ∀ a b : ℝ, |a| + |b| = r2 →
        1 * a + 1 * b = r2 ∨ 1 * a + (-1) * b = r2 ∨
        (-1) * a + 1 * b = r2 ∨ (-1) * a + (-1) * b = r2 := by
      intro a b hab
      rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩
      · left; linarith
      · right; left; linarith
      · right; right; left; linarith
      · right; right; right; linarith
    rcases hcases with h | h | h
    · left; left
      rcases abs_cases (x 0) (x 1) h with h' | h' | h' | h'
      · left; left; left; exact h'
      · left; left; right; exact h'
      · left; right; exact h'
      · right; exact h'
    · left; right
      rcases abs_cases (x 0) (x 2) h with h' | h' | h' | h'
      · left; left; left; exact h'
      · left; left; right; exact h'
      · left; right; exact h'
      · right; exact h'
    · right
      rcases abs_cases (x 1) (x 2) h with h' | h' | h' | h'
      · left; left; left; exact h'
      · left; left; right; exact h'
      · left; right; exact h'
      · right; exact h'
  refine measure_mono_null hsub ?_
  repeat' apply measure_union_null
  all_goals exact hyperplane_measure_zero _ _ (by decide) _ _ r2 (by norm_num)

lemma RDint_disjoint_translate {v : E3} (hv : v ∈ lattice fcc) (hv0 : v ≠ 0) :
    Disjoint RDint (v +ᵥ RD) := by
  rw [Set.disjoint_left]
  intro x hx hxv
  obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hxv
  obtain ⟨a, b, c, ⟨k, hk⟩, hv0', hv1', hv2'⟩ := (mem_lattice_fcc v).mp hv
  have pair_lt : ∀ i j : Fin 3, |(v + y) i| + |(v + y) j| < r2 → |y i| + |y j| ≤ r2 →
      |v i| + |v j| < 2 * r2 := by
    intro i j h1 h2
    have hti : |v i| ≤ |(v + y) i| + |y i| := by
      have : v i = (v + y) i - y i := by simp [PiLp.add_apply]
      rw [this]; exact abs_sub _ _
    have htj : |v j| ≤ |(v + y) j| + |y j| := by
      have : v j = (v + y) j - y j := by simp [PiLp.add_apply]
      rw [this]; exact abs_sub _ _
    linarith
  have h01 : |v 0| + |v 1| < 2 * r2 := pair_lt 0 1 hx.1 hy.1
  have h02 : |v 0| + |v 2| < 2 * r2 := pair_lt 0 2 hx.2.1 hy.2.1
  have h12 : |v 1| + |v 2| < 2 * r2 := pair_lt 1 2 hx.2.2 hy.2.2
  rw [hv0', hv1', abs_mul, abs_mul, abs_of_pos r2_pos] at h01
  rw [hv0', hv2', abs_mul, abs_mul, abs_of_pos r2_pos] at h02
  rw [hv1', hv2', abs_mul, abs_mul, abs_of_pos r2_pos] at h12
  have hab : |(a : ℝ)| + |(b : ℝ)| < 2 := by nlinarith [r2_pos]
  have hac : |(a : ℝ)| + |(c : ℝ)| < 2 := by nlinarith [r2_pos]
  have hbc : |(b : ℝ)| + |(c : ℝ)| < 2 := by nlinarith [r2_pos]
  have habZ : |a| + |b| < 2 := by exact_mod_cast hab
  have hacZ : |a| + |c| < 2 := by exact_mod_cast hac
  have hbcZ : |b| + |c| < 2 := by exact_mod_cast hbc
  have hzero : a = 0 ∧ b = 0 ∧ c = 0 := by
    rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
    rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
    rcases abs_cases c with ⟨hc, _⟩ | ⟨hc, _⟩ <;> omega
  apply hv0
  ext i
  fin_cases i
  · simp [hv0', hzero.1]
  · simp [hv1', hzero.2.1]
  · simp [hv2', hzero.2.2]

lemma isAddFundamentalDomain_RD : IsAddFundamentalDomain (lattice fcc) RD volume := by
  refine ⟨measurableSet_RD.nullMeasurableSet, ?_, ?_⟩
  · exact Filter.Eventually.of_forall exists_translate_mem_RD
  · intro g₁ g₂ hne
    change volume ((g₁ +ᵥ RD) ∩ (g₂ +ᵥ RD)) = 0
    let v : E3 := (g₂ : E3) - (g₁ : E3)
    have hv : v ∈ lattice fcc := Submodule.sub_mem _ g₂.2 g₁.2
    have hv0 : v ≠ 0 := by
      intro h; apply hne; apply Subtype.ext; exact (sub_eq_zero.mp h).symm
    have hsub : ((g₁ : E3) +ᵥ RD) ∩ ((g₂ : E3) +ᵥ RD) ⊆ (g₁ : E3) +ᵥ (RD \ RDint) := by
      intro x ⟨hx₁, hx₂⟩
      obtain ⟨y₁, hy₁, rfl⟩ := Set.mem_vadd_set.mp hx₁
      obtain ⟨y₂, hy₂, hy₂eq⟩ := Set.mem_vadd_set.mp hx₂
      refine Set.mem_vadd_set.mpr ⟨y₁, ⟨hy₁, ?_⟩, rfl⟩
      intro hy₁int
      have hy₁mem : y₁ ∈ v +ᵥ RD := by
        refine Set.mem_vadd_set.mpr ⟨y₂, hy₂, ?_⟩
        change ((g₂ : E3) - (g₁ : E3)) + y₂ = y₁
        change (g₂ : E3) + y₂ = (g₁ : E3) + y₁ at hy₂eq
        calc (g₂ : E3) - (g₁ : E3) + y₂ = ((g₂ : E3) + y₂) - (g₁ : E3) := by abel
          _ = ((g₁ : E3) + y₁) - (g₁ : E3) := by rw [hy₂eq]
          _ = y₁ := by abel
      exact Set.disjoint_left.mp (RDint_disjoint_translate hv hv0) hy₁int hy₁mem
    refine measure_mono_null hsub ?_
    rw [measure_vadd]
    exact volume_RD_diff_RDint

-- ============================================================
-- Step 3: perimeter RD ≤ ENNReal.ofReal (12 * Real.sqrt 2)
-- ============================================================

def Tset : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.2| ≤ p.1 ∧ p.1 + |p.2| ≤ r2}
def Sset : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| + |p.2| ≤ r2}

lemma isClosed_Tset : IsClosed Tset :=
  (isClosed_le (continuous_abs.comp continuous_snd) continuous_fst).inter
    (isClosed_le (continuous_fst.add (continuous_abs.comp continuous_snd)) continuous_const)

lemma measurableSet_Tset : MeasurableSet Tset := isClosed_Tset.measurableSet

lemma isClosed_Sset : IsClosed Sset :=
  isClosed_le ((continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd))
    continuous_const

lemma measurableSet_Sset : MeasurableSet Sset := isClosed_Sset.measurableSet

lemma Tset_subset_box : Tset ⊆ Set.Icc 0 r2 ×ˢ Set.Icc (-r2) r2 := by
  intro ⟨a, b⟩ ⟨h1, h2⟩
  have h1' : |b| ≤ a := h1
  have h2' : a + |b| ≤ r2 := h2
  refine ⟨⟨le_trans (abs_nonneg b) h1', by linarith [abs_nonneg b]⟩,
    abs_le.mp (by linarith [abs_nonneg b])⟩

lemma volume_Tset_ne_top : volume Tset ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono Tset_subset_box)
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])

lemma Sset_subset_box : Sset ⊆ Set.Icc (-r2) r2 ×ˢ Set.Icc (-r2) r2 := by
  intro ⟨a, b⟩ h
  have h' : |a| + |b| ≤ r2 := h
  exact ⟨abs_le.mp (by linarith [abs_nonneg b]), abs_le.mp (by linarith [abs_nonneg a])⟩

lemma volume_Sset_ne_top : volume Sset ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono Sset_subset_box)
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])

lemma volume_real_Tset : volume.real Tset = 1 := by
  have hind : Integrable (Tset.indicator (fun _ : ℝ × ℝ => (1 : ℝ))) volume :=
    (integrableOn_const volume_Tset_ne_top).integrable_indicator measurableSet_Tset
  have h1 : volume.real Tset = ∫ p : ℝ × ℝ, Tset.indicator (fun _ => (1 : ℝ)) p := by
    rw [integral_indicator measurableSet_Tset, setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, Measure.volume_eq_prod, integral_prod _ (by simpa [Measure.volume_eq_prod] using hind)]
  have hslice : ∀ a : ℝ, (∫ b : ℝ, Tset.indicator (fun _ => (1 : ℝ)) (a, b)) =
      (Set.Icc 0 (r2 / 2)).indicator (fun x => 2 * x) a +
      (Set.Ioc (r2 / 2) r2).indicator (fun x => 2 * (r2 - x)) a := by
    intro a
    by_cases hlo : a < 0
    · have h0 : ∀ b : ℝ, (a, b) ∉ Tset := fun b ⟨hb, _⟩ => by
        have hb' : |b| ≤ a := hb; linarith [abs_nonneg b]
      have hfn : ∀ b : ℝ, Tset.indicator (fun _ => (1 : ℝ)) (a, b) = 0 :=
        fun b => Set.indicator_of_notMem (h0 b) _
      simp_rw [hfn]
      rw [integral_zero,
        Set.indicator_of_notMem (show a ∉ Set.Icc 0 (r2 / 2) by intro h; linarith [h.1]),
        Set.indicator_of_notMem (show a ∉ Set.Ioc (r2 / 2) r2 by intro h; linarith [h.1, r2_pos]),
        add_zero]
    · have hlo' : 0 ≤ a := le_of_not_gt hlo
      by_cases hmid : a ≤ r2 / 2
      · have hset : {b : ℝ | (a, b) ∈ Tset} = Set.Icc (-a) a := by
          ext b
          change (|b| ≤ a ∧ a + |b| ≤ r2) ↔ (-a ≤ b ∧ b ≤ a)
          constructor
          · intro ⟨h1, _⟩; exact abs_le.mp h1
          · intro ⟨hb1, hb2⟩
            have habs : |b| ≤ a := abs_le.mpr ⟨hb1, hb2⟩
            exact ⟨habs, by linarith⟩
        have hfn : (fun b => Tset.indicator (fun _ => (1 : ℝ)) (a, b)) =
            (Set.Icc (-a) a).indicator (fun _ => (1 : ℝ)) := by
          ext b; by_cases hb : (a, b) ∈ Tset
          · have hb' : b ∈ Set.Icc (-a) a := by rw [← hset]; exact hb
            rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb']
          · have hb' : b ∉ Set.Icc (-a) a := by rw [← hset]; exact hb
            rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb']
        rw [hfn, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        have hmem1 : a ∈ Set.Icc 0 (r2 / 2) := ⟨hlo', hmid⟩
        have hmem2 : a ∉ Set.Ioc (r2 / 2) r2 := fun h => by linarith [h.1]
        rw [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hmem2]; ring
      · have hmid' : r2 / 2 < a := lt_of_not_ge hmid
        by_cases hhi : a ≤ r2
        · have hset : {b : ℝ | (a, b) ∈ Tset} = Set.Icc (-(r2 - a)) (r2 - a) := by
            ext b
            change (|b| ≤ a ∧ a + |b| ≤ r2) ↔ (-(r2 - a) ≤ b ∧ b ≤ r2 - a)
            constructor
            · intro ⟨_, h2⟩; exact abs_le.mp (by linarith)
            · intro ⟨hb1, hb2⟩
              have habs : |b| ≤ r2 - a := abs_le.mpr ⟨hb1, hb2⟩
              exact ⟨by linarith, by linarith⟩
          have hfn : (fun b => Tset.indicator (fun _ => (1 : ℝ)) (a, b)) =
              (Set.Icc (-(r2 - a)) (r2 - a)).indicator (fun _ => (1 : ℝ)) := by
            ext b; by_cases hb : (a, b) ∈ Tset
            · have hb' : b ∈ Set.Icc (-(r2 - a)) (r2 - a) := by rw [← hset]; exact hb
              rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb']
            · have hb' : b ∉ Set.Icc (-(r2 - a)) (r2 - a) := by rw [← hset]; exact hb
              rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb']
          rw [hfn, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
          have hmem1 : a ∉ Set.Icc 0 (r2 / 2) := fun h => by linarith [h.2]
          have hmem2 : a ∈ Set.Ioc (r2 / 2) r2 := ⟨hmid', hhi⟩
          rw [Set.indicator_of_notMem hmem1, Set.indicator_of_mem hmem2]; ring
        · have hhi' : r2 < a := lt_of_not_ge hhi
          have h0 : ∀ b : ℝ, (a, b) ∉ Tset := fun b ⟨_, hb⟩ => by
            have hb' : a + |b| ≤ r2 := hb; linarith [abs_nonneg b]
          have hfn : ∀ b : ℝ, Tset.indicator (fun _ => (1 : ℝ)) (a, b) = 0 :=
            fun b => Set.indicator_of_notMem (h0 b) _
          simp_rw [hfn]
          rw [integral_zero,
            Set.indicator_of_notMem (show a ∉ Set.Icc 0 (r2 / 2) by intro h; linarith [h.2, r2_pos]),
            Set.indicator_of_notMem (show a ∉ Set.Ioc (r2 / 2) r2 by intro h; linarith [h.2]),
            add_zero]
  simp_rw [hslice]
  have hint1 : Integrable ((Set.Icc 0 (r2 / 2)).indicator (fun x => 2 * x)) volume :=
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  have hint2 : Integrable ((Set.Ioc (r2 / 2) r2).indicator (fun x => 2 * (r2 - x))) volume :=
    (((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  rw [integral_add hint1 hint2, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [r2_pos]),
    ← intervalIntegral.integral_of_le (by linarith [r2_pos])]
  have hi1 : ∫ x in (0 : ℝ)..(r2 / 2), (2 * x) = (r2 / 2) ^ 2 - 0 ^ 2 := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := fun x => by
      simpa [pow_one] using hasDerivAt_pow 2 x
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
  have hi2 : ∫ x in (r2 / 2)..r2, (2 * (r2 - x)) = (2 * r2 * r2 - r2 ^ 2) -
      (2 * r2 * (r2 / 2) - (r2 / 2) ^ 2) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => 2 * r2 * t - t ^ 2) (2 * (r2 - x)) x := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => 2 * r2 * t) (2 * r2) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * r2)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa [pow_one] using hasDerivAt_pow 2 x
      have h3 : HasDerivAt (fun t : ℝ => 2 * r2 * t - t ^ 2) (2 * r2 - 2 * x) x := h1.sub h2
      rw [show 2 * (r2 - x) = 2 * r2 - 2 * x by ring]
      exact h3
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
  rw [hi1, hi2]
  nlinarith [r2_sq]

lemma integral_flipT (f : ℝ × ℝ → ℝ) :
    ∫ p in Tset, f (r2 - p.1, p.2) = ∫ p in Tset, f p := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.subLeft r2).prodCongr (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_sub_left volume r2).prod (MeasurePreserving.id volume)
  have hpre : e ⁻¹' Tset = Tset := by
    ext ⟨a, b⟩
    change (|b| ≤ r2 - a ∧ (r2 - a) + |b| ≤ r2) ↔ (|b| ≤ a ∧ a + |b| ≤ r2)
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have h := hmp.setIntegral_preimage_emb e.measurableEmbedding f Tset
  rw [hpre] at h
  exact h

-- Measure-preserving equivalence E3 ≃ᵐ ℝ × (ℝ × ℝ) sending x ↦ (x 0, (x 1, x 2))
noncomputable def e3ToProd : E3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ))

lemma e3ToProd_apply (x : E3) : e3ToProd x = (x 0, (x 1, x 2)) := rfl

lemma e3ToProd_symm_apply (t y z : ℝ) : e3ToProd.symm (t, (y, z)) = !₂[t, y, z] := by
  apply e3ToProd.injective
  rw [e3ToProd.apply_symm_apply, e3ToProd_apply]
  simp

lemma mp_e3ToProd : MeasurePreserving e3ToProd volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)) volume volume := by
    change MeasurePreserving (Prod.map id (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ))
      (volume.prod volume) (volume.prod volume)
    exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)

lemma diag_measure_zero : volume ({p : ℝ × ℝ | p.1 = p.2} ∪ {p : ℝ × ℝ | p.1 = -p.2}) = 0 := by
  refine measure_union_null ?_ ?_
  · let K : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ)
    have hK : K ≠ ⊤ := by
      intro h; have : ((1 : ℝ), (0 : ℝ)) ∈ K := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at this; norm_num at this
    have hsub : {p : ℝ × ℝ | p.1 = p.2} ⊆ (K : Set (ℝ × ℝ)) := by
      intro ⟨a, b⟩ hab
      have h' : a = b := hab
      rw [SetLike.mem_coe, LinearMap.mem_ker]; simp [h']
    exact measure_mono_null hsub (Measure.addHaar_submodule volume K hK)
  · let K : Submodule ℝ (ℝ × ℝ) := LinearMap.ker (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)
    have hK : K ≠ ⊤ := by
      intro h; have : ((1 : ℝ), (0 : ℝ)) ∈ K := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at this; norm_num at this
    have hsub : {p : ℝ × ℝ | p.1 = -p.2} ⊆ (K : Set (ℝ × ℝ)) := by
      intro ⟨a, b⟩ hab
      have h' : a = -b := hab
      rw [SetLike.mem_coe, LinearMap.mem_ker]; simp [h']
    exact measure_mono_null hsub (Measure.addHaar_submodule volume K hK)

lemma integral_deriv0_RD {φ : E3 → E3} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ x in RD, (fderiv ℝ φ x (EuclideanSpace.single 0 1)) 0 =
      (∫ p in Tset, ((φ !₂[r2 - p.1, p.1, p.2]) 0 - (φ !₂[-(r2 - p.1), p.1, p.2]) 0)) +
      (∫ p in Tset, ((φ !₂[r2 - p.1, -p.1, p.2]) 0 - (φ !₂[-(r2 - p.1), -p.1, p.2]) 0)) +
      (∫ p in Tset, ((φ !₂[r2 - p.1, p.2, p.1]) 0 - (φ !₂[-(r2 - p.1), p.2, p.1]) 0)) +
      (∫ p in Tset, ((φ !₂[r2 - p.1, p.2, -p.1]) 0 - (φ !₂[-(r2 - p.1), p.2, -p.1]) 0)) := by
  let F : E3 → ℝ := fun x => (fderiv ℝ φ x (EuclideanSpace.single 0 1)) 0
  have hFcont : Continuous F := by
    have h1 : Continuous (fun x => fderiv ℝ φ x) := hφ.continuous_fderiv (by norm_num)
    have h2 : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single 0 1)) :=
      (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single 0 1)).continuous.comp h1
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp h2
  have hFsupp : HasCompactSupport F := by
    have hsub : Function.support F ⊆ tsupport φ := by
      intro x hx
      by_contra hnx
      have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnx
      have hfd : fderiv ℝ φ x = 0 := by
        rw [h0.fderiv_eq]; simp
      exact hx (by simp [F, hfd])
    exact HasCompactSupport.of_support_subset_isCompact hc hsub
  have hFint : Integrable F volume := hFcont.integrable_of_hasCompactSupport hFsupp
  -- Transfer integral over RD to ℝ × (ℝ × ℝ)
  let G : ℝ × (ℝ × ℝ) → ℝ :=
    (e3ToProd.symm ⁻¹' RD).indicator (fun q => F (e3ToProd.symm q))
  have hGeq : ∫ x in RD, F x = ∫ q : ℝ × (ℝ × ℝ), G q := by
    rw [← integral_indicator measurableSet_RD]
    have h := mp_e3ToProd.symm.integral_comp e3ToProd.symm.measurableEmbedding
      (RD.indicator F)
    rw [← h]
    congr 1
  have hGint : Integrable G volume := by
    have h1 : Integrable (RD.indicator F) volume := hFint.indicator measurableSet_RD
    have h2 := (mp_e3ToProd.symm.integrable_comp_emb e3ToProd.symm.measurableEmbedding).mpr h1
    refine h2.congr (Filter.Eventually.of_forall fun q => ?_)
    change (RD.indicator F) (e3ToProd.symm q) = G q
    dsimp only [G]
    by_cases hq : e3ToProd.symm q ∈ RD
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (show q ∈ e3ToProd.symm ⁻¹' RD from hq)]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (show q ∉ e3ToProd.symm ⁻¹' RD from hq)]
  rw [hGeq, Measure.volume_eq_prod, integral_prod_symm _ (by simpa [Measure.volume_eq_prod] using hGint)]
  -- Evaluate the inner 1D integral for each p = (y, z)
  let hh : ℝ × ℝ → ℝ := fun p => min (r2 - |p.1|) (r2 - |p.2|)
  let B : ℝ × ℝ → ℝ := fun p => (φ !₂[hh p, p.1, p.2]) 0 - (φ !₂[-hh p, p.1, p.2]) 0
  have hinner : ∀ p : ℝ × ℝ, (∫ t : ℝ, G (t, p)) = Sset.indicator B p := by
    intro ⟨y, z⟩
    by_cases hp : (y, z) ∈ Sset
    · have hhh : 0 ≤ hh (y, z) := by
        simp only [hh, le_min_iff]
        have : |y| + |z| ≤ r2 := hp
        exact ⟨by linarith [abs_nonneg z], by linarith [abs_nonneg y]⟩
      have hmem : ∀ t : ℝ, e3ToProd.symm (t, (y, z)) ∈ RD ↔ t ∈ Set.Icc (-hh (y, z)) (hh (y, z)) := by
        intro t
        rw [e3ToProd_symm_apply]
        have hyz : |y| + |z| ≤ r2 := hp
        change (|t| + |y| ≤ r2 ∧ |t| + |z| ≤ r2 ∧ |y| + |z| ≤ r2) ↔
          (-min (r2 - |y|) (r2 - |z|) ≤ t ∧ t ≤ min (r2 - |y|) (r2 - |z|))
        constructor
        · intro ⟨h1, h2, _⟩
          have ht1 := abs_le.mp (show |t| ≤ r2 - |y| by linarith)
          have ht2 := abs_le.mp (show |t| ≤ r2 - |z| by linarith)
          refine ⟨?_, le_min ht1.2 ht2.2⟩
          rw [neg_le]
          exact le_min (by linarith) (by linarith)
        · intro ⟨hlo, hhi⟩
          have hlo1 : -(r2 - |y|) ≤ t := le_trans (neg_le_neg (min_le_left _ _)) hlo
          have hlo2 : -(r2 - |z|) ≤ t := le_trans (neg_le_neg (min_le_right _ _)) hlo
          have hhi1 : t ≤ r2 - |y| := le_trans hhi (min_le_left _ _)
          have hhi2 : t ≤ r2 - |z| := le_trans hhi (min_le_right _ _)
          exact ⟨by linarith [abs_le.mpr ⟨hlo1, hhi1⟩],
                 by linarith [abs_le.mpr ⟨hlo2, hhi2⟩], hyz⟩
      have hfn : (fun t : ℝ => G (t, (y, z))) =
          (Set.Icc (-hh (y, z)) (hh (y, z))).indicator (fun t => F !₂[t, y, z]) := by
        ext t
        dsimp only [G]
        by_cases ht : t ∈ Set.Icc (-hh (y, z)) (hh (y, z))
        · have ht' : (t, (y, z)) ∈ e3ToProd.symm ⁻¹' RD := (hmem t).mpr ht
          rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht, e3ToProd_symm_apply]
        · have ht' : (t, (y, z)) ∉ e3ToProd.symm ⁻¹' RD := fun h => ht ((hmem t).mp h)
          rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
      rw [hfn, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith), Set.indicator_of_mem hp]
      -- Apply 1D FTC to g(t) = (φ !₂[t, y, z]) 0
      let γ : ℝ → E3 := fun t => !₂[t, y, z]
      have hγ : ∀ t : ℝ, HasDerivAt γ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) t := by
        intro t
        have hlin : γ = fun s => !₂[(0 : ℝ), y, z] + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
          ext s i; fin_cases i <;> simp [γ]
        rw [hlin]
        have h1 : HasDerivAt (fun s : ℝ => s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
            ((1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) t :=
          (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        simpa using h1.const_add !₂[(0 : ℝ), y, z]
      let g : ℝ → ℝ := fun t => (φ (γ t)) 0
      have hg : ∀ t : ℝ, HasDerivAt g (F (γ t)) t := by
        intro t
        have hφd : HasFDerivAt φ (fderiv ℝ φ (γ t)) (γ t) :=
          (hφ.differentiable (by norm_num) (γ t)).hasFDerivAt
        have hcomp : HasDerivAt (φ ∘ γ) (fderiv ℝ φ (γ t) (EuclideanSpace.single 0 1)) t :=
          hφd.comp_hasDerivAt t (hγ t)
        exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hcomp
      have hcontFγ : Continuous (fun t => F (γ t)) := by
        have hγc : Continuous γ := by
          have : γ = fun s => !₂[(0 : ℝ), y, z] + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
            ext s i; fin_cases i <;> simp [γ]
          rw [this]; fun_prop
        exact hFcont.comp hγc
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
        (hcontFγ.intervalIntegrable _ _)
    · have h0 : ∀ t : ℝ, e3ToProd.symm (t, (y, z)) ∉ RD := by
        intro t ht
        rw [e3ToProd_symm_apply] at ht
        exact hp ht.2.2
      have hfn : ∀ t : ℝ, G (t, (y, z)) = 0 := fun t => Set.indicator_of_notMem (h0 t) _
      simp_rw [hfn]
      rw [integral_zero, Set.indicator_of_notMem hp]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Sset]
  -- Split Sset into 4 triangles T1, T2, T3, T4
  let T1 : Set (ℝ × ℝ) := Tset
  let T2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.2| ≤ -p.1 ∧ -p.1 + |p.2| ≤ r2}
  let T3 : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| ≤ p.2 ∧ p.2 + |p.1| ≤ r2}
  let T4 : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| ≤ -p.2 ∧ -p.2 + |p.1| ≤ r2}
  have hT2m : MeasurableSet T2 :=
    ((isClosed_le (continuous_abs.comp continuous_snd) continuous_fst.neg).inter
      (isClosed_le (continuous_fst.neg.add (continuous_abs.comp continuous_snd)) continuous_const)).measurableSet
  have hT3m : MeasurableSet T3 :=
    ((isClosed_le (continuous_abs.comp continuous_fst) continuous_snd).inter
      (isClosed_le (continuous_snd.add (continuous_abs.comp continuous_fst)) continuous_const)).measurableSet
  have hT4m : MeasurableSet T4 :=
    ((isClosed_le (continuous_abs.comp continuous_fst) continuous_snd.neg).inter
      (isClosed_le (continuous_snd.neg.add (continuous_abs.comp continuous_fst)) continuous_const)).measurableSet
  have hS_eq : Sset = ((T1 ∪ T2) ∪ T3) ∪ T4 := by
    ext ⟨y, z⟩
    simp only [Sset, T1, T2, T3, T4, Tset, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      rcases le_total |z| |y| with hle | hle
      · rcases le_total 0 y with hy | hy
        · left; left; left; rw [abs_of_nonneg hy] at h hle; exact ⟨hle, h⟩
        · left; left; right; rw [abs_of_nonpos hy] at h hle; exact ⟨hle, h⟩
      · rcases le_total 0 z with hz | hz
        · left; right; rw [abs_of_nonneg hz] at h hle; exact ⟨hle, by linarith⟩
        · right; rw [abs_of_nonpos hz] at h hle; exact ⟨hle, by linarith⟩
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · rw [abs_of_nonneg (le_trans (abs_nonneg z) h1)]; exact h2
      · rw [abs_of_nonpos (show y ≤ 0 by linarith [abs_nonneg z])]; exact h2
      · rw [abs_of_nonneg (le_trans (abs_nonneg y) h1)]; linarith
      · rw [abs_of_nonpos (show z ≤ 0 by linarith [abs_nonneg y])]; linarith
  have hBcont : Continuous B := by
    have hhc : Continuous hh :=
      (continuous_const.sub (continuous_abs.comp continuous_fst)).min
        (continuous_const.sub (continuous_abs.comp continuous_snd))
    have hc1 : Continuous (fun p : ℝ × ℝ => !₂[hh p, p.1, p.2] : ℝ × ℝ → E3) := by
      have : (fun p : ℝ × ℝ => (!₂[hh p, p.1, p.2] : E3)) =
          fun p => hh p • EuclideanSpace.single (0 : Fin 3) 1 +
            p.1 • EuclideanSpace.single (1 : Fin 3) 1 +
            p.2 • EuclideanSpace.single (2 : Fin 3) 1 := by
        ext p i; fin_cases i <;> simp
      rw [this]; fun_prop
    have hc2 : Continuous (fun p : ℝ × ℝ => !₂[-hh p, p.1, p.2] : ℝ × ℝ → E3) := by
      have : (fun p : ℝ × ℝ => (!₂[-hh p, p.1, p.2] : E3)) =
          fun p => (-hh p) • EuclideanSpace.single (0 : Fin 3) 1 +
            p.1 • EuclideanSpace.single (1 : Fin 3) 1 +
            p.2 • EuclideanSpace.single (2 : Fin 3) 1 := by
        ext p i; fin_cases i <;> simp
      rw [this]; fun_prop
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp (hφ.continuous.comp hc1)).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp (hφ.continuous.comp hc2))
  have hBint : IntegrableOn B Sset volume :=
    hBcont.continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_Sset Sset_subset_box)
  have hsub1 : T1 ⊆ Sset := by rw [hS_eq]; intro p hp; exact Or.inl (Or.inl (Or.inl hp))
  have hsub2 : T2 ⊆ Sset := by rw [hS_eq]; intro p hp; exact Or.inl (Or.inl (Or.inr hp))
  have hsub3 : T3 ⊆ Sset := by rw [hS_eq]; intro p hp; exact Or.inl (Or.inr hp)
  have hsub4 : T4 ⊆ Sset := by rw [hS_eq]; intro p hp; exact Or.inr hp
  have hdisj12 : AEDisjoint volume T1 T2 := by
    refine measure_mono_null ?_ diag_measure_zero
    intro ⟨y, z⟩ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    left; have hy : y = 0 := by linarith [abs_nonneg z]
    have hz : z = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg z))
    simp [hy, hz]
  have hdisj12_3 : AEDisjoint volume (T1 ∪ T2) T3 := by
    refine measure_mono_null ?_ diag_measure_zero
    intro ⟨y, z⟩ ⟨h12, ⟨h3, _⟩⟩
    have hyz : |y| = |z| := by
      rcases h12 with ⟨h1, _⟩ | ⟨h2, _⟩
      · have hy : 0 ≤ y := le_trans (abs_nonneg z) h1
        have hz : 0 ≤ z := le_trans (abs_nonneg y) h3
        rw [abs_of_nonneg hy, abs_of_nonneg hz] at *; linarith
      · have hy : y ≤ 0 := by linarith [abs_nonneg z]
        have hz : 0 ≤ z := le_trans (abs_nonneg y) h3
        rw [abs_of_nonpos hy, abs_of_nonneg hz] at *; linarith
    rcases abs_eq_abs.mp hyz with h | h
    · left; exact h
    · right; exact h
  have hdisj123_4 : AEDisjoint volume ((T1 ∪ T2) ∪ T3) T4 := by
    refine measure_mono_null ?_ diag_measure_zero
    intro ⟨y, z⟩ ⟨h123, ⟨h4, _⟩⟩
    have hyz : |y| = |z| := by
      rcases h123 with (⟨h1, _⟩ | ⟨h2, _⟩) | ⟨h3, _⟩
      · have hy : 0 ≤ y := le_trans (abs_nonneg z) h1
        have hz : z ≤ 0 := by linarith [abs_nonneg y]
        rw [abs_of_nonneg hy, abs_of_nonpos hz] at *; linarith
      · have hy : y ≤ 0 := by linarith [abs_nonneg z]
        have hz : z ≤ 0 := by linarith [abs_nonneg y]
        rw [abs_of_nonpos hy, abs_of_nonpos hz] at *; linarith
      · have hz : z = 0 := by linarith [abs_nonneg y]
        have hy : y = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg y))
        simp [hy, hz]
    rcases abs_eq_abs.mp hyz with h | h
    · left; exact h
    · right; exact h
  rw [hS_eq,
    setIntegral_union₀ hdisj123_4 hT4m.nullMeasurableSet
      (hBint.mono_set (by intro p hp; rw [hS_eq]; exact Or.inl hp)) (hBint.mono_set hsub4),
    setIntegral_union₀ hdisj12_3 hT3m.nullMeasurableSet
      (hBint.mono_set (by intro p hp; rw [hS_eq]; exact Or.inl (Or.inl hp))) (hBint.mono_set hsub3),
    setIntegral_union₀ hdisj12 hT2m.nullMeasurableSet
      (hBint.mono_set hsub1) (hBint.mono_set hsub2)]
  -- Simplify each of the 4 integrals to an integral over Tset
  have hI1 : ∫ p in T1, B p =
      ∫ p in Tset, ((φ !₂[r2 - p.1, p.1, p.2]) 0 - (φ !₂[-(r2 - p.1), p.1, p.2]) 0) := by
    refine setIntegral_congr_fun measurableSet_Tset fun ⟨a, b⟩ ⟨h1, _⟩ => ?_
    have hha : hh (a, b) = r2 - a := by
      simp only [hh, abs_of_nonneg (le_trans (abs_nonneg b) h1)]
      exact min_eq_left (by linarith)
    simp [B, hha]
  have hI2 : ∫ p in T2, B p =
      ∫ p in Tset, ((φ !₂[r2 - p.1, -p.1, p.2]) 0 - (φ !₂[-(r2 - p.1), -p.1, p.2]) 0) := by
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
    have hmp : MeasurePreserving e volume volume := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
    have hpre : e ⁻¹' T2 = Tset := by
      ext ⟨a, b⟩
      change (|b| ≤ -(-a) ∧ -(-a) + |b| ≤ r2) ↔ (|b| ≤ a ∧ a + |b| ≤ r2)
      simp
    rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding B T2, hpre]
    refine setIntegral_congr_fun measurableSet_Tset fun ⟨a, b⟩ ⟨h1, _⟩ => ?_
    have hha : hh (-a, b) = r2 - a := by
      simp only [hh, abs_neg, abs_of_nonneg (le_trans (abs_nonneg b) h1)]
      exact min_eq_left (by linarith)
    change B (-a, b) = _
    simp [B, hha]
  have hI3 : ∫ p in T3, B p =
      ∫ p in Tset, ((φ !₂[r2 - p.1, p.2, p.1]) 0 - (φ !₂[-(r2 - p.1), p.2, p.1]) 0) := by
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.prodComm
    have hmp : MeasurePreserving e volume volume := by
      rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
    have hpre : e ⁻¹' T3 = Tset := by
      ext ⟨a, b⟩
      change (|b| ≤ a ∧ a + |b| ≤ r2) ↔ (|b| ≤ a ∧ a + |b| ≤ r2)
      rfl
    rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding B T3, hpre]
    refine setIntegral_congr_fun measurableSet_Tset fun ⟨a, b⟩ ⟨h1, _⟩ => ?_
    have hha : hh (b, a) = r2 - a := by
      simp only [hh, abs_of_nonneg (le_trans (abs_nonneg b) h1)]
      exact min_eq_right (by linarith)
    change B (b, a) = _
    simp [B, hha]
  have hI4 : ∫ p in T4, B p =
      ∫ p in Tset, ((φ !₂[r2 - p.1, p.2, -p.1]) 0 - (φ !₂[-(r2 - p.1), p.2, -p.1]) 0) := by
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodComm
    have hmp : MeasurePreserving e volume volume := by
      rw [Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap.comp
        ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume))
    have hpre : e ⁻¹' T4 = Tset := by
      ext ⟨a, b⟩
      change (|b| ≤ -(-a) ∧ -(-a) + |b| ≤ r2) ↔ (|b| ≤ a ∧ a + |b| ≤ r2)
      simp
    rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding B T4, hpre]
    refine setIntegral_congr_fun measurableSet_Tset fun ⟨a, b⟩ ⟨h1, _⟩ => ?_
    have hha : hh (b, -a) = r2 - a := by
      simp only [hh, abs_neg, abs_of_nonneg (le_trans (abs_nonneg b) h1)]
      exact min_eq_right (by linarith)
    change B (b, -a) = _
    simp [B, hha]
  rw [hI1, hI2, hI3, hI4]

-- Coordinate swap linear isometries
noncomputable def swapIso (σ : Equiv.Perm (Fin 3)) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

lemma swapIso_apply (σ : Equiv.Perm (Fin 3)) (x : E3) (i : Fin 3) :
    swapIso σ x i = x (σ.symm i) := by
  simp [swapIso, LinearIsometryEquiv.piLpCongrLeft_apply]

lemma swapIso_preimage_RD (σ : Equiv.Perm (Fin 3)) : swapIso σ ⁻¹' RD = RD := by
  ext x
  have hpair : ∀ y : E3, y ∈ RD → ∀ i j : Fin 3, i ≠ j → |y i| + |y j| ≤ r2 := by
    intro y hy i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact hy.1
    · exact hy.2.1
    · linarith [hy.1]
    · exact hy.2.2
    · linarith [hy.2.1]
    · linarith [hy.2.2]
  constructor
  · intro hx
    have hσ (i j : Fin 3) (hij : i ≠ j) : |x i| + |x j| ≤ r2 := by
      have hne : σ i ≠ σ j := σ.injective.ne hij
      have h1 := hpair (swapIso σ x) hx (σ i) (σ j) hne
      simpa [swapIso_apply] using h1
    exact ⟨hσ 0 1 (by decide), hσ 0 2 (by decide), hσ 1 2 (by decide)⟩
  · intro hx
    have hσ (i j : Fin 3) (hij : i ≠ j) : |swapIso σ x i| + |swapIso σ x j| ≤ r2 := by
      rw [swapIso_apply, swapIso_apply]
      exact hpair x hx (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
    exact ⟨hσ 0 1 (by decide), hσ 0 2 (by decide), hσ 1 2 (by decide)⟩

lemma integral_deriv_conj (σ : Equiv.Perm (Fin 3)) (hσinv : σ.symm = σ)
    {φ : E3 → E3} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in RD, (fderiv ℝ φ x (EuclideanSpace.single (σ 0) 1)) (σ 0) =
      ∫ x in RD, (fderiv ℝ (fun y => swapIso σ (φ (swapIso σ y))) x
        (EuclideanSpace.single 0 1)) 0 := by
  let e := swapIso σ
  let ψ : E3 → E3 := fun y => e (φ (e y))
  have he_single : e (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = EuclideanSpace.single (σ 0) 1 := by
    ext i
    rw [swapIso_apply, PiLp.single_apply, PiLp.single_apply]
    have : σ.symm i = 0 ↔ i = σ 0 := by
      constructor
      · intro h; rw [← h, Equiv.apply_symm_apply]
      · intro h; rw [h, Equiv.symm_apply_apply]
    simp [this]
  have hfd : ∀ y, (fderiv ℝ ψ y (EuclideanSpace.single 0 1)) 0 =
      (fderiv ℝ φ (e y) (EuclideanSpace.single (σ 0) 1)) (σ 0) := by
    intro y
    have h1 : HasFDerivAt φ (fderiv ℝ φ (e y)) (e y) :=
      (hφ.differentiable (by norm_num) (e y)).hasFDerivAt
    have h2 : HasFDerivAt (fun z => φ (e z)) ((fderiv ℝ φ (e y)).comp e.toContinuousLinearMap) y :=
      h1.comp y e.toContinuousLinearMap.hasFDerivAt
    have h3 : HasFDerivAt ψ (e.toContinuousLinearMap.comp
        ((fderiv ℝ φ (e y)).comp e.toContinuousLinearMap)) y :=
      e.toContinuousLinearMap.hasFDerivAt.comp y h2
    rw [h3.fderiv]
    change (e (fderiv ℝ φ (e y) (e (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))))) 0 = _
    rw [he_single, swapIso_apply, hσinv]
  change _ = ∫ y in RD, (fderiv ℝ ψ y (EuclideanSpace.single 0 1)) 0
  simp_rw [hfd]
  have hmp := e.measurePreserving.setIntegral_preimage_emb e.toMeasurableEquiv.measurableEmbedding
    (fun x => (fderiv ℝ φ x (EuclideanSpace.single (σ 0) 1)) (σ 0)) RD
  rw [swapIso_preimage_RD] at hmp
  exact hmp.symm

lemma abs_add_le_r2_of_norm_le_one {v : E3} (hv : ‖v‖ ≤ 1) {i j : Fin 3} (hij : i ≠ j) :
    |v i| + |v j| ≤ r2 := by
  have hsq : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 ≤ 1 := by
    have h1 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three] at h1
    exact h1
  have hij2 : (v i) ^ 2 + (v j) ^ 2 ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : (|v i| + |v j|) ^ 2 ≤ r2 ^ 2 := by
    rw [r2_sq]
    nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
  nlinarith [r2_pos, abs_nonneg (v i), abs_nonneg (v j)]

lemma face_bound {φ : E3 → E3} (hφ : ContDiff ℝ 1 φ) (hb : ∀ x, ‖φ x‖ ≤ 1)
    {i j : Fin 3} (hij : i ≠ j) (s₁ s₂ : ℝ) (hs₁ : |s₁| = 1) (hs₂ : |s₂| = 1)
    (q : ℝ × ℝ → E3) (hq : Continuous q) :
    ∫ p in Tset, (s₁ * (φ (q p)) i + s₂ * (φ (q p)) j) ≤ r2 := by
  have hcont : Continuous (fun p : ℝ × ℝ => s₁ * (φ (q p)) i + s₂ * (φ (q p)) j) :=
    (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
      (hφ.continuous.comp hq))).add
    (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp
      (hφ.continuous.comp hq)))
  have hcompT : IsCompact Tset :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_Tset Tset_subset_box
  have hint : IntegrableOn (fun p => s₁ * (φ (q p)) i + s₂ * (φ (q p)) j) Tset volume :=
    hcont.continuousOn.integrableOn_compact hcompT
  have hle : ∀ p ∈ Tset, s₁ * (φ (q p)) i + s₂ * (φ (q p)) j ≤ r2 := by
    intro p _
    have h1 : s₁ * (φ (q p)) i ≤ |(φ (q p)) i| := by
      calc s₁ * (φ (q p)) i ≤ |s₁ * (φ (q p)) i| := le_abs_self _
        _ = |s₁| * |(φ (q p)) i| := abs_mul _ _
        _ = |(φ (q p)) i| := by rw [hs₁, one_mul]
    have h2 : s₂ * (φ (q p)) j ≤ |(φ (q p)) j| := by
      calc s₂ * (φ (q p)) j ≤ |s₂ * (φ (q p)) j| := le_abs_self _
        _ = |s₂| * |(φ (q p)) j| := abs_mul _ _
        _ = |(φ (q p)) j| := by rw [hs₂, one_mul]
    linarith [abs_add_le_r2_of_norm_le_one (hb (q p)) hij]
  calc ∫ p in Tset, (s₁ * (φ (q p)) i + s₂ * (φ (q p)) j)
      ≤ ∫ _ in Tset, r2 :=
        setIntegral_mono_on hint (integrableOn_const volume_Tset_ne_top) measurableSet_Tset hle
    _ = r2 := by rw [setIntegral_const, smul_eq_mul, volume_real_Tset, one_mul]

lemma integral_divergence_RD_le {φ : E3 → E3} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hb : ∀ x, ‖φ x‖ ≤ 1) :
    ∫ x in RD, divergence φ x ≤ 12 * r2 := by
  have hint_k : ∀ k : Fin 3, IntegrableOn (fun x => (fderiv ℝ φ x (EuclideanSpace.single k 1)) k)
      RD volume := by
    intro k
    have hcont : Continuous (fun x => (fderiv ℝ φ x (EuclideanSpace.single k 1)) k) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp
        ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single k 1)).continuous.comp
          (hφ.continuous_fderiv (by norm_num)))
    have hcompRD : IsCompact RD := by
      refine (isCompact_closedBall (0 : E3) (3 * r2)).of_isClosed_subset isClosed_RD ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx0 : |x 0| ≤ r2 := by linarith [hx.1, abs_nonneg (x 1)]
      have hx1 : |x 1| ≤ r2 := by linarith [hx.1, abs_nonneg (x 0)]
      have hx2 : |x 2| ≤ r2 := by linarith [hx.2.1, abs_nonneg (x 0)]
      have hsq : ‖x‖ ^ 2 ≤ (3 * r2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, Fin.sum_univ_three]
        nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), r2_pos]
      nlinarith [norm_nonneg x, r2_pos]
    exact hcont.continuousOn.integrableOn_compact hcompRD
  unfold divergence
  rw [integral_finsetSum _ (fun k _ => hint_k k), Fin.sum_univ_three]
  -- Evaluate k = 0 directly
  have hI0 := integral_deriv0_RD hφ hc
  -- Evaluate k = 1 via swap (0, 1)
  let σ1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hσ1_inv : σ1.symm = σ1 := Equiv.symm_swap 0 1
  let ψ1 : E3 → E3 := fun y => swapIso σ1 (φ (swapIso σ1 y))
  have hψ1_cd : ContDiff ℝ 1 ψ1 :=
    (swapIso σ1).contDiff.comp (hφ.comp (swapIso σ1).contDiff)
  have hψ1_cs : HasCompactSupport ψ1 :=
    (hc.comp_homeomorph (swapIso σ1).toHomeomorph).comp_left (map_zero (swapIso σ1))
  have hI1 : ∫ x in RD, (fderiv ℝ φ x (EuclideanSpace.single 1 1)) 1 =
      (∫ p in Tset, ((φ !₂[p.1, r2 - p.1, p.2]) 1 - (φ !₂[p.1, -(r2 - p.1), p.2]) 1)) +
      (∫ p in Tset, ((φ !₂[-p.1, r2 - p.1, p.2]) 1 - (φ !₂[-p.1, -(r2 - p.1), p.2]) 1)) +
      (∫ p in Tset, ((φ !₂[p.2, r2 - p.1, p.1]) 1 - (φ !₂[p.2, -(r2 - p.1), p.1]) 1)) +
      (∫ p in Tset, ((φ !₂[p.2, r2 - p.1, -p.1]) 1 - (φ !₂[p.2, -(r2 - p.1), -p.1]) 1)) := by
    have h1 := integral_deriv_conj σ1 hσ1_inv hφ
    have hσ1_0 : σ1 0 = 1 := Equiv.swap_apply_left 0 1
    rw [hσ1_0] at h1
    rw [h1, integral_deriv0_RD hψ1_cd hψ1_cs]
    have hswap : ∀ a b c : ℝ, swapIso σ1 !₂[a, b, c] = !₂[b, a, c] := by
      intro a b c; ext i; fin_cases i
      · simp [swapIso_apply, σ1]
      · simp [swapIso_apply, σ1]
      · simp [swapIso_apply, σ1, show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]
    have hψ1_val : ∀ a b c : ℝ, (ψ1 !₂[a, b, c]) 0 = (φ !₂[b, a, c]) 1 := by
      intro a b c
      change (swapIso σ1 (φ (swapIso σ1 !₂[a, b, c]))) 0 = (φ !₂[b, a, c]) 1
      rw [hswap, swapIso_apply]
      simp [σ1]
    simp_rw [hψ1_val]
  -- Evaluate k = 2 via swap (0, 2)
  let σ2 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hσ2_inv : σ2.symm = σ2 := Equiv.symm_swap 0 2
  let ψ2 : E3 → E3 := fun y => swapIso σ2 (φ (swapIso σ2 y))
  have hψ2_cd : ContDiff ℝ 1 ψ2 :=
    (swapIso σ2).contDiff.comp (hφ.comp (swapIso σ2).contDiff)
  have hψ2_cs : HasCompactSupport ψ2 :=
    (hc.comp_homeomorph (swapIso σ2).toHomeomorph).comp_left (map_zero (swapIso σ2))
  have hI2 : ∫ x in RD, (fderiv ℝ φ x (EuclideanSpace.single 2 1)) 2 =
      (∫ p in Tset, ((φ !₂[p.2, p.1, r2 - p.1]) 2 - (φ !₂[p.2, p.1, -(r2 - p.1)]) 2)) +
      (∫ p in Tset, ((φ !₂[p.2, -p.1, r2 - p.1]) 2 - (φ !₂[p.2, -p.1, -(r2 - p.1)]) 2)) +
      (∫ p in Tset, ((φ !₂[p.1, p.2, r2 - p.1]) 2 - (φ !₂[p.1, p.2, -(r2 - p.1)]) 2)) +
      (∫ p in Tset, ((φ !₂[-p.1, p.2, r2 - p.1]) 2 - (φ !₂[-p.1, p.2, -(r2 - p.1)]) 2)) := by
    have h2 := integral_deriv_conj σ2 hσ2_inv hφ
    have hσ2_0 : σ2 0 = 2 := Equiv.swap_apply_left 0 2
    rw [hσ2_0] at h2
    rw [h2, integral_deriv0_RD hψ2_cd hψ2_cs]
    have hswap : ∀ a b c : ℝ, swapIso σ2 !₂[a, b, c] = !₂[c, b, a] := by
      intro a b c; ext i; fin_cases i
      · simp [swapIso_apply, σ2]
      · simp [swapIso_apply, σ2, show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide]
      · simp [swapIso_apply, σ2]
    have hψ2_val : ∀ a b c : ℝ, (ψ2 !₂[a, b, c]) 0 = (φ !₂[c, b, a]) 2 := by
      intro a b c
      change (swapIso σ2 (φ (swapIso σ2 !₂[a, b, c]))) 0 = (φ !₂[c, b, a]) 2
      rw [hswap, swapIso_apply]
      simp [σ2]
    simp_rw [hψ2_val]
  -- Helper: integrability on Tset of continuous functions
  have hcompT : IsCompact Tset :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_Tset Tset_subset_box
  have hint_fn : ∀ (q : ℝ × ℝ → E3) (i : Fin 3), Continuous q →
      IntegrableOn (fun p => (φ (q p)) i) Tset volume := fun q i hq =>
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
      (hφ.continuous.comp hq)).continuousOn.integrableOn_compact hcompT
  -- Helper: continuity of affine maps ℝ × ℝ → E3
  have haff : ∀ (f0 f1 f2 : ℝ × ℝ → ℝ), Continuous f0 → Continuous f1 → Continuous f2 →
      Continuous (fun p : ℝ × ℝ => (!₂[f0 p, f1 p, f2 p] : E3)) := by
    intro f0 f1 f2 h0 h1 h2
    have : (fun p : ℝ × ℝ => (!₂[f0 p, f1 p, f2 p] : E3)) =
        fun p => f0 p • EuclideanSpace.single (0 : Fin 3) 1 +
          f1 p • EuclideanSpace.single (1 : Fin 3) 1 +
          f2 p • EuclideanSpace.single (2 : Fin 3) 1 := by
      ext p i; fin_cases i <;> simp
    rw [this]; fun_prop
  -- Helper to split a difference integral
  have split_sub : ∀ (q₁ q₂ : ℝ × ℝ → E3) (i : Fin 3), Continuous q₁ → Continuous q₂ →
      ∫ p in Tset, ((φ (q₁ p)) i - (φ (q₂ p)) i) =
      (∫ p in Tset, (φ (q₁ p)) i) - (∫ p in Tset, (φ (q₂ p)) i) :=
    fun q₁ q₂ i h1 h2 => integral_sub (hint_fn q₁ i h1) (hint_fn q₂ i h2)
  -- Helper to bound (∫_T s1 * φ(q p) i) + (∫_T s2 * φ(q p) j) ≤ r2
  have pair_le : ∀ (q : ℝ × ℝ → E3) (i j : Fin 3) (hij : i ≠ j)
      (s₁ s₂ : ℝ) (hs₁ : |s₁| = 1) (hs₂ : |s₂| = 1), Continuous q →
      s₁ * (∫ p in Tset, (φ (q p)) i) + s₂ * (∫ p in Tset, (φ (q p)) j) ≤ r2 := by
    intro q i j hij s₁ s₂ hs₁ hs₂ hq
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_fn q i hq).const_mul s₁) ((hint_fn q j hq).const_mul s₂)]
    exact face_bound hφ hb hij s₁ s₂ hs₁ hs₂ q hq
  -- Rewrite all 12 sub-integrals as differences of 24 integrals
  rw [hI0, hI1, hI2]
  rw [
    split_sub (fun p => !₂[r2 - p.1, p.1, p.2]) (fun p => !₂[-(r2 - p.1), p.1, p.2]) 0
      (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)),
    split_sub (fun p => !₂[r2 - p.1, -p.1, p.2]) (fun p => !₂[-(r2 - p.1), -p.1, p.2]) 0
      (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)),
    split_sub (fun p => !₂[r2 - p.1, p.2, p.1]) (fun p => !₂[-(r2 - p.1), p.2, p.1]) 0
      (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)),
    split_sub (fun p => !₂[r2 - p.1, p.2, -p.1]) (fun p => !₂[-(r2 - p.1), p.2, -p.1]) 0
      (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)),
    split_sub (fun p => !₂[p.1, r2 - p.1, p.2]) (fun p => !₂[p.1, -(r2 - p.1), p.2]) 1
      (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)),
    split_sub (fun p => !₂[-p.1, r2 - p.1, p.2]) (fun p => !₂[-p.1, -(r2 - p.1), p.2]) 1
      (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)),
    split_sub (fun p => !₂[p.2, r2 - p.1, p.1]) (fun p => !₂[p.2, -(r2 - p.1), p.1]) 1
      (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)),
    split_sub (fun p => !₂[p.2, r2 - p.1, -p.1]) (fun p => !₂[p.2, -(r2 - p.1), -p.1]) 1
      (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)),
    split_sub (fun p => !₂[p.2, p.1, r2 - p.1]) (fun p => !₂[p.2, p.1, -(r2 - p.1)]) 2
      (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)),
    split_sub (fun p => !₂[p.2, -p.1, r2 - p.1]) (fun p => !₂[p.2, -p.1, -(r2 - p.1)]) 2
      (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)),
    split_sub (fun p => !₂[p.1, p.2, r2 - p.1]) (fun p => !₂[p.1, p.2, -(r2 - p.1)]) 2
      (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)),
    split_sub (fun p => !₂[-p.1, p.2, r2 - p.1]) (fun p => !₂[-p.1, p.2, -(r2 - p.1)]) 2
      (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))]
  -- Flip (a, b) ↦ (r2 - a, b) on the 12 matching partner integrals:
  -- From I1: first 4 integrals (x = ±a, y = ±(r2-a), z = b) -> (x = ±(r2-a), y = ±a, z = b)
  have hf1 : ∫ p in Tset, (φ !₂[p.1, r2 - p.1, p.2]) 1 =
      ∫ p in Tset, (φ !₂[r2 - p.1, p.1, p.2]) 1 := by
    simpa [sub_sub_cancel] using (integral_flipT (fun p => (φ !₂[p.1, r2 - p.1, p.2]) 1)).symm
  have hf2 : ∫ p in Tset, (φ !₂[p.1, -(r2 - p.1), p.2]) 1 =
      ∫ p in Tset, (φ !₂[r2 - p.1, -p.1, p.2]) 1 := by
    simpa [sub_sub_cancel] using (integral_flipT (fun p => (φ !₂[p.1, -(r2 - p.1), p.2]) 1)).symm
  have hf3 : ∫ p in Tset, (φ !₂[-p.1, r2 - p.1, p.2]) 1 =
      ∫ p in Tset, (φ !₂[-(r2 - p.1), p.1, p.2]) 1 := by
    simpa [sub_sub_cancel] using (integral_flipT (fun p => (φ !₂[-p.1, r2 - p.1, p.2]) 1)).symm
  have hf4 : ∫ p in Tset, (φ !₂[-p.1, -(r2 - p.1), p.2]) 1 =
      ∫ p in Tset, (φ !₂[-(r2 - p.1), -p.1, p.2]) 1 := by
    simpa [sub_sub_cancel] using (integral_flipT (fun p => (φ !₂[-p.1, -(r2 - p.1), p.2]) 1)).symm
  -- From I2: all 8 integrals!
  -- First 4: (x = b, y = ±a, z = ±(r2-a)) -> (x = b, y = ±(r2-a), z = ±a) matching I1's last 4!
  have hf5 : ∫ p in Tset, (φ !₂[p.2, p.1, r2 - p.1]) 2 =
      ∫ p in Tset, (φ !₂[p.2, r2 - p.1, p.1]) 2 := by
    simpa [sub_sub_cancel] using (integral_flipT (fun p => (φ !₂[p.2, p.1, r2 - p.1]) 2)).symm
  have hf6 : ∫ p in Tset, (φ !₂[p.2, p.1, -(r2 - p.1)]) 2 =
      ∫ p in Tset, (φ !₂[p.2, r2 - p.1, -p.1]) 2 := by
    simpa [sub_sub_cancel] using (integral_flipT (fun p => (φ !₂[p.2, p.1, -(r2 - p.1)]) 2)).symm
  have hf7 : ∫ p in Tset, (φ !₂[p.2, -p.1, r2 - p.1]) 2 =
      ∫ p in Tset, (φ !₂[p.2, -(r2 - p.1), p.1]) 2 := by
    simpa [sub_sub_cancel] using (integral_flipT (fun p => (φ !₂[p.2, -p.1, r2 - p.1]) 2)).symm
  have hf8 : ∫ p in Tset, (φ !₂[p.2, -p.1, -(r2 - p.1)]) 2 =
      ∫ p in Tset, (φ !₂[p.2, -(r2 - p.1), -p.1]) 2 := by
    simpa [sub_sub_cancel] using (integral_flipT (fun p => (φ !₂[p.2, -p.1, -(r2 - p.1)]) 2)).symm
  -- Last 4: (x = ±a, y = b, z = ±(r2-a)) -> (x = ±(r2-a), y = b, z = ±a) matching I0's last 4!
  have hf9 : ∫ p in Tset, (φ !₂[p.1, p.2, r2 - p.1]) 2 =
      ∫ p in Tset, (φ !₂[r2 - p.1, p.2, p.1]) 2 := by
    simpa [sub_sub_cancel] using (integral_flipT (fun p => (φ !₂[p.1, p.2, r2 - p.1]) 2)).symm
  have hf10 : ∫ p in Tset, (φ !₂[p.1, p.2, -(r2 - p.1)]) 2 =
      ∫ p in Tset, (φ !₂[r2 - p.1, p.2, -p.1]) 2 := by
    simpa [sub_sub_cancel] using (integral_flipT (fun p => (φ !₂[p.1, p.2, -(r2 - p.1)]) 2)).symm
  have hf11 : ∫ p in Tset, (φ !₂[-p.1, p.2, r2 - p.1]) 2 =
      ∫ p in Tset, (φ !₂[-(r2 - p.1), p.2, p.1]) 2 := by
    simpa [sub_sub_cancel] using (integral_flipT (fun p => (φ !₂[-p.1, p.2, r2 - p.1]) 2)).symm
  have hf12 : ∫ p in Tset, (φ !₂[-p.1, p.2, -(r2 - p.1)]) 2 =
      ∫ p in Tset, (φ !₂[-(r2 - p.1), p.2, -p.1]) 2 := by
    simpa [sub_sub_cancel] using (integral_flipT (fun p => (φ !₂[-p.1, p.2, -(r2 - p.1)]) 2)).symm
  rw [hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12]
  -- Now bound each of the 12 matched pairs by r2!
  have hb1 := pair_le (fun p => !₂[r2 - p.1, p.1, p.2]) 0 1 (by decide) 1 1 (by norm_num) (by norm_num) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))
  have hb2 := pair_le (fun p => !₂[r2 - p.1, -p.1, p.2]) 0 1 (by decide) 1 (-1) (by norm_num) (by norm_num) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))
  have hb3 := pair_le (fun p => !₂[-(r2 - p.1), p.1, p.2]) 0 1 (by decide) (-1) 1 (by norm_num) (by norm_num) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))
  have hb4 := pair_le (fun p => !₂[-(r2 - p.1), -p.1, p.2]) 0 1 (by decide) (-1) (-1) (by norm_num) (by norm_num) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))
  have hb5 := pair_le (fun p => !₂[r2 - p.1, p.2, p.1]) 0 2 (by decide) 1 1 (by norm_num) (by norm_num) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))
  have hb6 := pair_le (fun p => !₂[r2 - p.1, p.2, -p.1]) 0 2 (by decide) 1 (-1) (by norm_num) (by norm_num) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))
  have hb7 := pair_le (fun p => !₂[-(r2 - p.1), p.2, p.1]) 0 2 (by decide) (-1) 1 (by norm_num) (by norm_num) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))
  have hb8 := pair_le (fun p => !₂[-(r2 - p.1), p.2, -p.1]) 0 2 (by decide) (-1) (-1) (by norm_num) (by norm_num) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))
  have hb9 := pair_le (fun p => !₂[p.2, r2 - p.1, p.1]) 1 2 (by decide) 1 1 (by norm_num) (by norm_num) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))
  have hb10 := pair_le (fun p => !₂[p.2, r2 - p.1, -p.1]) 1 2 (by decide) 1 (-1) (by norm_num) (by norm_num) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))
  have hb11 := pair_le (fun p => !₂[p.2, -(r2 - p.1), p.1]) 1 2 (by decide) (-1) 1 (by norm_num) (by norm_num) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))
  have hb12 := pair_le (fun p => !₂[p.2, -(r2 - p.1), -p.1]) 1 2 (by decide) (-1) (-1) (by norm_num) (by norm_num) (haff _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))
  linarith

lemma perimeter_RD_le : perimeter RD ≤ ENNReal.ofReal (12 * Real.sqrt 2) := by
  unfold perimeter
  refine iSup₂_le fun φ hφ => ?_
  exact ENNReal.ofReal_le_ofReal (integral_divergence_RD_le hφ.1 hφ.2.1 hφ.2.2)

theorem H2_proof : leastArea fcc ≤ ENNReal.ofReal (12 * Real.sqrt 2) :=
  iInf_le_of_le RD (iInf_le_of_le ⟨isAddFundamentalDomain_RD, 0, volume_ball_diff_RD⟩ perimeter_RD_le)

end FCC_H2


theorem OMA.solution : OMA.R_least_surface_cells_around_unit_spheres_fcc_R1.H2 :=
  FCC_H2.H2_proof
