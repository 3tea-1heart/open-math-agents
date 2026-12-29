import OMAReductions.R_one_cell_foam_body_centred_cubic_optimal_R1

-- Credit: @GusEllerm

open OMA.S_one_cell_foam_body_centred_cubic_optimal
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

private lemma scale_pos : 0 < scale := by
  unfold scale
  positivity

private lemma scale_cube : scale ^ 3 = (1 / 4 : ℝ) := by
  unfold scale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

private lemma kelvin_bound : (3 + 6 * √3) * scale ^ 2 ≤ (16 / 3 : ℝ) := by
  have hL : 0 < scale := scale_pos
  have h1 : (0 : ℝ) ≤ (3 + 6 * √3) * scale ^ 2 := by positivity
  have h2 : (0 : ℝ) ≤ (16 / 3 : ℝ) := by norm_num
  suffices hcube : ((3 + 6 * √3) * scale ^ 2) ^ 3 ≤ ((16 / 3 : ℝ)) ^ 3 by
    nlinarith [sq_nonneg ((3 + 6 * √3) * scale ^ 2 - 16 / 3),
      sq_nonneg ((3 + 6 * √3) * scale ^ 2), sq_nonneg (16 / 3 : ℝ)]
  have hsc6 : (scale ^ 2) ^ 3 = (1 / 16 : ℝ) := by
    calc
      (scale ^ 2) ^ 3 = (scale ^ 3) ^ 2 := by ring
      _ = (1 / 4 : ℝ) ^ 2 := by rw [scale_cube]
      _ = 1 / 16 := by norm_num
  rw [mul_pow, hsc6]
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsqrt_lt : √3 < 38563 / 21870 := by
    have h0 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
    have hsq : √3 ^ 2 < (38563 / 21870 : ℝ) ^ 2 := by
      rw [hsq3]
      norm_num
    nlinarith
  have hexp : (3 + 6 * √3) ^ 3 = 999 + 810 * √3 := by
    nlinarith [hsq3]
  rw [hexp]
  linarith

/-- The open Kelvin truncated octahedron (Voronoi cell of `bcc`). -/
private def kelvinD : Set E3 :=
  {x : E3 | |x 0| < scale ∧ |x 1| < scale ∧ |x 2| < scale ∧
    |x 0| + |x 1| + |x 2| < (3 / 2 : ℝ) * scale}

private lemma kelvinD_open : IsOpen kelvinD := by
  have hc (i : Fin 3) : Continuous (fun x : E3 => |x i|) :=
    continuous_abs.comp (EuclideanSpace.proj i).continuous
  have h0 : IsOpen {x : E3 | |x 0| < scale} := isOpen_lt (hc 0) continuous_const
  have h1 : IsOpen {x : E3 | |x 1| < scale} := isOpen_lt (hc 1) continuous_const
  have h2 : IsOpen {x : E3 | |x 2| < scale} := isOpen_lt (hc 2) continuous_const
  have h3 : IsOpen {x : E3 | |x 0| + |x 1| + |x 2| < (3 / 2 : ℝ) * scale} :=
    isOpen_lt (((hc 0).add (hc 1)).add (hc 2)) continuous_const
  exact h0.inter (h1.inter (h2.inter h3))

private lemma mem_lattice_bcc_iff (v : E3) :
    v ∈ lattice bcc ↔ ∃ a b c : ℤ,
      a % 2 = b % 2 ∧ b % 2 = c % 2 ∧
      v 0 = scale * (a : ℝ) ∧ v 1 = scale * (b : ℝ) ∧ v 2 = scale * (c : ℝ) := by
  constructor
  · intro hv
    let S : Submodule ℤ E3 :=
      { carrier := {w : E3 | ∃ a b c : ℤ, a % 2 = b % 2 ∧ b % 2 = c % 2 ∧
          w 0 = scale * (a : ℝ) ∧ w 1 = scale * (b : ℝ) ∧ w 2 = scale * (c : ℝ)}
        zero_mem' := ⟨0, 0, 0, rfl, rfl, by simp, by simp, by simp⟩
        add_mem' := by
          rintro x y ⟨a₁, b₁, c₁, hab₁, hbc₁, hx0, hx1, hx2⟩
            ⟨a₂, b₂, c₂, hab₂, hbc₂, hy0, hy1, hy2⟩
          refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by omega, by omega, ?_, ?_, ?_⟩
          · simp [hx0, hy0]; ring
          · simp [hx1, hy1]; ring
          · simp [hx2, hy2]; ring
        smul_mem' := by
          rintro k x ⟨a, b, c, hab, hbc, hx0, hx1, hx2⟩
          refine ⟨k * a, k * b, k * c, ?_, ?_, ?_, ?_, ?_⟩
          · rw [Int.mul_emod, hab, ← Int.mul_emod]
          · rw [Int.mul_emod, hbc, ← Int.mul_emod]
          · simp [hx0]; ring
          · simp [hx1]; ring
          · simp [hx2]; ring }
    have hle : lattice bcc ≤ S := by
      unfold lattice
      rw [Submodule.span_le]
      rintro w ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, 1, 1, rfl, rfl, by simp [bcc], by simp [bcc], by simp [bcc]⟩
      · exact ⟨1, 1, -1, rfl, rfl, by simp [bcc], by simp [bcc], by simp [bcc]⟩
      · exact ⟨1, -1, 1, rfl, rfl, by simp [bcc], by simp [bcc], by simp [bcc]⟩
    exact hle hv
  · rintro ⟨a, b, c, hab, hbc, hv0, hv1, hv2⟩
    let n₁ : ℤ := (b + c) / 2
    let n₂ : ℤ := (a - c) / 2
    let n₃ : ℤ := (a - b) / 2
    have hcomb : v = n₁ • bcc 0 + n₂ • bcc 1 + n₃ • bcc 2 := by
      ext i
      have ha : n₁ + n₂ + n₃ = a := by dsimp [n₁, n₂, n₃]; omega
      have hb : n₁ + n₂ - n₃ = b := by dsimp [n₁, n₂, n₃]; omega
      have hc : n₁ - n₂ + n₃ = c := by dsimp [n₁, n₂, n₃]; omega
      fin_cases i
      · change v 0 = (n₁ • bcc 0 + n₂ • bcc 1 + n₃ • bcc 2) 0
        have hcast : ((n₁ : ℝ) + (n₂ : ℝ) + (n₃ : ℝ)) = (a : ℝ) := by exact_mod_cast ha
        rw [hv0, ← hcast]
        simp [bcc]
        ring
      · change v 1 = (n₁ • bcc 0 + n₂ • bcc 1 + n₃ • bcc 2) 1
        have hcast : ((n₁ : ℝ) + (n₂ : ℝ) - (n₃ : ℝ)) = (b : ℝ) := by exact_mod_cast hb
        rw [hv1, ← hcast]
        simp [bcc]
        ring
      · change v 2 = (n₁ • bcc 0 + n₂ • bcc 1 + n₃ • bcc 2) 2
        have hcast : ((n₁ : ℝ) - (n₂ : ℝ) + (n₃ : ℝ)) = (c : ℝ) := by exact_mod_cast hc
        rw [hv2, ← hcast]
        simp [bcc]
        ring
    rw [hcomb]
    unfold lattice
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

private lemma kelvinD_disjoint {v : E3} (hv : v ∈ lattice bcc) (hne : v ≠ 0) :
    Disjoint (v +ᵥ kelvinD) kelvinD := by
  rw [Set.disjoint_left]
  rintro x ⟨y, hy, rfl⟩ hx
  obtain ⟨a, b, c, hab, hbc, hv0, hv1, hv2⟩ := (mem_lattice_bcc_iff v).mp hv
  have hL : 0 < scale := scale_pos
  have hdiff (i : Fin 3) : |v i| = |(v +ᵥ y) i - y i| := by
    congr 1; simp [vadd_eq_add]
  have ha2 : |(a : ℝ)| < 2 := by
    have h1 : |v 0| < 2 * scale := by
      rw [hdiff 0]
      have := abs_sub_le ((v +ᵥ y) 0) 0 (y 0)
      have hx0 := hx.1
      have hy0 := hy.1
      simp only [sub_zero, zero_sub, abs_neg] at this
      linarith
    rw [hv0, abs_mul, abs_of_pos hL] at h1
    nlinarith
  have hb2 : |(b : ℝ)| < 2 := by
    have h1 : |v 1| < 2 * scale := by
      rw [hdiff 1]
      have := abs_sub_le ((v +ᵥ y) 1) 0 (y 1)
      have hx1 := hx.2.1
      have hy1 := hy.2.1
      simp only [sub_zero, zero_sub, abs_neg] at this
      linarith
    rw [hv1, abs_mul, abs_of_pos hL] at h1
    nlinarith
  have hc2 : |(c : ℝ)| < 2 := by
    have h1 : |v 2| < 2 * scale := by
      rw [hdiff 2]
      have := abs_sub_le ((v +ᵥ y) 2) 0 (y 2)
      have hx2 := hx.2.2.1
      have hy2 := hy.2.2.1
      simp only [sub_zero, zero_sub, abs_neg] at this
      linarith
    rw [hv2, abs_mul, abs_of_pos hL] at h1
    nlinarith
  have ha_int : |a| < 2 := by exact_mod_cast ha2
  have hb_int : |b| < 2 := by exact_mod_cast hb2
  have hc_int : |c| < 2 := by exact_mod_cast hc2
  have hnz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    fin_cases i
    · simp [hv0, hall.1]
    · simp [hv1, hall.2.1]
    · simp [hv2, hall.2.2]
  have habs_sum : |a| + |b| + |c| = 3 := by
    have ha1 : a = -1 ∨ a = 0 ∨ a = 1 := by rcases abs_lt.mp ha_int with ⟨h1, h2⟩; omega
    have hb1 : b = -1 ∨ b = 0 ∨ b = 1 := by rcases abs_lt.mp hb_int with ⟨h1, h2⟩; omega
    have hc1 : c = -1 ∨ c = 0 ∨ c = 1 := by rcases abs_lt.mp hc_int with ⟨h1, h2⟩; omega
    have ha0 : a ≠ 0 := by
      intro h0; subst h0
      have hb0 : b = 0 := by omega
      have hc0 : c = 0 := by omega
      rcases hnz with h | h | h <;> omega
    have hb0 : b ≠ 0 := by
      intro h0; subst h0
      have : a = 0 := by omega
      exact ha0 this
    have hc0 : c ≠ 0 := by
      intro h0; subst h0
      have : b = 0 := by omega
      exact hb0 this
    rcases ha1 with rfl | h | rfl
    · rcases hb1 with rfl | h' | rfl
      · rcases hc1 with rfl | h'' | rfl <;> first | exact absurd h'' hc0 | norm_num
      · exact absurd h' hb0
      · rcases hc1 with rfl | h'' | rfl <;> first | exact absurd h'' hc0 | norm_num
    · exact absurd h ha0
    · rcases hb1 with rfl | h' | rfl
      · rcases hc1 with rfl | h'' | rfl <;> first | exact absurd h'' hc0 | norm_num
      · exact absurd h' hb0
      · rcases hc1 with rfl | h'' | rfl <;> first | exact absurd h'' hc0 | norm_num
  have hsum_real : |v 0| + |v 1| + |v 2| = 3 * scale := by
    rw [hv0, hv1, hv2, abs_mul, abs_mul, abs_mul, abs_of_pos hL]
    have hcr : |(a : ℝ)| + |(b : ℝ)| + |(c : ℝ)| = 3 := by exact_mod_cast habs_sum
    linear_combination scale * hcr
  have htri : |v 0| + |v 1| + |v 2| ≤
      (|(v +ᵥ y) 0| + |(v +ᵥ y) 1| + |(v +ᵥ y) 2|) + (|y 0| + |y 1| + |y 2|) := by
    have t0 : |v 0| ≤ |(v +ᵥ y) 0| + |y 0| := by
      rw [hdiff 0]; exact abs_sub _ _
    have t1 : |v 1| ≤ |(v +ᵥ y) 1| + |y 1| := by
      rw [hdiff 1]; exact abs_sub _ _
    have t2 : |v 2| ≤ |(v +ᵥ y) 2| + |y 2| := by
      rw [hdiff 2]; exact abs_sub _ _
    linarith
  linarith [hx.2.2.2, hy.2.2.2]

private lemma exists_bcc_close (x : E3) :
    ∃ v ∈ lattice bcc,
      |x 0 - v 0| ≤ scale ∧ |x 1 - v 1| ≤ scale ∧ |x 2 - v 2| ≤ scale ∧
      |x 0 - v 0| + |x 1 - v 1| + |x 2 - v 2| ≤ (3 / 2 : ℝ) * scale := by
  have hL : 0 < scale := scale_pos
  have hcoord : ∀ t : ℝ, ∃ p q : ℤ,
      p % 2 = 0 ∧ q % 2 = 1 ∧ |t - (p : ℝ)| ≤ 1 ∧ |t - (q : ℝ)| ≤ 1 ∧
      |t - (p : ℝ)| + |t - (q : ℝ)| = 1 := by
    intro t
    let k : ℤ := ⌊t⌋
    have hk1 : (k : ℝ) ≤ t := Int.floor_le t
    have hk2 : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
    by_cases hpar : k % 2 = 0
    · refine ⟨k, k + 1, hpar, by omega, ?_, ?_, ?_⟩
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by push_cast; linarith)]
        push_cast; ring
    · refine ⟨k + 1, k, by omega, by omega, ?_, ?_, ?_⟩
      · rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by push_cast; linarith), abs_of_nonneg (by linarith)]
        push_cast; ring
  obtain ⟨p0, q0, hp0, hq0, hpe0, hqe0, hsum0⟩ := hcoord (x 0 / scale)
  obtain ⟨p1, q1, hp1, hq1, hpe1, hqe1, hsum1⟩ := hcoord (x 1 / scale)
  obtain ⟨p2, q2, hp2, hq2, hpe2, hqe2, hsum2⟩ := hcoord (x 2 / scale)
  have htot :
      (|x 0 / scale - (p0 : ℝ)| + |x 1 / scale - (p1 : ℝ)| + |x 2 / scale - (p2 : ℝ)|) +
      (|x 0 / scale - (q0 : ℝ)| + |x 1 / scale - (q1 : ℝ)| + |x 2 / scale - (q2 : ℝ)|) = 3 := by
    linarith
  have hpick :
      ∃ a b c : ℤ, a % 2 = b % 2 ∧ b % 2 = c % 2 ∧
        |x 0 / scale - (a : ℝ)| ≤ 1 ∧ |x 1 / scale - (b : ℝ)| ≤ 1 ∧ |x 2 / scale - (c : ℝ)| ≤ 1 ∧
        |x 0 / scale - (a : ℝ)| + |x 1 / scale - (b : ℝ)| + |x 2 / scale - (c : ℝ)| ≤ 3 / 2 := by
    by_cases hle :
        |x 0 / scale - (p0 : ℝ)| + |x 1 / scale - (p1 : ℝ)| + |x 2 / scale - (p2 : ℝ)| ≤ 3 / 2
    · exact ⟨p0, p1, p2, by omega, by omega, hpe0, hpe1, hpe2, hle⟩
    · exact ⟨q0, q1, q2, by omega, by omega, hqe0, hqe1, hqe2, by linarith⟩
  obtain ⟨a, b, c, hab, hbc, ha, hb, hc, hsum⟩ := hpick
  let v : E3 := !₂[scale * (a : ℝ), scale * (b : ℝ), scale * (c : ℝ)]
  have hv_mem : v ∈ lattice bcc := (mem_lattice_bcc_iff v).mpr ⟨a, b, c, hab, hbc, rfl, rfl, rfl⟩
  have hscale (t : ℝ) (k : ℤ) : |t - scale * (k : ℝ)| = scale * |t / scale - (k : ℝ)| := by
    calc |t - scale * (k : ℝ)|
        = |scale * (t / scale - (k : ℝ))| := by
          congr 1; field_simp [hL.ne']
      _ = |scale| * |t / scale - (k : ℝ)| := abs_mul _ _
      _ = scale * |t / scale - (k : ℝ)| := by rw [abs_of_pos hL]
  refine ⟨v, hv_mem, ?_, ?_, ?_, ?_⟩
  · change |x 0 - scale * (a : ℝ)| ≤ scale
    rw [hscale]; nlinarith
  · change |x 1 - scale * (b : ℝ)| ≤ scale
    rw [hscale]; nlinarith
  · change |x 2 - scale * (c : ℝ)| ≤ scale
    rw [hscale]; nlinarith
  · change |x 0 - scale * (a : ℝ)| + |x 1 - scale * (b : ℝ)| + |x 2 - scale * (c : ℝ)| ≤
      3 / 2 * scale
    rw [hscale, hscale, hscale]
    nlinarith

private lemma volume_hyperplane_zero (w : E3) (hw : w ≠ 0) (c : ℝ) :
    volume {x : E3 | inner ℝ w x = c} = 0 := by
  let f : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => inner ℝ w x
      map_add' := fun x y => inner_add_right w x y
      map_smul' := fun r x => by simp [inner_smul_right] }
  have hf_ne : f ≠ 0 := by
    intro h0
    have hww : inner ℝ w w = 0 := congrArg (fun g : E3 →ₗ[ℝ] ℝ => g w) h0
    rw [real_inner_self_eq_norm_sq] at hww
    exact hw (norm_eq_zero.mp (sq_eq_zero_iff.mp hww))
  have hker_ne : LinearMap.ker f ≠ ⊤ := by
    intro htop
    apply hf_ne
    ext x
    have hx : x ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
    simpa using hx
  by_cases hne : ({x : E3 | inner ℝ w x = c} : Set E3).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hset : {x : E3 | inner ℝ w x = c} =
        (fun x : E3 => -x₀ + x) ⁻¹' (LinearMap.ker f : Set E3) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker]
      change inner ℝ w x = c ↔ inner ℝ w (-x₀ + x) = 0
      rw [inner_add_right, inner_neg_right, hx₀]
      constructor <;> intro h <;> linarith
    rw [hset, measure_preimage_add]
    exact Measure.addHaar_submodule volume (LinearMap.ker f) hker_ne
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private lemma volume_kelvinD_boundary_zero :
    volume {x : E3 | |x 0| = scale ∨ |x 1| = scale ∨ |x 2| = scale ∨
      |x 0| + |x 1| + |x 2| = (3 / 2 : ℝ) * scale} = 0 := by
  let S : Set E3 :=
    {x : E3 | x 0 = scale} ∪ {x : E3 | x 0 = -scale} ∪
    {x : E3 | x 1 = scale} ∪ {x : E3 | x 1 = -scale} ∪
    {x : E3 | x 2 = scale} ∪ {x : E3 | x 2 = -scale} ∪
    ⋃ (s0 : Fin 2) (s1 : Fin 2) (s2 : Fin 2),
      {x : E3 | (if s0 = 0 then (1 : ℝ) else -1) * x 0 +
        (if s1 = 0 then (1 : ℝ) else -1) * x 1 +
        (if s2 = 0 then (1 : ℝ) else -1) * x 2 = (3 / 2 : ℝ) * scale}
  have hsub : {x : E3 | |x 0| = scale ∨ |x 1| = scale ∨ |x 2| = scale ∨
      |x 0| + |x 1| + |x 2| = (3 / 2 : ℝ) * scale} ⊆ S := by
    intro x hx
    rcases hx with h0 | h1 | h2 | h3
    · rcases eq_or_eq_neg_of_abs_eq h0 with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · rcases eq_or_eq_neg_of_abs_eq h1 with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · rcases eq_or_eq_neg_of_abs_eq h2 with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    · right
      let s0 : Fin 2 := if 0 ≤ x 0 then 0 else 1
      let s1 : Fin 2 := if 0 ≤ x 1 then 0 else 1
      let s2 : Fin 2 := if 0 ≤ x 2 then 0 else 1
      refine Set.mem_iUnion.mpr ⟨s0, Set.mem_iUnion.mpr ⟨s1, Set.mem_iUnion.mpr ⟨s2, ?_⟩⟩⟩
      change (if s0 = 0 then (1 : ℝ) else -1) * x 0 +
        (if s1 = 0 then (1 : ℝ) else -1) * x 1 +
        (if s2 = 0 then (1 : ℝ) else -1) * x 2 = (3 / 2 : ℝ) * scale
      have heq (t : ℝ) : (if (if 0 ≤ t then (0 : Fin 2) else 1) = 0 then (1 : ℝ) else -1) * t = |t| := by
        by_cases ht : 0 ≤ t
        · simp [ht, abs_of_nonneg ht]
        · simp [ht, abs_of_neg (lt_of_not_ge ht)]
      dsimp [s0, s1, s2]
      rw [heq, heq, heq]
      exact h3
  have hzero_plane (a b c d : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
      volume {x : E3 | a * x 0 + b * x 1 + c * x 2 = d} = 0 := by
    let w : E3 := !₂[a, b, c]
    have hw : w ≠ 0 := by
      intro h0
      rcases hne with ha | hb | hc
      · exact ha (by simpa [w] using congrArg (fun u : E3 => u 0) h0)
      · exact hb (by simpa [w] using congrArg (fun u : E3 => u 1) h0)
      · exact hc (by simpa [w] using congrArg (fun u : E3 => u 2) h0)
    have hset : {x : E3 | a * x 0 + b * x 1 + c * x 2 = d} = {x : E3 | inner ℝ w x = d} := by
      ext x
      simp only [Set.mem_ofPred_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three, star_trivial, w]
      simp [mul_comm, add_assoc]
    rw [hset]
    exact volume_hyperplane_zero w hw d
  have hS : volume S = 0 := by
    simp only [S]
    refine measure_union_null (measure_union_null (measure_union_null (measure_union_null
      (measure_union_null (measure_union_null ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · simpa using hzero_plane 1 0 0 scale (Or.inl one_ne_zero)
    · simpa using hzero_plane 1 0 0 (-scale) (Or.inl one_ne_zero)
    · simpa using hzero_plane 0 1 0 scale (Or.inr (Or.inl one_ne_zero))
    · simpa using hzero_plane 0 1 0 (-scale) (Or.inr (Or.inl one_ne_zero))
    · simpa using hzero_plane 0 0 1 scale (Or.inr (Or.inr one_ne_zero))
    · simpa using hzero_plane 0 0 1 (-scale) (Or.inr (Or.inr one_ne_zero))
    · refine measure_iUnion_null fun s0 => measure_iUnion_null fun s1 => measure_iUnion_null fun s2 => ?_
      apply hzero_plane
      left
      split_ifs <;> norm_num
  exact measure_mono_null hsub hS

private lemma kelvinD_fundamentalDomain :
    IsAddFundamentalDomain (lattice bcc) kelvinD volume := by
  have : Countable (lattice bcc) := by unfold lattice; infer_instance
  refine ⟨kelvinD_open.nullMeasurableSet, ?_, ?_⟩
  · -- ae_covers
    let B : Set E3 := {x : E3 | |x 0| = scale ∨ |x 1| = scale ∨ |x 2| = scale ∨
      |x 0| + |x 1| + |x 2| = (3 / 2 : ℝ) * scale}
    have hnull : volume (⋃ v : lattice bcc, (v : E3) +ᵥ B) = 0 := by
      refine measure_iUnion_null fun v => ?_
      have htr : (v : E3) +ᵥ B = (fun y : E3 => -(v : E3) + y) ⁻¹' B := by
        ext x
        simp only [Set.mem_vadd_set, Set.mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩; simpa [vadd_eq_add] using hy
        · intro hx; exact ⟨-(v : E3) + x, hx, by simp [vadd_eq_add]⟩
      rw [htr, measure_preimage_add]
      exact volume_kelvinD_boundary_zero
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    obtain ⟨v, hv, h0, h1, h2, h3⟩ := exists_bcc_close x
    have hnotB : x - v ∉ B := by
      intro hmem
      apply hx
      refine Set.mem_iUnion.mpr ⟨⟨v, hv⟩, ⟨x - v, hmem, ?_⟩⟩
      simp [vadd_eq_add]
    refine ⟨⟨-v, Submodule.neg_mem _ hv⟩, ?_⟩
    show -v + x ∈ kelvinD
    have heq : -v + x = x - v := by abel
    rw [heq]
    simp only [kelvinD, Set.mem_ofPred_eq]
    simp only [B, Set.mem_ofPred_eq, not_or] at hnotB
    exact ⟨lt_of_le_of_ne h0 hnotB.1, lt_of_le_of_ne h1 hnotB.2.1,
      lt_of_le_of_ne h2 hnotB.2.2.1, lt_of_le_of_ne h3 hnotB.2.2.2⟩
  · -- aedisjoint
    intro g₁ g₂ hne
    have hdiff : (g₁ : E3) - (g₂ : E3) ∈ lattice bcc := Submodule.sub_mem _ g₁.2 g₂.2
    have hdiff_ne : (g₁ : E3) - (g₂ : E3) ≠ 0 := by
      intro h0
      exact hne (Subtype.ext (sub_eq_zero.mp h0))
    have hdisj : Disjoint (((g₁ : E3) - (g₂ : E3)) +ᵥ kelvinD) kelvinD :=
      kelvinD_disjoint hdiff hdiff_ne
    have hdisj' : Disjoint ((g₁ : E3) +ᵥ kelvinD) ((g₂ : E3) +ᵥ kelvinD) := by
      rw [Set.disjoint_left] at hdisj ⊢
      rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
      apply hdisj (a := (g₁ : E3) - (g₂ : E3) + y₁) ⟨y₁, hy₁, rfl⟩
      have : (g₁ : E3) - (g₂ : E3) + y₁ = y₂ := by
        have h' : (g₁ : E3) + y₁ = (g₂ : E3) + y₂ := by simpa [vadd_eq_add] using heq.symm
        rw [sub_add_eq_add_sub, h', add_sub_cancel_left]
      rwa [this]
    exact hdisj'.aedisjoint

/-- 2D octagonal projection of `kelvinD`. -/
private def projP : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | |q.1| < scale ∧ |q.2| < scale ∧ |q.1| + |q.2| < (3 / 2 : ℝ) * scale}

/-- Half-height of `kelvinD` above `(y, z) ∈ projP`. -/
private noncomputable def halfH (q : ℝ × ℝ) : ℝ :=
  min scale ((3 / 2 : ℝ) * scale - |q.1| - |q.2|)

/-- Central square-face projection region. -/
private def projSq : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | |q.1| + |q.2| ≤ (1 / 2 : ℝ) * scale}

/-- First-quadrant hexagonal-face projection region. -/
private def projQ : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < scale ∧ 0 < q.2 ∧ q.2 < scale ∧
    (1 / 2 : ℝ) * scale < q.1 + q.2 ∧ q.1 + q.2 < (3 / 2 : ℝ) * scale}

private lemma projP_measurable : MeasurableSet projP := by
  have hc1 : Continuous (fun q : ℝ × ℝ => |q.1|) := continuous_abs.comp continuous_fst
  have hc2 : Continuous (fun q : ℝ × ℝ => |q.2|) := continuous_abs.comp continuous_snd
  have h1 : IsOpen {q : ℝ × ℝ | |q.1| < scale} := isOpen_lt hc1 continuous_const
  have h2 : IsOpen {q : ℝ × ℝ | |q.2| < scale} := isOpen_lt hc2 continuous_const
  have h3 : IsOpen {q : ℝ × ℝ | |q.1| + |q.2| < (3 / 2 : ℝ) * scale} :=
    isOpen_lt (hc1.add hc2) continuous_const
  exact (h1.inter (h2.inter h3)).measurableSet

private lemma projSq_measurable : MeasurableSet projSq := by
  have hc : Continuous (fun q : ℝ × ℝ => |q.1| + |q.2|) :=
    (continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd)
  exact isClosed_le hc continuous_const |>.measurableSet

private lemma projQ_measurable : MeasurableSet projQ := by
  have h1 : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {q : ℝ × ℝ | q.1 < scale} := isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have h4 : IsOpen {q : ℝ × ℝ | q.2 < scale} := isOpen_lt continuous_snd continuous_const
  have h5 : IsOpen {q : ℝ × ℝ | (1 / 2 : ℝ) * scale < q.1 + q.2} :=
    isOpen_lt continuous_const (continuous_fst.add continuous_snd)
  have h6 : IsOpen {q : ℝ × ℝ | q.1 + q.2 < (3 / 2 : ℝ) * scale} :=
    isOpen_lt (continuous_fst.add continuous_snd) continuous_const
  exact (h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))).measurableSet

private lemma e3_triple_equiv :
    ∃ e : E3 ≃ᵐ ℝ × (ℝ × ℝ),
      MeasurePreserving e volume volume ∧
      (∀ x : E3, e x = (x 0, (x 1, x 2))) := by
  let e0 : E3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e1 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let e : E3 ≃ᵐ ℝ × (ℝ × ℝ) := e0.trans (e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2))
  have hmp0 : MeasurePreserving e0 volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hmp1 : MeasurePreserving e1 volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hmp2 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2) volume volume :=
    (MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  refine ⟨e, hmp2.comp (hmp1.comp hmp0), fun x => ?_⟩
  rfl

private lemma ftc_slab_coord0 (F : ℝ → ℝ → ℝ → ℝ)
    (hF_diff : ∀ t y z, HasDerivAt (fun u => F u y z) (deriv (fun u => F u y z) t) t)
    (hF_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => deriv (fun u => F u p.2.1 p.2.2) p.1))
    (_hF_val_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)) :
    (∫ p : ℝ × (ℝ × ℝ) in {p | p.2 ∈ projP ∧ p.1 ∈ Set.Ioo (-halfH p.2) (halfH p.2)},
        deriv (fun u => F u p.2.1 p.2.2) p.1) =
      ∫ q in projP, (F (halfH q) q.1 q.2 - F (-halfH q) q.1 q.2) := by
  let D3 : Set (ℝ × (ℝ × ℝ)) := {p | p.2 ∈ projP ∧ p.1 ∈ Set.Ioo (-halfH p.2) (halfH p.2)}
  have hD3_meas : MeasurableSet D3 := by
    have hch : Continuous halfH :=
      continuous_const.min ((continuous_const.sub (continuous_abs.comp continuous_fst)).sub
        (continuous_abs.comp continuous_snd))
    have h1 : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.2 ∈ projP} := projP_measurable.preimage measurable_snd
    have h2 : MeasurableSet {p : ℝ × (ℝ × ℝ) | -halfH p.2 < p.1} :=
      (isOpen_lt (hch.comp continuous_snd).neg continuous_fst).measurableSet
    have h3 : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.1 < halfH p.2} :=
      (isOpen_lt continuous_fst (hch.comp continuous_snd)).measurableSet
    exact h1.inter (h2.inter h3)
  have hD3_bdd : Bornology.IsBounded D3 := by
    have hsub : D3 ⊆ Set.Icc (-scale) scale ×ˢ (Set.Icc (-scale) scale ×ˢ Set.Icc (-scale) scale) := by
      rintro ⟨t, y, z⟩ ⟨⟨hy, hz, _⟩, ht1, ht2⟩
      have hh : halfH (y, z) ≤ scale := min_le_left _ _
      exact ⟨⟨by linarith, by linarith⟩, ⟨(abs_le.mp hy.le).1, (abs_le.mp hy.le).2⟩,
        ⟨(abs_le.mp hz.le).1, (abs_le.mp hz.le).2⟩⟩
    exact ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).isBounded).subset hsub
  have hint : IntegrableOn (fun p : ℝ × (ℝ × ℝ) => deriv (fun u => F u p.2.1 p.2.2) p.1) D3 volume := by
    have hcomp : IsCompact (closure D3) := hD3_bdd.isCompact_closure
    exact (hF_cont.continuousOn.integrableOn_compact hcomp).mono_set subset_closure
  rw [← integral_indicator hD3_meas, Measure.volume_eq_prod]
  rw [integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hint.integrable_indicator hD3_meas)]
  rw [← integral_indicator projP_measurable]
  congr 1
  funext q
  by_cases hq : q ∈ projP
  · simp only [Set.indicator_of_mem hq]
    have hpos : 0 < halfH q := by
      unfold halfH
      exact lt_min scale_pos (by linarith [hq.2.2])
    have heq : (fun t : ℝ => D3.indicator (fun p : ℝ × (ℝ × ℝ) => deriv (fun u => F u p.2.1 p.2.2) p.1) (t, q)) =
        (Set.Ioo (-halfH q) (halfH q)).indicator (fun t => deriv (fun u => F u q.1 q.2) t) := by
      funext t
      by_cases ht : t ∈ Set.Ioo (-halfH q) (halfH q)
      · have hm : (t, q) ∈ D3 := ⟨hq, ht⟩
        simp [hm, ht]
      · have hm : (t, q) ∉ D3 := fun h => ht h.2
        simp [hm, ht]
    rw [heq, integral_indicator measurableSet_Ioo]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [← intervalIntegral.integral_of_le (by linarith : -halfH q ≤ halfH q)]
    have hcont_line : Continuous (fun t => deriv (fun u => F u q.1 q.2) t) :=
      hF_cont.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_diff t q.1 q.2)
      (hcont_line.intervalIntegrable _ _)
  · simp only [Set.indicator_of_notMem hq]
    have heq : (fun t : ℝ => D3.indicator (fun p : ℝ × (ℝ × ℝ) => deriv (fun u => F u p.2.1 p.2.2) p.1) (t, q)) =
        fun _ => 0 := by
      funext t
      have hm : (t, q) ∉ D3 := fun h => hq h.1
      simp [hm]
    rw [heq, integral_zero]

private lemma proj_decomp_integral (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g (closure projP)) :
    (∫ q in projP, g q) =
      (∫ q in projSq, g q) +
      ∑ s1 : Fin 2, ∑ s2 : Fin 2,
        ∫ q in projQ, g ((if s1 = 0 then (1 : ℝ) else -1) * q.1,
          (if s2 = 0 then (1 : ℝ) else -1) * q.2) := by
  have hL : 0 < scale := scale_pos
  have hP_bdd : Bornology.IsBounded projP := by
    have hsub : projP ⊆ Set.Icc (-scale) scale ×ˢ Set.Icc (-scale) scale := by
      rintro ⟨y, z⟩ ⟨hy, hz, _⟩
      exact ⟨abs_le.mp hy.le, abs_le.mp hz.le⟩
    exact (isCompact_Icc.prod isCompact_Icc).isBounded.subset hsub
  have hintP : IntegrableOn g projP volume :=
    (hg.integrableOn_compact hP_bdd.isCompact_closure).mono_set subset_closure
  have hSq_sub : projSq ⊆ projP := by
    rintro ⟨y, z⟩ h
    simp only [projSq, Set.mem_ofPred_eq] at h
    refine ⟨?_, ?_, ?_⟩
    · linarith [abs_nonneg z]
    · linarith [abs_nonneg y]
    · linarith
  let Phex : Set (ℝ × ℝ) := projP \ projSq
  have hsplit : projP = projSq ∪ Phex := (Set.union_sdiff_cancel hSq_sub).symm
  have hdisj : Disjoint projSq Phex := disjoint_sdiff_self_right
  have hPhex_meas : MeasurableSet Phex := projP_measurable.diff projSq_measurable
  have hintSq : IntegrableOn g projSq volume := hintP.mono_set hSq_sub
  have hintHex : IntegrableOn g Phex volume := hintP.mono_set Set.sdiff_subset
  rw [hsplit, setIntegral_union hdisj hPhex_meas hintSq hintHex]
  congr 1
  -- Split Phex into the 4 sign quadrants (axes have measure zero)
  let Qsign (s1 s2 : Fin 2) : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | ((if s1 = 0 then (1 : ℝ) else -1) * q.1,
      (if s2 = 0 then (1 : ℝ) else -1) * q.2) ∈ projQ}
  have hQsign_sub (s1 s2 : Fin 2) : Qsign s1 s2 ⊆ Phex := by
    rintro ⟨y, z⟩ hq
    simp only [Qsign, projQ, Set.mem_ofPred_eq] at hq
    rcases hq with ⟨h1, h2, h3, h4, h5, h6⟩
    have hy : |(if s1 = 0 then (1 : ℝ) else -1) * y| = |y| := by
      rw [abs_mul]; split_ifs <;> simp
    have hz : |(if s2 = 0 then (1 : ℝ) else -1) * z| = |z| := by
      rw [abs_mul]; split_ifs <;> simp
    have hy' : |y| = (if s1 = 0 then (1 : ℝ) else -1) * y := by rw [← hy, abs_of_pos h1]
    have hz' : |z| = (if s2 = 0 then (1 : ℝ) else -1) * z := by rw [← hz, abs_of_pos h3]
    refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_⟩
    simp only [projSq, Set.mem_ofPred_eq, not_le]
    linarith
  have haxes : volume ({q : ℝ × ℝ | q.1 = 0} ∪ {q : ℝ × ℝ | q.2 = 0}) = 0 := by
    refine measure_union_null ?_ ?_
    · have : ({q : ℝ × ℝ | q.1 = 0} : Set (ℝ × ℝ)) = ({0} : Set ℝ) ×ˢ Set.univ := by ext ⟨a, b⟩; simp
      rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    · have : ({q : ℝ × ℝ | q.2 = 0} : Set (ℝ × ℝ)) = Set.univ ×ˢ ({0} : Set ℝ) := by ext ⟨a, b⟩; simp
      rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  let Qunion : Set (ℝ × ℝ) := (Qsign 0 0 ∪ Qsign 0 1) ∪ (Qsign 1 0 ∪ Qsign 1 1)
  have hae : Phex =ᵐ[volume] Qunion := by
    apply MeasureTheory.ae_eq_set.mpr
    constructor
    · refine measure_mono_null ?_ haxes
      rintro ⟨y, z⟩ ⟨⟨⟨hy, hz, hsum⟩, hgt⟩, hnot⟩
      simp only [projSq, Set.mem_ofPred_eq, not_le] at hgt
      by_contra hnz
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnz
      rcases lt_or_gt_of_ne hnz.1 with hyneg | hypos <;>
        rcases lt_or_gt_of_ne hnz.2 with hzneg | hzpos
      · apply hnot; right; right
        simp only [Qsign, projQ, Set.mem_ofPred_eq]
        dsimp only at hy hz hsum
        rw [abs_of_neg hyneg] at hy hsum hgt
        rw [abs_of_neg hzneg] at hz hsum hgt
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp; linarith)
      · apply hnot; right; left
        simp only [Qsign, projQ, Set.mem_ofPred_eq]
        dsimp only at hy hz hsum
        rw [abs_of_neg hyneg] at hy hsum hgt
        rw [abs_of_pos hzpos] at hz hsum hgt
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp; linarith)
      · apply hnot; left; right
        simp only [Qsign, projQ, Set.mem_ofPred_eq]
        dsimp only at hy hz hsum
        rw [abs_of_pos hypos] at hy hsum hgt
        rw [abs_of_neg hzneg] at hz hsum hgt
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp; linarith)
      · apply hnot; left; left
        simp only [Qsign, projQ, Set.mem_ofPred_eq]
        dsimp only at hy hz hsum
        rw [abs_of_pos hypos] at hy hsum hgt
        rw [abs_of_pos hzpos] at hz hsum hgt
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp; linarith)
    · have hsub : Qunion ⊆ Phex :=
        Set.union_subset (Set.union_subset (hQsign_sub 0 0) (hQsign_sub 0 1))
          (Set.union_subset (hQsign_sub 1 0) (hQsign_sub 1 1))
      rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  have hQmeas (s1 s2 : Fin 2) : MeasurableSet (Qsign s1 s2) := by
    have hm : Measurable (fun q : ℝ × ℝ => ((if s1 = 0 then (1 : ℝ) else -1) * q.1,
        (if s2 = 0 then (1 : ℝ) else -1) * q.2)) :=
      (measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)
    exact projQ_measurable.preimage hm
  have hQdisj {a1 a2 b1 b2 : Fin 2} (hne : a1 ≠ b1 ∨ a2 ≠ b2) :
      Disjoint (Qsign a1 a2) (Qsign b1 b2) := by
    rw [Set.disjoint_left]
    rintro ⟨y, z⟩ h1 h2
    simp only [Qsign, projQ, Set.mem_ofPred_eq] at h1 h2
    rcases hne with h | h
    · fin_cases a1 <;> fin_cases b1 <;> simp_all <;> linarith
    · fin_cases a2 <;> fin_cases b2 <;> simp_all <;> linarith
  rw [setIntegral_congr_set hae]
  dsimp only [Qunion]
  rw [setIntegral_union
    (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨hQdisj (Or.inl (by decide)),
      hQdisj (Or.inl (by decide))⟩, Set.disjoint_union_right.mpr ⟨hQdisj (Or.inl (by decide)),
      hQdisj (Or.inl (by decide))⟩⟩)
    ((hQmeas 1 0).union (hQmeas 1 1))
    ((hintHex.mono_set (hQsign_sub 0 0)).union (hintHex.mono_set (hQsign_sub 0 1)))
    ((hintHex.mono_set (hQsign_sub 1 0)).union (hintHex.mono_set (hQsign_sub 1 1)))]
  rw [setIntegral_union (hQdisj (Or.inr (by decide))) (hQmeas 0 1)
    (hintHex.mono_set (hQsign_sub 0 0)) (hintHex.mono_set (hQsign_sub 0 1))]
  rw [setIntegral_union (hQdisj (Or.inr (by decide))) (hQmeas 1 1)
    (hintHex.mono_set (hQsign_sub 1 0)) (hintHex.mono_set (hQsign_sub 1 1))]
  simp only [Fin.sum_univ_two]
  have hsign_int (s1 s2 : Fin 2) :
      (∫ q in Qsign s1 s2, g q) =
        ∫ q in projQ, g ((if s1 = 0 then (1 : ℝ) else -1) * q.1,
          (if s2 = 0 then (1 : ℝ) else -1) * q.2) := by
    let e1 : ℝ ≃ᵐ ℝ := if s1 = 0 then MeasurableEquiv.refl ℝ else MeasurableEquiv.neg ℝ
    let e2 : ℝ ≃ᵐ ℝ := if s2 = 0 then MeasurableEquiv.refl ℝ else MeasurableEquiv.neg ℝ
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.prodCongr e1 e2
    have hmp1 : MeasurePreserving e1 volume volume := by
      fin_cases s1
      · change MeasurePreserving (MeasurableEquiv.refl ℝ) volume volume
        exact MeasurePreserving.id volume
      · simpa [e1] using Measure.measurePreserving_neg volume
    have hmp2 : MeasurePreserving e2 volume volume := by
      fin_cases s2
      · change MeasurePreserving (MeasurableEquiv.refl ℝ) volume volume
        exact MeasurePreserving.id volume
      · simpa [e2] using Measure.measurePreserving_neg volume
    have hmp : MeasurePreserving e volume volume := hmp1.prod hmp2
    have he_apply (q : ℝ × ℝ) : e q = ((if s1 = 0 then (1 : ℝ) else -1) * q.1,
        (if s2 = 0 then (1 : ℝ) else -1) * q.2) := by
      rcases q with ⟨y, z⟩
      fin_cases s1 <;> fin_cases s2 <;> simp [e, e1, e2] <;> rfl
    have hpre : e ⁻¹' Qsign s1 s2 = projQ := by
      ext ⟨y, z⟩
      simp only [Set.mem_preimage, Qsign, Set.mem_ofPred_eq, he_apply]
      fin_cases s1 <;> fin_cases s2 <;> simp
    rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding g (Qsign s1 s2), hpre]
    refine setIntegral_congr_fun projQ_measurable fun q _ => by rw [he_apply]
  rw [hsign_int 0 0, hsign_int 0 1, hsign_int 1 0, hsign_int 1 1]
  simp only [↓reduceIte]

private lemma hasDerivAt_sq_mul (c u : ℝ) : HasDerivAt (fun t : ℝ => c * t ^ 2) (2 * c * u) u := by
  have h : HasDerivAt (fun t : ℝ => t * t) (1 * u + u * 1) u :=
    (hasDerivAt_id' u).fun_mul (hasDerivAt_id' u)
  have hsq : (fun t : ℝ => c * t ^ 2) = fun t => c * (t * t) := by funext t; ring
  rw [hsq]
  have hc : HasDerivAt (fun t : ℝ => c * (t * t)) (c * (1 * u + u * 1)) u := h.const_mul c
  have hd : c * (1 * u + u * 1) = 2 * c * u := by ring
  rwa [hd] at hc

private lemma integral_projSq_const : (∫ _ in projSq, (2 : ℝ)) = scale ^ 2 := by
  have hL : 0 < scale := scale_pos
  have hsub : projSq ⊆ Set.Icc (-scale) scale ×ˢ Set.Icc (-scale) scale := by
    rintro ⟨y, z⟩ h
    simp only [projSq, Set.mem_ofPred_eq] at h
    exact ⟨abs_le.mp (by linarith [abs_nonneg z]), abs_le.mp (by linarith [abs_nonneg y])⟩
  have hint : IntegrableOn (fun _ : ℝ × ℝ => (2 : ℝ)) projSq volume :=
    (continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  rw [← integral_indicator projSq_measurable, Measure.volume_eq_prod]
  rw [integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint.integrable_indicator projSq_measurable)]
  have hinner (y : ℝ) :
      (∫ z : ℝ, projSq.indicator (fun _ => (2 : ℝ)) (y, z)) =
        (Set.Icc (-(1 / 2 * scale)) (1 / 2 * scale)).indicator (fun u => 2 * (scale - 2 * |u|)) y := by
    by_cases hy : y ∈ Set.Icc (-(1 / 2 * scale)) (1 / 2 * scale)
    · simp only [Set.indicator_of_mem hy]
      have hy_abs : |y| ≤ 1 / 2 * scale := abs_le.mpr hy
      let b : ℝ := 1 / 2 * scale - |y|
      have hb : 0 ≤ b := by dsimp [b]; linarith
      have heq : (fun z : ℝ => projSq.indicator (fun _ => (2 : ℝ)) (y, z)) =
          (Set.Icc (-b) b).indicator (fun _ => (2 : ℝ)) := by
        funext z
        by_cases hz : z ∈ Set.Icc (-b) b
        · have hmem : (y, z) ∈ projSq := by
            simp only [projSq, Set.mem_ofPred_eq]
            have := abs_le.mpr hz
            dsimp [b] at this; linarith
          simp [hmem, hz]
        · have hmem : (y, z) ∉ projSq := by
            intro hm
            apply hz
            simp only [projSq, Set.mem_ofPred_eq] at hm
            exact abs_le.mp (by dsimp [b]; linarith)
          simp [hmem, hz]
      rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      dsimp [b]; ring
    · simp only [Set.indicator_of_notMem hy]
      have hgt : 1 / 2 * scale < |y| := by
        by_contra hle; push Not at hle; exact hy (abs_le.mp hle)
      have heq : (fun z : ℝ => projSq.indicator (fun _ => (2 : ℝ)) (y, z)) = fun _ => 0 := by
        funext z
        have hmem : (y, z) ∉ projSq := by
          simp only [projSq, Set.mem_ofPred_eq, not_le]
          linarith [abs_nonneg z]
        simp [hmem]
      rw [heq, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(1 / 2 * scale) ≤ 1 / 2 * scale)]
  have hcont_sq : Continuous (fun u : ℝ => 2 * (scale - 2 * |u|)) :=
    continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_abs))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hcont_sq.intervalIntegrable _ _) (hcont_sq.intervalIntegrable _ _)]
  have hleft : (∫ u in (-(1 / 2 * scale))..0, 2 * (scale - 2 * |u|)) = scale ^ 2 / 2 := by
    have hcongr : ∀ u ∈ Set.uIcc (-(1 / 2 * scale)) 0, 2 * (scale - 2 * |u|) = 2 * scale + 4 * u := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      rw [abs_of_nonpos hu.2]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ u ∈ Set.uIcc (-(1 / 2 * scale)) 0,
        HasDerivAt (fun t : ℝ => 2 * scale * t + 2 * t ^ 2) (2 * scale + 4 * u) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => 2 * scale * t) (2 * scale) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * scale)
      have h2 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * u) u := by
        convert hasDerivAt_sq_mul 2 u using 1; ring
      exact h1.fun_add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    ring
  have hright : (∫ u in (0 : ℝ)..(1 / 2 * scale), 2 * (scale - 2 * |u|)) = scale ^ 2 / 2 := by
    have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2 * scale), 2 * (scale - 2 * |u|) = 2 * scale - 4 * u := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      rw [abs_of_nonneg hu.1]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2 * scale),
        HasDerivAt (fun t : ℝ => 2 * scale * t - 2 * t ^ 2) (2 * scale - 4 * u) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => 2 * scale * t) (2 * scale) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * scale)
      have h2 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * u) u := by
        convert hasDerivAt_sq_mul 2 u using 1; ring
      exact h1.fun_sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    ring
  rw [hleft, hright]
  ring

private lemma integral_projQ_const : (∫ _ in projQ, (1 : ℝ)) = (3 / 4 : ℝ) * scale ^ 2 := by
  have hL : 0 < scale := scale_pos
  have hsub : projQ ⊆ Set.Icc 0 scale ×ˢ Set.Icc 0 scale := by
    rintro ⟨y, z⟩ ⟨h1, h2, h3, h4, _, _⟩
    exact ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩
  have hint : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) projQ volume :=
    (continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  rw [← integral_indicator projQ_measurable, Measure.volume_eq_prod]
  rw [integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint.integrable_indicator projQ_measurable)]
  have hinner (y : ℝ) :
      (∫ z : ℝ, projQ.indicator (fun _ => (1 : ℝ)) (y, z)) =
        (Set.Ioo 0 scale).indicator
          (fun u => min scale (3 / 2 * scale - u) - max 0 (1 / 2 * scale - u)) y := by
    by_cases hy : y ∈ Set.Ioo 0 scale
    · simp only [Set.indicator_of_mem hy]
      let a : ℝ := max 0 (1 / 2 * scale - y)
      let b : ℝ := min scale (3 / 2 * scale - y)
      have hab : a ≤ b := by
        dsimp [a, b]
        exact max_le (le_min hL.le (by linarith [hy.2])) (le_min (by linarith [hy.1]) (by linarith))
      have heq : (fun z : ℝ => projQ.indicator (fun _ => (1 : ℝ)) (y, z)) =
          (Set.Ioo a b).indicator (fun _ => (1 : ℝ)) := by
        funext z
        by_cases hz : z ∈ Set.Ioo a b
        · have hmem : (y, z) ∈ projQ := by
            have h1 := max_lt_iff.mp hz.1
            have h2 := lt_min_iff.mp hz.2
            exact ⟨hy.1, hy.2, h1.1, h2.1, by linarith, by linarith⟩
          simp [hmem, hz]
        · have hmem : (y, z) ∉ projQ := by
            intro ⟨_, _, h3, h4, h5, h6⟩
            apply hz
            exact ⟨max_lt h3 (by linarith), lt_min h4 (by linarith)⟩
          simp [hmem, hz]
      rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    · simp only [Set.indicator_of_notMem hy]
      have heq : (fun z : ℝ => projQ.indicator (fun _ => (1 : ℝ)) (y, z)) = fun _ => 0 := by
        funext z
        have hmem : (y, z) ∉ projQ := fun h => hy ⟨h.1, h.2.1⟩
        simp [hmem]
      rw [heq, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hL.le]
  have hcont : Continuous (fun u : ℝ => min scale (3 / 2 * scale - u) - max 0 (1 / 2 * scale - u)) :=
    (continuous_const.min (continuous_const.sub continuous_id)).sub
      (continuous_const.max (continuous_const.sub continuous_id))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2 * scale)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h1 : (∫ u in (0 : ℝ)..(1 / 2 * scale),
      (min scale (3 / 2 * scale - u) - max 0 (1 / 2 * scale - u))) = 3 / 8 * scale ^ 2 := by
    have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2 * scale),
        min scale (3 / 2 * scale - u) - max 0 (1 / 2 * scale - u) = 1 / 2 * scale + u := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      rw [min_eq_left (by linarith [hu.2]), max_eq_right (by linarith [hu.2])]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2 * scale),
        HasDerivAt (fun t : ℝ => 1 / 2 * scale * t + 1 / 2 * t ^ 2) (1 / 2 * scale + u) u := by
      intro u _
      have ha : HasDerivAt (fun t : ℝ => 1 / 2 * scale * t) (1 / 2 * scale) u := by
        simpa using (hasDerivAt_id u).const_mul (1 / 2 * scale)
      have hb : HasDerivAt (fun t : ℝ => 1 / 2 * t ^ 2) u u := by
        convert hasDerivAt_sq_mul (1 / 2) u using 1; ring
      exact ha.fun_add hb
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.add continuous_id).intervalIntegrable _ _)]
    ring
  have h2 : (∫ u in (1 / 2 * scale)..scale,
      (min scale (3 / 2 * scale - u) - max 0 (1 / 2 * scale - u))) = 3 / 8 * scale ^ 2 := by
    have hcongr : ∀ u ∈ Set.uIcc (1 / 2 * scale) scale,
        min scale (3 / 2 * scale - u) - max 0 (1 / 2 * scale - u) = 3 / 2 * scale - u := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      rw [min_eq_right (by linarith [hu.1]), max_eq_left (by linarith [hu.1])]; ring
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ u ∈ Set.uIcc (1 / 2 * scale) scale,
        HasDerivAt (fun t : ℝ => 3 / 2 * scale * t - 1 / 2 * t ^ 2) (3 / 2 * scale - u) u := by
      intro u _
      have ha : HasDerivAt (fun t : ℝ => 3 / 2 * scale * t) (3 / 2 * scale) u := by
        simpa using (hasDerivAt_id u).const_mul (3 / 2 * scale)
      have hb : HasDerivAt (fun t : ℝ => 1 / 2 * t ^ 2) u u := by
        convert hasDerivAt_sq_mul (1 / 2) u using 1; ring
      exact ha.fun_sub hb
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    ring
  rw [h1, h2]
  ring

private lemma shear1_integral_projQ (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    (∫ q in projQ, f q) = ∫ q in projQ, f ((3 / 2 : ℝ) * scale - q.1 - q.2, q.2) := by
  have hsub : projQ ⊆ Set.Icc 0 scale ×ˢ Set.Icc 0 scale := by
    rintro ⟨y, z⟩ ⟨h1, h2, h3, h4, _, _⟩
    exact ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩
  have hint : IntegrableOn f projQ volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have hint_ind : Integrable (projQ.indicator f) volume := hint.integrable_indicator projQ_measurable
  have hmem_iff (u v : ℝ) : ((3 / 2 : ℝ) * scale - u - v, v) ∈ projQ ↔ (u, v) ∈ projQ := by
    simp only [projQ, Set.mem_ofPred_eq]
    constructor <;> intro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
      exact ⟨by linarith, by linarith, h3, h4, by linarith, by linarith⟩
  have hind_eq (u v : ℝ) :
      projQ.indicator f ((3 / 2 : ℝ) * scale - u - v, v) =
        projQ.indicator (fun q => f ((3 / 2 : ℝ) * scale - q.1 - q.2, q.2)) (u, v) := by
    by_cases h : (u, v) ∈ projQ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem_iff u v).mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hmem_iff u v).mp h)]
  have hint2 : Integrable (projQ.indicator (fun q => f ((3 / 2 : ℝ) * scale - q.1 - q.2, q.2))) volume := by
    have hc2 : Continuous (fun q : ℝ × ℝ => f ((3 / 2 : ℝ) * scale - q.1 - q.2, q.2)) :=
      hf.comp (((continuous_const.sub continuous_fst).sub continuous_snd).prodMk continuous_snd)
    exact ((hc2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub).integrable_indicator projQ_measurable
  rw [← integral_indicator projQ_measurable, ← integral_indicator projQ_measurable, Measure.volume_eq_prod]
  rw [integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hint_ind),
    integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hint2)]
  congr 1
  funext v
  have hsub_eq : (∫ u : ℝ, projQ.indicator f ((3 / 2 : ℝ) * scale - v - u, v)) =
      ∫ u : ℝ, projQ.indicator f (u, v) :=
    MeasureTheory.integral_sub_left_eq_self (fun u => projQ.indicator f (u, v)) volume ((3 / 2 : ℝ) * scale - v)
  rw [← hsub_eq]
  congr 1
  funext u
  rw [← hind_eq u v]
  congr 2
  ring

private lemma shear2_integral_projQ (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    (∫ q in projQ, f q) = ∫ q in projQ, f ((3 / 2 : ℝ) * scale - q.1 - q.2, q.1) := by
  have hsub : projQ ⊆ Set.Icc 0 scale ×ˢ Set.Icc 0 scale := by
    rintro ⟨y, z⟩ ⟨h1, h2, h3, h4, _, _⟩
    exact ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩
  have hint : IntegrableOn f projQ volume :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have hint_ind : Integrable (projQ.indicator f) volume := hint.integrable_indicator projQ_measurable
  have hmem_iff (u v : ℝ) : ((3 / 2 : ℝ) * scale - u - v, u) ∈ projQ ↔ (u, v) ∈ projQ := by
    simp only [projQ, Set.mem_ofPred_eq]
    constructor <;> intro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hind_eq (u v : ℝ) :
      projQ.indicator f ((3 / 2 : ℝ) * scale - u - v, u) =
        projQ.indicator (fun q => f ((3 / 2 : ℝ) * scale - q.1 - q.2, q.1)) (u, v) := by
    by_cases h : (u, v) ∈ projQ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem_iff u v).mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hmem_iff u v).mp h)]
  have hint2 : Integrable (projQ.indicator (fun q => f ((3 / 2 : ℝ) * scale - q.1 - q.2, q.1))) volume := by
    have hc2 : Continuous (fun q : ℝ × ℝ => f ((3 / 2 : ℝ) * scale - q.1 - q.2, q.1)) :=
      hf.comp (((continuous_const.sub continuous_fst).sub continuous_snd).prodMk continuous_fst)
    exact ((hc2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub).integrable_indicator projQ_measurable
  rw [← integral_indicator projQ_measurable, ← integral_indicator projQ_measurable, Measure.volume_eq_prod]
  rw [integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hint_ind),
    integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint2)]
  congr 1
  funext u
  have hsub_eq : (∫ v : ℝ, projQ.indicator f ((3 / 2 : ℝ) * scale - u - v, u)) =
      ∫ v : ℝ, projQ.indicator f (v, u) :=
    MeasureTheory.integral_sub_left_eq_self (fun v => projQ.indicator f (v, u)) volume ((3 / 2 : ℝ) * scale - u)
  rw [← hsub_eq]
  congr 1
  funext v
  exact hind_eq u v

private lemma continuous_e3_mk {α : Type*} [TopologicalSpace α]
    (f0 f1 f2 : α → ℝ) (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) :
    Continuous (fun a : α => (!₂[f0 a, f1 a, f2 a] : E3)) := by
  have hpi : Continuous (fun a : α => ![f0 a, f1 a, f2 a]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

private def sgn (s : Fin 2) : ℝ := if s = 0 then 1 else -1

private def kelvinD3 : Set (ℝ × (ℝ × ℝ)) :=
  {p | p.2 ∈ projP ∧ p.1 ∈ Set.Ioo (-halfH p.2) (halfH p.2)}

private lemma mem_kelvinD_iff_D3 (t y z : ℝ) :
    !₂[t, y, z] ∈ kelvinD ↔ (t, (y, z)) ∈ kelvinD3 := by
  change |t| < scale ∧ |y| < scale ∧ |z| < scale ∧
    |t| + |y| + |z| < (3 / 2 : ℝ) * scale ↔ _
  simp only [kelvinD3, projP, halfH, Set.mem_ofPred_eq, Set.mem_Ioo, lt_min_iff,
    neg_lt, lt_sub_iff_add_lt]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨⟨h1, h2, by linarith [abs_nonneg t]⟩, ?_, ?_⟩
    · constructor <;> linarith [neg_abs_le t, le_abs_self t]
    · constructor <;> linarith [neg_abs_le t, le_abs_self t]
  · rintro ⟨⟨h1, h2, _⟩, ⟨ht1, ht2⟩, ⟨ht3, ht4⟩⟩
    refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, h1, h2, ?_⟩
    have : |t| < 3 / 2 * scale - |y| - |z| := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith

private lemma hasDerivAt_coord_slice (φ : E3 → E3) (hφ_diff : Differentiable ℝ φ)
    (k : Fin 3) (x : E3) :
    HasDerivAt (fun t : ℝ => φ (x + (t - x k) • EuclideanSpace.single k (1 : ℝ)) k)
      ((fderiv ℝ φ x (EuclideanSpace.single k 1)) k) (x k) := by
  let γ : ℝ → E3 := fun t => x + (t - x k) • EuclideanSpace.single k (1 : ℝ)
  have hγ : HasDerivAt γ (EuclideanSpace.single k (1 : ℝ)) (x k) := by
    have h1 : HasDerivAt (fun t : ℝ => t - x k) 1 (x k) :=
      (hasDerivAt_id (x k)).sub_const (x k)
    have h2 := h1.smul_const (EuclideanSpace.single k (1 : ℝ))
    simpa [γ] using h2.const_add x
  have hγx : γ (x k) = x := by simp [γ]
  have hφ_at : HasFDerivAt φ (fderiv ℝ φ x) (γ (x k)) := by
    rw [hγx]; exact (hφ_diff x).hasFDerivAt
  have hφγ : HasDerivAt (fun t => φ (γ t)) (fderiv ℝ φ x (EuclideanSpace.single k 1)) (x k) :=
    hφ_at.comp_hasDerivAt (x k) hγ
  exact (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt (x k) hφγ

private lemma div_integral_coord0 (φ : E3 → E3) (hφ_smooth : ContDiff ℝ 1 φ) :
    (∫ x in kelvinD, (fderiv ℝ φ x (EuclideanSpace.single 0 1)) 0) =
      ∫ q in projP, (φ !₂[halfH q, q.1, q.2] 0 - φ !₂[-halfH q, q.1, q.2] 0) := by
  obtain ⟨e, hmp_e, he_app⟩ := e3_triple_equiv
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have hφ_diff : Differentiable ℝ φ := hφ_smooth.differentiable one_ne_zero
  have hfderiv_cont : Continuous (fderiv ℝ φ) := hφ_smooth.continuous_fderiv one_ne_zero
  let F0 : ℝ → ℝ → ℝ → ℝ := fun t y z => φ !₂[t, y, z] 0
  have hpre : e ⁻¹' kelvinD3 = kelvinD := by
    ext x
    rw [Set.mem_preimage, he_app x]
    have hx : x = !₂[x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    conv_rhs => rw [hx]
    exact (mem_kelvinD_iff_D3 (x 0) (x 1) (x 2)).symm
  have hF0_deriv (t y z : ℝ) :
      HasDerivAt (fun u => F0 u y z)
        ((fderiv ℝ φ !₂[t, y, z] (EuclideanSpace.single 0 1)) 0) t := by
    have h := hasDerivAt_coord_slice φ hφ_diff 0 !₂[t, y, z]
    have heq_fn : (fun u : ℝ => φ (!₂[t, y, z] + (u - !₂[t, y, z] 0) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) = fun u => F0 u y z := by
      funext u
      have hv : (!₂[t, y, z] + (u - !₂[t, y, z] 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3) = !₂[u, y, z] := by
        ext i; fin_cases i <;> simp
      dsimp only [F0]; rw [hv]
    rw [heq_fn] at h
    simpa using h
  have hF0_d (t y z : ℝ) :
      deriv (fun u => F0 u y z) t = (fderiv ℝ φ !₂[t, y, z] (EuclideanSpace.single 0 1)) 0 :=
    (hF0_deriv t y z).deriv
  have htr : (∫ x in kelvinD, (fderiv ℝ φ x (EuclideanSpace.single 0 1)) 0) =
      ∫ p in kelvinD3, deriv (fun u => F0 u p.2.1 p.2.2) p.1 := by
    rw [← hpre, ← hmp_e.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (ℝ × ℝ) => deriv (fun u => F0 u p.2.1 p.2.2) p.1) kelvinD3]
    refine setIntegral_congr_fun (hpre.symm ▸ kelvinD_open.measurableSet) fun x _ => ?_
    rw [he_app x, hF0_d]
    have hx : !₂[x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
    rw [hx]
  rw [htr]
  have hc_vec : Continuous (fun p : ℝ × (ℝ × ℝ) => (!₂[p.1, p.2.1, p.2.2] : E3)) :=
    continuous_e3_mk _ _ _ continuous_fst (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
  apply ftc_slab_coord0 F0
  · intro t y z; rw [hF0_d]; exact hF0_deriv t y z
  · have hc : Continuous (fun p : ℝ × (ℝ × ℝ) =>
        (fderiv ℝ φ !₂[p.1, p.2.1, p.2.2] (EuclideanSpace.single 0 1)) 0) :=
      (EuclideanSpace.proj 0).continuous.comp
        ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single 0 (1 : ℝ))).continuous.comp
          (hfderiv_cont.comp hc_vec))
    simpa only [← hF0_d] using hc
  · exact (EuclideanSpace.proj 0).continuous.comp (hφ_cont.comp hc_vec)

private lemma div_integral_coord1 (φ : E3 → E3) (hφ_smooth : ContDiff ℝ 1 φ) :
    (∫ x in kelvinD, (fderiv ℝ φ x (EuclideanSpace.single 1 1)) 1) =
      ∫ q in projP, (φ !₂[q.1, halfH q, q.2] 1 - φ !₂[q.1, -halfH q, q.2] 1) := by
  obtain ⟨e, hmp_e, he_app⟩ := e3_triple_equiv
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have hφ_diff : Differentiable ℝ φ := hφ_smooth.differentiable one_ne_zero
  have hfderiv_cont : Continuous (fderiv ℝ φ) := hφ_smooth.continuous_fderiv one_ne_zero
  let F1 : ℝ → ℝ → ℝ → ℝ := fun t x z => φ !₂[x, t, z] 1
  let sw01 : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)
  let e' : E3 ≃ᵐ ℝ × (ℝ × ℝ) := sw01.toHomeomorph.toMeasurableEquiv.trans e
  have hmp_e' : MeasurePreserving e' volume volume := hmp_e.comp sw01.measurePreserving
  have he'_app (x : E3) : e' x = (x 1, (x 0, x 2)) := by
    show e (sw01 x) = (x 1, (x 0, x 2))
    rw [he_app]
    simp [sw01, Equiv.swap_apply_def]
  have hpre : e' ⁻¹' kelvinD3 = kelvinD := by
    ext x
    rw [Set.mem_preimage, he'_app x]
    have h1 := mem_kelvinD_iff_D3 (x 1) (x 0) (x 2)
    change |x 1| < scale ∧ |x 0| < scale ∧ |x 2| < scale ∧
      |x 1| + |x 0| + |x 2| < (3 / 2 : ℝ) * scale ↔ _ at h1
    simp only [kelvinD, Set.mem_ofPred_eq]
    rw [← h1]
    constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨b, a, c, by linarith⟩
  have hF1_deriv (t x z : ℝ) :
      HasDerivAt (fun u => F1 u x z)
        ((fderiv ℝ φ !₂[x, t, z] (EuclideanSpace.single 1 1)) 1) t := by
    have h := hasDerivAt_coord_slice φ hφ_diff 1 !₂[x, t, z]
    have heq_fn : (fun u : ℝ => φ (!₂[x, t, z] + (u - !₂[x, t, z] 1) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1) = fun u => F1 u x z := by
      funext u
      have hv : (!₂[x, t, z] + (u - !₂[x, t, z] 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : E3) = !₂[x, u, z] := by
        ext i; fin_cases i <;> simp
      dsimp only [F1]; rw [hv]
    rw [heq_fn] at h
    simpa using h
  have hF1_d (t x z : ℝ) :
      deriv (fun u => F1 u x z) t = (fderiv ℝ φ !₂[x, t, z] (EuclideanSpace.single 1 1)) 1 :=
    (hF1_deriv t x z).deriv
  have htr : (∫ x in kelvinD, (fderiv ℝ φ x (EuclideanSpace.single 1 1)) 1) =
      ∫ p in kelvinD3, deriv (fun u => F1 u p.2.1 p.2.2) p.1 := by
    rw [← hpre, ← hmp_e'.setIntegral_preimage_emb e'.measurableEmbedding
      (fun p : ℝ × (ℝ × ℝ) => deriv (fun u => F1 u p.2.1 p.2.2) p.1) kelvinD3]
    refine setIntegral_congr_fun (hpre.symm ▸ kelvinD_open.measurableSet) fun x _ => ?_
    rw [he'_app x, hF1_d]
    have hx : !₂[x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
    rw [hx]
  rw [htr]
  have hc_vec : Continuous (fun p : ℝ × (ℝ × ℝ) => (!₂[p.2.1, p.1, p.2.2] : E3)) :=
    continuous_e3_mk _ _ _ (continuous_fst.comp continuous_snd) continuous_fst (continuous_snd.comp continuous_snd)
  apply ftc_slab_coord0 F1
  · intro t x z; rw [hF1_d]; exact hF1_deriv t x z
  · have hc : Continuous (fun p : ℝ × (ℝ × ℝ) =>
        (fderiv ℝ φ !₂[p.2.1, p.1, p.2.2] (EuclideanSpace.single 1 1)) 1) :=
      (EuclideanSpace.proj 1).continuous.comp
        ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single 1 (1 : ℝ))).continuous.comp
          (hfderiv_cont.comp hc_vec))
    simpa only [← hF1_d] using hc
  · exact (EuclideanSpace.proj 1).continuous.comp (hφ_cont.comp hc_vec)

private lemma div_integral_coord2 (φ : E3 → E3) (hφ_smooth : ContDiff ℝ 1 φ) :
    (∫ x in kelvinD, (fderiv ℝ φ x (EuclideanSpace.single 2 1)) 2) =
      ∫ q in projP, (φ !₂[q.1, q.2, halfH q] 2 - φ !₂[q.1, q.2, -halfH q] 2) := by
  obtain ⟨e, hmp_e, he_app⟩ := e3_triple_equiv
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have hφ_diff : Differentiable ℝ φ := hφ_smooth.differentiable one_ne_zero
  have hfderiv_cont : Continuous (fderiv ℝ φ) := hφ_smooth.continuous_fderiv one_ne_zero
  let F2 : ℝ → ℝ → ℝ → ℝ := fun t x y => φ !₂[x, y, t] 2
  let sw02 : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)
  let e'' : E3 ≃ᵐ ℝ × (ℝ × ℝ) := sw02.toHomeomorph.toMeasurableEquiv.trans e
  have hmp_e'' : MeasurePreserving e'' volume volume := hmp_e.comp sw02.measurePreserving
  have he''_app (x : E3) : e'' x = (x 2, (x 0, x 1)) := by
    show e (sw02 x) = (x 2, (x 0, x 1))
    rw [he_app]
    show (x ((finRotate 3).symm 0), (x ((finRotate 3).symm 1), x ((finRotate 3).symm 2))) =
      (x 2, (x 0, x 1))
    have h0 : (finRotate 3).symm 0 = 2 := by decide
    have h1 : (finRotate 3).symm 1 = 0 := by decide
    have h2 : (finRotate 3).symm 2 = 1 := by decide
    rw [h0, h1, h2]
  have hpre : e'' ⁻¹' kelvinD3 = kelvinD := by
    ext x
    rw [Set.mem_preimage, he''_app x]
    have h1 := mem_kelvinD_iff_D3 (x 2) (x 0) (x 1)
    change |x 2| < scale ∧ |x 0| < scale ∧ |x 1| < scale ∧
      |x 2| + |x 0| + |x 1| < (3 / 2 : ℝ) * scale ↔ _ at h1
    simp only [kelvinD, Set.mem_ofPred_eq]
    rw [← h1]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨b, c, a, by linarith⟩
    · rintro ⟨a, b, c, d⟩; exact ⟨c, a, b, by linarith⟩
  have hF2_deriv (t x y : ℝ) :
      HasDerivAt (fun u => F2 u x y)
        ((fderiv ℝ φ !₂[x, y, t] (EuclideanSpace.single 2 1)) 2) t := by
    have h := hasDerivAt_coord_slice φ hφ_diff 2 !₂[x, y, t]
    have heq_fn : (fun u : ℝ => φ (!₂[x, y, t] + (u - !₂[x, y, t] 2) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2) = fun u => F2 u x y := by
      funext u
      have hv : (!₂[x, y, t] + (u - !₂[x, y, t] 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3) = !₂[x, y, u] := by
        ext i; fin_cases i <;> simp
      dsimp only [F2]; rw [hv]
    rw [heq_fn] at h
    simpa using h
  have hF2_d (t x y : ℝ) :
      deriv (fun u => F2 u x y) t = (fderiv ℝ φ !₂[x, y, t] (EuclideanSpace.single 2 1)) 2 :=
    (hF2_deriv t x y).deriv
  have htr : (∫ x in kelvinD, (fderiv ℝ φ x (EuclideanSpace.single 2 1)) 2) =
      ∫ p in kelvinD3, deriv (fun u => F2 u p.2.1 p.2.2) p.1 := by
    rw [← hpre, ← hmp_e''.setIntegral_preimage_emb e''.measurableEmbedding
      (fun p : ℝ × (ℝ × ℝ) => deriv (fun u => F2 u p.2.1 p.2.2) p.1) kelvinD3]
    refine setIntegral_congr_fun (hpre.symm ▸ kelvinD_open.measurableSet) fun x _ => ?_
    rw [he''_app x, hF2_d]
    have hx : !₂[x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
    rw [hx]
  rw [htr]
  have hc_vec : Continuous (fun p : ℝ × (ℝ × ℝ) => (!₂[p.2.1, p.2.2, p.1] : E3)) :=
    continuous_e3_mk _ _ _ (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd) continuous_fst
  apply ftc_slab_coord0 F2
  · intro t x y; rw [hF2_d]; exact hF2_deriv t x y
  · have hc : Continuous (fun p : ℝ × (ℝ × ℝ) =>
        (fderiv ℝ φ !₂[p.2.1, p.2.2, p.1] (EuclideanSpace.single 2 1)) 2) :=
      (EuclideanSpace.proj 2).continuous.comp
        ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single 2 (1 : ℝ))).continuous.comp
          (hfderiv_cont.comp hc_vec))
    simpa only [← hF2_d] using hc
  · exact (EuclideanSpace.proj 2).continuous.comp (hφ_cont.comp hc_vec)

private noncomputable def hexPt (s0 s1 s2 : Fin 2) (q : ℝ × ℝ) : E3 :=
  !₂[sgn s0 * ((3 / 2 : ℝ) * scale - q.1 - q.2), sgn s1 * q.1, sgn s2 * q.2]

private lemma hexPt_continuous (s0 s1 s2 : Fin 2) : Continuous (hexPt s0 s1 s2) :=
  continuous_e3_mk _ _ _
    (continuous_const.mul ((continuous_const.sub continuous_fst).sub continuous_snd))
    (continuous_const.mul continuous_fst)
    (continuous_const.mul continuous_snd)

private lemma halfH_on_projQ (s1 s2 : Fin 2) {q : ℝ × ℝ} (hq : q ∈ projQ) :
    halfH (sgn s1 * q.1, sgn s2 * q.2) = (3 / 2 : ℝ) * scale - q.1 - q.2 := by
  unfold halfH
  have ha1 : |sgn s1 * q.1| = q.1 := by
    rw [abs_mul, abs_of_pos hq.1]; fin_cases s1 <;> simp [sgn]
  have ha2 : |sgn s2 * q.2| = q.2 := by
    rw [abs_mul, abs_of_pos hq.2.2.1]; fin_cases s2 <;> simp [sgn]
  rw [ha1, ha2, min_eq_right (by linarith [hq.2.2.2.2.1])]

private lemma integrableOn_projQ_of_continuous (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    IntegrableOn f projQ volume := by
  have hQ_sub : projQ ⊆ Set.Icc 0 scale ×ˢ Set.Icc 0 scale := by
    rintro ⟨y, z⟩ ⟨h1, h2, h3, h4, _, _⟩
    exact ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hQ_sub

private lemma hex_sum_bound (φ : E3 → E3) (hφ_cont : Continuous φ) (hφ_norm : ∀ x, ‖φ x‖ ≤ 1) :
    (∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2, ∫ q in projQ, sgn s0 * φ (hexPt s0 s1 s2 q) 0) +
    (∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2, ∫ q in projQ, sgn s1 * φ (hexPt s0 s1 s2 q) 1) +
    (∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2, ∫ q in projQ, sgn s2 * φ (hexPt s0 s1 s2 q) 2) ≤
    6 * √3 * scale ^ 2 := by
  have hcomb :
      (∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2, ∫ q in projQ, sgn s0 * φ (hexPt s0 s1 s2 q) 0) +
      (∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2, ∫ q in projQ, sgn s1 * φ (hexPt s0 s1 s2 q) 1) +
      (∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2, ∫ q in projQ, sgn s2 * φ (hexPt s0 s1 s2 q) 2) =
      ∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
        ∫ q in projQ, (sgn s0 * φ (hexPt s0 s1 s2 q) 0 + sgn s1 * φ (hexPt s0 s1 s2 q) 1 +
          sgn s2 * φ (hexPt s0 s1 s2 q) 2) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s0 _ => Finset.sum_congr rfl fun s1 _ =>
      Finset.sum_congr rfl fun s2 _ => ?_
    have hc (k : Fin 3) (c : ℝ) : Continuous (fun q => c * φ (hexPt s0 s1 s2 q) k) :=
      continuous_const.mul ((EuclideanSpace.proj k).continuous.comp (hφ_cont.comp (hexPt_continuous s0 s1 s2)))
    have hi0 := integrableOn_projQ_of_continuous _ (hc 0 (sgn s0))
    have hi1 := integrableOn_projQ_of_continuous _ (hc 1 (sgn s1))
    have hi2 := integrableOn_projQ_of_continuous _ (hc 2 (sgn s2))
    have hi01 : IntegrableOn (fun q => sgn s0 * φ (hexPt s0 s1 s2 q) 0 +
        sgn s1 * φ (hexPt s0 s1 s2 q) 1) projQ volume := hi0.add hi1
    rw [← integral_add hi0 hi1, ← integral_add hi01 hi2]
  rw [hcomb]
  have hterm (s0 s1 s2 : Fin 2) :
      (∫ q in projQ, (sgn s0 * φ (hexPt s0 s1 s2 q) 0 + sgn s1 * φ (hexPt s0 s1 s2 q) 1 +
        sgn s2 * φ (hexPt s0 s1 s2 q) 2)) ≤ √3 * ((3 / 4 : ℝ) * scale ^ 2) := by
    rw [← integral_projQ_const, ← integral_const_mul]
    have hc : Continuous (fun q => sgn s0 * φ (hexPt s0 s1 s2 q) 0 +
        sgn s1 * φ (hexPt s0 s1 s2 q) 1 + sgn s2 * φ (hexPt s0 s1 s2 q) 2) :=
      (((continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp (hφ_cont.comp (hexPt_continuous s0 s1 s2)))).add
        (continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp (hφ_cont.comp (hexPt_continuous s0 s1 s2))))).add
        (continuous_const.mul ((EuclideanSpace.proj 2).continuous.comp (hφ_cont.comp (hexPt_continuous s0 s1 s2)))))
    refine setIntegral_mono_on (integrableOn_projQ_of_continuous _ hc)
      (integrableOn_projQ_of_continuous _ continuous_const) projQ_measurable fun q _ => ?_
    set a := sgn s0 * φ (hexPt s0 s1 s2 q) 0
    set b := sgn s1 * φ (hexPt s0 s1 s2 q) 1
    set c := sgn s2 * φ (hexPt s0 s1 s2 q) 2
    have hsq : a ^ 2 + b ^ 2 + c ^ 2 ≤ 1 := by
      have hn : ‖φ (hexPt s0 s1 s2 q)‖ ^ 2 ≤ 1 := by
        nlinarith [hφ_norm (hexPt s0 s1 s2 q), norm_nonneg (φ (hexPt s0 s1 s2 q))]
      have hnorm : ‖φ (hexPt s0 s1 s2 q)‖ ^ 2 =
          φ (hexPt s0 s1 s2 q) 0 ^ 2 + φ (hexPt s0 s1 s2 q) 1 ^ 2 + φ (hexPt s0 s1 s2 q) 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
      have hs (s : Fin 2) : sgn s ^ 2 = 1 := by fin_cases s <;> simp [sgn]
      have ha : a ^ 2 = φ (hexPt s0 s1 s2 q) 0 ^ 2 := by simp [a, mul_pow, hs]
      have hb : b ^ 2 = φ (hexPt s0 s1 s2 q) 1 ^ 2 := by simp [b, mul_pow, hs]
      have hc' : c ^ 2 = φ (hexPt s0 s1 s2 q) 2 ^ 2 := by simp [c, mul_pow, hs]
      linarith
    have hcs : (a + b + c) ^ 2 ≤ 3 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have hsqrt3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  calc
    (∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
        ∫ q in projQ, (sgn s0 * φ (hexPt s0 s1 s2 q) 0 + sgn s1 * φ (hexPt s0 s1 s2 q) 1 +
          sgn s2 * φ (hexPt s0 s1 s2 q) 2))
      ≤ ∑ _s0 : Fin 2, ∑ _s1 : Fin 2, ∑ _s2 : Fin 2, √3 * ((3 / 4 : ℝ) * scale ^ 2) :=
        Finset.sum_le_sum fun s0 _ => Finset.sum_le_sum fun s1 _ =>
          Finset.sum_le_sum fun s2 _ => hterm s0 s1 s2
    _ = 6 * √3 * scale ^ 2 := by simp; ring

private lemma div_integral_kelvinD_le (φ : E3 → E3)
    (hφ_smooth : ContDiff ℝ 1 φ) (hφ_norm : ∀ x, ‖φ x‖ ≤ 1) :
    (∫ x in kelvinD, divergence φ x) ≤ (3 + 6 * √3) * scale ^ 2 := by
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have hfderiv_cont : Continuous (fderiv ℝ φ) := hφ_smooth.continuous_fderiv one_ne_zero
  have hdiv_sum : (∫ x in kelvinD, divergence φ x) =
      (∫ x in kelvinD, (fderiv ℝ φ x (EuclideanSpace.single 0 1)) 0) +
      (∫ x in kelvinD, (fderiv ℝ φ x (EuclideanSpace.single 1 1)) 1) +
      (∫ x in kelvinD, (fderiv ℝ φ x (EuclideanSpace.single 2 1)) 2) := by
    have hD_bdd : Bornology.IsBounded kelvinD := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨2 * scale, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
      have h0 : x 0 ^ 2 ≤ scale ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos scale_pos]; exact hx.1.le)
      have h1 : x 1 ^ 2 ≤ scale ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos scale_pos]; exact hx.2.1.le)
      have h2 : x 2 ^ 2 ≤ scale ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos scale_pos]; exact hx.2.2.1.le)
      nlinarith [norm_nonneg x, scale_pos]
    have hint_k (k : Fin 3) : IntegrableOn (fun x : E3 => (fderiv ℝ φ x (EuclideanSpace.single k 1)) k)
        kelvinD volume := by
      have hc : Continuous (fun x : E3 => (fderiv ℝ φ x (EuclideanSpace.single k 1)) k) :=
        (EuclideanSpace.proj k).continuous.comp
          ((ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single k (1 : ℝ))).continuous.comp hfderiv_cont)
      exact (hc.continuousOn.integrableOn_compact hD_bdd.isCompact_closure).mono_set subset_closure
    have hint01 : IntegrableOn (fun x : E3 => (fderiv ℝ φ x (EuclideanSpace.single 0 1)) 0 +
        (fderiv ℝ φ x (EuclideanSpace.single 1 1)) 1) kelvinD volume := (hint_k 0).add (hint_k 1)
    simp only [divergence, Fin.sum_univ_three]
    rw [integral_add hint01 (hint_k 2), integral_add (hint_k 0) (hint_k 1)]
  have hch : Continuous halfH :=
    continuous_const.min ((continuous_const.sub (continuous_abs.comp continuous_fst)).sub
      (continuous_abs.comp continuous_snd))
  have hc_vec0 (s : ℝ) : Continuous (fun q : ℝ × ℝ => (!₂[s * halfH q, q.1, q.2] : E3)) :=
    continuous_e3_mk _ _ _ (continuous_const.mul hch) continuous_fst continuous_snd
  have hc_vec1 (s : ℝ) : Continuous (fun q : ℝ × ℝ => (!₂[q.1, s * halfH q, q.2] : E3)) :=
    continuous_e3_mk _ _ _ continuous_fst (continuous_const.mul hch) continuous_snd
  have hc_vec2 (s : ℝ) : Continuous (fun q : ℝ × ℝ => (!₂[q.1, q.2, s * halfH q] : E3)) :=
    continuous_e3_mk _ _ _ continuous_fst continuous_snd (continuous_const.mul hch)
  have hg0_cont : Continuous (fun q : ℝ × ℝ => φ !₂[halfH q, q.1, q.2] 0 - φ !₂[-halfH q, q.1, q.2] 0) :=
    ((EuclideanSpace.proj 0).continuous.comp (hφ_cont.comp (by simpa using hc_vec0 1))).sub
      ((EuclideanSpace.proj 0).continuous.comp (hφ_cont.comp (by simpa using hc_vec0 (-1))))
  have hg1_cont : Continuous (fun q : ℝ × ℝ => φ !₂[q.1, halfH q, q.2] 1 - φ !₂[q.1, -halfH q, q.2] 1) :=
    ((EuclideanSpace.proj 1).continuous.comp (hφ_cont.comp (by simpa using hc_vec1 1))).sub
      ((EuclideanSpace.proj 1).continuous.comp (hφ_cont.comp (by simpa using hc_vec1 (-1))))
  have hg2_cont : Continuous (fun q : ℝ × ℝ => φ !₂[q.1, q.2, halfH q] 2 - φ !₂[q.1, q.2, -halfH q] 2) :=
    ((EuclideanSpace.proj 2).continuous.comp (hφ_cont.comp (by simpa using hc_vec2 1))).sub
      ((EuclideanSpace.proj 2).continuous.comp (hφ_cont.comp (by simpa using hc_vec2 (-1))))
  rw [hdiv_sum, div_integral_coord0 φ hφ_smooth, div_integral_coord1 φ hφ_smooth,
    div_integral_coord2 φ hφ_smooth,
    proj_decomp_integral _ hg0_cont.continuousOn,
    proj_decomp_integral _ hg1_cont.continuousOn,
    proj_decomp_integral _ hg2_cont.continuousOn]
  have hsq_le (g : ℝ × ℝ → ℝ) (hg : Continuous g) (hle : ∀ q, g q ≤ 2) :
      (∫ q in projSq, g q) ≤ scale ^ 2 := by
    rw [← integral_projSq_const]
    have hsub : projSq ⊆ Set.Icc (-scale) scale ×ˢ Set.Icc (-scale) scale := by
      rintro ⟨y, z⟩ h
      simp only [projSq, Set.mem_ofPred_eq] at h
      exact ⟨abs_le.mp (by linarith [abs_nonneg z, scale_pos]),
        abs_le.mp (by linarith [abs_nonneg y, scale_pos])⟩
    have hint1 : IntegrableOn g projSq volume :=
      (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
    have hint2 : IntegrableOn (fun _ => (2 : ℝ)) projSq volume :=
      (continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
    exact setIntegral_mono_on hint1 hint2 projSq_measurable fun q _ => hle q
  have hcoord_le (x : E3) (k : Fin 3) : |φ x k| ≤ 1 := (PiLp.norm_apply_le (φ x) k).trans (hφ_norm x)
  have hsq0 : (∫ q in projSq, (φ !₂[halfH q, q.1, q.2] 0 - φ !₂[-halfH q, q.1, q.2] 0)) ≤ scale ^ 2 :=
    hsq_le _ hg0_cont fun q => by
      linarith [(abs_le.mp (hcoord_le !₂[halfH q, q.1, q.2] 0)).2,
        (abs_le.mp (hcoord_le !₂[-halfH q, q.1, q.2] 0)).1]
  have hsq1 : (∫ q in projSq, (φ !₂[q.1, halfH q, q.2] 1 - φ !₂[q.1, -halfH q, q.2] 1)) ≤ scale ^ 2 :=
    hsq_le _ hg1_cont fun q => by
      linarith [(abs_le.mp (hcoord_le !₂[q.1, halfH q, q.2] 1)).2,
        (abs_le.mp (hcoord_le !₂[q.1, -halfH q, q.2] 1)).1]
  have hsq2 : (∫ q in projSq, (φ !₂[q.1, q.2, halfH q] 2 - φ !₂[q.1, q.2, -halfH q] 2)) ≤ scale ^ 2 :=
    hsq_le _ hg2_cont fun q => by
      linarith [(abs_le.mp (hcoord_le !₂[q.1, q.2, halfH q] 2)).2,
        (abs_le.mp (hcoord_le !₂[q.1, q.2, -halfH q] 2)).1]
  have hhex0 :
      (∑ s1 : Fin 2, ∑ s2 : Fin 2,
        ∫ q in projQ, (φ !₂[halfH (sgn s1 * q.1, sgn s2 * q.2), sgn s1 * q.1, sgn s2 * q.2] 0 -
          φ !₂[-halfH (sgn s1 * q.1, sgn s2 * q.2), sgn s1 * q.1, sgn s2 * q.2] 0)) =
      ∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
        ∫ q in projQ, sgn s0 * φ (hexPt s0 s1 s2 q) 0 := by
    conv_rhs => rw [Fin.sum_univ_two]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    have hc (s0 : Fin 2) : Continuous (fun q => sgn s0 * φ (hexPt s0 s1 s2 q) 0) :=
      continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp (hφ_cont.comp (hexPt_continuous s0 s1 s2)))
    rw [← integral_add (integrableOn_projQ_of_continuous _ (hc 0))
      (integrableOn_projQ_of_continuous _ (hc 1))]
    refine setIntegral_congr_fun projQ_measurable fun q hq => ?_
    rw [halfH_on_projQ s1 s2 hq]
    simp [hexPt, sgn, sub_eq_add_neg]
  have hhex1 :
      (∑ s0 : Fin 2, ∑ s2 : Fin 2,
        ∫ q in projQ, (φ !₂[sgn s0 * q.1, halfH (sgn s0 * q.1, sgn s2 * q.2), sgn s2 * q.2] 1 -
          φ !₂[sgn s0 * q.1, -halfH (sgn s0 * q.1, sgn s2 * q.2), sgn s2 * q.2] 1)) =
      ∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
        ∫ q in projQ, sgn s1 * φ (hexPt s0 s1 s2 q) 1 := by
    refine Finset.sum_congr rfl fun s0 _ => ?_
    conv_rhs => rw [Fin.sum_univ_two]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    have hc_fn (s1 : Fin 2) : Continuous (fun q : ℝ × ℝ =>
        sgn s1 * φ (!₂[sgn s0 * q.1, sgn s1 * ((3 / 2 : ℝ) * scale - q.1 - q.2), sgn s2 * q.2] : E3) 1) := by
      have hv : Continuous (fun q : ℝ × ℝ =>
          (!₂[sgn s0 * q.1, sgn s1 * ((3 / 2 : ℝ) * scale - q.1 - q.2), sgn s2 * q.2] : E3)) :=
        continuous_e3_mk _ _ _
          (continuous_const.mul continuous_fst)
          (continuous_const.mul ((continuous_const.sub continuous_fst).sub continuous_snd))
          (continuous_const.mul continuous_snd)
      exact continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp (hφ_cont.comp hv))
    have hstep (s1 : Fin 2) :
        (∫ q in projQ, sgn s1 * φ (!₂[sgn s0 * q.1, sgn s1 * ((3 / 2 : ℝ) * scale - q.1 - q.2), sgn s2 * q.2] : E3) 1) =
        ∫ q in projQ, sgn s1 * φ (hexPt s0 s1 s2 q) 1 := by
      rw [shear1_integral_projQ _ (hc_fn s1)]
      refine setIntegral_congr_fun projQ_measurable fun q _ => ?_
      have hvec : (!₂[sgn s0 * ((3 / 2 : ℝ) * scale - q.1 - q.2),
            sgn s1 * ((3 / 2 : ℝ) * scale - ((3 / 2 : ℝ) * scale - q.1 - q.2) - q.2), sgn s2 * q.2] : E3) =
          hexPt s0 s1 s2 q := by
        ext i
        fin_cases i
        · rfl
        · change sgn s1 * ((3 / 2 : ℝ) * scale - ((3 / 2 : ℝ) * scale - q.1 - q.2) - q.2) = sgn s1 * q.1
          ring
        · rfl
      dsimp only
      rw [hvec]
    rw [← hstep 0, ← hstep 1, ← integral_add (integrableOn_projQ_of_continuous _ (hc_fn 0))
      (integrableOn_projQ_of_continuous _ (hc_fn 1))]
    refine setIntegral_congr_fun projQ_measurable fun q hq => ?_
    rw [halfH_on_projQ s0 s2 hq]
    simp [sgn, sub_eq_add_neg]
  have hhex2 :
      (∑ s0 : Fin 2, ∑ s1 : Fin 2,
        ∫ q in projQ, (φ !₂[sgn s0 * q.1, sgn s1 * q.2, halfH (sgn s0 * q.1, sgn s1 * q.2)] 2 -
          φ !₂[sgn s0 * q.1, sgn s1 * q.2, -halfH (sgn s0 * q.1, sgn s1 * q.2)] 2)) =
      ∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
        ∫ q in projQ, sgn s2 * φ (hexPt s0 s1 s2 q) 2 := by
    refine Finset.sum_congr rfl fun s0 _ => Finset.sum_congr rfl fun s1 _ => ?_
    conv_rhs => rw [Fin.sum_univ_two]
    have hc_fn (s2 : Fin 2) : Continuous (fun q : ℝ × ℝ =>
        sgn s2 * φ (!₂[sgn s0 * q.1, sgn s1 * q.2, sgn s2 * ((3 / 2 : ℝ) * scale - q.1 - q.2)] : E3) 2) := by
      have hv : Continuous (fun q : ℝ × ℝ =>
          (!₂[sgn s0 * q.1, sgn s1 * q.2, sgn s2 * ((3 / 2 : ℝ) * scale - q.1 - q.2)] : E3)) :=
        continuous_e3_mk _ _ _
          (continuous_const.mul continuous_fst)
          (continuous_const.mul continuous_snd)
          (continuous_const.mul ((continuous_const.sub continuous_fst).sub continuous_snd))
      exact continuous_const.mul ((EuclideanSpace.proj 2).continuous.comp (hφ_cont.comp hv))
    have hstep (s2 : Fin 2) :
        (∫ q in projQ, sgn s2 * φ (!₂[sgn s0 * q.1, sgn s1 * q.2, sgn s2 * ((3 / 2 : ℝ) * scale - q.1 - q.2)] : E3) 2) =
        ∫ q in projQ, sgn s2 * φ (hexPt s0 s1 s2 q) 2 := by
      rw [shear2_integral_projQ _ (hc_fn s2)]
      refine setIntegral_congr_fun projQ_measurable fun q _ => ?_
      have hvec : (!₂[sgn s0 * ((3 / 2 : ℝ) * scale - q.1 - q.2), sgn s1 * q.1,
            sgn s2 * ((3 / 2 : ℝ) * scale - ((3 / 2 : ℝ) * scale - q.1 - q.2) - q.1)] : E3) =
          hexPt s0 s1 s2 q := by
        ext i
        fin_cases i
        · rfl
        · rfl
        · change sgn s2 * ((3 / 2 : ℝ) * scale - ((3 / 2 : ℝ) * scale - q.1 - q.2) - q.1) = sgn s2 * q.2
          ring
      dsimp only
      rw [hvec]
    rw [← hstep 0, ← hstep 1, ← integral_add (integrableOn_projQ_of_continuous _ (hc_fn 0))
      (integrableOn_projQ_of_continuous _ (hc_fn 1))]
    refine setIntegral_congr_fun projQ_measurable fun q hq => ?_
    rw [halfH_on_projQ s0 s1 hq]
    simp [sgn, sub_eq_add_neg]
  have hre0 : (∑ s1 : Fin 2, ∑ s2 : Fin 2,
        ∫ q in projQ, (φ !₂[halfH ((if s1 = 0 then (1 : ℝ) else -1) * q.1,
            (if s2 = 0 then (1 : ℝ) else -1) * q.2),
            (if s1 = 0 then (1 : ℝ) else -1) * q.1, (if s2 = 0 then (1 : ℝ) else -1) * q.2] 0 -
          φ !₂[-halfH ((if s1 = 0 then (1 : ℝ) else -1) * q.1,
            (if s2 = 0 then (1 : ℝ) else -1) * q.2),
            (if s1 = 0 then (1 : ℝ) else -1) * q.1, (if s2 = 0 then (1 : ℝ) else -1) * q.2] 0)) =
      ∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
        ∫ q in projQ, sgn s0 * φ (hexPt s0 s1 s2 q) 0 := hhex0
  have hre1 : (∑ s0 : Fin 2, ∑ s2 : Fin 2,
        ∫ q in projQ, (φ !₂[(if s0 = 0 then (1 : ℝ) else -1) * q.1,
            halfH ((if s0 = 0 then (1 : ℝ) else -1) * q.1, (if s2 = 0 then (1 : ℝ) else -1) * q.2),
            (if s2 = 0 then (1 : ℝ) else -1) * q.2] 1 -
          φ !₂[(if s0 = 0 then (1 : ℝ) else -1) * q.1,
            -halfH ((if s0 = 0 then (1 : ℝ) else -1) * q.1, (if s2 = 0 then (1 : ℝ) else -1) * q.2),
            (if s2 = 0 then (1 : ℝ) else -1) * q.2] 1)) =
      ∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
        ∫ q in projQ, sgn s1 * φ (hexPt s0 s1 s2 q) 1 := hhex1
  have hre2 : (∑ s0 : Fin 2, ∑ s1 : Fin 2,
        ∫ q in projQ, (φ !₂[(if s0 = 0 then (1 : ℝ) else -1) * q.1,
            (if s1 = 0 then (1 : ℝ) else -1) * q.2,
            halfH ((if s0 = 0 then (1 : ℝ) else -1) * q.1, (if s1 = 0 then (1 : ℝ) else -1) * q.2)] 2 -
          φ !₂[(if s0 = 0 then (1 : ℝ) else -1) * q.1,
            (if s1 = 0 then (1 : ℝ) else -1) * q.2,
            -halfH ((if s0 = 0 then (1 : ℝ) else -1) * q.1, (if s1 = 0 then (1 : ℝ) else -1) * q.2)] 2)) =
      ∑ s0 : Fin 2, ∑ s1 : Fin 2, ∑ s2 : Fin 2,
        ∫ q in projQ, sgn s2 * φ (hexPt s0 s1 s2 q) 2 := hhex2
  rw [hre0, hre1, hre2]
  have hhex_tot := hex_sum_bound φ hφ_cont hφ_norm
  linarith

theorem OMA.solution : OMA.R_one_cell_foam_body_centred_cubic_optimal_R1.H1 := by
  show leastArea bcc ≤ ENNReal.ofReal (16 / 3)
  unfold leastArea
  refine iInf_le_of_le kelvinD (iInf_le_of_le kelvinD_fundamentalDomain ?_)
  unfold perimeter
  refine iSup_le fun φ => iSup_le fun ⟨hφ_smooth, _, hφ_norm⟩ => ?_
  exact ENNReal.ofReal_le_ofReal ((div_integral_kelvinD_le φ hφ_smooth hφ_norm).trans kelvin_bound)
