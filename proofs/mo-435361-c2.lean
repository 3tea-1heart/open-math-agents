import OMAStatements.S_mo_435361_c2

namespace OMA.P_mo_435361_c2
open OMA.S_mo_435361_c2 Real MeasureTheory

lemma intOn {E : Type} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [T2Space E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {C : Set E} (hC : IsCompact C) {f : E → ℝ} (hf : Continuous f) :
    Integrable f (μ.restrict C) :=
  hf.continuousOn.integrableOn_compact hC

noncomputable def aa (C : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  ∫ x in C, ((x.1 - p.1) ^ 2 - (x.2 - p.2) ^ 2)
noncomputable def bb (C : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  ∫ x in C, (2 * (x.1 - p.1) * (x.2 - p.2))

lemma diff_eq {C : Set (ℝ × ℝ)} (hC : IsCompact C) (p : ℝ × ℝ) (θ : ℝ) :
    inertia C p θ - inertia C p (θ + π / 2) = -(aa C p * cos (2 * θ) + bb C p * sin (2 * θ)) := by
  unfold inertia aa bb
  rw [← integral_sub (intOn hC (by fun_prop)) (intOn hC (by fun_prop)),
    ← integral_mul_const, ← integral_mul_const,
    ← integral_add (intOn hC (by fun_prop)) (intOn hC (by fun_prop)), ← integral_neg]
  congr 1
  ext x
  rw [cos_add_pi_div_two, sin_add_pi_div_two, cos_two_mul', sin_two_mul]
  ring

lemma many_iff {C : Set (ℝ × ℝ)} (hC : IsCompact C) (p : ℝ × ℝ) :
    ManyPairs C p ↔ aa C p = 0 ∧ bb C p = 0 := by
  have key : ∀ θ, inertia C p θ = inertia C p (θ + π / 2) ↔
      aa C p * cos (2 * θ) + bb C p * sin (2 * θ) = 0 := by
    intro θ
    have := diff_eq hC p θ
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨t, ht, u, hu, hne, h1, h2⟩
    rw [key] at h1 h2
    have hs : sin (2 * u - 2 * t) ≠ 0 := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1, hu.2])).ne'
      · exact (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [ht.2, hu.1])).ne
    rw [sin_sub] at hs
    constructor
    · refine (mul_eq_zero.1 (?_ : aa C p * _ = 0)).resolve_right hs
      linear_combination sin (2 * u) * h1 - sin (2 * t) * h2
    · refine (mul_eq_zero.1 (?_ : bb C p * _ = 0)).resolve_right hs
      linear_combination cos (2 * t) * h2 - cos (2 * u) * h1
  · rintro ⟨h1, h2⟩
    refine ⟨0, ⟨le_rfl, by positivity⟩, π / 4, ⟨by positivity, by linarith [pi_pos]⟩,
      by positivity, ?_, ?_⟩ <;> rw [key, h1, h2] <;> ring

lemma aa_eq {C : Set (ℝ × ℝ)} (hC : IsCompact C) (p : ℝ × ℝ) :
    aa C p = (∫ x in C, (x.1 ^ 2 - x.2 ^ 2)) - 2 * p.1 * (∫ x in C, x.1) + 2 * p.2 * (∫ x in C, x.2)
      + (p.1 ^ 2 - p.2 ^ 2) * (∫ _ in C, (1 : ℝ)) := by
  unfold aa
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (intOn hC (by fun_prop)) (intOn hC (by fun_prop)),
    ← integral_add (intOn hC (by fun_prop)) (intOn hC (by fun_prop)),
    ← integral_add (intOn hC (by fun_prop)) (intOn hC (by fun_prop))]
  congr 1
  ext x
  ring

lemma bb_eq {C : Set (ℝ × ℝ)} (hC : IsCompact C) (p : ℝ × ℝ) :
    bb C p = 2 * (∫ x in C, (x.1 * x.2)) - 2 * p.2 * (∫ x in C, x.1) - 2 * p.1 * (∫ x in C, x.2)
      + (2 * p.1 * p.2) * (∫ _ in C, (1 : ℝ)) := by
  unfold bb
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (intOn hC (by fun_prop)) (intOn hC (by fun_prop)),
    ← integral_sub (intOn hC (by fun_prop)) (intOn hC (by fun_prop)),
    ← integral_add (intOn hC (by fun_prop)) (intOn hC (by fun_prop))]
  congr 1
  ext x
  ring

lemma part1 (C : Set (ℝ × ℝ)) (h : IsBody C) : ∃ q : ℝ × ℝ, ∀ p : ℝ × ℝ,
    ManyPairs C p ↔ p = (⨍ x in C, x) + q ∨ p = (⨍ x in C, x) - q := by
  obtain ⟨-, hC, hi⟩ := h
  have hA : 0 < ∫ _ in C, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    exact ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hi).trans_le
      (measure_mono interior_subset)).ne' hC.measure_lt_top.ne
  have hid : Integrable (fun x : ℝ × ℝ => x) (volume.restrict C) :=
    continuous_id.continuousOn.integrableOn_compact hC
  have hAv : volume.real C = ∫ _ in C, (1 : ℝ) := by simp
  have hc1 : (∫ _ in C, (1 : ℝ)) * (⨍ x in C, x).1 = ∫ x in C, x.1 := by
    rw [setAverage_eq, Prod.smul_fst, fst_integral hid, hAv, smul_eq_mul, mul_inv_cancel_left₀ hA.ne']
  have hc2 : (∫ _ in C, (1 : ℝ)) * (⨍ x in C, x).2 = ∫ x in C, x.2 := by
    rw [setAverage_eq, Prod.smul_snd, snd_integral hid, hAv, smul_eq_mul, mul_inv_cancel_left₀ hA.ne']
  have ha := aa_eq hC
  have hb := bb_eq hC
  rw [← hc1, ← hc2] at ha hb
  generalize (⨍ x in C, x) = c at *
  generalize (∫ _ in C, (1 : ℝ)) = A at *
  generalize (∫ x in C, (x.1 ^ 2 - x.2 ^ 2)) = M at *
  generalize (∫ x in C, (x.1 * x.2)) = N at *
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (⟨-(M / A - c.1 ^ 2 + c.2 ^ 2), -(2 * N / A - 2 * c.1 * c.2)⟩ : ℂ) (n := 2) (by norm_num)
  have hz1 : z.re ^ 2 - z.im ^ 2 = -(M / A - c.1 ^ 2 + c.2 ^ 2) := by
    have := congrArg Complex.re hz
    simp only [sq, Complex.mul_re] at this ⊢
    linarith
  have hz2 : 2 * z.re * z.im = -(2 * N / A - 2 * c.1 * c.2) := by
    have := congrArg Complex.im hz
    simp only [sq, Complex.mul_im] at this ⊢
    linarith
  refine ⟨(z.re, z.im), fun p => ?_⟩
  rw [many_iff hC, ha, hb]
  have e1 : M - 2 * p.1 * (A * c.1) + 2 * p.2 * (A * c.2) + (p.1 ^ 2 - p.2 ^ 2) * A
      = A * (((p.1 - c.1) ^ 2 - (p.2 - c.2) ^ 2) - (z.re ^ 2 - z.im ^ 2)) := by
    rw [hz1]; field_simp; ring
  have e2 : 2 * N - 2 * p.2 * (A * c.1) - 2 * p.1 * (A * c.2) + (2 * p.1 * p.2) * A
      = A * (2 * (p.1 - c.1) * (p.2 - c.2) - 2 * z.re * z.im) := by
    rw [hz2]; field_simp; ring
  rw [e1, e2, mul_eq_zero, mul_eq_zero, or_iff_right hA.ne', or_iff_right hA.ne']
  have e3 : (((p.1 - c.1) ^ 2 - (p.2 - c.2) ^ 2) - (z.re ^ 2 - z.im ^ 2) = 0 ∧
      2 * (p.1 - c.1) * (p.2 - c.2) - 2 * z.re * z.im = 0) ↔
      (⟨p.1 - c.1, p.2 - c.2⟩ : ℂ) ^ 2 = z ^ 2 := by
    rw [Complex.ext_iff]
    simp only [sq, Complex.mul_re, Complex.mul_im]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e3, sq_eq_sq_iff_eq_or_eq_neg]
  simp only [Complex.ext_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Complex.neg_re, Complex.neg_im]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · left; constructor <;> linarith
  · right; constructor <;> linarith
  · left; constructor <;> linarith
  · right; constructor <;> linarith

def rect (s : ℝ) : Set (ℝ × ℝ) := Set.Icc (-s) s ×ˢ Set.Icc (-1) 1

lemma rect_compact (s : ℝ) : IsCompact (rect s) := isCompact_Icc.prod isCompact_Icc

lemma rect_body {s : ℝ} (hs : 0 < s) : IsBody (rect s) := by
  refine ⟨(convex_Icc _ _).prod (convex_Icc _ _), rect_compact s, (0, 0), ?_⟩
  rw [rect, interior_prod_eq, interior_Icc, interior_Icc]
  constructor <;> constructor <;> simp [hs]

lemma rect_symm {s : ℝ} : ∀ x ∈ rect s, -x ∈ rect s := by
  rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, h3, h4⟩
  simp only at h1 h2 h3 h4
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Prod.neg_mk] <;> linarith

lemma Iint {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) : ∫ x in Set.Icc (-s) s, f x = ∫ x in (-s)..s, f x := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]

lemma rint {s : ℝ} (hs : 0 < s) (f g : ℝ → ℝ) : ∫ x in rect s, f x.1 * g x.2 =
    (∫ x in (-s)..s, f x) * ∫ x in (-1)..1, g x := by
  rw [← Iint hs, ← Iint one_pos, rect, Measure.volume_eq_prod, setIntegral_prod_mul]

lemma rect_many {s : ℝ} (hs : 0 < s) (p : ℝ × ℝ) :
    ManyPairs (rect s) p ↔ p.1 * p.2 = 0 ∧ (s ^ 2 - 1) / 3 + p.1 ^ 2 - p.2 ^ 2 = 0 := by
  have hC := rect_compact s
  have hA : ∫ _ in rect s, (1 : ℝ) = 4 * s := by
    have := rint hs (fun _ => 1) (fun _ => 1)
    simp only [mul_one] at this
    rw [this]; simp; ring
  have h1 : ∫ x in rect s, x.1 = 0 := by
    have := rint hs (fun x => x) (fun _ => 1)
    simp only [mul_one] at this
    rw [this]; simp
  have h2 : ∫ x in rect s, x.2 = 0 := by
    have := rint hs (fun _ => 1) (fun x => x)
    simp only [one_mul] at this
    rw [this]; simp
  have h3 : ∫ x in rect s, x.1 * x.2 = 0 := by
    have := rint hs (fun x => x) (fun x => x)
    rw [this]; simp
  have h4 : ∫ x in rect s, (x.1 ^ 2 - x.2 ^ 2) = 4 * s * ((s ^ 2 - 1) / 3) := by
    have t1 := rint hs (fun x => x ^ 2) (fun _ => 1)
    have t2 := rint hs (fun _ => 1) (fun x => x ^ 2)
    simp only [one_mul, mul_one] at t1 t2
    rw [integral_sub (intOn hC (by fun_prop)) (intOn hC (by fun_prop)), t1, t2]
    simp [integral_pow]; ring
  rw [many_iff hC, aa_eq hC, bb_eq hC, hA, h1, h2, h3, h4]
  have hs' : (4 * s) ≠ 0 := by positivity
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨mul_left_cancel₀ hs' (by linear_combination hb / 2),
      mul_left_cancel₀ hs' (by linear_combination ha)⟩
  · rintro ⟨hb, ha⟩
    exact ⟨by linear_combination 4 * s * ha, by linear_combination 8 * s * hb⟩

lemma part2 : ∃ C : Set (ℝ × ℝ), IsBody C ∧ (∀ x ∈ C, -x ∈ C) ∧ ¬ ManyPairs C 0 ∧
    {p ∈ C | ManyPairs C p}.ncard = 2 := by
  refine ⟨rect (3 / 2), rect_body (by norm_num), rect_symm, ?_, ?_⟩
  · rw [rect_many (by norm_num)]; norm_num
  · have hr : √(5 / 12) ^ 2 = 5 / 12 := sq_sqrt (by norm_num)
    have hr0 : 0 < √(5 / 12) := sqrt_pos.2 (by norm_num)
    generalize √(5 / 12) = r at *
    rw [Set.ncard_eq_two]
    refine ⟨(0, r), (0, -r), ?_, ?_⟩
    · intro h
      have := congrArg Prod.snd h
      simp only at this
      linarith
    · ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, rect_many (show (0 : ℝ) < 3 / 2 by norm_num),
        Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨-, h1, h2⟩
        have hx : x = 0 := by
          rcases mul_eq_zero.1 h1 with h | h
          · exact h
          · subst h; nlinarith [sq_nonneg x]
        subst hx
        have : y ^ 2 = r ^ 2 := by rw [hr]; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨rfl, h⟩
      · have : r ≤ 1 := by nlinarith
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        exact ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩,
          by ring, by linarith⟩

lemma part3 : ∃ C : Set (ℝ × ℝ), IsBody C ∧ (∀ x ∈ C, -x ∈ C) ∧ ∀ p ∈ C, ¬ ManyPairs C p := by
  refine ⟨rect 3, rect_body (by norm_num), rect_symm, ?_⟩
  rintro ⟨x, y⟩ ⟨-, h3, h4⟩ h
  rw [rect_many (by norm_num)] at h
  simp only at h h3 h4
  nlinarith [sq_nonneg x]

abbrev V := EuclideanSpace ℝ (Fin 3)
open scoped InnerProductSpace

noncomputable def Q (C : Set V) (P e : V) : ℝ := ∫ x in C, ⟪x - P, e⟫_ℝ ^ 2

lemma infDist_sq (x P e : V) (he : ‖e‖ = 1) :
    (Metric.infDist x {y | ∃ t : ℝ, y = P + t • e}) ^ 2 = ‖x - P‖ ^ 2 - ⟪x - P, e⟫_ℝ ^ 2 := by
  have hd : ∀ t : ℝ, dist x (P + t • e) ^ 2 =
      ‖x - P‖ ^ 2 - ⟪x - P, e⟫_ℝ ^ 2 + (t - ⟪x - P, e⟫_ℝ) ^ 2 := by
    intro t
    rw [dist_eq_norm, ← sub_sub, norm_sub_sq_real, norm_smul, he, inner_smul_right, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have h0 := hd ⟪x - P, e⟫_ℝ
  rw [sub_self, zero_pow two_ne_zero, add_zero] at h0
  rw [← h0]
  congr 1
  apply le_antisymm
  · exact Metric.infDist_le_dist_of_mem (show _ ∈ {y | ∃ t : ℝ, y = P + t • e} from ⟨⟪x - P, e⟫_ℝ, rfl⟩)
  · rw [Metric.le_infDist (show {y | ∃ t : ℝ, y = P + t • e}.Nonempty from ⟨P + (0 : ℝ) • e, 0, rfl⟩)]
    rintro y ⟨t, rfl⟩
    apply le_of_sq_le_sq _ dist_nonneg
    rw [h0, hd t]
    nlinarith [sq_nonneg (t - ⟪x - P, e⟫_ℝ)]

lemma lineInertia_eq {C : Set V} (hC : IsCompact C) (P e : V) (he : ‖e‖ = 1) :
    lineInertia C P e = (∫ x in C, ‖x - P‖ ^ 2) - Q C P e := by
  unfold lineInertia Q
  rw [← integral_sub (intOn hC (by fun_prop)) (intOn hC (by fun_prop))]
  congr 1
  ext x
  exact infDist_sq x P e he

lemma Q_sum {C : Set V} (hC : IsCompact C) (P : V) (b : OrthonormalBasis (Fin 3) ℝ V) :
    Q C P (b 0) + Q C P (b 1) + Q C P (b 2) = ∫ x in C, ‖x - P‖ ^ 2 := by
  unfold Q
  rw [← integral_add (intOn hC (by fun_prop)) (intOn hC (by fun_prop)),
    ← integral_add (intOn hC (by fun_prop)) (intOn hC (by fun_prop))]
  congr 1
  ext x
  rw [← b.sum_sq_norm_inner_left (x - P), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

lemma rot {C : Set V} (hC : IsCompact C) (P u v : V) (t : ℝ) (h1 : Q C P u ≤ t) (h2 : t ≤ Q C P v) :
    ∃ θ : ℝ, Q C P (cos θ • u + sin θ • v) = t := by
  have hQ : ∀ θ : ℝ, Q C P (cos θ • u + sin θ • v) = cos θ ^ 2 * Q C P u + sin θ ^ 2 * Q C P v
      + 2 * cos θ * sin θ * ∫ x in C, ⟪x - P, u⟫_ℝ * ⟪x - P, v⟫_ℝ := by
    intro θ
    unfold Q
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (intOn hC (by fun_prop)) (intOn hC (by fun_prop)),
      ← integral_add (intOn hC (by fun_prop)) (intOn hC (by fun_prop))]
    congr 1
    ext x
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    ring
  have hc : Continuous fun θ : ℝ => Q C P (cos θ • u + sin θ • v) := by
    simp only [hQ]; fun_prop
  have := intermediate_value_Icc (show (0 : ℝ) ≤ π / 2 by positivity) hc.continuousOn
  obtain ⟨θ, -, h⟩ := this (show t ∈ _ by simpa using ⟨h1, h2⟩)
  exact ⟨θ, h⟩

lemma rot' {C : Set V} (hC : IsCompact C) (P u v : V) (t : ℝ)
    (h : (Q C P u ≤ t ∧ t ≤ Q C P v) ∨ (Q C P v ≤ t ∧ t ≤ Q C P u)) :
    ∃ θ : ℝ, Q C P (cos θ • u + sin θ • v) = t := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact rot hC P u v t h1 h2
  · obtain ⟨θ, h⟩ := rot hC P v u t h1 h2
    refine ⟨π / 2 - θ, ?_⟩
    rw [cos_pi_div_two_sub, sin_pi_div_two_sub, add_comm, h]

lemma unit {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (θ : ℝ) :
    ‖cos θ • u + sin θ • v‖ = 1 := by
  have : ‖cos θ • u + sin θ • v‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, huv, hu, hv]
    simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

lemma part4 (C : Set V) (h : IsBody C) (P : V) :
    ∃ e : OrthonormalBasis (Fin 3) ℝ V, ∀ i j, lineInertia C P (e i) = lineInertia C P (e j) := by
  obtain ⟨-, hC, -⟩ := h
  obtain ⟨t, ht⟩ : ∃ t, ∫ x in C, ‖x - P‖ ^ 2 = 3 * t := ⟨(∫ x in C, ‖x - P‖ ^ 2) / 3, by ring⟩
  have hS : ∀ b : OrthonormalBasis (Fin 3) ℝ V, Q C P (b 0) + Q C P (b 1) + Q C P (b 2) = 3 * t :=
    fun b => (Q_sum hC P b).trans ht
  have hcard : Module.finrank ℝ V = Fintype.card (Fin 3) := by simp
  obtain ⟨g, hg, hgQ⟩ : ∃ g : V, ‖g‖ = 1 ∧ Q C P g = t := by
    let b : OrthonormalBasis (Fin 3) ℝ V := EuclideanSpace.basisFun (Fin 3) ℝ
    have hb := hS b
    have hn : ∀ i, ‖b i‖ = 1 := b.orthonormal.1
    have ho : ∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0 := fun i j hij => b.orthonormal.2 hij
    have go : ∀ i j, i ≠ j → ((Q C P (b i) ≤ t ∧ t ≤ Q C P (b j)) ∨
        (Q C P (b j) ≤ t ∧ t ≤ Q C P (b i))) → ∃ g : V, ‖g‖ = 1 ∧ Q C P g = t := by
      intro i j hij h
      obtain ⟨θ, hθ⟩ := rot' hC P _ _ t h
      exact ⟨_, unit (hn i) (hn j) (ho i j hij) θ, hθ⟩
    by_cases h01 : (Q C P (b 0) ≤ t ∧ t ≤ Q C P (b 1)) ∨ (Q C P (b 1) ≤ t ∧ t ≤ Q C P (b 0))
    · exact go 0 1 (by decide) h01
    · apply go 0 2 (by decide)
      by_contra h02
      push Not at h01 h02
      rcases le_total (Q C P (b 0)) t with h0 | h0
      · linarith [h01.1 h0, h02.1 h0]
      · by_cases h1 : Q C P (b 1) ≤ t
        · linarith [h01.2 h1]
        · by_cases h2 : Q C P (b 2) ≤ t
          · linarith [h02.2 h2]
          · linarith
  obtain ⟨f, hf⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) hcard
    (v := fun _ : Fin 3 => g) (s := {0}) (by
      constructor
      · intro i; exact hg
      · intro i j hij; exact absurd (Subsingleton.elim i j) hij)
  have hf0 : f 0 = g := hf 0 rfl
  have hfn : ∀ i, ‖f i‖ = 1 := f.orthonormal.1
  have hfo : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0 := fun i j hij => f.orthonormal.2 hij
  have hfs := hS f
  rw [hf0, hgQ] at hfs
  obtain ⟨θ, hθ⟩ := rot' hC P (f 1) (f 2) t (by
    rcases le_total (Q C P (f 1)) t with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith)
  have hu := unit (hfn 1) (hfn 2) (hfo 1 2 (by decide)) θ
  have hgo : ⟪g, cos θ • f 1 + sin θ • f 2⟫_ℝ = 0 := by
    rw [← hf0, inner_add_right, inner_smul_right, inner_smul_right, hfo 0 1 (by decide),
      hfo 0 2 (by decide)]
    ring
  generalize cos θ • f 1 + sin θ • f 2 = k at *
  obtain ⟨e, he⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) hcard
    (v := fun i : Fin 3 => if i = 0 then g else k) (s := {0, 1}) (by
      constructor
      · rintro ⟨i, rfl | rfl⟩ <;> simp [hg, hu]
      · rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩ hij
        · exact absurd rfl hij
        · simpa using hgo
        · simpa [real_inner_comm] using hgo
        · exact absurd rfl hij)
  have he0 : e 0 = g := by simpa using he 0 (by simp)
  have he1 : e 1 = k := by simpa using he 1 (by simp)
  have hes := hS e
  have q0 : Q C P (e 0) = t := by rw [he0, hgQ]
  have q1 : Q C P (e 1) = t := by rw [he1, hθ]
  have q2 : Q C P (e 2) = t := by linarith
  have hall : ∀ i, Q C P (e i) = t := by
    intro i; fin_cases i
    · exact q0
    · exact q1
    · exact q2
  refine ⟨e, fun i j => ?_⟩
  rw [lineInertia_eq hC P _ (e.orthonormal.1 i), lineInertia_eq hC P _ (e.orthonormal.1 j),
    hall i, hall j]

end OMA.P_mo_435361_c2

theorem OMA.solution : type_of% @OMA.S_mo_435361_c2.main :=
  ⟨OMA.P_mo_435361_c2.part1, OMA.P_mo_435361_c2.part2, OMA.P_mo_435361_c2.part3,
    fun C h P _ => OMA.P_mo_435361_c2.part4 C h P⟩
