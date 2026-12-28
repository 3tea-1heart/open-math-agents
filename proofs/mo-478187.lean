import OMAStatements.S_mo_478187
import Mathlib

-- Source: https://mathoverflow.net/questions/478187
-- Statement: @drdedge, PR #396597

open Matrix hiding J
open OMA.S_mo_478187 MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Nonvanishing
variable {n m : ℕ}

def frame (g : Onm n m) : Fin (n + m) → Fin m → ℝ :=
  fun i j => (g⁻¹.1 * v₀ n m) i j

theorem cont_frame : Continuous (frame (n := n) (m := m)) := by
  exact continuous_pi fun i => continuous_pi fun j =>
    (show Continuous (fun a : Matrix (Fin (n + m)) (Fin m) ℝ => a i j) from
      (continuous_apply j).comp (continuous_apply i)).comp
      ((continuous_subtype_val.comp continuous_inv).matrix_mul continuous_const)

theorem J_sq (n m : ℕ) : J n m * J n m = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [J, diagonal_mul_diagonal, diagonal_apply_eq, Matrix.one_apply_eq]
    split_ifs <;> norm_num
  · simp [J, h]

theorem sig (x : Onm n m) : x.1 * J n m * x.1ᵀ = J n m := by
  have h : (J n m * x.1ᵀ * J n m) * x.1 = 1 := by
    rw [Matrix.mul_assoc (J n m), Matrix.mul_assoc]
    have h' : x.1ᵀ * J n m * x.1 = J n m := x.2
    rw [h', J_sq]
  have h' := mul_eq_one_comm.mp h
  calc
    _ = x.1 * (J n m * x.1ᵀ * J n m) * J n m := by
      simp only [Matrix.mul_assoc, J_sq, Matrix.mul_one]
    _ = _ := by rw [h', Matrix.one_mul]

def rowGram (n m : ℕ) (a : Fin (n+m) → Fin m → ℝ) : Matrix (Fin (n+m)) (Fin (n+m)) ℝ :=
  J n m + (2 : ℝ) • (Matrix.of a * (Matrix.of a)ᵀ)

theorem base_gram (n m : ℕ) : rowGram n m (v₀ n m) = 1 := by
  ext i j
  simp only [rowGram, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, J, diagonal_apply, Matrix.one_apply]
  change _ + 2 * (∑ l : Fin m, (if i.val = n + l.val then (1:ℝ) else 0) *
    (if j.val = n + l.val then (1:ℝ) else 0)) = (if i = j then 1 else 0)
  by_cases hi : i.val < n
  · have h : ∀ l : Fin m, i.val ≠ n + l.val := by intro l; omega
    by_cases he : i = j
    · subst j; simp [h, hi]
    · simp [he, h]
  · let k : Fin m := ⟨i.val - n, by omega⟩
    have h : ∀ l : Fin m, i.val = n + l.val ↔ k = l := by
      intro l
      rw [Fin.ext_iff]
      dsimp [k]
      omega
    have hj : j.val = n + k.val ↔ i = j := by
      rw [Fin.ext_iff]
      dsimp [k]
      omega
    rw [Finset.sum_eq_single k]
    · by_cases he : i = j
      · subst j
        simp [(h k).mpr rfl]
        norm_num
      · simp [he, mt hj.mp he]
    · intro b _ hb
      simp [(h b).not.mpr (Ne.symm hb)]
    · simp

theorem frame_gram (g : Onm n m) : rowGram n m (frame g) = g⁻¹.1 * g⁻¹.1ᵀ := by
  have p : Matrix.of (frame g) = g⁻¹.1 * v₀ n m := rfl
  have b : J n m + (2 : ℝ) • (v₀ n m * (v₀ n m)ᵀ) = 1 := base_gram n m
  calc
    _ = g⁻¹.1 * (J n m + (2 : ℝ) • (v₀ n m * (v₀ n m)ᵀ)) * g⁻¹.1ᵀ := by
      unfold rowGram
      rw [p, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, sig, Matrix.mul_smul,
        Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [b, Matrix.mul_one]

theorem frame_fiber (g : Onm n m) (h : frame g = v₀ n m) : g ∈ KSubgroup n m := by
  have hx := frame_gram g
  rw [h, base_gram] at hx
  have hi : g⁻¹ ∈ KSubgroup n m := mul_eq_one_comm.mp hx.symm
  exact inv_mem_iff.mp hi

theorem frame_near (n m : ℕ) :
    ∃ B : Set (Onm n m), IsCompact B ∧
    ∀ᶠ a in 𝓝 (show Fin (n+m) → Fin m → ℝ from v₀ n m),
      ∀ g : Onm n m, frame g = a → g ∈ B := by
  let box : Set (Matrix (Fin (n+m)) (Fin (n+m)) ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-2 : ℝ) 2
  have hb : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hcl : IsClosed (Onm n m : Set (Matrix (Fin (n+m)) (Fin (n+m)) ℝ)) :=
    isClosed_eq ((continuous_id.matrix_transpose.mul continuous_const).mul continuous_id)
      continuous_const
  have hc : IsCompact (Subtype.val ⁻¹' box : Set (Onm n m)) :=
    hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hb
  refine ⟨_, hc.image (show Continuous (fun g : Onm n m => g⁻¹) from continuous_inv), ?_⟩
  have hA : Continuous (rowGram n m) := by
    have hf : Continuous (fun a : Fin (n+m) → Fin m → ℝ => Matrix.of a) :=
      continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
    exact continuous_const.add ((continuous_const (y := (2 : ℝ))).smul (hf.matrix_mul hf.matrix_transpose))
  have hsmall : ∀ᶠ a in 𝓝 (show Fin (n+m) → Fin m → ℝ from v₀ n m),
      ∀ i, rowGram n m a i i < 2 := by
    refine eventually_all.mpr fun i => (hA.matrix_elem i i).continuousAt.eventually
      (gt_mem_nhds ?_)
    change rowGram n m (v₀ n m) i i < 2
    rw [base_gram, Matrix.one_apply_eq]
    norm_num
  filter_upwards [hsmall] with a ha g hg
  refine ⟨g⁻¹, ?_, inv_inv g⟩
  intro i _ j _
  have hd := ha i
  rw [← hg, frame_gram, Matrix.mul_apply] at hd
  have he : (g⁻¹.1 i j)^2 ≤ ∑ k, (g⁻¹.1 i k)^2 :=
    Finset.single_le_sum (f := fun k => (g⁻¹.1 i k)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  simp only [Matrix.transpose_apply, ← sq] at hd
  change g⁻¹.1 i j ∈ Set.Icc (-2 : ℝ) 2
  constructor <;> nlinarith


theorem lift_near (U : Set (Onm n m)) (ho : IsOpen U)
    (hk : (KSubgroup n m : Set (Onm n m)) ⊆ U) :
    ∃ (B : Set (Onm n m)) (V : Set (Fin (n+m) → Fin m → ℝ)),
      IsCompact B ∧ V ∈ 𝓝 (show Fin (n+m) → Fin m → ℝ from v₀ n m) ∧
      ∀ g : Onm n m, frame g ∈ V → g ∈ B ∧ g ∈ U := by
  obtain ⟨B, hB, hnear⟩ := frame_near n m
  have hcl := ((hB.inter_right ho.isClosed_compl).image cont_frame).isClosed
  have hnot : (v₀ n m : Fin (n+m) → Fin m → ℝ) ∉ frame '' (B ∩ Uᶜ) := by
    rintro ⟨x, hx, he⟩
    exact hx.2 (hk (frame_fiber x he))
  refine ⟨B, _, hB, inter_mem hnear (hcl.isOpen_compl.mem_nhds hnot), ?_⟩
  intro g hg
  have hb := hg.1 g rfl
  refine ⟨hb, by_contra fun h => hg.2 ⟨g, ⟨hb, h⟩, rfl⟩⟩

theorem iso_dot (hnm : m < n) (i j : Fin m) :
    uVec n m i ⬝ᵥ uVec n m j = if i = j then 1 else 0 := by
  let r : Fin (n+m) := ⟨i.val, by omega⟩
  let s : Fin (n+m) := ⟨n+i.val, by omega⟩
  have hrs : r ≠ s := by
    intro h
    have := congrArg Fin.val h
    dsimp [r,s] at this
    omega
  rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ ({r,s} : Finset (Fin (n+m))))]
  · rw [Finset.sum_pair hrs]
    have h1 : ∀ a : Fin m, uVec n m a r = if i = a then (Real.sqrt 2)⁻¹ else 0 := by
      intro a
      simp [uVec, r, show i.val ≠ n + a.val by omega, Fin.ext_iff]
    have h2 : ∀ a : Fin m, uVec n m a s = if i = a then (Real.sqrt 2)⁻¹ else 0 := by
      intro a
      simp [uVec, s, show n + i.val ≠ a.val by omega, Fin.ext_iff]
    rw [h1, h1, h2, h2]
    simp only [if_true]
    by_cases e : i = j
    swap
    · simp [e]
    simp only [if_pos e]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · intro a _ ha
    have h : uVec n m i a = 0 := by
      unfold uVec
      apply if_neg
      rintro (h|h)
      · exact ha (by rw [show a = r by exact Fin.ext h]; simp)
      · exact ha (by rw [show a = s by exact Fin.ext h]; simp)
    rw [h, zero_mul]

theorem gram_K (hnm : m < n) (g : Onm n m) (hg : g ∈ KSubgroup n m) (k : ℕ) (hk : k ≤ m) :
    gramMatrix n m g k hk = 1 := by
  have ha : g.1ᵀ * g.1 = 1 := hg
  ext a b
  let i : Fin m := ⟨a.val, by omega⟩
  let j : Fin m := ⟨b.val, by omega⟩
  change (g.1 *ᵥ uVec n m i) ⬝ᵥ (g.1 *ᵥ uVec n m j) = _
  rw [← dotProduct_transpose_mulVec, mulVec_mulVec, ha, one_mulVec, iso_dot hnm, Matrix.one_apply]
  simp only [Fin.ext_iff, i, j, eq_comm]


theorem gram_cont (k : ℕ) (hk : k ≤ m) :
    Continuous (fun g : Onm n m => (gramMatrix n m g k hk).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous (fun g : Onm n m => ∑ l : Fin (n+m),
    (g.1 *ᵥ uVec n m ⟨i.val, by omega⟩) l *
    (g.1 *ᵥ uVec n m ⟨j.val, by omega⟩) l)
  exact continuous_finsetSum _ fun l _ =>
    ((continuous_apply l).comp (continuous_subtype_val.matrix_mulVec continuous_const)).mul
      ((continuous_apply l).comp (continuous_subtype_val.matrix_mulVec continuous_const))

def clipped (g : Onm n m) (k : ℕ) (hk : k ≤ m) : ℝ :=
  (1 / 2 : ℝ) * Real.log (max (1 / 2) (gramMatrix n m g k hk).det)

theorem clipped_cont (k : ℕ) (hk : k ≤ m) :
    Continuous (fun g : Onm n m => clipped g k hk) := by
  refine continuous_const.mul ((continuous_const.max (gram_cont k hk)).log ?_)
  exact fun _ => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) (le_max_left _ _))

def ht (g : Onm n m) (i : Fin m) : ℝ :=
  clipped g (i.val + 1) i.isLt - clipped g i.val (le_of_lt i.isLt)

theorem ht_cont (i : Fin m) : Continuous (fun g : Onm n m => ht g i) :=
  (clipped_cont _ _).sub (clipped_cont _ _)

theorem ht_zero (hnm : m < n) (x : Onm n m) (hx : x ∈ KSubgroup n m) (i : Fin m) :
    ht x i = 0 := by
  simp only [ht, clipped, gram_K hnm x hx, det_one, sub_self]


def kernel (p : Onm n m × (Fin m → ℂ)) (k : KSubgroup n m) : ℂ :=
  Complex.exp (∑ i : Fin m, (Complex.I * p.2 i - (rho n m i : ℂ)) *
      (ht (p.1 * k.1) i : ℂ))

def phi (p : Onm n m × (Fin m → ℂ)) : ℂ :=
  ∫ k, kernel p k ∂(haarK n m)

theorem cont_kernel (n m : ℕ) :
    Continuous (Function.uncurry (kernel (n := n) (m := m))) := by
  unfold Function.uncurry kernel
  apply Continuous.cexp
  refine continuous_finsetSum _ fun i _ => ?_
  refine (continuous_const.mul ((continuous_apply i).comp continuous_fst.snd) |>.sub
    continuous_const).mul ?_
  exact Complex.continuous_ofReal.comp
    ((ht_cont i).comp (continuous_fst.fst.mul (continuous_subtype_val.comp continuous_snd)))

theorem cont_phi (n m : ℕ) : Continuous (phi (n := n) (m := m)) := by
  let _ : IsProbabilityMeasure (haarK n m) := ⟨Measure.haarMeasure_self⟩
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support (μ := haarK n m)
    (f := kernel) isCompact_univ (cont_kernel n m).continuousOn (by simp)

theorem phi_K (hnm : m < n) (x : Onm n m) (hx : x ∈ KSubgroup n m) (lam : Fin m → ℂ) :
    phi (x, lam) = 1 := by
  have h : kernel (x, lam) = fun _ => 1 := by
    funext k
    simp [kernel, ht_zero hnm _ ((KSubgroup n m).mul_mem hx k.2)]
  have hn : haarK n m univ = 1 := Measure.haarMeasure_self
  rw [phi, h, integral_const, Measure.real, hn, ENNReal.toReal_one, one_smul]


theorem sph_near (hnm : m < n) (C : Set (Fin m → ℂ)) (hc : IsCompact C) :
    ∃ U : Set (Onm n m), IsOpen U ∧ (KSubgroup n m : Set (Onm n m)) ⊆ U ∧
      ∀ g ∈ U, ∀ lam ∈ C,
        0 < (phi (g, -lam)).re ∧ sphericalFn n m (-lam) g = phi (g, -lam) := by
  have hk : IsCompact (KSubgroup n m : Set (Onm n m)) :=
    isCompact_iff_compactSpace.mpr (instCompactSpaceKSubgroup n m)
  let P : Set (Onm n m × (Fin m → ℂ)) := {p | 0 < (phi (p.1, -p.2)).re}
  have hp : IsOpen P := isOpen_lt continuous_const
    (Complex.continuous_re.comp ((cont_phi n m).comp (continuous_fst.prodMk continuous_snd.neg)))
  have hkp : (KSubgroup n m : Set (Onm n m)) ×ˢ C ⊆ P := by
    rintro ⟨x, lam⟩ hx
    change (0:ℝ) < (phi (x, -lam)).re
    rw [phi_K hnm x hx.1, Complex.one_re]
    exact zero_lt_one
  obtain ⟨U, W, huo, _, hu, hw, hpos⟩ := generalized_tube_lemma hk hc hp hkp
  let Q : Set (Onm n m × KSubgroup n m) :=
    ⋂ j : Fin (m+1), {p | (1/2 : ℝ) < (gramMatrix n m (p.1 * p.2.1)
        j.val (Nat.le_of_lt_succ j.isLt)).det}
  have hq : IsOpen Q := by
    refine isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ?_
    exact (gram_cont _ _).comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  have hkq : (KSubgroup n m : Set (Onm n m)) ×ˢ (univ : Set (KSubgroup n m)) ⊆ Q := by
    rintro ⟨x, k⟩ hx
    apply mem_iInter.mpr
    intro j
    change (1/2 : ℝ) < (gramMatrix n m (x * k.1) j.val _).det
    rw [gram_K hnm _ ((KSubgroup n m).mul_mem hx.1 k.2), det_one]
    norm_num
  obtain ⟨V, T, hvo, _, hv, ht', hgram⟩ :=
    generalized_tube_lemma hk isCompact_univ hq hkq
  refine ⟨U ∩ V, huo.inter hvo, subset_inter hu hv, ?_⟩
  intro g hg lam hl
  refine ⟨hpos (a := (g,lam)) ⟨hg.1, hw hl⟩, ?_⟩
  unfold sphericalFn phi
  apply integral_congr_ae
  filter_upwards with k
  have h : (g,k) ∈ Q := hgram ⟨hg.2, ht' (mem_univ k)⟩
  have he : ∀ (a : ℕ) (ha : a ≤ m), clipped (g*k.1) a ha = cumH n m (g*k.1) a ha := by
    intro a ha
    have hx : (1/2 : ℝ) < (gramMatrix n m (g*k.1) a ha).det :=
      mem_iInter.mp h ⟨a,Nat.lt_succ_of_le ha⟩
    rw [clipped, cumH, max_eq_right hx.le]
  simp only [kernel, ht, he, iwasawaH]


theorem result (hnm : m < n) (μG : Measure (Onm n m)) [μG.IsHaarMeasure]
    (C : Set (Fin m → ℂ)) (hc : IsCompact C) :
    ∃ s : (Fin (n + m) → Fin m → ℝ) → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) s ∧ HasCompactSupport s ∧
      ∀ lam ∈ C,
        (∫ g : Onm n m, s (fun i j => (g⁻¹.1 * v₀ n m) i j) *
          sphericalFn n m (-lam) g ∂μG) ≠ 0 := by
  obtain ⟨U, ho, hk, hu⟩ := sph_near hnm C hc
  obtain ⟨B, V, hb, hv, hv'⟩ := lift_near U ho hk
  obtain ⟨f, hf, hfc, hfd, hfr, hf1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hv
  refine ⟨fun a => (f a : ℂ), ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp hfd
  · apply HasCompactSupport.of_support_subset_isCompact hfc
    intro a ha
    apply subset_tsupport f
    intro h
    apply ha
    simp [h]
  intro lam hl
  let b : Onm n m → ℂ := fun g => (f (frame g) : ℂ) * phi (g, -lam)
  have hbc : Continuous b := by
    exact (Complex.continuous_ofReal.comp (hfd.continuous.comp cont_frame)).mul
      ((cont_phi n m).comp (continuous_id.prodMk continuous_const))
  have hbs : ∀ g : Onm n m, f (frame g) ≠ 0 → g ∈ B ∧ g ∈ U :=
    fun g h => hv' g (hf (subset_tsupport _ h))
  have hbk : HasCompactSupport b := by
    refine HasCompactSupport.of_support_subset_isCompact hb ?_
    intro g hg
    refine (hbs g ?_).1
    intro h
    apply hg
    simp [b, h]
  have hr : Continuous fun g => (b g).re := Complex.continuous_re.comp hbc
  have hrk : HasCompactSupport fun g => (b g).re := by
    refine HasCompactSupport.of_support_subset_isCompact hb ?_
    intro g hg
    refine (hbs g ?_).1
    intro h
    apply hg
    simp [b, h]
  have hp : 0 ≤ (fun g => (b g).re) := by
    intro g
    change 0 ≤ (b g).re
    by_cases h : f (frame g) = 0
    · simp [b, h]
    simp only [b, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hfr (mem_range_self (frame g))).1 (hu g (hbs g h).2 lam hl).1.le
  have h1 : frame (1 : Onm n m) = v₀ n m := by
    unfold frame
    rw [inv_one]
    exact Matrix.one_mul (v₀ n m)
  have hne : (b 1).re ≠ 0 := by
    simp [b, h1, hf1, phi_K hnm _ (one_mem (KSubgroup n m))]
  have hpos : 0 < ∫ g, (b g).re ∂μG :=
    hr.integral_pos_of_hasCompactSupport_nonneg_nonzero hrk hp hne
  have he : (∫ g, (b g).re ∂μG) = (∫ g, b g ∂μG).re :=
    integral_re (hbc.integrable_of_hasCompactSupport hbk)
  rw [he] at hpos
  have heq : (fun g : Onm n m => (f (frame g) : ℂ) * sphericalFn n m (-lam) g) = b := by
    funext g
    by_cases h : f (frame g) = 0
    · simp [h, b]
    exact congrArg (fun z => (f (frame g) : ℂ) * z) (hu g (hbs g h).2 lam hl).2
  change (∫ g, (f (frame g) : ℂ) * sphericalFn n m (-lam) g ∂μG) ≠ 0
  rw [heq]
  intro hz
  simp [hz] at hpos

end Nonvanishing

end


theorem OMA.solution : type_of% @OMA.S_mo_478187.main := by
  intro n m hnm _hm μG _ C hC
  exact Nonvanishing.result hnm μG C hC
