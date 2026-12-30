import OMAStatements.S_mo_406533_c2
import Mathlib

namespace OMA.P_mo_406533_c2
open Matrix Filter Topology

lemma exists_least {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : Matrix ι ι ℝ)
    (hM : M.IsHermitian) : ∃ μ : ℝ, IsLeast (spectrum ℝ M) μ ∧
      (∀ v : ι → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ M *ᵥ v) ∧
      ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ M *ᵥ v = μ := by
  obtain ⟨i, hi⟩ := Finite.exists_min hM.eigenvalues
  have hL : IsLeast (spectrum ℝ M) (hM.eigenvalues i) := by
    rw [hM.spectrum_real_eq_range_eigenvalues]
    exact ⟨⟨i, rfl⟩, by rintro _ ⟨j, rfl⟩; exact hi j⟩
  refine ⟨hM.eigenvalues i, hL, ?_, ?_⟩
  · intro v
    have hH : (M - hM.eigenvalues i • (1 : Matrix ι ι ℝ)).IsHermitian := by
      refine hM.sub ?_
      simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
    have hP : (M - hM.eigenvalues i • (1 : Matrix ι ι ℝ)).PosSemidef := by
      rw [hH.posSemidef_iff_eigenvalues_nonneg]
      intro j
      have h1 := hH.eigenvalues_mem_spectrum_real j
      have h2 : hH.eigenvalues j + hM.eigenvalues i ∈ spectrum ℝ M := by
        rw [spectrum.mem_iff] at h1 ⊢
        convert h1 using 2
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, add_smul]
        abel
      have := hL.2 h2
      simp only [Pi.zero_apply]; linarith
    have := hP.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
    linarith
  · refine ⟨(hM.eigenvectorBasis i).ofLp, ?_, ?_⟩
    · have := hM.eigenvectorBasis.orthonormal.1 i
      have h2 : ‖hM.eigenvectorBasis i‖ ^ 2 = 1 := by rw [this]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h2
      simp only [dotProduct]
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    · have h := hM.mulVec_eigenvectorBasis i
      have hn := hM.eigenvectorBasis.orthonormal.1 i
      have h2 : ‖hM.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hn]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h2
      rw [h, dotProduct_smul, smul_eq_mul]
      have : (hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis i).ofLp = 1 := by
        simp only [dotProduct]
        rw [← h2]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      rw [this, mul_one]

lemma sum_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (f : ι → ℝ) (h : f a = 0) :
    ∑ i, f i = ∑ i : {v : ι // v ≠ a}, f i := by
  rw [← Finset.sum_erase (Finset.univ) h]
  exact Finset.sum_subtype _ (by simp) f

/-- the removed-row matrix -/
lemma exists_least_red {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hM : M.IsHermitian) (a : ι) [Nonempty {v : ι // v ≠ a}] : ∃ μ : ℝ,
      IsLeast (spectrum ℝ (M.submatrix (Subtype.val : {v : ι // v ≠ a} → ι) (Subtype.val : {v : ι // v ≠ a} → ι))) μ ∧
      (∀ v : ι → ℝ, v a = 0 → μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ M *ᵥ v) ∧
      ∃ v : ι → ℝ, v a = 0 ∧ v ⬝ᵥ v = 1 ∧ v ⬝ᵥ M *ᵥ v = μ := by
  obtain ⟨μ, h1, h2, w, h3, h4⟩ := exists_least (ι := {v : ι // v ≠ a})
    (M.submatrix (Subtype.val : {v : ι // v ≠ a} → ι) (Subtype.val : {v : ι // v ≠ a} → ι)) (hM.submatrix (Subtype.val : {v : ι // v ≠ a} → ι))
  have key1 : ∀ v : ι → ℝ, v a = 0 →
      (fun i : {v : ι // v ≠ a} => v i) ⬝ᵥ (fun i : {v : ι // v ≠ a} => v i) = v ⬝ᵥ v := by
    intro v hv
    simp only [dotProduct]
    rw [sum_sub a _ (by simp [hv])]
  have key2 : ∀ v : ι → ℝ, v a = 0 →
      (fun i : {v : ι // v ≠ a} => v i) ⬝ᵥ
        (M.submatrix (Subtype.val : {v : ι // v ≠ a} → ι) (Subtype.val : {v : ι // v ≠ a} → ι)) *ᵥ
        (fun i : {v : ι // v ≠ a} => v i) = v ⬝ᵥ M *ᵥ v := by
    intro v hv
    simp only [dotProduct, mulVec, Matrix.submatrix_apply]
    rw [sum_sub a (fun i => v i * ∑ j, M i j * v j) (by simp [hv])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_sub a (fun j => M i j * v j) (by simp [hv])]
  refine ⟨μ, h1, ?_, ?_⟩
  · intro v hv
    rw [← key1 v hv, ← key2 v hv]
    exact h2 _
  · have hw : (fun i : {v : ι // v ≠ a} => (fun i => if h : i ≠ a then w ⟨i, h⟩ else 0) i.1) = w := by
      funext i
      simp [i.2]
    refine ⟨fun i => if h : i ≠ a then w ⟨i, h⟩ else 0, by simp, ?_, ?_⟩
    · rw [← key1 _ (by simp), hw, h3]
    · rw [← key2 _ (by simp), hw, h4]

lemma single_form {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (s : ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (Matrix.single a a s) *ᵥ v = s * v a ^ 2 := by
  rw [Matrix.single_mulVec]
  simp [dotProduct, Function.update_apply]
  ring

lemma limit_red {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hM : M.IsHermitian) (hpos : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ M *ᵥ v) (a : ι) (μ : ℝ)
    (h1 : ∀ v : ι → ℝ, v a = 0 → μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ M *ᵥ v)
    (h2 : ∃ v : ι → ℝ, v a = 0 ∧ v ⬝ᵥ v = 1 ∧ v ⬝ᵥ M *ᵥ v = μ) :
    ∃ lam : ℝ → ℝ, (∀ s : ℝ, 0 < s → IsLeast (spectrum ℝ (M + Matrix.single a a s)) (lam s)) ∧
        Tendsto lam atTop (𝓝 μ) := by
  have : Nonempty ι := ⟨a⟩
  have hH : ∀ s : ℝ, (M + Matrix.single a a s).IsHermitian := by
    intro s
    refine hM.add ?_
    simp [Matrix.IsHermitian, Matrix.conjTranspose_single]
  choose lam hl1 hl2 hl3 using fun s : ℝ => exists_least (M + Matrix.single a a s) (hH s)
  have hf : ∀ s (v : ι → ℝ), v ⬝ᵥ (M + Matrix.single a a s) *ᵥ v = v ⬝ᵥ M *ᵥ v + s * v a ^ 2 := by
    intro s v
    rw [Matrix.add_mulVec, dotProduct_add, single_form]
  refine ⟨lam, fun s _ => hl1 s, ?_⟩
  obtain ⟨w, hw0, hw1, hw2⟩ := h2
  have hμ : 0 ≤ μ := hw2 ▸ hpos w
  have hup : ∀ s, lam s ≤ μ := by
    intro s
    have := hl2 s w
    rw [hf, hw1, hw2, hw0] at this
    linarith
  set B : ℝ := ∑ j, |M a j| with hB
  have hlow : ∀ s, 0 < s → μ - (2 * B * √(μ / s) + (|M a a| + μ) * (μ / s)) ≤ lam s := by
    intro s hs
    obtain ⟨v, hv1, hv2⟩ := hl3 s
    rw [hf] at hv2
    set t := v a with ht
    have hcoord : ∀ j, |v j| ≤ 1 := by
      intro j
      rw [← sq_le_one_iff_abs_le_one, ← hv1, sq]
      exact Finset.single_le_sum (f := fun i => v i * v i)
        (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
    have ht2 : t ^ 2 ≤ μ / s := by
      rw [le_div_iff₀ hs]
      nlinarith [hup s, hpos v]
    have ht1 : |t| ≤ √(μ / s) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ht2
    have hMv : |(M *ᵥ v) a| ≤ B := by
      simp only [mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hcoord j)
    have e1 : ∀ u : ι → ℝ, (Pi.single a t : ι → ℝ) ⬝ᵥ u = t * u a := by
      intro u; simp
    have hsym : v ⬝ᵥ M *ᵥ (Pi.single a t) = t * (M *ᵥ v) a := by
      have hT : Mᵀ = M := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm, e1]
    have hv' := h1 (v - Pi.single a t) (by simp [ht])
    have e2 : (v - Pi.single a t) ⬝ᵥ (v - Pi.single a t) = 1 - t ^ 2 := by
      rw [sub_dotProduct, dotProduct_sub, hv1, e1, dotProduct_comm v, e1]
      simp [← ht]
      ring
    have e3 : (v - Pi.single a t) ⬝ᵥ M *ᵥ (v - Pi.single a t)
        = v ⬝ᵥ M *ᵥ v - 2 * (t * (M *ᵥ v) a) + t ^ 2 * M a a := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym, e1, e1]
      simp
      ring
    rw [e2, e3] at hv'
    have h5 : -(2 * (t * (M *ᵥ v) a)) ≤ 2 * B * √(μ / s) := by
      have : |t * (M *ᵥ v) a| ≤ √(μ / s) * B := by
        rw [abs_mul]; exact mul_le_mul ht1 hMv (abs_nonneg _) (Real.sqrt_nonneg _)
      have := neg_abs_le (t * (M *ᵥ v) a)
      linarith
    have h6 : t ^ 2 * M a a ≤ |M a a| * (μ / s) := by
      have := le_abs_self (M a a)
      nlinarith [sq_nonneg t, abs_nonneg (M a a)]
    have h7 : μ * t ^ 2 ≤ μ * (μ / s) := mul_le_mul_of_nonneg_left ht2 hμ
    nlinarith [mul_nonneg hs.le (sq_nonneg t)]
  have hq : Tendsto (fun s : ℝ => μ / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun s : ℝ => μ - (2 * B * √(μ / s) + (|M a a| + μ) * (μ / s))) atTop (𝓝 μ) := by
    have h := (tendsto_const_nhds (x := μ) (f := atTop (α := ℝ))).sub
      (((hq.sqrt).const_mul (2 * B)).add (hq.const_mul (|M a a| + μ)))
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (by filter_upwards [eventually_gt_atTop 0] with s hs using hlow s hs)
    (Eventually.of_forall hup)

end OMA.P_mo_406533_c2

namespace OMA.P_mo_406533_c2
open Matrix Filter Topology

/-- real part of the standard character -/
noncomputable def c (N : ℕ) [NeZero N] (j : ZMod N) : ℝ := (ZMod.stdAddChar j : ℂ).re

noncomputable def ev (N : ℕ) [NeZero N] (q : ZMod N × ZMod N) : ℝ := 4 - 2 * c N q.1 - 2 * c N q.2

lemma c_eq (N : ℕ) [NeZero N] (j : ZMod N) : c N j = Real.cos (2 * Real.pi * j.val / N) := by
  unfold c
  have h := ZMod.stdAddChar_coe (N := N) (j.val : ℤ)
  have h2 : (((j.val : ℤ)) : ZMod N) = j := by simp
  rw [h2] at h
  rw [h, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

lemma c_sin (N : ℕ) [NeZero N] (j : ZMod N) :
    2 - 2 * c N j = 4 * Real.sin (Real.pi * j.val / N) ^ 2 := by
  rw [c_eq, show 2 * Real.pi * (j.val : ℝ) / N = 2 * (Real.pi * j.val / N) by ring,
    Real.cos_two_mul, Real.cos_sq']
  ring

lemma chi_conj (N : ℕ) [NeZero N] (j : ZMod N) :
    (ZMod.stdAddChar j : ℂ) + ZMod.stdAddChar (-j) = ((2 * c N j : ℝ) : ℂ) := by
  have h : (ZMod.stdAddChar (-j) : ℂ) = (starRingEnd ℂ) (ZMod.stdAddChar j) := by
    rw [AddChar.map_neg_eq_conj]
  rw [h, Complex.add_conj]; rfl

lemma sin_pos' (N : ℕ) (m : ℕ) (h0 : 0 < m) (h1 : m < N) : 0 < Real.sin (Real.pi * m / N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (h0.trans h1)
  have hm : (0 : ℝ) < m := by exact_mod_cast h0
  have hmN : (m : ℝ) < N := by exact_mod_cast h1
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hN]; exact mul_lt_mul_of_pos_left hmN Real.pi_pos

lemma c_lt (N : ℕ) [NeZero N] (j : ZMod N) (hj : j ≠ 0) : c N j < 1 := by
  have h := sin_pos' N j.val (Nat.pos_of_ne_zero (by simpa [ZMod.val_eq_zero] using hj)) (ZMod.val_lt j)
  have := c_sin N j
  nlinarith

lemma c_le (N : ℕ) [NeZero N] (j : ZMod N) : c N j ≤ 1 := by
  rw [c_eq]; exact Real.cos_le_one _

lemma ev_pos (N : ℕ) [NeZero N] (q : ZMod N × ZMod N) (hq : q ≠ 0) : 0 < ev N q := by
  unfold ev
  have h1 := c_le N q.1
  have h2 := c_le N q.2
  by_cases h : q.1 = 0
  · have : q.2 ≠ 0 := fun h' => hq (Prod.ext h h')
    linarith [c_lt N _ this]
  · linarith [c_lt N _ h]

lemma sum_chi (N : ℕ) [NeZero N] (b : ZMod N) :
    ∑ x : ZMod N, (ZMod.stdAddChar (x * b) : ℂ) = if b = 0 then (N : ℂ) else 0 := by
  have := AddChar.sum_mulShift (R' := ℂ) b (ZMod.isPrimitive_stdAddChar N)
  rw [this]
  split_ifs <;> simp [ZMod.card]

noncomputable def u (N : ℕ) [NeZero N] (q p : ZMod N × ZMod N) : ℝ :=
  (ZMod.stdAddChar (q.1 * p.1 + q.2 * p.2) : ℂ).re

lemma u_comm (N : ℕ) [NeZero N] (q p : ZMod N × ZMod N) : u N q p = u N p q := by
  unfold u; rw [mul_comm q.1, mul_comm q.2]

lemma u_zero (N : ℕ) [NeZero N] (p : ZMod N × ZMod N) : u N 0 p = 1 := by
  simp [u]

lemma sum_u (N : ℕ) [NeZero N] (p : ZMod N × ZMod N) :
    ∑ q, u N q p = if p = 0 then (N : ℝ) ^ 2 else 0 := by
  unfold u
  rw [← Complex.re_sum, Fintype.sum_prod_type]
  simp only [AddChar.map_add_eq_mul]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_chi]
  by_cases h1 : p.1 = 0 <;> by_cases h2 : p.2 = 0
  · have : p = 0 := Prod.ext h1 h2
    rw [if_pos h1, if_pos h2, if_pos this]
    norm_cast; ring
  all_goals
    have : p ≠ 0 := by rintro rfl; simp at h1 h2
    simp [h1, h2, this]

lemma u_lap (N : ℕ) [NeZero N] (q p : ZMod N × ZMod N) :
    4 * u N q p - u N q (p.1 + 1, p.2) - u N q (p.1 - 1, p.2) - u N q (p.1, p.2 + 1)
      - u N q (p.1, p.2 - 1) = ev N q * u N q p := by
  have key : ∀ x y : ZMod N, (ZMod.stdAddChar (x + y) : ℂ).re + (ZMod.stdAddChar (x - y) : ℂ).re
      = 2 * c N y * (ZMod.stdAddChar x : ℂ).re := by
    intro x y
    rw [← Complex.add_re, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ← mul_add,
      chi_conj, Complex.re_mul_ofReal]
    ring
  have h1 := key (q.1 * p.1 + q.2 * p.2) q.1
  have h2 := key (q.1 * p.1 + q.2 * p.2) q.2
  unfold u ev
  simp only
  rw [show q.1 * (p.1 + 1) + q.2 * p.2 = q.1 * p.1 + q.2 * p.2 + q.1 by ring,
    show q.1 * (p.1 - 1) + q.2 * p.2 = q.1 * p.1 + q.2 * p.2 - q.1 by ring,
    show q.1 * p.1 + q.2 * (p.2 + 1) = q.1 * p.1 + q.2 * p.2 + q.2 by ring,
    show q.1 * p.1 + q.2 * (p.2 - 1) = q.1 * p.1 + q.2 * p.2 - q.2 by ring]
  linarith

/-- the diagonal value of the Green function -/
noncomputable def g (N : ℕ) [NeZero N] : ℝ :=
  (1 / (N : ℝ) ^ 2) * ∑ q ∈ Finset.univ.erase (0 : ZMod N × ZMod N), 1 / ev N q

lemma green (N : ℕ) [NeZero N] (a : ZMod N × ZMod N) : ∃ G : ZMod N × ZMod N → ℝ,
    (∀ p, 4 * G p - G (p.1 + 1, p.2) - G (p.1 - 1, p.2) - G (p.1, p.2 + 1) - G (p.1, p.2 - 1)
      = (if p = a then 1 else 0) - 1 / (N : ℝ) ^ 2) ∧ ∑ p, G p = 0 ∧ G a = g N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine ⟨fun p => (1 / (N : ℝ) ^ 2) * ∑ q ∈ Finset.univ.erase (0 : ZMod N × ZMod N),
    u N q (p - a) / ev N q, ?_, ?_, ?_⟩
  · intro p
    have h : ∀ q ∈ Finset.univ.erase (0 : ZMod N × ZMod N),
        4 * (u N q (p - a) / ev N q) - u N q ((p.1 + 1, p.2) - a) / ev N q
        - u N q ((p.1 - 1, p.2) - a) / ev N q - u N q ((p.1, p.2 + 1) - a) / ev N q
        - u N q ((p.1, p.2 - 1) - a) / ev N q = u N q (p - a) := by
      intro q hq
      have h0 := (ev_pos N q (Finset.ne_of_mem_erase hq)).ne'
      have h1 := u_lap N q (p - a)
      rw [show ((p.1 + 1, p.2) - a : ZMod N × ZMod N) = ((p - a).1 + 1, (p - a).2) by
          ext <;> simp; ring,
        show ((p.1 - 1, p.2) - a : ZMod N × ZMod N) = ((p - a).1 - 1, (p - a).2) by
          ext <;> simp; ring,
        show ((p.1, p.2 + 1) - a : ZMod N × ZMod N) = ((p - a).1, (p - a).2 + 1) by
          ext <;> simp; ring,
        show ((p.1, p.2 - 1) - a : ZMod N × ZMod N) = ((p - a).1, (p - a).2 - 1) by
          ext <;> simp; ring]
      field_simp
      linarith
    have h2 := Finset.sum_congr rfl h
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
    have h3 : ∑ q ∈ Finset.univ.erase (0 : ZMod N × ZMod N), u N q (p - a)
        = (if p = a then (N : ℝ) ^ 2 else 0) - 1 := by
      have := Finset.add_sum_erase Finset.univ (fun q => u N q (p - a))
        (Finset.mem_univ (0 : ZMod N × ZMod N))
      rw [sum_u, u_zero] at this
      simp only [sub_eq_zero] at this
      linarith
    rw [h3] at h2
    have h4 : (if p = a then (1 : ℝ) else 0) - 1 / (N : ℝ) ^ 2
        = (1 / (N : ℝ) ^ 2) * ((if p = a then (N : ℝ) ^ 2 else 0) - 1) := by
      split_ifs <;> field_simp
      ring
    rw [h4, ← h2]
    ring
  · rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_eq_zero, mul_zero]
    intro q hq
    rw [← Finset.sum_div]
    have : ∑ p, u N q (p - a) = 0 := by
      have h5 := Equiv.sum_comp (Equiv.subRight a) (fun p => u N q p)
      simp only [Equiv.subRight_apply] at h5
      rw [h5]
      simp_rw [u_comm N q]
      rw [sum_u, if_neg (Finset.ne_of_mem_erase hq)]
    rw [this, zero_div]
  · simp only [sub_self, g]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [u_comm, u_zero]

lemma closed (N : ℕ) [NeZero N] (z : ℝ) (hz : 1 < z) :
    ∑ k : ZMod N, 1 / (z + 1 / z - 2 * c N k) = N * (z ^ N + 1) / ((z - 1 / z) * (z ^ N - 1)) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hzN : 1 < z ^ N := one_lt_pow₀ hz hN0
  have hz0 : (0 : ℝ) < z := by linarith
  have hd : z - 1 / z ≠ 0 := by
    have : 1 / z < 1 := by rw [div_lt_one hz0]; exact hz
    linarith
  have hne : ∀ k : ZMod N, (z : ℂ) - ZMod.stdAddChar k ≠ 0 := by
    intro k h
    have h1 : ‖(z : ℂ)‖ = 1 := by rw [sub_eq_zero.1 h]; exact AddChar.norm_apply _ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0] at h1
    linarith
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have hzNC : (z : ℂ) ^ N - 1 ≠ 0 := by
    have : z ^ N - 1 ≠ 0 := by linarith
    exact_mod_cast this
  have hdC : (z : ℂ) - 1 / z ≠ 0 := by exact_mod_cast hd
  -- one geometric sum
  have hs1 : ∑ k : ZMod N, (z : ℂ) / (z - ZMod.stdAddChar k) = N * z ^ N / (z ^ N - 1) := by
    have h1 : ∀ k : ZMod N, (z : ℂ) / (z - ZMod.stdAddChar k)
        = (∑ i ∈ Finset.range N, (ZMod.stdAddChar (k * (i : ZMod N)) : ℂ) * (z : ℂ) ^ (N - i))
          / (z ^ N - 1) := by
      intro k
      rw [div_eq_div_iff (hne k) hzNC]
      have hg := Commute.geom_sum₂_mul (Commute.all (ZMod.stdAddChar k : ℂ) (z : ℂ)) N
      have hp : ∀ i : ℕ, (ZMod.stdAddChar (k * (i : ZMod N)) : ℂ) = (ZMod.stdAddChar k : ℂ) ^ i := by
        intro i
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
      have hN1 : (ZMod.stdAddChar k : ℂ) ^ N = 1 := by
        rw [← hp N]; simp
      rw [hN1] at hg
      have h2 : ∑ i ∈ Finset.range N, (ZMod.stdAddChar (k * (i : ZMod N)) : ℂ) * (z : ℂ) ^ (N - i)
          = z * ∑ i ∈ Finset.range N, (ZMod.stdAddChar k : ℂ) ^ i * (z : ℂ) ^ (N - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.1 hi
        rw [hp, show N - i = (N - 1 - i) + 1 by omega, pow_succ]
        ring
      rw [h2]
      linear_combination (z : ℂ) * hg
    simp_rw [h1]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    simp_rw [← Finset.sum_mul, sum_chi]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi h0
      have : ((i : ℕ) : ZMod N) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h) (by
          have := Finset.mem_range.1 hi; omega)
      simp [this]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero hN0)) h
  have hs2 : ∑ k : ZMod N, (z : ℂ) / (z - ZMod.stdAddChar (-k)) = N * z ^ N / (z ^ N - 1) := by
    rw [← hs1]
    exact Equiv.sum_comp (Equiv.neg (ZMod N)) (fun k => (z : ℂ) / (z - ZMod.stdAddChar k))
  have hterm : ∀ k : ZMod N, ((1 / (z + 1 / z - 2 * c N k) : ℝ) : ℂ)
      = 1 / ((z : ℂ) - 1 / z) *
        ((z : ℂ) / (z - ZMod.stdAddChar k) + (z : ℂ) / (z - ZMod.stdAddChar (-k)) - 1) := by
    intro k
    have h1 := hne k
    have h2 := hne (-k)
    have h3 : (ZMod.stdAddChar k : ℂ) * ZMod.stdAddChar (-k) = 1 := by
      rw [← AddChar.map_add_eq_mul]; simp
    have h4 := chi_conj N k
    push_cast at h4 ⊢
    rw [← h4]
    set w : ℂ := ZMod.stdAddChar k
    set w' : ℂ := ZMod.stdAddChar (-k)
    have e1 : (z : ℂ) + 1 / z - (w + w') = (z - w) * (z - w') / z := by
      field_simp
      linear_combination (-1 : ℂ) * h3
    have e2 : (z : ℂ) / (z - w) + z / (z - w') - 1 = (z ^ 2 - 1) / ((z - w) * (z - w')) := by
      field_simp
      linear_combination (-1 : ℂ) * h3
    have e3 : (z : ℂ) - 1 / z = (z ^ 2 - 1) / z := by field_simp
    have e4 : (z : ℂ) ^ 2 - 1 ≠ 0 := by
      intro h; apply hdC; rw [e3, h, zero_div]
    rw [e1, e2, e3]
    field_simp
  have hfin : ((∑ k : ZMod N, 1 / (z + 1 / z - 2 * c N k) : ℝ) : ℂ)
      = ((N * (z ^ N + 1) / ((z - 1 / z) * (z ^ N - 1)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs1, hs2]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    push_cast
    generalize (z : ℂ) - 1 / z = D at hdC ⊢
    field_simp
    ring
  exact_mod_cast hfin
end OMA.P_mo_406533_c2

namespace OMA.P_mo_406533_c2
lemma sin_est1 (y : ℝ) (h0 : 0 < y) (h1 : y ≤ Real.pi / 2) :
    0 ≤ 1 / Real.sin y - 1 / y ∧ 1 / Real.sin y - 1 / y ≤ 1 := by
  have hp := Real.pi_pos
  have hs := Real.mul_le_sin h0.le h1
  have hs2 := Real.sin_gt_sub_cube h0
  have hs3 := Real.sin_lt h0
  have hs0 : 0 < Real.sin y := lt_of_lt_of_le (by positivity) hs
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  constructor
  · rw [sub_nonneg]; exact one_div_le_one_div_of_le hs0 hs3.le
  · rw [div_sub_div _ _ hs0.ne' h0.ne', div_le_one (by positivity)]
    have h2 : y / 2 ≤ Real.sin y := by
      refine le_trans ?_ hs
      have : 1 / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) hp]; linarith
      calc y / 2 = 1 / 2 * y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this h0.le
    nlinarith [mul_pos h0 h0, mul_le_mul_of_nonneg_right h2 h0.le]

/-- the estimates used for one row -/
lemma sin_est2 (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    |1 / Real.sin (Real.pi * x) - (1 / Real.pi) * (1 / x + 1 / (1 - x))| ≤ 1 ∧
    1 / Real.sin (Real.pi * x) ^ 2 ≤ (1 / 4) * (1 / x ^ 2 + 1 / (1 - x) ^ 2) := by
  have hp := Real.pi_pos
  have key : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 →
    |1 / Real.sin (Real.pi * x) - (1 / Real.pi) * (1 / x + 1 / (1 - x))| ≤ 1 ∧
    1 / Real.sin (Real.pi * x) ^ 2 ≤ (1 / 4) * (1 / x ^ 2 + 1 / (1 - x) ^ 2) := by
    intro x h0 h2
    have hy : 0 < Real.pi * x := by positivity
    have hy2 : Real.pi * x ≤ Real.pi / 2 := by nlinarith
    obtain ⟨e1, e2⟩ := sin_est1 _ hy hy2
    have h3 := Real.mul_le_sin hy.le hy2
    have h4 : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    rw [h4] at h3
    have h5 : 0 < 1 - x := by linarith
    have h6 : (1 / Real.pi) * (1 / x + 1 / (1 - x)) = 1 / (Real.pi * x) + 1 / (Real.pi * (1 - x)) := by
      field_simp
    have h7 : 1 / (Real.pi * (1 - x)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    have h8 : 0 ≤ 1 / (Real.pi * (1 - x)) := by positivity
    refine ⟨?_, ?_⟩
    · rw [h6, abs_le]; constructor <;> linarith
    · have : 1 / Real.sin (Real.pi * x) ^ 2 ≤ 1 / (2 * x) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      refine this.trans ?_
      have h9 : 1 / (2 * x) ^ 2 = (1 / 4) * (1 / x ^ 2) := by field_simp; norm_num
      rw [h9]
      have : 0 ≤ 1 / (1 - x) ^ 2 := by positivity
      linarith
  rcases le_total x (1 / 2) with h | h
  · exact key x h0 h
  · have := key (1 - x) (by linarith) (by linarith)
    rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub,
      show 1 - (1 - x) = x by ring, add_comm (1 / (1 - x)), add_comm (1 / (1 - x) ^ 2)] at this
    exact this

/-- one row, with `s` the sine -/
lemma row_est (N : ℕ) (hN : 0 < N) (s : ℝ) (h0 : 0 < s) (h1 : s ≤ 1) : ∃ z : ℝ, 1 < z ∧
    z + 1 / z = 2 + 4 * s ^ 2 ∧
    1 / (4 * s) - 1 / 4 ≤ (z ^ N + 1) / ((z - 1 / z) * (z ^ N - 1)) ∧
    (z ^ N + 1) / ((z - 1 / z) * (z ^ N - 1)) ≤ 1 / (4 * s) + 1 / (4 * N * s ^ 2) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set r := √(1 + s ^ 2) with hr
  have hr2 : r ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg s])
  have hr3 : r ≤ 1 + s := by nlinarith
  set z := 1 + 2 * s ^ 2 + 2 * s * r with hz
  have hz1 : 1 + 2 * s ≤ z := by nlinarith [sq_nonneg s]
  have hz0 : 0 < z := by linarith
  have hinv : 1 / z = 1 + 2 * s ^ 2 - 2 * s * r := by
    rw [div_eq_iff hz0.ne', hz]
    linear_combination (4 * s ^ 2) * hr2
  have hzN : 2 * s * N ≤ z ^ N - 1 := by
    have h := one_add_mul_le_pow (a := z - 1) (by linarith) N
    rw [show 1 + (z - 1) = z by ring] at h
    have : (N : ℝ) * (2 * s) ≤ N * (z - 1) := mul_le_mul_of_nonneg_left (by linarith) hNR.le
    linarith
  have hsN : 0 < 2 * s * N := by positivity
  have hzz : z - 1 / z = 4 * s * r := by rw [hinv, hz]; ring
  refine ⟨z, by linarith, by rw [hinv, hz]; ring, ?_, ?_⟩
  · rw [hzz]
    have e1 : 1 / (4 * s * r) ≤ (z ^ N + 1) / (4 * s * r * (z ^ N - 1)) := by
      rw [div_le_div_iff₀ (by positivity) (mul_pos (by positivity) (by linarith))]
      have : 0 < 4 * s * r := by positivity
      nlinarith
    refine le_trans ?_ e1
    have e2 : 1 / (4 * s) - 1 / (4 * s * r) = (r - 1) / (4 * s * r) := by field_simp
    have e3 : (r - 1) / (4 * s * r) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · rw [hzz]
    have hq : 0 < z ^ N - 1 := by linarith
    have e1 : (z ^ N + 1) / (4 * s * r * (z ^ N - 1))
        = 1 / (4 * s * r) + (1 / (2 * s * r)) * (1 / (z ^ N - 1)) := by
      field_simp; ring
    rw [e1]
    have e2 : 1 / (4 * s * r) ≤ 1 / (4 * s) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have e3 : 1 / (2 * s * r) ≤ 1 / (2 * s) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have e4 : 1 / (z ^ N - 1) ≤ 1 / (2 * s * N) := one_div_le_one_div_of_le hsN hzN
    have e5 : (1 / (2 * s * r)) * (1 / (z ^ N - 1)) ≤ (1 / (2 * s)) * (1 / (2 * s * N)) :=
      mul_le_mul e3 e4 (by positivity) (by positivity)
    have e6 : (1 / (2 * s)) * (1 / (2 * s * N)) = 1 / (4 * N * s ^ 2) := by field_simp; norm_num
    linarith
end OMA.P_mo_406533_c2

namespace OMA.P_mo_406533_c2

lemma zsum (N : ℕ) [NeZero N] (F : ℕ → ℝ) :
    ∑ j ∈ Finset.univ.erase (0 : ZMod N), F j.val = ∑ m ∈ Finset.Ico 1 N, F m := by
  refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    have h0 : j ≠ 0 := Finset.ne_of_mem_erase hj
    exact Finset.mem_Ico.2 ⟨Nat.pos_of_ne_zero (by simpa [ZMod.val_eq_zero] using h0), ZMod.val_lt j⟩
  · intro a _ b _ h; exact ZMod.val_injective N h
  · intro m hm
    rw [Finset.mem_Ico] at hm
    have hv : ((m : ZMod N)).val = m := ZMod.val_natCast_of_lt hm.2
    refine ⟨(m : ZMod N), ?_, hv⟩
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
    intro h; rw [h, ZMod.val_zero] at hv; omega
  · intro j _; rfl

lemma refl_sum (N : ℕ) (F : ℝ → ℝ) :
    ∑ m ∈ Finset.Ico 1 N, F ((N : ℝ) - m) = ∑ m ∈ Finset.Ico 1 N, F m := by
  refine Finset.sum_nbij' (fun m => N - m) (fun m => N - m) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
  · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
  · intro m hm; simp only [Finset.mem_Ico] at hm; omega
  · intro m hm; simp only [Finset.mem_Ico] at hm; omega
  · intro m hm; simp only [Finset.mem_Ico] at hm
    rw [Nat.cast_sub (by omega)]

lemma sq_sum (N : ℕ) : ∑ m ∈ Finset.Ico 1 N, (1 / (m : ℝ) ^ 2 + 1 / ((N : ℝ) - m) ^ 2) ≤ 4 := by
  rw [Finset.sum_add_distrib, refl_sum N (fun t => 1 / t ^ 2)]
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 N
  have h2 : Finset.Ioo 0 N = Finset.Ico 1 N := by ext; simp [Nat.succ_le_iff]
  rw [h2] at h
  simp only [one_div]
  norm_num at h
  linarith

lemma harm (N : ℕ) (hN : 2 ≤ N) : Real.log N ≤ ∑ m ∈ Finset.Ico 1 N, 1 / (m : ℝ) ∧
    ∑ m ∈ Finset.Ico 1 N, 1 / (m : ℝ) ≤ 1 + Real.log N := by
  have h1 : ∑ m ∈ Finset.Ico 1 N, 1 / (m : ℝ) = ((harmonic (N - 1) : ℚ) : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range, harmonic]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_div, add_comm]
  rw [h1]
  constructor
  · have := log_add_one_le_harmonic (N - 1)
    rwa [show N - 1 + 1 = N by omega] at this
  · refine (harmonic_le_one_add_log (N - 1)).trans ?_
    have : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N - 1)) (by exact_mod_cast Nat.sub_le N 1)
    linarith

lemma g_est (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    |g N - 1 / (2 * Real.pi) * ∑ m ∈ Finset.Ico 1 N, 1 / (m : ℝ)| ≤ 1 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hp := Real.pi_pos
  have hc0 : c N 0 = 1 := by simp [c]
  set H := ∑ m ∈ Finset.Ico 1 N, 1 / (m : ℝ) with hH
  -- facts for one index
  have facts : ∀ j : ZMod N, j ≠ 0 →
      0 < Real.sin (Real.pi * j.val / N) ∧
      |1 / Real.sin (Real.pi * j.val / N)
        - (N / Real.pi) * (1 / (j.val : ℝ) + 1 / ((N : ℝ) - j.val))| ≤ 1 ∧
      1 / Real.sin (Real.pi * j.val / N) ^ 2
        ≤ ((N : ℝ) ^ 2 / 4) * (1 / (j.val : ℝ) ^ 2 + 1 / ((N : ℝ) - j.val) ^ 2) := by
    intro j hj
    have hm0 : 0 < j.val := Nat.pos_of_ne_zero (by simpa [ZMod.val_eq_zero] using hj)
    have hm1 := ZMod.val_lt j
    have hmR : (0 : ℝ) < j.val := by exact_mod_cast hm0
    have hmN : (j.val : ℝ) < N := by exact_mod_cast hm1
    have hd : (0 : ℝ) < N - j.val := by linarith
    refine ⟨sin_pos' N _ hm0 hm1, ?_⟩
    obtain ⟨a1, a2⟩ := sin_est2 ((j.val : ℝ) / N) (by positivity) (by rwa [div_lt_one hNR])
    rw [← mul_div_assoc] at a1 a2
    have b0 : 1 - (j.val : ℝ) / N = (N - j.val) / N := by field_simp
    rw [b0] at a1 a2
    constructor
    · convert a1 using 3
      field_simp
    · convert a2 using 1
      field_simp
  have hrow0 : 0 ≤ ∑ k : ZMod N, 1 / ev N (0, k) ∧ ∑ k : ZMod N, 1 / ev N (0, k) ≤ (N : ℝ) ^ 2 / 4 := by
    have h0 : (1 : ℝ) / ev N (0, 0) = 0 := by simp only [ev, hc0]; norm_num
    rw [← Finset.sum_erase Finset.univ (f := fun k : ZMod N => 1 / ev N (0, k)) h0]
    have he : ∀ k : ZMod N, ev N (0, k) = 4 * Real.sin (Real.pi * k.val / N) ^ 2 := by
      intro k; rw [← c_sin]; simp only [ev, hc0]; ring
    constructor
    · exact Finset.sum_nonneg fun k _ => by rw [he]; positivity
    · calc _ ≤ ∑ k ∈ Finset.univ.erase (0 : ZMod N), ((N : ℝ) ^ 2 / 16) *
            (1 / (k.val : ℝ) ^ 2 + 1 / ((N : ℝ) - k.val) ^ 2) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have := (facts k (Finset.ne_of_mem_erase hk)).2.2
              rw [he, one_div, mul_inv, ← one_div (Real.sin _ ^ 2)]
              linarith
        _ = ((N : ℝ) ^ 2 / 16) * ∑ m ∈ Finset.Ico 1 N, (1 / (m : ℝ) ^ 2 + 1 / ((N : ℝ) - m) ^ 2) := by
              rw [zsum N (fun m => ((N : ℝ) ^ 2 / 16) * (1 / (m : ℝ) ^ 2 + 1 / ((N : ℝ) - m) ^ 2)),
                Finset.mul_sum]
        _ ≤ ((N : ℝ) ^ 2 / 16) * 4 := mul_le_mul_of_nonneg_left (sq_sum N) (by positivity)
        _ = _ := by ring
  have hrow : ∀ j : ZMod N, j ≠ 0 →
      N * ((N / (4 * Real.pi)) * (1 / (j.val : ℝ) + 1 / ((N : ℝ) - j.val)) - 1 / 2)
        ≤ ∑ k : ZMod N, 1 / ev N (j, k) ∧
      ∑ k : ZMod N, 1 / ev N (j, k) ≤
        N * ((N / (4 * Real.pi)) * (1 / (j.val : ℝ) + 1 / ((N : ℝ) - j.val)) + 1 / 2
          + (N / 16) * (1 / (j.val : ℝ) ^ 2 + 1 / ((N : ℝ) - j.val) ^ 2)) := by
    intro j hj
    obtain ⟨f1, f2, f3⟩ := facts j hj
    set s := Real.sin (Real.pi * j.val / N) with hs
    obtain ⟨z, z1, z2, z3, z4⟩ := row_est N (by omega) s f1 (Real.sin_le_one _)
    have e1 : ∑ k : ZMod N, 1 / ev N (j, k)
        = N * ((z ^ N + 1) / ((z - 1 / z) * (z ^ N - 1))) := by
      rw [← mul_div_assoc, ← closed N z z1]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := c_sin N j
      rw [← hs] at this
      congr 1
      simp only [ev]; linarith
    rw [e1]
    set P := 1 / (j.val : ℝ) + 1 / ((N : ℝ) - j.val)
    set Q := 1 / (j.val : ℝ) ^ 2 + 1 / ((N : ℝ) - j.val) ^ 2
    have q1 : (N : ℝ) / (4 * Real.pi) * P = (1 / 4) * (N / Real.pi * P) := by field_simp
    have q2 : 1 / (4 * s) = (1 / 4) * (1 / s) := by field_simp
    have q3 : 1 / (4 * N * s ^ 2) = (1 / (4 * N)) * (1 / s ^ 2) := by field_simp
    have q4 : 1 / (4 * N * s ^ 2) ≤ (N / 16) * Q := by
      rw [q3]
      calc _ ≤ (1 / (4 * (N : ℝ))) * ((N : ℝ) ^ 2 / 4 * Q) :=
            mul_le_mul_of_nonneg_left f3 (by positivity)
        _ = _ := by field_simp; ring
    rw [abs_le] at f2
    constructor
    · refine mul_le_mul_of_nonneg_left (le_trans ?_ z3) hNR.le
      rw [q1, q2]; linarith [f2.1]
    · refine mul_le_mul_of_nonneg_left (z4.trans ?_) hNR.le
      rw [q1, q2]; linarith [f2.2]
  have hg : g N = (1 / (N : ℝ) ^ 2) * (∑ k : ZMod N, 1 / ev N (0, k)
      + ∑ j ∈ Finset.univ.erase (0 : ZMod N), ∑ k : ZMod N, 1 / ev N (j, k)) := by
    unfold g
    congr 1
    have h0 : (1 : ℝ) / ev N 0 = 0 := by simp only [ev, Prod.fst_zero, Prod.snd_zero, hc0]; norm_num
    rw [Finset.sum_erase Finset.univ (f := fun q => 1 / ev N q) h0, Fintype.sum_prod_type,
      Finset.add_sum_erase Finset.univ (fun j => ∑ k : ZMod N, 1 / ev N (j, k)) (Finset.mem_univ 0)]
  have hPsum : ∑ m ∈ Finset.Ico 1 N, (1 / (m : ℝ) + 1 / ((N : ℝ) - m)) = 2 * H := by
    rw [Finset.sum_add_distrib, refl_sum N (fun t => 1 / t)]; ring
  have hcard : ∑ m ∈ Finset.Ico 1 N, (1 / 2 : ℝ) ≤ N / 2 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    linarith
  have hlow : N * ((N / (4 * Real.pi)) * (2 * H) - N / 2)
      ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod N), ∑ k : ZMod N, 1 / ev N (j, k) := by
    refine le_trans ?_ (Finset.sum_le_sum fun j hj => (hrow j (Finset.ne_of_mem_erase hj)).1)
    rw [zsum N (fun m => N * ((N / (4 * Real.pi)) * (1 / (m : ℝ) + 1 / ((N : ℝ) - m)) - 1 / 2)),
      ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hPsum]
    exact mul_le_mul_of_nonneg_left (by linarith) hNR.le
  have hupp : ∑ j ∈ Finset.univ.erase (0 : ZMod N), ∑ k : ZMod N, 1 / ev N (j, k)
      ≤ N * ((N / (4 * Real.pi)) * (2 * H) + N / 2 + N / 4) := by
    refine (Finset.sum_le_sum fun j hj => (hrow j (Finset.ne_of_mem_erase hj)).2).trans ?_
    rw [zsum N (fun m => N * ((N / (4 * Real.pi)) * (1 / (m : ℝ) + 1 / ((N : ℝ) - m)) + 1 / 2
          + (N / 16) * (1 / (m : ℝ) ^ 2 + 1 / ((N : ℝ) - m) ^ 2))),
      ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hPsum]
    refine mul_le_mul_of_nonneg_left ?_ hNR.le
    have := mul_le_mul_of_nonneg_left (sq_sum N) (by positivity : (0 : ℝ) ≤ N / 16)
    linarith
  have hid : 1 / (2 * Real.pi) * H = (1 / (N : ℝ) ^ 2) * (N * ((N / (4 * Real.pi)) * (2 * H))) := by
    field_simp; ring
  rw [hg, hid, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (N : ℝ) ^ 2)]
  rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity), abs_le]
  constructor <;> nlinarith [hrow0.1, hrow0.2, sq_nonneg (N : ℝ)]

lemma g_log (N : ℕ) [NeZero N] (hN : 2 ≤ N) : |g N - Real.log N / (2 * Real.pi)| ≤ 2 := by
  have h1 := g_est N hN
  obtain ⟨h2, h3⟩ := harm N hN
  set H := ∑ m ∈ Finset.Ico 1 N, 1 / (m : ℝ)
  have hp := Real.pi_gt_three
  have h4 : 1 / (2 * Real.pi) * H - Real.log N / (2 * Real.pi) = (H - Real.log N) / (2 * Real.pi) := by
    ring
  have h5 : (H - Real.log N) / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h6 : 0 ≤ (H - Real.log N) / (2 * Real.pi) := div_nonneg (by linarith) (by positivity)
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

end OMA.P_mo_406533_c2

namespace OMA.P_mo_406533_c2
open Matrix Filter Topology
open OMA.S_mo_406533_c2

lemma fin_facts (n : ℕ) (x : Fin (n + 3)) : x + 1 ≠ x ∧ x - 1 ≠ x ∧ x + 1 ≠ x - 1 := by
  have h1 : (1 : Fin (n + 3)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  have h2 : (1 : Fin (n + 3)) + 1 ≠ 0 := by
    intro h; have := congrArg Fin.val h
    rw [Fin.val_add] at this
    simp only [Fin.val_one, Fin.val_zero] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  refine ⟨by simp, by simp, fun h => h2 ?_⟩
  have h3 : x + (1 + 1) = x := by
    rw [← add_assoc, h, sub_add_cancel]
  simpa using h3

lemma cyc_adj (n : ℕ) (x y : Fin (n + 3)) :
    (SimpleGraph.cycleGraph (n + 3)).Adj x y ↔ y = x + 1 ∨ y = x - 1 := by
  rw [SimpleGraph.cycleGraph_adj]
  constructor
  · rintro (h | h)
    · right; rw [← h]; abel
    · left; rw [← h]; abel
  · rintro (h | h)
    · right; rw [h]; abel
    · left; rw [h]; abel

open scoped Classical in
lemma lap_mulVec (n : ℕ) (f : Fin (n + 3) × Fin (n + 3) → ℝ) (p : Fin (n + 3) × Fin (n + 3)) :
    (lap (n + 3) *ᵥ f) p = 4 * f p - f (p.1 + 1, p.2) - f (p.1 - 1, p.2) - f (p.1, p.2 + 1)
      - f (p.1, p.2 - 1) := by
  unfold lap
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    SimpleGraph.adjMatrix_mulVec_apply]
  have hs : (torus (n + 3)).neighborFinset p
      = {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)} := by
    ext ⟨x, y⟩
    obtain ⟨p1, p2⟩ := p
    rw [SimpleGraph.mem_neighborFinset]
    simp only [torus, SimpleGraph.boxProd_adj, cyc_adj,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨h | h, h'⟩ | ⟨h | h, h'⟩) <;> simp [h, h']
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩) <;> simp [h, h']
  obtain ⟨a1, a2, a3⟩ := fin_facts n p.1
  obtain ⟨b1, b2, b3⟩ := fin_facts n p.2
  rw [hs, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [smul_eq_mul]; ring
  · simp [b3]
  · simp [a2]
  · simp [a1, a3]

open scoped Classical in
lemma lap_herm (N : ℕ) : (lap N).IsHermitian := by
  unfold lap
  refine Matrix.IsHermitian.sub ?_ ?_
  · simp [Matrix.IsHermitian]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (torus N).transpose_adjMatrix ..

lemma lap_form (n : ℕ) (f : Fin (n + 3) × Fin (n + 3) → ℝ) :
    f ⬝ᵥ lap (n + 3) *ᵥ f = ∑ p : Fin (n + 3) × Fin (n + 3),
      ((f (p.1 + 1, p.2) - f p) ^ 2 + (f (p.1, p.2 + 1) - f p) ^ 2) := by
  simp only [dotProduct, lap_mulVec]
  have h1 := Equiv.sum_comp ((Equiv.addRight (1 : Fin (n + 3))).prodCongr (Equiv.refl (Fin (n + 3))))
    (fun p => f p * f (p.1 - 1, p.2))
  have h2 := Equiv.sum_comp ((Equiv.refl (Fin (n + 3))).prodCongr (Equiv.addRight (1 : Fin (n + 3))))
    (fun p => f p * f (p.1, p.2 - 1))
  have h3 := Equiv.sum_comp ((Equiv.addRight (1 : Fin (n + 3))).prodCongr (Equiv.refl (Fin (n + 3))))
    (fun p => f p ^ 2)
  have h4 := Equiv.sum_comp ((Equiv.refl (Fin (n + 3))).prodCongr (Equiv.addRight (1 : Fin (n + 3))))
    (fun p => f p ^ 2)
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.refl_apply,
    add_sub_cancel_right] at h1 h2 h3 h4
  have e1 : ∀ p : Fin (n + 3) × Fin (n + 3), f p * (4 * f p - f (p.1 + 1, p.2) - f (p.1 - 1, p.2)
      - f (p.1, p.2 + 1) - f (p.1, p.2 - 1)) = 4 * f p ^ 2 - f (p.1 + 1, p.2) * f (p.1, p.2)
      - f p * f (p.1 - 1, p.2) - f (p.1, p.2 + 1) * f (p.1, p.2) - f p * f (p.1, p.2 - 1) := by
    intro p; ring
  have e2 : ∀ p : Fin (n + 3) × Fin (n + 3),
      ((f (p.1 + 1, p.2) - f p) ^ 2 + (f (p.1, p.2 + 1) - f p) ^ 2)
      = f (p.1 + 1, p.2) ^ 2 + f (p.1, p.2 + 1) ^ 2 + 2 * f p ^ 2
        - 2 * (f (p.1 + 1, p.2) * f (p.1, p.2)) - 2 * (f (p.1, p.2 + 1) * f (p.1, p.2)) := by
    intro p; ring
  simp only [e1, e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

lemma lap_nonneg (n : ℕ) (f : Fin (n + 3) × Fin (n + 3) → ℝ) : 0 ≤ f ⬝ᵥ lap (n + 3) *ᵥ f := by
  rw [lap_form]; exact Finset.sum_nonneg fun p _ => by positivity

lemma path (N : ℕ) (H : ℕ → ℝ) (x y : ℕ) (hxy : x ≤ y) (hy : y < N) :
    (H y - H x) ^ 2 ≤ N * ∑ i ∈ Finset.range N, (H (i + 1) - H i) ^ 2 := by
  have h1 : H y - H x = ∑ i ∈ Finset.Ico x y, (H (i + 1) - H i) := by
    rw [Finset.sum_Ico_eq_sub _ hxy, Finset.sum_range_sub, Finset.sum_range_sub]; ring
  rw [h1]
  refine (sq_sum_le_card_mul_sum_sq).trans ?_
  have hc : ((Finset.Ico x y).card : ℝ) ≤ N := by
    rw [Nat.card_Ico]; exact_mod_cast (by omega : y - x ≤ N)
  refine mul_le_mul hc ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
  intro i hi
  rw [Finset.mem_Ico] at hi
  exact Finset.mem_range.2 (by omega)

lemma cyc (n : ℕ) (h : Fin (n + 3) → ℝ) (x y : Fin (n + 3)) :
    (h x - h y) ^ 2 ≤ ((n + 3 : ℕ) : ℝ) * ∑ i, (h (i + 1) - h i) ^ 2 := by
  have h0 : ∑ i, (h (i + 1) - h i) ^ 2 = ∑ i ∈ Finset.range (n + 3),
      (h (Fin.ofNat (n + 3) (i + 1)) - h (Fin.ofNat (n + 3) i)) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun i : ℕ => (h (Fin.ofNat (n + 3) (i + 1)) - h (Fin.ofNat (n + 3) i)) ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have a1 : Fin.ofNat (n + 3) i.val = i := by simp
    have a2 : Fin.ofNat (n + 3) (i.val + 1) = i + 1 := by
      apply Fin.ext; rw [Fin.val_add]; simp [Fin.val_ofNat]
    rw [a1, a2]
  rw [h0]
  have key := path (n + 3) (fun i : ℕ => h (Fin.ofNat (n + 3) i))
  rcases le_total x y with hxy | hxy
  · have := key x.val y.val hxy y.isLt
    simp only [Fin.ofNat_val_eq_self] at this
    rw [show (h x - h y) ^ 2 = (h y - h x) ^ 2 by ring]
    exact this
  · have := key y.val x.val hxy x.isLt
    simp only [Fin.ofNat_val_eq_self] at this
    exact this

lemma poincare (n : ℕ) (f : Fin (n + 3) × Fin (n + 3) → ℝ) (hf : ∑ p, f p = 0) :
    ∑ p, f p ^ 2 ≤ ((n + 3 : ℕ) : ℝ) ^ 2 * (f ⬝ᵥ lap (n + 3) *ᵥ f) := by
  set N : ℝ := ((n + 3 : ℕ) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; positivity
  set D1 : Fin (n + 3) → ℝ := fun y => ∑ i, (f (i + 1, y) - f (i, y)) ^ 2 with hD1
  set D2 : Fin (n + 3) → ℝ := fun x => ∑ i, (f (x, i + 1) - f (x, i)) ^ 2 with hD2
  have hE : f ⬝ᵥ lap (n + 3) *ᵥ f = ∑ y, D1 y + ∑ x, D2 x := by
    rw [lap_form, Finset.sum_add_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  have hpt : ∀ x y x' y' : Fin (n + 3), (f (x, y) - f (x', y')) ^ 2 ≤ 2 * N * D1 y + 2 * N * D2 x' := by
    intro x y x' y'
    have h1 := cyc n (fun i => f (i, y)) x x'
    have h2 := cyc n (fun i => f (x', i)) y y'
    simp only [← hN] at h1 h2
    have h3 : (f (x, y) - f (x', y')) ^ 2 ≤ 2 * (f (x, y) - f (x', y)) ^ 2
        + 2 * (f (x', y) - f (x', y')) ^ 2 := by
      nlinarith [sq_nonneg ((f (x, y) - f (x', y)) - (f (x', y) - f (x', y')))]
    calc _ ≤ _ := h3
      _ ≤ 2 * (N * D1 y) + 2 * (N * D2 x') := by linarith
      _ = _ := by ring
  have hsum : ∑ x, ∑ y, ∑ x', ∑ y', (f (x, y) - f (x', y')) ^ 2
      ≤ ∑ x : Fin (n + 3), ∑ y, ∑ x', ∑ y' : Fin (n + 3), (2 * N * D1 y + 2 * N * D2 x') :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x' _ =>
      Finset.sum_le_sum fun y' _ => hpt x y x' y'
  have hR : ∑ x : Fin (n + 3), ∑ y, ∑ x', ∑ y' : Fin (n + 3), (2 * N * D1 y + 2 * N * D2 x')
      = 2 * N ^ 4 * (∑ y, D1 y + ∑ x, D2 x) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← hN]
    ring
  have hL : ∑ x, ∑ y, ∑ x', ∑ y', (f (x, y) - f (x', y')) ^ 2 = 2 * N ^ 2 * ∑ p, f p ^ 2 := by
    have e : ∑ x, ∑ y, ∑ x', ∑ y', (f (x, y) - f (x', y')) ^ 2
        = ∑ p, ∑ q, (f p - f q) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_prod_type]
    rw [e]
    have e2 : ∀ p q, (f p - f q) ^ 2 = f p ^ 2 + f q ^ 2 - 2 * (f p * f q) := by intros; ring
    simp only [e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hf, mul_zero, Finset.sum_const_zero]
    push_cast [hN]
    ring
  rw [hL, hR] at hsum
  rw [hE]
  have : 0 < 2 * N ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ this
  linarith

lemma form_shift (n : ℕ) (f : Fin (n + 3) × Fin (n + 3) → ℝ) (t : Fin (n + 3) × Fin (n + 3)) :
    (fun p => f (p + t)) ⬝ᵥ lap (n + 3) *ᵥ (fun p => f (p + t)) = f ⬝ᵥ lap (n + 3) *ᵥ f := by
  rw [lap_form, lap_form]
  rw [← Equiv.sum_comp (Equiv.addRight t)
    (fun p => (f (p.1 + 1, p.2) - f p) ^ 2 + (f (p.1, p.2 + 1) - f p) ^ 2)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : ((p.1 + 1, p.2) + t : Fin (n + 3) × Fin (n + 3)) = ((p + t).1 + 1, (p + t).2) := by
    ext1 <;> simp [add_right_comm]
  have h2 : ((p.1, p.2 + 1) + t : Fin (n + 3) × Fin (n + 3)) = ((p + t).1, (p + t).2 + 1) := by
    ext1 <;> simp [add_right_comm]
  rw [h1, h2]; rfl

end OMA.P_mo_406533_c2

namespace OMA.P_mo_406533_c2
open Matrix Filter Topology
open OMA.S_mo_406533_c2

lemma psd_cs {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (hM : M.IsHermitian)
    (hpos : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ M *ᵥ v) (v w : ι → ℝ) :
    (v ⬝ᵥ M *ᵥ w) ^ 2 ≤ (v ⬝ᵥ M *ᵥ v) * (w ⬝ᵥ M *ᵥ w) := by
  have hT : Mᵀ = M := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM
  have hs : w ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
  have h : ∀ t : ℝ, 0 ≤ (w ⬝ᵥ M *ᵥ w) * (t * t) + (2 * (v ⬝ᵥ M *ᵥ w)) * t + v ⬝ᵥ M *ᵥ v := by
    intro t
    have := hpos (v + t • w)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hs] at this
    simp only [smul_eq_mul] at this
    linarith
  have := discrim_le_zero h
  unfold discrim at this
  linarith

lemma green' (n : ℕ) (a : Fin (n + 3) × Fin (n + 3)) : ∃ G : Fin (n + 3) × Fin (n + 3) → ℝ,
    (∀ p, (lap (n + 3) *ᵥ G) p = (if p = a then 1 else 0) - 1 / ((n + 3 : ℕ) : ℝ) ^ 2) ∧
      ∑ p, G p = 0 ∧ G a = g (n + 3) := by
  obtain ⟨G, h1, h2, h3⟩ := green (n + 3) a
  exact ⟨G, fun p => (lap_mulVec n G p).trans (h1 p), h2, h3⟩

lemma bounds (n : ℕ) (a : Fin (n + 3) × Fin (n + 3)) (μ : ℝ)
    (h1 : ∀ v : Fin (n + 3) × Fin (n + 3) → ℝ, v a = 0 →
      μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ lap (n + 3) *ᵥ v)
    (h2 : ∃ v : Fin (n + 3) × Fin (n + 3) → ℝ, v a = 0 ∧ v ⬝ᵥ v = 1 ∧
      v ⬝ᵥ lap (n + 3) *ᵥ v = μ) :
    1 ≤ ((n + 3 : ℕ) : ℝ) ^ 2 * μ * (g (n + 3) + 1) ∧
      (0 < g (n + 3) → ((n + 3 : ℕ) : ℝ) ^ 2 * μ * g (n + 3) ≤ 1) := by
  obtain ⟨G, G1, G2, G3⟩ := green' n a
  set N : ℝ := ((n + 3 : ℕ) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; positivity
  set γ := g (n + 3) with hγ
  have hdot : ∀ v : Fin (n + 3) × Fin (n + 3) → ℝ,
      v ⬝ᵥ lap (n + 3) *ᵥ G = v a - (∑ p, v p) / N ^ 2 := by
    intro v
    simp only [dotProduct, G1, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul]
    simp [div_eq_mul_inv]
  have hGG : G ⬝ᵥ lap (n + 3) *ᵥ G = γ := by rw [hdot, G2, G3]; simp
  have hconst : ∀ (v : Fin (n + 3) × Fin (n + 3) → ℝ) (r : ℝ),
      (fun p => v p - r) ⬝ᵥ lap (n + 3) *ᵥ (fun p => v p - r) = v ⬝ᵥ lap (n + 3) *ᵥ v := by
    intro v r
    rw [lap_form, lap_form]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [sub_sub_sub_cancel_right]
  have hcard : ∀ r : ℝ, ∑ _p : Fin (n + 3) × Fin (n + 3), r = N ^ 2 * r := by
    intro r
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast [hN]; ring
  constructor
  · obtain ⟨v, v1, v2, v3⟩ := h2
    set m := (∑ p, v p) / N ^ 2 with hm
    have hsum : ∑ p, v p = N ^ 2 * m := by rw [hm]; field_simp
    have hcs := psd_cs (lap (n + 3)) (lap_herm _) (lap_nonneg n) v G
    rw [hdot, v1, v3, hGG, ← hm] at hcs
    have hz : ∑ p, (v p - m) = 0 := by
      rw [Finset.sum_sub_distrib, hcard, hsum, sub_self]
    have hp := poincare n (fun p => v p - m) hz
    rw [hconst, v3, ← hN] at hp
    have hv2 : ∑ p, v p ^ 2 = 1 := by
      rw [← v2]; simp only [dotProduct, sq]
    have he : ∑ p, (v p - m) ^ 2 = 1 - N ^ 2 * m ^ 2 := by
      have : ∀ p, (v p - m) ^ 2 = v p ^ 2 - 2 * m * v p + m ^ 2 := by intro p; ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv2, hsum,
        hcard]
      ring
    rw [he] at hp
    have := mul_le_mul_of_nonneg_left hcs (sq_nonneg N)
    nlinarith
  · intro hpos
    have h := h1 (fun p => G p - γ) (by simp [G3])
    rw [hconst, hGG] at h
    have he : (fun p => G p - γ) ⬝ᵥ (fun p => G p - γ) = ∑ p, G p ^ 2 + N ^ 2 * γ ^ 2 := by
      simp only [dotProduct]
      have : ∀ p, (G p - γ) * (G p - γ) = G p ^ 2 - 2 * γ * G p + γ ^ 2 := by intro p; ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, G2, hcard]
      ring
    rw [he] at h
    have hμ : 0 ≤ μ := by
      obtain ⟨v, _, _, v3⟩ := h2
      rw [← v3]; exact lap_nonneg n v
    have hG0 : 0 ≤ ∑ p, G p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    have h' : N ^ 2 * μ * γ * γ ≤ 1 * γ := by nlinarith [mul_nonneg hμ hG0]
    exact le_of_mul_le_mul_right h' hpos

lemma indep (n : ℕ) (a b : Fin (n + 3) × Fin (n + 3)) (μ ν : ℝ)
    (h1 : ∀ v : Fin (n + 3) × Fin (n + 3) → ℝ, v a = 0 →
      μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ lap (n + 3) *ᵥ v)
    (h2 : ∃ v : Fin (n + 3) × Fin (n + 3) → ℝ, v b = 0 ∧ v ⬝ᵥ v = 1 ∧
      v ⬝ᵥ lap (n + 3) *ᵥ v = ν) : μ ≤ ν := by
  obtain ⟨v, v1, v2, v3⟩ := h2
  have h := h1 (fun p => v (p + (b - a))) (by simp [v1])
  rw [form_shift, v3] at h
  have : (fun p => v (p + (b - a))) ⬝ᵥ (fun p => v (p + (b - a))) = v ⬝ᵥ v := by
    simp only [dotProduct]
    exact Equiv.sum_comp (Equiv.addRight (b - a)) (fun p => v p * v p)
  rw [this, v2, mul_one] at h
  exact h

lemma each (n : ℕ) : ∃ μ : ℝ, (∀ a : Fin (n + 3) × Fin (n + 3),
      IsLeast (spectrum ℝ (reduced (n + 3) a)) μ ∧
      ∃ lam : ℝ → ℝ, (∀ s : ℝ, 0 < s → IsLeast (spectrum ℝ (regulated (n + 3) a s)) (lam s)) ∧
        Tendsto lam atTop (𝓝 μ)) ∧
    1 ≤ ((n + 3 : ℕ) : ℝ) ^ 2 * μ * (g (n + 3) + 1) ∧
      (0 < g (n + 3) → ((n + 3 : ℕ) : ℝ) ^ 2 * μ * g (n + 3) ≤ 1) := by
  have hne : ∀ a : Fin (n + 3) × Fin (n + 3), Nonempty {v : Fin (n + 3) × Fin (n + 3) // v ≠ a} :=
    fun a => ⟨⟨(a.1 + 1, a.2), fun h => (fin_facts n a.1).1 (congrArg Prod.fst h)⟩⟩
  have hall : ∀ a : Fin (n + 3) × Fin (n + 3), ∃ μ : ℝ,
      IsLeast (spectrum ℝ (reduced (n + 3) a)) μ ∧
      (∀ v : Fin (n + 3) × Fin (n + 3) → ℝ, v a = 0 →
        μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ lap (n + 3) *ᵥ v) ∧
      ∃ v : Fin (n + 3) × Fin (n + 3) → ℝ, v a = 0 ∧ v ⬝ᵥ v = 1 ∧
        v ⬝ᵥ lap (n + 3) *ᵥ v = μ := by
    intro a
    have := hne a
    obtain ⟨μ, h1, h2, h3⟩ := exists_least_red (lap (n + 3)) (lap_herm _) a
    refine ⟨μ, ?_, h2, h3⟩
    unfold reduced
    convert h1
  choose μ m1 m2 m3 using hall
  have heq : ∀ a, μ a = μ 0 := fun a =>
    le_antisymm (indep n a 0 _ _ (m2 a) (m3 0)) (indep n 0 a _ _ (m2 0) (m3 a))
  refine ⟨μ 0, fun a => ⟨heq a ▸ m1 a, ?_⟩, bounds n 0 (μ 0) (m2 0) (m3 0)⟩
  obtain ⟨lam, l1, l2⟩ := limit_red (lap (n + 3)) (lap_herm _) (lap_nonneg n) a (μ a) (m2 a) (m3 a)
  refine ⟨lam, fun s hs => ?_, heq a ▸ l2⟩
  unfold regulated
  convert l1 s hs

lemma asymp (μ γ : ℕ → ℝ) (hγ : ∀ᶠ N : ℕ in atTop, |γ N - Real.log N / (2 * Real.pi)| ≤ 2)
    (h1 : ∀ᶠ N : ℕ in atTop, 1 ≤ (N : ℝ) ^ 2 * μ N * (γ N + 1))
    (h2 : ∀ᶠ N : ℕ in atTop, 0 < γ N → (N : ℝ) ^ 2 * μ N * γ N ≤ 1) :
    Tendsto (fun N : ℕ => μ N * ((N : ℝ) ^ 2 * Real.log N)) atTop (𝓝 (2 * Real.pi)) := by
  have hp := Real.pi_pos
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) := hlog.inv_tendsto_atTop
  have lim : ∀ C : ℝ, Tendsto (fun N : ℕ => (1 / (2 * Real.pi) + C * (Real.log N)⁻¹)⁻¹) atTop
      (𝓝 (2 * Real.pi)) := by
    intro C
    have h := (tendsto_const_nhds (x := 1 / (2 * Real.pi)) (f := atTop (α := ℕ))).add
      (hinv.const_mul C)
    have h' := h.inv₀ (by simp only [mul_zero, add_zero]; positivity)
    simpa using h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim 3) (lim (-2)) ?_ ?_
  · filter_upwards [hγ, h1, hlog.eventually_gt_atTop (2 * (2 * Real.pi))] with N e1 e2 e3'
    have e3 : 0 < Real.log N := lt_trans (by positivity) e3'
    have k2' : 2 < Real.log N / (2 * Real.pi) := by rw [lt_div_iff₀ (by positivity)]; exact e3'
    rw [abs_le] at e1
    have k1 : 1 / (2 * Real.pi) + 3 * (Real.log N)⁻¹
        = (Real.log N / (2 * Real.pi) + 3) / Real.log N := by field_simp
    have k2 : 0 < Real.log N / (2 * Real.pi) := by positivity
    rw [k1, inv_div, div_le_iff₀ (by linarith)]
    have k3 : 0 < (N : ℝ) ^ 2 * μ N := by
      by_contra hc
      push Not at hc
      have h : 0 < γ N + 1 := by linarith [e1.1]
      nlinarith
    have k4 : 1 ≤ (N : ℝ) ^ 2 * μ N * (Real.log N / (2 * Real.pi) + 3) :=
      e2.trans (mul_le_mul_of_nonneg_left (by linarith [e1.2]) k3.le)
    have := mul_le_mul_of_nonneg_right k4 e3.le
    linarith
  · filter_upwards [hγ, h1, h2, hlog.eventually_gt_atTop (2 * (2 * Real.pi))] with N e1 e2 e2' e3
    rw [abs_le] at e1
    have e4 : 0 < Real.log N := lt_trans (by positivity) e3
    have k2 : 2 < Real.log N / (2 * Real.pi) := by rw [lt_div_iff₀ (by positivity)]; exact e3
    have k0 : 0 < γ N := by linarith [e1.1]
    have k1 : 1 / (2 * Real.pi) + (-2) * (Real.log N)⁻¹
        = (Real.log N / (2 * Real.pi) - 2) / Real.log N := by field_simp; ring
    rw [k1, inv_div, le_div_iff₀ (by linarith)]
    have k3 : 0 < (N : ℝ) ^ 2 * μ N := by
      by_contra hc
      push Not at hc
      nlinarith
    have k4 : (N : ℝ) ^ 2 * μ N * (Real.log N / (2 * Real.pi) - 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith [e1.1]) k3.le).trans (e2' k0)
    have := mul_le_mul_of_nonneg_right k4 e4.le
    linarith

end OMA.P_mo_406533_c2

open OMA.P_mo_406533_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_406533_c2.main := by
  choose μ h1 h2 h3 using each
  have hN : ∀ N : ℕ, 3 ≤ N → ∃ n, N = n + 3 := fun N h => ⟨N - 3, by omega⟩
  refine ⟨fun N => μ (N - 3), ?_, ?_⟩
  · intro N h a
    obtain ⟨n, rfl⟩ := hN N h
    simpa only [Nat.add_sub_cancel] using h1 n a
  · refine asymp (fun N => μ (N - 3)) (fun N => g (N - 3 + 3)) ?_ ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 3] with N h
      obtain ⟨n, rfl⟩ := hN N h
      simpa only [Nat.add_sub_cancel] using g_log (n + 3) (by omega)
    · filter_upwards [Filter.eventually_ge_atTop 3] with N h
      obtain ⟨n, rfl⟩ := hN N h
      simpa only [Nat.add_sub_cancel] using h2 n
    · filter_upwards [Filter.eventually_ge_atTop 3] with N h
      obtain ⟨n, rfl⟩ := hN N h
      simpa only [Nat.add_sub_cancel] using h3 n
