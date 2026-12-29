import OMAReductions.R_arxiv_1905_02856_R2

-- Credit: @longvvy

namespace OMA.P_arxiv_1905_02856_R2_H1

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_not : ∀ b, sgn (!b) = -sgn b := by simp [sgn]

def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

lemma clip_neg (x : ℝ) : clip (-x) = -clip x := by
  simp [clip, max_min_distrib_left, ← min_neg_neg, ← max_neg_neg]

lemma clip_mono {x y : ℝ} (h : x ≤ y) : clip x ≤ clip y :=
  max_le_max_left _ (min_le_min_left _ h)

lemma clip_lipschitz (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  simpa [clip, Real.dist_eq] using
    ((LipschitzWith.id.const_min (1 : ℝ)).const_max (-1)).dist_le_mul x y

def flipAt (v : V) (s : V → Bool) : V → Bool := Function.update s v (!s v)

lemma sum_sgn_flip {i : V} {S : Finset V} (hi : i ∉ S) (s : V → Bool) :
    ∑ u ∈ S, sgn (flipAt i s u) = ∑ u ∈ S, sgn (s u) :=
  sum_congr rfl fun u hu => by simp [flipAt, Function.update_of_ne (ne_of_mem_of_not_mem hu hi)]

lemma two_mul_sum_sgn (i : V) (f : (V → Bool) → ℝ) :
    2 * ∑ s, sgn (s i) * f s = ∑ s, sgn (s i) * (f s - f (flipAt i s)) := by
  have hf : Function.Involutive (flipAt (V := V) i) := fun s => by simp [flipAt]
  have h := Equiv.sum_comp (hf.toPerm _) fun s => sgn (s i) * f s
  have : ∀ s : V → Bool, sgn (flipAt i s i) = -sgn (s i) := fun s => by simp [flipAt, sgn_not]
  simp only [Function.Involutive.coe_toPerm, this, neg_mul, sum_neg_distrib] at h
  simp only [mul_sub, sum_sub_distrib]
  linarith

lemma sum_sgn_sgn (u v : V) : ∑ s : V → Bool, sgn (s u) * sgn (s v) =
    if u = v then (Fintype.card (V → Bool) : ℝ) else 0 := by
  split_ifs with h
  · subst h
    have : ∀ b, sgn b * sgn b = 1 := by simp [sgn]
    simp [this]
  · simpa [flipAt, Function.update_of_ne (Ne.symm h)] using two_mul_sum_sgn u fun s => sgn (s v)

lemma sum_lin_sq (S : Finset V) :
    ∑ s : V → Bool, (∑ u ∈ S, sgn (s u)) ^ 2 = (Fintype.card (V → Bool) : ℝ) * S.card := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ), sum_sgn_sgn]
  simp [mul_comm]

lemma abs_sum_clip_shift_le (A : Finset V) (t c : ℝ) :
    |∑ x : V → Bool, clip (t * ∑ u ∈ A, sgn (x u) + c)| ≤ Fintype.card (V → Bool) * |c| := by
  have h2 : ∑ x : V → Bool, clip (t * ∑ u ∈ A, sgn (x u) + c) =
      ∑ x : V → Bool, clip (-(t * ∑ u ∈ A, sgn (x u)) + c) := by
    have hn : Function.Involutive fun (x : V → Bool) u => !x u := fun x => by simp
    rw [← Equiv.sum_comp (hn.toPerm _)]
    simp [sgn_not]
  have h3 : ∀ a : ℝ, |clip (a + c) + clip (-a + c)| ≤ 2 * |c| := fun a => by
    rw [show -a + c = -(a - c) by ring, clip_neg, ← sub_eq_add_neg, ← abs_two, ← abs_mul]
    exact (clip_lipschitz _ _).trans_eq (by ring_nf)
  have h4 := (abs_sum_le_sum_abs _ univ).trans
    (sum_le_sum fun (x : V → Bool) _ => h3 (t * ∑ u ∈ A, sgn (x u)))
  rw [sum_add_distrib, ← h2, ← two_mul, abs_mul, abs_two, sum_const, card_univ, nsmul_eq_mul] at h4
  linarith

lemma sum_piecewise_mul (A : Finset V) (f g : (V → Bool) → ℝ)
    (hg : ∀ x s, g (A.piecewise x s) = g s) :
    ∑ s, g s * ∑ x, f (A.piecewise x s) = Fintype.card (V → Bool) * ∑ s, f s * g s := by
  have hσ : Function.Involutive fun p : (V → Bool) × (V → Bool) =>
      (A.piecewise p.2 p.1, A.piecewise p.1 p.2) := fun p => by
    ext u <;> by_cases h : u ∈ A <;> simp [h]
  have h := Equiv.sum_comp (hσ.toPerm _) fun p => g p.1 * f p.1
  simp only [Function.Involutive.coe_toPerm, Fintype.sum_prod_type, hg] at h
  simp_rw [mul_sum, h]
  simp [mul_comm]

lemma sum_clip_mul_clip_le (U₁ U₂ : Finset V) (t : ℝ) :
    ∑ s : V → Bool, clip (t * ∑ u ∈ U₁, sgn (s u)) * clip (t * ∑ u ∈ U₂, sgn (s u)) ≤
      Fintype.card (V → Bool) * (t ^ 2 * (U₁ ∩ U₂).card) := by
  let f (U : Finset V) (s : V → Bool) := clip (t * ∑ u ∈ U, sgn (s u))
  have hF : ∀ (U W : Finset V) s, |∑ x, f U ((U \ W).piecewise x s)| ≤
      Fintype.card (V → Bool) * |t * ∑ u ∈ U ∩ W, sgn (s u)| := fun U W s => by
    refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun x _ => ?_)) (abs_sum_clip_shift_le (U \ W) t _)
    simp only [f, Finset.piecewise, apply_ite sgn, sum_ite, filter_mem_eq_inter, mul_add,
      filter_notMem_eq_sdiff, inter_eq_right.2 sdiff_subset, sdiff_sdiff_self_left]
  have e1 := sum_piecewise_mul (U₁ \ U₂) (f U₁) (f U₂) fun x s =>
    congrArg (fun y => clip (t * y)) (sum_congr rfl fun u hu => by simp [Finset.piecewise, hu])
  have e2 := sum_piecewise_mul (U₂ \ U₁) (f U₂) (fun s => ∑ x, f U₁ ((U₁ \ U₂).piecewise x s))
    fun y s => sum_congr rfl fun x _ => congrArg (fun y => clip (t * y))
      (sum_congr rfl fun u hu => by simp [Finset.piecewise, hu])
  have h3 : ∑ s, (∑ x, f U₁ ((U₁ \ U₂).piecewise x s)) * (∑ x, f U₂ ((U₂ \ U₁).piecewise x s)) ≤
      ∑ s : V → Bool, (Fintype.card (V → Bool) : ℝ) ^ 2 * (t * ∑ u ∈ U₁ ∩ U₂, sgn (s u)) ^ 2 := by
    refine sum_le_sum fun s _ => ?_
    have h2 := hF U₂ U₁ s
    rw [inter_comm] at h2
    rw [← sq_abs (t * _), ← mul_pow, sq (_ * |_|)]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul (hF U₁ U₂ s) h2 (abs_nonneg _) (by positivity)))
  replace h3 := e2.symm.trans_le h3
  rw [e1] at h3
  simp only [mul_pow t, ← mul_sum, sum_lin_sq] at h3
  have hc : (0 : ℝ) < Fintype.card (V → Bool) := by exact_mod_cast Fintype.card_pos
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left (h3.trans_eq (by ring)) hc) hc

lemma two_mul_sum_sgn_clip {U : Finset V} {i : V} (hi : i ∈ U) (t : ℝ) :
    2 * ∑ s : V → Bool, sgn (s i) * clip (t * ∑ u ∈ U, sgn (s u)) =
      ∑ s : V → Bool, (clip (t * ∑ u ∈ U.erase i, sgn (s u) + t) -
        clip (t * ∑ u ∈ U.erase i, sgn (s u) - t)) := by
  rw [two_mul_sum_sgn]
  refine sum_congr rfl fun s _ => ?_
  rw [← add_sum_erase U (fun u => sgn (s u)) hi, ← add_sum_erase U (fun u => sgn (flipAt i s u)) hi,
    sum_sgn_flip (notMem_erase i U)]
  generalize ∑ u ∈ U.erase i, sgn (s u) = E
  cases h : s i <;> simp [flipAt, sgn, h] <;> ring_nf

lemma sum_sgn_mul_clip_nonneg (U : Finset V) (i : V) {t : ℝ} (ht : 0 < t) :
    0 ≤ ∑ s : V → Bool, sgn (s i) * clip (t * ∑ u ∈ U, sgn (s u)) := by
  by_cases hi : i ∈ U
  · refine (mul_nonneg_iff_of_pos_left two_pos).1 ?_
    rw [two_mul_sum_sgn_clip hi]
    exact sum_nonneg fun s _ => sub_nonneg.2 (clip_mono (by linarith))
  · have h := two_mul_sum_sgn i fun s => clip (t * ∑ u ∈ U, sgn (s u))
    simp only [sum_sgn_flip hi, sub_self, mul_zero, sum_const_zero] at h
    linarith

lemma le_clip_sub {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) (x : ℝ) :
    2 * t * (1 - 4 * x ^ 2) ≤ clip (x + t) - clip (x - t) := by
  by_cases hx : |x| ≤ 1 / 2
  · rw [abs_le] at hx
    unfold clip
    rw [min_eq_right, max_eq_right, min_eq_right, max_eq_right] <;> nlinarith [sq_nonneg x]
  · have : 1 / 4 < x ^ 2 := by nlinarith [sq_abs x]
    have := clip_mono (show x - t ≤ x + t by linarith)
    nlinarith

lemma sum_sgn_mul_clip_ge {U : Finset V} {i : V} (hi : i ∈ U) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    (hcard : 16 * t ^ 2 * U.card ≤ 1) :
    (Fintype.card (V → Bool) : ℝ) * (t / 2) ≤
      ∑ s : V → Bool, sgn (s i) * clip (t * ∑ u ∈ U, sgn (s u)) := by
  have h := sum_le_sum fun (s : V → Bool) (_ : s ∈ univ) =>
    le_clip_sub ht0 ht1 (t * ∑ u ∈ U.erase i, sgn (s u))
  rw [← two_mul_sum_sgn_clip hi] at h
  simp only [mul_pow, mul_sub, sum_sub_distrib, ← mul_sum, sum_lin_sq, sum_const, card_univ,
    nsmul_eq_mul] at h
  have : 16 * t ^ 2 * (U.erase i).card ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card_erase_le) (by positivity)) hcard
  have h0 : (0 : ℝ) ≤ Fintype.card (V → Bool) * t := by positivity
  linarith [mul_le_mul_of_nonneg_left this h0]

end OMA.P_arxiv_1905_02856_R2_H1

theorem OMA.solution : OMA.R_arxiv_1905_02856_R2.H1 := by
  open OMA.P_arxiv_1905_02856_R2_H1 in
  intro V _ _ B t ht0 ht1 hcard
  refine ⟨fun s i => sgn (s i) - clip (t * ∑ u ∈ B i, sgn (s u)), fun s i => ?_, fun i j hij hmem => ?_⟩
  · have h1 : |sgn (s i)| ≤ 1 := by cases s i <;> norm_num [sgn]
    have h2 : |clip (t * ∑ u ∈ B i, sgn (s u))| ≤ 1 :=
      abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    linarith [abs_sub (sgn (s i)) (clip (t * ∑ u ∈ B i, sgn (s u)))]
  · simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_comm (clip _) (sgn _), sum_sgn_sgn,
      if_neg hij]
    have h0 := sum_clip_mul_clip_le (B i) (B j) t
    have h1 := sum_sgn_mul_clip_nonneg (B j) i ht0
    have h2 := sum_sgn_mul_clip_nonneg (B i) j ht0
    rcases hmem with h | h
    · linarith [sum_sgn_mul_clip_ge h ht0 ht1 (hcard j)]
    · linarith [sum_sgn_mul_clip_ge h ht0 ht1 (hcard i)]
