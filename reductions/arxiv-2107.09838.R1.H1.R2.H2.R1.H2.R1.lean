import OMAReductions.R_arxiv_2107_09838_R1_H1_R2_H2_R1

-- Reduction arxiv-2107.09838.R1.H1.R2.H2.R1.H2.R1 of step arxiv-2107.09838.R1.H1.R2.H2.R1.H2
-- Credit: @Cube-Oakley

namespace OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1

open Finset

-- Adapted to an arbitrary finite index type.
-- Credit: @senamakel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/GaussCircleProblem.error_not_isLittleO.lean#L650-L700 (via LTS Wiki)
private theorem dirichlet_simul {ι : Type} [Fintype ι] (Q : ℕ) (hQ : 0 < Q) (α : ι → ℝ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ^ Fintype.card ι ∧ ∀ i, ∃ m : ℤ, |(q : ℝ) * α i - m| ≤ 1 / Q := by
  classical
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hlt : ∀ (q : ℕ) (i : ι), ⌊(Q:ℝ) * Int.fract ((q:ℝ) * α i)⌋₊ < Q := by
    intro q i
    apply (Nat.floor_lt (by have := Int.fract_nonneg ((q:ℝ) * α i); positivity)).mpr
    have := Int.fract_lt_one ((q:ℝ) * α i)
    nlinarith
  let f : ℕ → (ι → Fin Q) := fun q i => ⟨⌊(Q:ℝ) * Int.fract ((q:ℝ) * α i)⌋₊, hlt q i⟩
  have hc : (Finset.univ : Finset (ι → Fin Q)).card < (Finset.range (Q ^ Fintype.card ι + 1)).card := by
    simp
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc (f := f) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.mem_range] at hx hy
  -- key: equal boxes give close fractional parts
  have key : ∀ a b : ℕ, f a = f b → ∀ i,
      |Int.fract ((a:ℝ) * α i) - Int.fract ((b:ℝ) * α i)| < 1 / Q := by
    intro a b hab i
    have h := congrArg (fun g => (g i : ℕ)) hab
    simp only [f] at h
    set A := (Q:ℝ) * Int.fract ((a:ℝ) * α i)
    set B := (Q:ℝ) * Int.fract ((b:ℝ) * α i)
    have hA0 : 0 ≤ A := mul_nonneg hQr.le (Int.fract_nonneg _)
    have hB0 : 0 ≤ B := mul_nonneg hQr.le (Int.fract_nonneg _)
    have h1 := Nat.floor_le hA0
    have h2 := Nat.lt_floor_add_one A
    have h3 := Nat.floor_le hB0
    have h4 := Nat.lt_floor_add_one B
    rw [h] at h1 h2
    have hAB : |A - B| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [lt_div_iff₀ hQr]
    have : |A - B| = |Int.fract ((a:ℝ) * α i) - Int.fract ((b:ℝ) * α i)| * Q := by
      simp only [A, B]; rw [← mul_sub, abs_mul, abs_of_pos hQr, mul_comm]
    linarith
  have approx : ∀ a b : ℕ, a < b → b ≤ Q ^ Fintype.card ι → f a = f b →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ^ Fintype.card ι ∧ ∀ i, ∃ m : ℤ, |(q : ℝ) * α i - m| ≤ 1 / Q := by
    intro a b hab hb hf
    refine ⟨b - a, by omega, by omega, fun i => ?_⟩
    refine ⟨⌊(b:ℝ) * α i⌋ - ⌊(a:ℝ) * α i⌋, ?_⟩
    have hk := key b a hf.symm i
    have hcast : ((b - a : ℕ) : ℝ) = (b:ℝ) - a := by rw [Nat.cast_sub hab.le]
    rw [hcast]
    have e1 := Int.floor_add_fract ((b:ℝ) * α i)
    have e2 := Int.floor_add_fract ((a:ℝ) * α i)
    have : ((b:ℝ) - a) * α i - ((⌊(b:ℝ) * α i⌋ - ⌊(a:ℝ) * α i⌋ : ℤ) : ℝ) =
        Int.fract ((b:ℝ) * α i) - Int.fract ((a:ℝ) * α i) := by
      push_cast; linarith
    rw [this]; exact hk.le
  rcases lt_or_gt_of_ne hxy with h | h
  · exact approx x y h (by omega) hfxy
  · exact approx y x h (by omega) hfxy.symm

variable {ι : Type} [Fintype ι]

/-- A short direction nearly parallel to the vector of multiplicities.
Every positive entry survives subtraction. The tolerance is chosen so
that any linear form with coefficients from 0 to 3 has error below 1/4. -/
private theorem short_step (w : ι → ℕ) (h : ∀ i, 0 < w i) (L : ℕ)
    (big : 2 * (L+1) * (12 * Fintype.card ι + 1) ^ Fintype.card ι < ∑ i, w i) :
    ∃ (m : ι → ℕ) (θ : ℝ), (∀ i, m i < w i) ∧ 0 < ∑ i, m i ∧
      0 < θ ∧ θ * (L + 1) < 1 / 2 ∧
      ∀ a : ι → ℕ, (∀ i, a i ≤ 3) →
        |θ * ((∑ i, a i * w i : ℕ) : ℝ) - ((∑ i, a i * m i : ℕ) : ℝ)| < 1 / 4 := by
  classical
  let d := ∑ i, w i
  let r := Fintype.card ι
  let Q := 12 * r + 1
  have hQ : (0:ℝ) < Q := by unfold Q; positivity
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d from lt_of_le_of_lt (Nat.zero_le _) big)
  obtain ⟨q,hq,upper,small⟩ := dirichlet_simul Q (by unfold Q; omega)
    (fun i => (w i : ℝ) / d)
  let θ := (q : ℝ) / d
  have θ0 : 0 < θ := by unfold θ; positivity
  have θ1 : θ * (L + 1) < 1 / 2 := by
    have a : 2 * (L+1) * q < d := lt_of_le_of_lt (Nat.mul_le_mul_left _ upper) big
    have b : (2 : ℝ) * (L+1) * q < d := by exact_mod_cast a
    unfold θ
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hd (by norm_num : (0:ℝ) < 2)]
    linarith
  choose z hz using small
  have hQ1 : 1 ≤ (Q : ℝ) := by unfold Q; push_cast; linarith
  have err (i) : |θ * w i - z i| ≤ 1 / (Q:ℝ) := by
    simpa only [θ, div_mul_eq_mul_div, mul_div_assoc] using hz i
  have z0 (i) : 0 ≤ z i := by
    by_contra! no
    have v : (z i : ℝ) ≤ -1 := by exact_mod_cast (show z i ≤ -1 by omega)
    have b := (abs_le.mp (err i)).2
    have c := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hQ1
    have wi : (0:ℝ) < w i := by exact_mod_cast h i
    nlinarith [mul_pos θ0 wi]
  let m (i) := (z i).toNat
  have mz (i) : (m i : ℝ) = z i := by
    exact_mod_cast Int.toNat_of_nonneg (z0 i)
  have all (a : ι → ℕ) (ha : ∀ i, a i ≤ 3) :
      |θ * ((∑ i, a i * w i : ℕ) : ℝ) - ((∑ i, a i * m i : ℕ) : ℝ)| < 1 / 4 := by
    have he (i) : |(a i : ℝ) * (θ * w i - m i)| ≤ 3 * (1 / (Q:ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ a i), mz]
      exact mul_le_mul (by exact_mod_cast ha i) (err i) (abs_nonneg _) (by norm_num)
    have hs := (abs_sum_le_sum_abs (fun i => (a i : ℝ) * (θ * w i - m i)) univ).trans
      (sum_le_sum fun i _ => he i)
    have iden (i) : θ * ((a i : ℝ) * w i) - (a i : ℝ) * m i = (a i : ℝ) * (θ * w i - m i : ℝ) := by ring
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    simp_rw [iden]
    apply lt_of_le_of_lt hs
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hQ]
    unfold Q r
    push_cast
    linarith
  have ml (i) : m i < w i := by
    have tt : θ < 1 / 2 := by nlinarith [show 0 ≤ (L:ℝ) by positivity]
    have hi : 1 ≤ (w i : ℝ) := by exact_mod_cast h i
    have hmi := (abs_le.mp (err i)).1
    have d0 : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    have huge : 13 ≤ (Q : ℝ) := by
      exact_mod_cast (show 13 ≤ Q by unfold Q r; omega)
    have c := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 13) huge
    have v : (m i : ℝ) < w i := by rw [mz]; nlinarith
    exact_mod_cast v
  refine ⟨m, θ, ml, ?_, θ0, θ1, all⟩
  have v := all (fun _ => 1) (fun _ => by decide)
  simp only [one_mul] at v
  change |θ * d - ((∑ i, m i : ℕ) : ℝ)| < (1:ℝ) / 4 at v
  have hm : 0 < ((∑ i, m i : ℕ) : ℝ) := by
    have e : θ * d = q := div_mul_cancel₀ _ hd.ne'
    have hqr : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    linarith [(abs_lt.mp v).2]
  exact_mod_cast hm

/-- If an exponent decreases more, the two exponents are separated by
a large gap even after the decrease. -/
private theorem large_gap {L a b x y : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (hL : θ * (L + 1) < 1 / 2)
    (ha : |θ * a - x| < 1 / 4) (hb : |θ * b - y| < 1 / 4) (h : y < x) :
    b + L + x ≤ a + y := by
  have h1 : (y:ℝ) + 1 ≤ x := by exact_mod_cast h
  have h2 : θ < 1 / 2 := by nlinarith [show 0 ≤ (L:ℝ) by positivity]
  have h3 : (b:ℝ) + L + x ≤ a + (y:ℝ) := by
    by_contra! no
    nlinarith [(abs_lt.mp ha).1, (abs_lt.mp hb).2,
      mul_lt_mul_of_pos_left no hθ,
      mul_nonneg (sub_nonneg.mpr h2.le) (sub_nonneg.mpr h1)]
  exact_mod_cast h3

/-- A nonzero high part controls the sign. The entire low part has
magnitude smaller than a common divisor of all the high terms. -/
private theorem dominates {κ : Type} (s t : Finset κ) (c : κ → ℤ) (a : κ → ℕ) (L : ℕ)
    (mass : ∑ i ∈ t, |c i| < (2:ℤ)^L)
    (gap : ∀ i ∈ s, ∀ j ∈ t, a j + L ≤ a i)
    (ne : (∑ i ∈ s, c i * (2:ℤ) ^ a i) ≠ 0) :
    (0 ≤ (∑ i ∈ s, c i * (2:ℤ) ^ a i) + ∑ i ∈ t, c i * (2:ℤ) ^ a i) ↔
      0 ≤ ∑ i ∈ s, c i * (2:ℤ) ^ a i := by
  classical
  by_cases ht : t.Nonempty
  · obtain ⟨j,hj,maxj⟩ := t.exists_max_image a ht
    have dv : (2:ℤ) ^ (a j + L) ∣ ∑ i ∈ s, c i * (2:ℤ) ^ a i :=
      dvd_sum fun i hi => dvd_mul_of_dvd_right (pow_dvd_pow _ (gap i hi j hj)) _
    have lb : (2:ℤ) ^ (a j + L) ≤ |∑ i ∈ s, c i * (2:ℤ) ^ a i| := by
      apply Int.le_of_dvd (abs_pos.mpr ne)
      rw [abs_eq_max_neg, max_def]
      split
      · exact dvd_neg.mpr dv
      · exact dv
    have ub : |∑ i ∈ t, c i * (2:ℤ) ^ a i| < (2:ℤ) ^ (a j + L) := by
      calc
        _ ≤ ∑ i ∈ t, |c i * (2:ℤ) ^ a i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ t, |c i| * (2:ℤ) ^ a j := by
          refine sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2 ^ a i)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (maxj i hi))
            (abs_nonneg _)
        _ < _ := by
          rw [← sum_mul, add_comm (a j), pow_add]
          exact mul_lt_mul_of_pos_right mass (by positivity)
    have ui := abs_lt.mp ub
    rw [abs_eq_max_neg, max_def] at lb
    split at lb <;> omega
  · rw [not_nonempty_iff_eq_empty.mp ht, sum_empty, add_zero]

/-- Shift each power down by a prescribed amount, keeping close
exponents together. This preserves the sign even with cancellations. -/
private theorem sign_iff {κ : Type} (s : Finset κ) (c : κ → ℤ) (v r : κ → ℕ) (L : ℕ)
    (mass : ∑ i ∈ s, |c i| < (2:ℤ)^L)
    (gap : ∀ i j, r j < r i → v j + L ≤ v i) :
    (0 ≤ ∑ i ∈ s, c i * (2:ℤ) ^ (v i + r i)) ↔
      0 ≤ ∑ i ∈ s, c i * (2:ℤ) ^ v i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨j,hj,mx⟩ := s.exists_max_image r h
      let hi := s.filter fun i => r i = r j
      let lo := s.filter fun i => ¬ r i = r j
      have sl : lo ⊂ s := by
        refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨j,hj,?_⟩
        simp
      have ml := lt_of_le_of_lt
        (sum_le_sum_of_subset_of_nonneg sl.1 (fun i _ _ => abs_nonneg (c i))) mass
      have cmp (u) (hu : u ∈ hi) (l) (hl : l ∈ lo) : r l < r u := by
        have hu' := (mem_filter.mp hu).2
        obtain ⟨hl',hne⟩ := mem_filter.mp hl
        exact hu'.symm ▸ lt_of_le_of_ne (mx l hl') hne
      have cut (a : κ → ℕ) :
          (∑ i ∈ s, c i * (2:ℤ)^a i) =
          (∑ i ∈ hi, c i * (2:ℤ)^a i) + ∑ i ∈ lo, c i * (2:ℤ)^a i :=
        (sum_filter_add_sum_filter_not s (fun i => r i = r j) _).symm
      have scale : (∑ i ∈ hi, c i * (2:ℤ)^(v i + r i)) =
          (∑ i ∈ hi, c i * (2:ℤ)^v i) * (2:ℤ)^r j := by
        rw [sum_mul]
        exact sum_congr rfl fun i hi' => by rw [(mem_filter.mp hi').2, pow_add, mul_assoc]
      rw [cut (fun i => v i + r i), cut v]
      by_cases zero : (∑ i ∈ hi, c i * (2:ℤ)^v i) = 0
      · simp only [scale, zero, zero_mul, zero_add]
        exact ih lo sl ml
      · have pn : (0:ℤ) < 2^r j := by positivity
        have old : (∑ i ∈ hi, c i * (2:ℤ)^(v i + r i)) ≠ 0 := by
          rw [scale]
          exact mul_ne_zero zero pn.ne'
        rw [dominates hi lo c (fun i => v i + r i) L ml (fun i hi l hl => by
            have h1 := cmp i hi l hl
            have h2 := gap i l h1
            omega) old,
          dominates hi lo c v L ml (fun i hi l hl => gap i l (cmp i hi l hl)) zero,
          scale, mul_nonneg_iff_of_pos_right pn]
    · simp [not_nonempty_iff_eq_empty.mp h]

/-- Finite witness bound for any signed sum of monomials in the powers
of two of the input weights. The degree in each variable is at most 3. -/
theorem finite_witness {κ : Type} (s : Finset κ) (c : κ → ℤ) (a : κ → ι → ℕ) (L : ℕ)
    (mass : ∑ j ∈ s, |c j| < (2:ℤ)^L)
    (deg : ∀ j i, a j i ≤ 3)
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) :
    ∃ v : ι → ℕ, (∀ i, 0 < v i ∧ v i ≤ w i) ∧
      ∑ i, v i ≤ 2 * (L+1) * (12 * Fintype.card ι + 1) ^ Fintype.card ι ∧
      ((0 ≤ ∑ j ∈ s, c j * (2:ℤ) ^ (∑ i, a j i * w i)) ↔
       (0 ≤ ∑ j ∈ s, c j * (2:ℤ) ^ (∑ i, a j i * v i))) := by
  classical
  induction w using WellFounded.induction
      (measure (fun t : ι → ℕ => ∑ i, t i)).wf with
  | h w ih =>
    by_cases ok : ∑ i, w i ≤ 2 * (L+1) * (12 * Fintype.card ι + 1) ^ Fintype.card ι
    · exact ⟨w, fun i => ⟨hw i, le_rfl⟩, ok, Iff.rfl⟩
    obtain ⟨m,θ,ml,mp,pos,cost,err⟩ := short_step w hw L (lt_of_not_ge ok)
    let u := fun i => w i - m i
    have add (i) : w i = u i + m i := (Nat.sub_add_cancel (ml i).le).symm
    have us : (measure (fun t : ι → ℕ => ∑ i, t i)).rel u w := by
      change (∑ i, u i) < ∑ i, w i
      conv_rhs => arg 2; ext i; rw [add i]
      rw [sum_add_distrib]
      omega
    obtain ⟨v,hv,vb,e⟩ := ih u us (fun i => Nat.sub_pos_of_lt (ml i))
    refine ⟨v,fun i => ⟨(hv i).1, (hv i).2.trans (Nat.sub_le _ _)⟩,vb, ?_⟩
    let b := fun j => ∑ i, a j i * u i
    let r := fun j => ∑ i, a j i * m i
    have eq (j) : ∑ i, a j i * w i = b j + r j := by
      unfold b r
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [add i, mul_add]
    refine Iff.trans ?_ e
    simp_rw [eq]
    refine sign_iff s c b r L mass ?_
    intro i j h
    have g := large_gap pos cost (err (a i) (deg i)) (err (a j) (deg j)) h
    rw [eq i, eq j] at g
    change b j + r j + L + r i ≤ b i + r i + r j at g
    omega

variable {α : Type} [DecidableEq α]

/-- Inclusion-exclusion turns the signed difference into a sum of
powers. Products add degrees and multiply coefficient budgets.
Keeping summands separate avoids any assumptions on cancellation. -/
private theorem expansion (P : ι → Finset α) (S T U : Finset α)
    (st : Disjoint S T) (tu : Disjoint T U) (us : Disjoint U S) :
    let hits (w : ι → ℕ) (V : Finset α) :=
      ∑ J ∈ V.powerset, (-1:ℤ)^J.card *
        2^(∑ i, if Disjoint (P i) J then w i else 0)
    let N (w : ι → ℕ) := (2:ℤ)^(∑ i, w i)
    ∃ (κ : Type) (s : Finset κ) (c : κ → ℤ) (a : κ → ι → ℕ),
      (∑ j ∈ s, |c j| < (2:ℤ)^(S.card + T.card + U.card + 3)) ∧
      (∀ j i, a j i ≤ 3) ∧
      ∀ w, 2 * (N w)^2 * hits w (S ∪ (T ∪ U)) + hits w S * hits w T * hits w U -
        N w * (hits w (S ∪ T) * hits w U + hits w (U ∪ S) * hits w T +
          hits w (T ∪ U) * hits w S) =
        ∑ j ∈ s, c j * (2:ℤ)^(∑ i, a j i * w i) := by
  classical
  intro hits N
  let Rep (d : ℕ) (b : ℤ) (F : (ι → ℕ) → ℤ) :=
    ∃ (κ : Type) (s : Finset κ) (c : κ → ℤ) (a : κ → ι → ℕ),
      (∑ j ∈ s, |c j| = b) ∧ (∀ j i, a j i ≤ d) ∧
        ∀ w, F w = ∑ j ∈ s, c j * (2:ℤ)^(∑ i, a j i * w i)
  have plus {d b e F G} (f : Rep d b F) (g : Rep d e G) :
      Rep d (b+e) (fun w => F w + G w) := by
    obtain ⟨K,s,c,a,hc,ha,hf⟩ := f
    obtain ⟨L,t,z,r,hz,hr,hg⟩ := g
    refine ⟨K ⊕ L, s.disjSum t, Sum.elim c z, Sum.elim a r, ?_, ?_, ?_⟩
    · simpa only [sum_disjSum, Sum.elim_inl, Sum.elim_inr] using congrArg₂ (· + ·) hc hz
    · rintro (j|j) i
      · exact ha j i
      · exact hr j i
    · intro w
      simp only [hf, hg, sum_disjSum, Sum.elim_inl, Sum.elim_inr]
  have neg {d b F} (f : Rep d b F) : Rep d b (fun w => -F w) := by
    obtain ⟨K,s,c,a,hc,ha,hf⟩ := f
    refine ⟨K,s,fun j => -c j,a,by simpa only [abs_neg] using hc,ha,?_⟩
    intro w
    simp only [hf, neg_mul, sum_neg_distrib]
  have times {d e b k F G} (f : Rep d b F) (g : Rep e k G) :
      Rep (d+e) (b*k) (fun w => F w * G w) := by
    obtain ⟨K,s,c,a,hc,ha,hf⟩ := f
    obtain ⟨L,t,z,r,hz,hr,hg⟩ := g
    refine ⟨K × L, s ×ˢ t, fun j => c j.1 * z j.2, fun j i => a j.1 i + r j.2 i,
      ?_,fun j i => Nat.add_le_add (ha _ _) (hr _ _),?_⟩
    · simp only [sum_product, abs_mul, ← mul_sum, ← sum_mul, hc, hz]
    · intro w
      dsimp only
      rw [hf, hg, sum_product, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      simp only [add_mul, sum_add_distrib, pow_add]
      ring
  have term (V : Finset α) : Rep 1 ((2:ℤ)^V.card) (fun w => hits w V) := by
    refine ⟨Finset α,V.powerset,fun J => (-1:ℤ)^J.card,
      fun J i => if Disjoint (P i) J then 1 else 0, ?_, ?_, ?_⟩
    · simp [abs_pow, card_powerset]
    · intro j i
      dsimp only
      split <;> decide
    · intro w
      simp [hits, ite_mul]
  have unit : Rep 1 1 N := by
    simpa [hits, N] using term ∅
  let m := S.card + T.card + U.card
  have a : Rep 3 (2^m) (fun w => N w * N w * hits w (S ∪ (T ∪ U))) := by
    have d := disjoint_union_right.mpr ⟨st,us.symm⟩
    simpa only [card_union_of_disjoint d, card_union_of_disjoint tu, one_mul,
      m, ← add_assoc] using times (times unit unit) (term (S ∪ (T ∪ U)))
  have b : Rep 3 (2^m) (fun w => hits w S * hits w T * hits w U) := by
    simpa only [m, pow_add] using times (times (term S) (term T)) (term U)
  have mixed (V W X : Finset α) (vw : Disjoint V W) (vx : V.card + W.card + X.card = m) :
      Rep 3 (2^m) (fun w => -(N w * (hits w (V ∪ W) * hits w X))) := by
    simpa only [card_union_of_disjoint vw, one_mul, ← pow_add, vx] using
      neg (times unit (times (term (V ∪ W)) (term X)))
  obtain ⟨K,s,c,f,hc,hf,q⟩ := plus (plus (plus (plus (plus a a) b)
    (mixed S T U st rfl)) (mixed U S T us (by unfold m; omega)))
      (mixed T U S tu (by unfold m; omega))
  refine ⟨K,s,c,f,?_,hf,?_⟩
  · rw [hc, pow_add _ _ 3]
    change _ < (2:ℤ)^m * 2^3
    linarith [show 0 < (2:ℤ)^m by positivity]
  · intro w
    rw [← q w]
    ring

variable {d : ℕ}

open Classical in
/-- The intersection of a family of filters leaves just those columns
free on which all the generators are zero. -/
private theorem common_count (J : Finset (Fin d → Bool)) :
    #(univ.filter fun x => ∀ u ∈ J, u ≤ x) =
      2 ^ #(univ.filter fun i : Fin d => ∀ u ∈ J, u i = false) := by
  classical
  let free := fun i : Fin d => ∀ u ∈ J, u i = false
  let choices := fun i => if free i then (univ : Finset Bool) else {true}
  have eq : (univ.filter fun x => ∀ u ∈ J, u ≤ x) = Fintype.piFinset choices := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases f : free i
      · simp [choices,f]
      · have e : x i = true := by
          by_contra! no
          apply f
          intro u hu
          have le := h u hu i
          have z := Bool.eq_false_iff.mpr no
          exact le_antisymm (z ▸ le) (Bool.false_le _)
        simp [choices,f,e]
    · intro h u hu i
      by_cases f : free i
      · rw [f u hu]
        exact Bool.false_le _
      · have e : x i = true := by simpa [choices,f] using h i
        rw [e]
        exact Bool.le_true _
  have card (i) : #(choices i) = if free i then 2 else 1 := by
    by_cases f : free i <;> simp [choices,f]
  rw [eq,Fintype.card_piFinset]
  simp_rw [card]
  rw [← prod_filter, prod_const]

open Classical in
/-- Count points avoiding every generator by inclusion-exclusion. -/
private theorem avoids_count (V : Finset (Fin d → Bool)) :
    (#(univ.filter fun x => ¬∃ u ∈ V, u ≤ x) : ℤ) =
      ∑ J ∈ V.powerset, (-1:ℤ)^J.card *
        2 ^ #(univ.filter fun i : Fin d => ∀ u ∈ J, u i = false) := by
  classical
  have point (x : Fin d → Bool) :
      (if ¬∃ u ∈ V, u ≤ x then (1:ℤ) else 0) =
        ∑ J ∈ V.powerset, if ∀ u ∈ J, u ≤ x then (-1:ℤ)^J.card else 0 := by
    let hit := V.filter fun u => u ≤ x
    have p : (V.powerset.filter fun J => ∀ u ∈ J, u ≤ x) = hit.powerset := by
      ext J
      simp only [mem_filter, mem_powerset, subset_iff, hit]
      grind
    have empty : hit = ∅ ↔ ¬∃ u ∈ V, u ≤ x := by
      rw [← not_nonempty_iff_eq_empty]
      simp [hit, Finset.Nonempty]
    rw [← sum_filter,p,sum_powerset_neg_one_pow_card]
    simp only [empty]
  calc
    _ = ∑ x : Fin d → Bool, if ¬∃ u ∈ V, u ≤ x then (1:ℤ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      simp_rw [point]
      rw [sum_comm]
      refine sum_congr rfl fun J _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, common_count, mul_comm]
      push_cast
      rfl

/-- Reducing the multiplicities preserves the truth value of the
correlation inequality, including when some leading terms cancel. -/
private theorem compact_weights (P : ι → Finset α) (S T U : Finset α)
    (st : Disjoint S T) (tu : Disjoint T U) (us : Disjoint U S)
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) :
    let n (v : ι → ℕ) (V : Finset α) :=
      ∑ J ∈ V.powerset, (-1:ℤ)^J.card *
        2^(∑ i, if Disjoint (P i) J then v i else 0)
    let N (v : ι → ℕ) := (2:ℤ)^(∑ i, v i)
    let good (v : ι → ℕ) :=
      N v * (n v (S ∪ T) * n v U + n v (U ∪ S) * n v T + n v (T ∪ U) * n v S) ≤
        2 * (N v)^2 * n v (S ∪ (T ∪ U)) + n v S * n v T * n v U
    ∃ v : ι → ℕ, (∀ i, 0 < v i ∧ v i ≤ w i) ∧
      ∑ i, v i ≤ 2 * (S.card + T.card + U.card + 4) *
        (12 * Fintype.card ι + 1) ^ Fintype.card ι ∧ (good w ↔ good v) := by
  intro n N good
  obtain ⟨κ,s,c,a,hm,hd,e⟩ := expansion P S T U st tu us
  obtain ⟨v,hv,b,sg⟩ := finite_witness s c a _ hm hd w hw
  refine ⟨v,hv,b,?_⟩
  rw [← e w, ← e v, sub_nonneg, sub_nonneg] at sg
  exact sg

private theorem grouped [DecidableEq ι] (C : Fin d → ι) (p : ι → Prop) [DecidablePred p] :
    #(univ.filter fun i => p (C i)) =
      ∑ j, if p j then #(univ.filter fun i => C i = j) else 0 := by
  calc
    _ = ∑ i, if p (C i) then (1:ℕ) else 0 := by rw [← sum_filter]; simp
    _ = ∑ j, ∑ i with C i = j, if p (C i) then (1:ℕ) else 0 :=
      (sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=C) (fun i _ => mem_univ _) _).symm
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      calc
        _ = ∑ i with C i = j, if p j then (1:ℕ) else 0 := by
          refine sum_congr rfl fun i h => ?_
          rw [(mem_filter.mp h).2]
        _ = _ := by by_cases h : p j <;> simp [h]

/- Each i indexes a distinct incidence column P i of a matrix whose
rows are the m forbidden sets. The weight w i is its multiplicity.
Up to relabeling there are only finitely many instances at each m:
P is injective into the powerset of the rows, and the bound on total
weight depends only on m and the number of distinct columns.
The two cases distinguish the presence of a column meeting all colors. -/

/-- Every column meets exactly two colors, with bounded total weight. -/
def H1 : Prop := by
  classical
  exact ∀ (A I : Type) [DecidableEq A] [Fintype I]
    (S T U : Finset A) (P : I → Finset A),
    3 ≤ S.card → 3 ≤ T.card → 3 ≤ U.card →
    Disjoint S T → Disjoint T U → Disjoint U S →
    Function.Injective P → (∀ i, P i ⊆ S ∪ T ∪ U) →
    (∀ x ∈ S ∪ T ∪ U, ∀ y ∈ S ∪ T ∪ U, x ≠ y → ∃ i, x ∈ P i ∧ y ∉ P i) →
    (∀ i, (∃ x ∈ S ∪ T, x ∈ P i) ∧
      (∃ x ∈ T ∪ U, x ∈ P i) ∧ (∃ x ∈ U ∪ S, x ∈ P i)) →
    (¬∃ i, (∃ x ∈ S, x ∈ P i) ∧ (∃ x ∈ T, x ∈ P i) ∧ (∃ x ∈ U, x ∈ P i)) →
    ∀ w : I → ℕ, (∀ i, 0 < w i) →
    ∑ i, w i ≤ 2 * (S.card + T.card + U.card + 4) *
      (12 * Fintype.card I + 1) ^ Fintype.card I →
    let n := fun V : Finset A => ∑ J ∈ V.powerset, (-1:ℤ)^J.card *
      2^(∑ i, if Disjoint (P i) J then w i else 0)
    let N := (2:ℤ)^(∑ i, w i)
    N * (n (S ∪ T) * n U + n (U ∪ S) * n T + n (T ∪ U) * n S) ≤
      2 * N^2 * n (S ∪ (T ∪ U)) + n S * n T * n U

/-- Some column meets all three colors, with bounded total weight. -/
def H2 : Prop := by
  classical
  exact ∀ (A I : Type) [DecidableEq A] [Fintype I]
    (S T U : Finset A) (P : I → Finset A),
    3 ≤ S.card → 3 ≤ T.card → 3 ≤ U.card →
    Disjoint S T → Disjoint T U → Disjoint U S →
    Function.Injective P → (∀ i, P i ⊆ S ∪ T ∪ U) →
    (∀ x ∈ S ∪ T ∪ U, ∀ y ∈ S ∪ T ∪ U, x ≠ y → ∃ i, x ∈ P i ∧ y ∉ P i) →
    (∀ i, (∃ x ∈ S ∪ T, x ∈ P i) ∧
      (∃ x ∈ T ∪ U, x ∈ P i) ∧ (∃ x ∈ U ∪ S, x ∈ P i)) →
    (∃ i, (∃ x ∈ S, x ∈ P i) ∧ (∃ x ∈ T, x ∈ P i) ∧ (∃ x ∈ U, x ∈ P i)) →
    ∀ w : I → ℕ, (∀ i, 0 < w i) →
    ∑ i, w i ≤ 2 * (S.card + T.card + U.card + 4) *
      (12 * Fintype.card I + 1) ^ Fintype.card I →
    let n := fun V : Finset A => ∑ J ∈ V.powerset, (-1:ℤ)^J.card *
      2^(∑ i, if Disjoint (P i) J then w i else 0)
    let N := (2:ℤ)^(∑ i, w i)
    N * (n (S ∪ T) * n U + n (U ∪ S) * n T + n (T ∪ U) * n S) ≤
      2 * N^2 * n (S ∪ (T ∪ U)) + n S * n T * n U

theorem main : H1 → H2 → OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1.H2 := by
  set_option maxHeartbeats 1200000 in
  exact by
    classical
    intro h₁ h₂ d S T U _ hs ht hu _ st tu us anti occ
    let E := S ∪ T ∪ U
    let col := fun i : Fin d => E.filter (fun x => x i = true)
    let I := univ.image col
    let C : Fin d → ↥I := fun i => ⟨col i, mem_image_of_mem col (mem_univ _)⟩
    let P : ↥I → Finset (Fin d → Bool) := Subtype.val
    let w := fun j : ↥I => #(univ.filter fun i => C i = j)
    have onto : Function.Surjective C := by
      intro j
      obtain ⟨i,_,hi⟩ := mem_image.mp j.property
      exact ⟨i, Subtype.ext hi⟩
    have hw (j) : 0 < w j := by
      obtain ⟨i,hi⟩ := onto j
      exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have sub (j) : P j ⊆ E := by
      obtain ⟨i,rfl⟩ := onto j
      exact filter_subset _ _
    have sep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∃ i, x ∈ P i ∧ y ∉ P i := by
      intro x hx y hy ne
      have no : ¬ x ≤ y := anti hx hy ne
      by_contra! h
      apply no
      intro i
      cases e : x i with
      | false => exact Bool.false_le _
      | true =>
        have hyi := h (C i) (mem_filter.mpr ⟨hx,e⟩)
        rw [(mem_filter.mp hyi).2]
    have meet (j) : (∃ x ∈ S ∪ T, x ∈ P j) ∧
        (∃ x ∈ T ∪ U, x ∈ P j) ∧ (∃ x ∈ U ∪ S, x ∈ P j) := by
      obtain ⟨i,rfl⟩ := onto j
      obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩,⟨z,hz,ez⟩⟩ := occ i
      refine ⟨⟨x,hx,mem_filter.mpr ⟨?_,ex⟩⟩, ⟨y,hy,mem_filter.mpr ⟨?_,ey⟩⟩,
        ⟨z,hz,mem_filter.mpr ⟨?_,ez⟩⟩⟩ <;> unfold E <;> grind
    obtain ⟨v,hv,b,sg⟩ := compact_weights P S T U st tu us w hw
    have goal := sg.mpr (by
      by_cases all : ∃ i, (∃ x ∈ S, x ∈ P i) ∧ (∃ x ∈ T, x ∈ P i) ∧ (∃ x ∈ U, x ∈ P i)
      · exact h₂ _ _ S T U P hs ht hu st tu us Subtype.val_injective sub sep meet
          all v (fun i => (hv i).1) b
      · exact h₁ _ _ S T U P hs ht hu st tu us Subtype.val_injective sub sep meet
          all v (fun i => (hv i).1) b)
    have total : d = ∑ i, w i := by
      simpa [w] using grouped C (fun _ => True)
    let n := fun V : Finset (Fin d → Bool) => #(univ.filter fun x => ¬∃ u ∈ V, u ≤ x)
    have count (V : Finset (Fin d → Bool)) (hV : V ⊆ E) :
        (n V : ℤ) = ∑ J ∈ V.powerset, (-1:ℤ)^J.card *
          2^(∑ i, if Disjoint (P i) J then w i else 0) := by
      unfold n
      rw [avoids_count]
      refine sum_congr rfl fun J hJ => ?_
      have eq (i : Fin d) : (∀ u ∈ J, u i = false) ↔ Disjoint (P (C i)) J := by
        rw [disjoint_left]
        constructor
        · intro h u he hu
          have e := (mem_filter.mp he).2
          exact Bool.false_ne_true ((h u hu).symm.trans e)
        · intro h u hu
          exact Bool.eq_false_iff.mpr fun e =>
            h (mem_filter.mpr ⟨hV (mem_powerset.mp hJ hu),e⟩) hu
      have same : (univ.filter fun i : Fin d => ∀ u ∈ J, u i = false) =
          (univ.filter fun i => Disjoint (P (C i)) J) := by
        ext i
        simp only [mem_filter, eq]
      rw [same, grouped C (fun j => Disjoint (P j) J)]
    let N := 2^d
    have key : (N : ℤ) = (2:ℤ)^(∑ i, w i) := by rw [← total]; simp [N]
    suffices (N : ℤ) * ((n (S ∪ T) : ℤ) * n U + (n (U ∪ S) : ℤ) * n T +
        (n (T ∪ U) : ℤ) * n S) ≤
        2 * (N : ℤ)^2 * n (S ∪ (T ∪ U)) + (n S : ℤ) * n T * n U by
      exact_mod_cast this
    rw [key, count (S ∪ T) (by unfold E; grind), count U (by unfold E; grind),
      count (U ∪ S) (by unfold E; grind), count T (by unfold E; grind),
      count (T ∪ U) (by unfold E; grind), count S (by unfold E; grind),
      count (S ∪ (T ∪ U)) (by unfold E; grind)]
    exact goal

end OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1
