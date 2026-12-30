import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Few transverse planes in one ball

Let `W` be a maximal separated set of tubes that meet the ball. Each point `x` of the ball gives the set `H x` of the
classes in `W` with many tubes through `x`; it has at least `μ / (2 a)` elements. If the normals of `x` and `y` are
transverse, the directions in `H x ∩ H y` are near the line normal to both (`trans_caps`), so `H x ∩ H y` is small.
Then the sets `H x` are almost disjoint (`few`), and their number is at most `4 a N / μ`.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1

open MeasureTheory Metric Module

/-- A unit vector that is almost orthogonal to two transverse unit vectors is near the line normal to both. -/
theorem coord {a b c d e f x y z s t : ℝ} (h1 : a * a + b * b + c * c = 1) (h2 : d * d + e * e + f * f = 1)
    (hu : x * a + y * b + z * c = s) (hv : x * d + y * e + z * f = t)
    (A B C G g : ℝ) (hA : A = b * f - c * e) (hB : B = c * d - a * f) (hC : C = a * e - b * d)
    (hG : G = A * A + B * B + C * C) (hg : g = x * A + y * B + z * C) :
    (x * G - g * A) ^ 2 + (y * G - g * B) ^ 2 + (z * G - g * C) ^ 2 = G * (s ^ 2 + t ^ 2 - 2 * s * t * (a * d + b * e + c * f)) := by
  have k1 : G = 1 - (a * d + b * e + c * f) ^ 2 := by
    have : G = (a * a + b * b + c * c) * (d * d + e * e + f * f) - (a * d + b * e + c * f) ^ 2 := by
      rw [hG, hA, hB, hC]; ring
    rw [this, h1, h2]; ring
  have k2 : (x * G - g * A) ^ 2 + (y * G - g * B) ^ 2 + (z * G - g * C) ^ 2 = G * ((x * x + y * y + z * z) * G - g ^ 2) := by
    have : (x * G - g * A) ^ 2 + (y * G - g * B) ^ 2 + (z * G - g * C) ^ 2 =
      (x * x + y * y + z * z) * G ^ 2 - 2 * G * g * (x * A + y * B + z * C) + g ^ 2 * (A * A + B * B + C * C) := by ring
    rw [this, ← hg, ← hG]; ring
  have k3 : (x * x + y * y + z * z) * G - g ^ 2 =
      (d * d + e * e + f * f) * s ^ 2 + (a * a + b * b + c * c) * t ^ 2 - 2 * s * t * (a * d + b * e + c * f) := by
    rw [hG, hg, hA, hB, hC, ← hu, ← hv]; ring
  rw [k2, k3, h1, h2, one_mul, one_mul]

/-- Two unit vectors near one line. -/
theorem two_near (p q N : (EuclideanSpace ℝ (Fin 3))) (h : ℝ) (hh : 0 ≤ h) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hN : ‖N‖ = 1)
    (α β : ℝ) (h1 : ‖p - α • N‖ ≤ h) (h2 : ‖q - β • N‖ ≤ h) (e1 : ‖p - α • N‖ ^ 2 = 1 - α ^ 2) (e2 : ‖q - β • N‖ ^ 2 = 1 - β ^ 2) :
    ‖p - q‖ ≤ 3 * h ∨ ‖p + q‖ ≤ 3 * h := by
  have s1 : 1 - α ^ 2 ≤ h ^ 2 := by rw [← e1]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have s2 : 1 - β ^ 2 ≤ h ^ 2 := by rw [← e2]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have s3 : 0 ≤ 1 - α ^ 2 := by rw [← e1]; positivity
  have s4 : 0 ≤ 1 - β ^ 2 := by rw [← e2]; positivity
  rcases le_total 0 (α * β) with hab | hab
  · left
    have : |α - β| ≤ h := by
      refine abs_le_of_sq_le_sq ?_ hh
      rcases le_total (α ^ 2) (β ^ 2) with l | l
      · have l' := mul_le_mul_of_nonneg_left (sq_le_sq.mp l) (abs_nonneg α)
        rw [← abs_mul, ← abs_mul, abs_mul_self, abs_of_nonneg hab] at l'
        nlinarith
      · have l' := mul_le_mul_of_nonneg_left (sq_le_sq.mp l) (abs_nonneg β)
        rw [← abs_mul, ← abs_mul, abs_mul_self, mul_comm β α, abs_of_nonneg hab] at l'
        nlinarith
    have e : p - q = (p - α • N) - (q - β • N) + (α - β) • N := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (p - α • N) (q - β • N)
    rw [norm_smul, hN, mul_one, Real.norm_eq_abs]
    linarith
  · right
    have : |α + β| ≤ h := by
      refine abs_le_of_sq_le_sq ?_ hh
      rcases le_total (α ^ 2) (β ^ 2) with l | l
      · have l' := mul_le_mul_of_nonneg_left (sq_le_sq.mp l) (abs_nonneg α)
        rw [← abs_mul, ← abs_mul, abs_mul_self, abs_of_nonpos hab] at l'
        nlinarith
      · have l' := mul_le_mul_of_nonneg_left (sq_le_sq.mp l) (abs_nonneg β)
        rw [← abs_mul, ← abs_mul, abs_mul_self, mul_comm β α, abs_of_nonpos hab] at l'
        nlinarith
    have e : p + q = (p - α • N) + (q - β • N) + (α + β) • N := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (p - α • N) (q - β • N)
    rw [norm_smul, hN, mul_one, Real.norm_eq_abs]
    linarith

set_option maxHeartbeats 1000000 in
/-- Common directions of two transverse planes are in two caps. -/
theorem trans_caps {m₁ m₂ p q : (EuclideanSpace ℝ (Fin 3))} {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (h1 : ‖m₁‖ = 1) (h2 : ‖m₂‖ = 1) (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (hm : θ < ‖m₁ - m₂‖) (hm' : θ < ‖m₁ + m₂‖) (p1 : |inner ℝ p m₁| ≤ 2 * r) (p2 : |inner ℝ p m₂| ≤ 2 * r)
    (q1 : |inner ℝ q m₁| ≤ 2 * r) (q2 : |inner ℝ q m₂| ≤ 2 * r) : ‖p - q‖ ≤ 18 * r / θ ∨ ‖p + q‖ ≤ 18 * r / θ := by
  have ip : ∀ v w : (EuclideanSpace ℝ (Fin 3)), (inner ℝ v w : ℝ) = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
    intro v w
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have nn : ∀ v : (EuclideanSpace ℝ (Fin 3)), ‖v‖ ^ 2 = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := fun v => by rw [← ip, real_inner_self_eq_norm_sq]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = inner ℝ m₁ m₂ := ⟨_, rfl⟩
  have c1 : ‖m₁ - m₂‖ ^ 2 = 2 - 2 * c := by rw [norm_sub_sq_real, h1, h2, hc]; ring
  have c2 : ‖m₁ + m₂‖ ^ 2 = 2 + 2 * c := by rw [norm_add_sq_real, h1, h2, hc]; ring
  have d1 : θ ^ 2 < 2 - 2 * c := by rw [← c1]; exact pow_lt_pow_left₀ hm hθ.le two_ne_zero
  have d2 : θ ^ 2 < 2 + 2 * c := by rw [← c2]; exact pow_lt_pow_left₀ hm' hθ.le two_ne_zero
  have hs : θ ^ 2 / 2 ≤ 1 - c ^ 2 := by nlinarith [sq_nonneg θ]
  obtain ⟨g, hg0, hg⟩ : ∃ g : ℝ, 0 < g ∧ g ^ 2 = 1 - c ^ 2 := by
    have : 0 < 1 - c ^ 2 := lt_of_lt_of_le (by positivity) hs
    exact ⟨√(1 - c ^ 2), Real.sqrt_pos.mpr this, Real.sq_sqrt this.le⟩
  obtain ⟨M, hM⟩ : ∃ M : (EuclideanSpace ℝ (Fin 3)), M = WithLp.toLp 2 ![m₁ 1 * m₂ 2 - m₁ 2 * m₂ 1, m₁ 2 * m₂ 0 - m₁ 0 * m₂ 2, m₁ 0 * m₂ 1 - m₁ 1 * m₂ 0] :=
    ⟨_, rfl⟩
  have M0 : M 0 = m₁ 1 * m₂ 2 - m₁ 2 * m₂ 1 := by rw [hM]; rfl
  have M1 : M 1 = m₁ 2 * m₂ 0 - m₁ 0 * m₂ 2 := by rw [hM]; rfl
  have M2 : M 2 = m₁ 0 * m₂ 1 - m₁ 1 * m₂ 0 := by rw [hM]; rfl
  have n1 : m₁ 0 * m₁ 0 + m₁ 1 * m₁ 1 + m₁ 2 * m₁ 2 = 1 := by rw [← nn, h1]; norm_num
  have n2 : m₂ 0 * m₂ 0 + m₂ 1 * m₂ 1 + m₂ 2 * m₂ 2 = 1 := by rw [← nn, h2]; norm_num
  have hMg : ‖M‖ ^ 2 = g ^ 2 := by
    rw [hg, nn, M0, M1, M2, hc, ip]
    linear_combination (m₂ 0 * m₂ 0 + m₂ 1 * m₂ 1 + m₂ 2 * m₂ 2) * n1 + n2
  have hMn : ‖M‖ = g := (pow_left_inj₀ (norm_nonneg _) hg0.le two_ne_zero).mp hMg
  have hN : ‖g⁻¹ • M‖ = 1 := by
    rw [norm_smul, hMn, Real.norm_of_nonneg (inv_nonneg.mpr hg0.le), inv_mul_cancel₀ hg0.ne']
  have main : ∀ v : (EuclideanSpace ℝ (Fin 3)), ‖v‖ = 1 → |inner ℝ v m₁| ≤ 2 * r → |inner ℝ v m₂| ≤ 2 * r →
      ‖v - (inner ℝ v (g⁻¹ • M) : ℝ) • (g⁻¹ • M)‖ ≤ 6 * r / θ ∧
      ‖v - (inner ℝ v (g⁻¹ • M) : ℝ) • (g⁻¹ • M)‖ ^ 2 = 1 - (inner ℝ v (g⁻¹ • M) : ℝ) ^ 2 := by
    intro v hv v1 v2
    have e2 : ‖v - (inner ℝ v (g⁻¹ • M) : ℝ) • (g⁻¹ • M)‖ ^ 2 = 1 - (inner ℝ v (g⁻¹ • M) : ℝ) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hN, hv, inner_smul_right, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    refine ⟨?_, e2⟩
    have k := coord n1 n2 (ip v m₁).symm (ip v m₂).symm (M 0) (M 1) (M 2) (g ^ 2) (inner ℝ v M) M0 M1 M2
      (by rw [← hMg, nn]) (ip v M)
    have k' : ‖v - (inner ℝ v (g⁻¹ • M) : ℝ) • (g⁻¹ • M)‖ ^ 2 * g ^ 4 = (v 0 * g ^ 2 - inner ℝ v M * M 0) ^ 2 +
        (v 1 * g ^ 2 - inner ℝ v M * M 1) ^ 2 + (v 2 * g ^ 2 - inner ℝ v M * M 2) ^ 2 := by
      rw [nn]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_smul_right]
      field_simp
    rw [k, ← ip m₁ m₂, ← hc] at k'
    have w1 : (inner ℝ v m₁ : ℝ) ^ 2 ≤ 4 * r ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ v m₁ : ℝ)]
    have w2 : (inner ℝ v m₂ : ℝ) ^ 2 ≤ 4 * r ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ v m₂ : ℝ)]
    generalize (inner ℝ v m₁ : ℝ) = s at *
    generalize (inner ℝ v m₂ : ℝ) = t at *
    have w3 : s ^ 2 + t ^ 2 - 2 * s * t * c ≤ 16 * r ^ 2 := by
      have u1 : c ≤ 1 := by linarith [sq_nonneg θ]
      have u2 : -1 ≤ c := by linarith [sq_nonneg θ]
      have u3 := mul_nonneg (by linarith : 0 ≤ 1 + c) (sq_nonneg (s + t))
      have u4 := mul_nonneg (by linarith : 0 ≤ 1 - c) (sq_nonneg (s - t))
      have u5 : (1 + c) * (s + t) ^ 2 + (1 - c) * (s - t) ^ 2 = 2 * (s ^ 2 + t ^ 2 + 2 * s * t * c) := by ring
      linarith
    have w4 : ‖v - (inner ℝ v (g⁻¹ • M) : ℝ) • (g⁻¹ • M)‖ ^ 2 * g ^ 2 ≤ 16 * r ^ 2 := by
      have g2 : 0 < g ^ 2 := by positivity
      refine le_of_mul_le_mul_right ?_ g2
      calc _ = ‖v - (inner ℝ v (g⁻¹ • M) : ℝ) • (g⁻¹ • M)‖ ^ 2 * g ^ 4 := by ring
        _ = g ^ 2 * (s ^ 2 + t ^ 2 - 2 * s * t * c) := k'
        _ ≤ g ^ 2 * (16 * r ^ 2) := mul_le_mul_of_nonneg_left w3 g2.le
        _ = _ := by ring
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [div_pow, le_div_iff₀ (by positivity)]
    rw [← hg] at hs
    have := mul_le_mul_of_nonneg_left hs (sq_nonneg ‖v - (inner ℝ v (g⁻¹ • M) : ℝ) • (g⁻¹ • M)‖)
    nlinarith [sq_nonneg r]
  obtain ⟨a1, a2⟩ := main p hp p1 p2
  obtain ⟨b1, b2⟩ := main q hq q1 q2
  have := two_near p q _ (6 * r / θ) (by positivity) hp hq hN _ _ a1 b1 a2 b2
  rwa [show 3 * (6 * r / θ) = 18 * r / θ by ring] at this

/-- Few disjoint parts: `m` sets with size at least `A` in a set of size `N` and small pairwise intersections. -/
theorem few {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (S : Finset ι) (W : Finset κ) (H : ι → Finset κ) (A B N : ℝ) (hB : 0 ≤ B)
    (hH : ∀ i ∈ S, H i ⊆ W) (hA : ∀ i ∈ S, A ≤ (H i).card) (hW : (W.card : ℝ) ≤ N)
    (hI : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ((H i ∩ H j).card : ℝ) ≤ B) :
    (S.card : ℝ) * (A - S.card * B) ≤ N := by
  obtain ⟨D, hD⟩ : ∃ D : ι → Finset κ, D = fun i => H i \ (S.erase i).biUnion H := ⟨_, rfl⟩
  have hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [hD] at hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, hj⟩, (Finset.mem_sdiff.mp hy).1⟩)
  have hc : ∀ i ∈ S, A - S.card * B ≤ ((D i).card : ℝ) := by
    intro i hi
    have h1 : (H i).card ≤ (D i).card + ∑ j ∈ S.erase i, (H i ∩ H j).card := by
      have s : H i ⊆ D i ∪ (S.erase i).biUnion fun j => H i ∩ H j := by
        intro x hx
        by_cases h : x ∈ (S.erase i).biUnion H
        · obtain ⟨j, hj, hj'⟩ := Finset.mem_biUnion.mp h
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_inter.mpr ⟨hx, hj'⟩⟩)
        · refine Finset.mem_union_left _ ?_
          rw [hD]
          exact Finset.mem_sdiff.mpr ⟨hx, h⟩
      exact (Finset.card_le_card s).trans ((Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_biUnion_le))
    have h2 : (∑ j ∈ S.erase i, ((H i ∩ H j).card : ℝ)) ≤ S.card * B := by
      refine (Finset.sum_le_sum fun j hj => hI i hi j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))) hB
    have h3 : ((H i).card : ℝ) ≤ (D i).card + ∑ j ∈ S.erase i, ((H i ∩ H j).card : ℝ) := by exact_mod_cast h1
    have := hA i hi
    linarith
  calc (S.card : ℝ) * (A - S.card * B) = ∑ _i ∈ S, (A - S.card * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, ((D i).card : ℝ) := Finset.sum_le_sum hc
    _ = ((S.biUnion D).card : ℝ) := by rw [Finset.card_biUnion hdis]; push_cast; rfl
    _ ≤ W.card := by
        refine Nat.cast_le.mpr (Finset.card_le_card (Finset.biUnion_subset.mpr fun i hi => ?_))
        rw [hD]
        exact Finset.sdiff_subset.trans (hH i hi)
    _ ≤ N := hW

/-- A maximal separated subset. -/
theorem maxsep (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (r : ℝ) : ∃ W ⊆ V, (∀ v ∈ W, ∀ w ∈ W, v ≠ w → r < ‖v - w‖) ∧
    ∀ v ∈ V, ∃ w ∈ W, ‖v - w‖ ≤ max r 0 := by
  classical
  obtain ⟨W, hW, hmax⟩ := (V.powerset.filter fun W => ∀ v ∈ W, ∀ w ∈ W, v ≠ w → r < ‖v - w‖).exists_max_image
    Finset.card ⟨∅, by simp⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hW
  rw [Finset.mem_powerset] at h1
  refine ⟨W, h1, h2, fun v hv => ?_⟩
  by_contra hcon
  push Not at hcon
  have hvW : v ∉ W := fun h => by
    have := hcon v h
    rw [sub_self, norm_zero] at this
    exact absurd this (not_lt.mpr (le_max_right _ _))
  have := hmax (insert v W) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hv h1), by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with e1 | ha'
    · rcases Finset.mem_insert.mp hb with e2 | hb'
      · exact absurd (e1.trans e2.symm) hab
      · rw [e1]; exact (le_max_left _ _).trans_lt (hcon b hb')
    · rcases Finset.mem_insert.mp hb with e2 | hb'
      · rw [e2, norm_sub_rev]; exact (le_max_left _ _).trans_lt (hcon a ha')
      · exact h2 a ha' b hb' hab⟩)
  rw [Finset.card_insert_of_notMem hvW] at this
  omega

open Classical in
set_option maxHeartbeats 1000000 in
theorem count (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))) (n : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (r θ a b N μ : ℝ) (hr : 0 < r) (hθ : 0 < θ) (hμ : 0 < μ)
   (hV : ∀ v ∈ V, ‖v.2‖ = 1) (hn : ∀ x, ‖n x‖ = 1) (hp : ∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v.2 (n x)| ≤ r)
   (hm : ∀ v ∈ V, ∀ x ∈ Y v, μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ))
   (ha : ∀ x w : (EuclideanSpace ℝ (Fin 3)), ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ r}.ncard : ℝ) ≤ a)
   (hb : ∀ x w : (EuclideanSpace ℝ (Fin 3)), ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v.2 - w‖ ≤ 20 * r / θ}.ncard : ℝ) ≤ b)
   (hN : ∀ x : (EuclideanSpace ℝ (Fin 3)), ∀ W ⊆ V, (∀ v ∈ W, ∀ w ∈ W, v ≠ w → r < ‖v - w‖) →
    (∀ w ∈ W, ∃ y ∈ Y w, ‖y - x‖ ≤ r) → (W.card : ℝ) ≤ N)
   (hnum : 160 * a ^ 2 * N ^ 2 * b ≤ μ ^ 3)
   (z : (EuclideanSpace ℝ (Fin 3))) (S : Finset (EuclideanSpace ℝ (Fin 3))) (hS : ∀ x ∈ S, ‖x - z‖ ≤ r ∧ ∃ v ∈ V, x ∈ Y v)
   (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → θ < ‖n x - n y‖ ∧ θ < ‖n x + n y‖) : (S.card : ℝ) * μ ≤ 4 * a * N := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have := (Nat.cast_nonneg _).trans (ha 0 0)
    have := (Nat.cast_nonneg _).trans (hN 0 ∅ (by simp) (by simp) (by simp))
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  have nc : ∀ (p : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) → Prop) [DecidablePred p], ({v | v ∈ V ∧ p v}.ncard : ℝ) = ((V.filter p).card : ℝ) := by
    intro p _
    rw [← Set.ncard_coe_finset]
    congr 2
    ext v
    simp
  simp only [nc] at hm ha hb
  obtain ⟨W, hW, hW1, hW2⟩ := maxsep (V.filter fun v => ∃ y ∈ Y v, ‖y - z‖ ≤ r) r
  rw [max_eq_left hr.le] at hW2
  have hWV : W ⊆ V := hW.trans (Finset.filter_subset _ _)
  have hWN : (W.card : ℝ) ≤ N := hN z W hWV hW1 fun w hw => (Finset.mem_filter.mp (hW hw)).2
  choose! π hπ hπ' using hW2
  obtain ⟨T, hT⟩ : ∃ T : (EuclideanSpace ℝ (Fin 3)) → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), ∀ x, T x = V.filter fun v => x ∈ Y v := ⟨_, fun _ => rfl⟩
  have hTf : ∀ x ∈ S, ∀ v ∈ T x, v ∈ V.filter fun v => ∃ y ∈ Y v, ‖y - z‖ ≤ r := by
    intro x hx v hv
    rw [hT] at hv
    obtain ⟨v1, v2⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨v1, x, v2, (hS x hx).1⟩
  have hTπ : ∀ x ∈ S, ∀ v ∈ T x, π v ∈ W := fun x hx v hv => hπ v (hTf x hx v hv)
  have hTd : ∀ x ∈ S, ∀ v ∈ T x, ‖v.2 - (π v).2‖ ≤ r := fun x hx v hv =>
    (norm_snd_le (v - π v)).trans (hπ' v (hTf x hx v hv))
  have hTc : ∀ x ∈ S, μ ≤ ((T x).card : ℝ) := by
    intro x hx
    obtain ⟨_, v, hv, hxv⟩ := hS x hx
    rw [hT]
    exact hm v hv x hxv
  obtain ⟨f, hf⟩ : ∃ f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) → ℕ, ∀ x w, f x w = ((T x).filter fun v => π v = w).card := ⟨_, fun _ _ => rfl⟩
  have hfs : ∀ x ∈ S, ((T x).card : ℝ) = ∑ w ∈ W, (f x w : ℝ) := by
    intro x hx
    simp only [hf]
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (hTπ x hx)
  have hfa : ∀ x ∈ S, ∀ w, (f x w : ℝ) ≤ a := by
    intro x hx w
    refine le_trans (Nat.cast_le.mpr ?_) (ha x w.2)
    rw [hf]
    refine Finset.card_le_card fun v hv => ?_
    obtain ⟨v1, v2⟩ := Finset.mem_filter.mp hv
    have v3 := hTd x hx v v1
    rw [v2] at v3
    rw [hT] at v1
    obtain ⟨v4, v5⟩ := Finset.mem_filter.mp v1
    exact Finset.mem_filter.mpr ⟨v4, v5, v3⟩
  have haN : μ ≤ N * a := by
    refine (hTc x₀ hx₀).trans ?_
    rw [hfs x₀ hx₀]
    refine (Finset.sum_le_sum fun w _ => hfa x₀ hx₀ w).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hWN ((Nat.cast_nonneg _).trans (ha 0 0))
  have ha0 : 0 ≤ a := (Nat.cast_nonneg _).trans (ha 0 0)
  have hb0 : 0 ≤ b := (Nat.cast_nonneg _).trans (hb 0 0)
  have hN0 : 0 ≤ N := (Nat.cast_nonneg _).trans hWN
  have hNp : 0 < N := lt_of_le_of_ne hN0 fun h => by rw [← h, zero_mul] at haN; linarith
  have hap : 0 < a := lt_of_le_of_ne ha0 fun h => by rw [← h, mul_zero] at haN; linarith
  obtain ⟨H, hH⟩ : ∃ H : (EuclideanSpace ℝ (Fin 3)) → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), ∀ x, H x = W.filter fun w => μ / (2 * N) ≤ (f x w : ℝ) := ⟨_, fun _ => rfl⟩
  have hHc : ∀ x ∈ S, μ / (2 * a) ≤ ((H x).card : ℝ) := by
    intro x hx
    have h1 := hTc x hx
    rw [hfs x hx, ← Finset.sum_filter_add_sum_filter_not W fun w => μ / (2 * N) ≤ (f x w : ℝ)] at h1
    have h2 : ∑ w ∈ W.filter (fun w => ¬ μ / (2 * N) ≤ (f x w : ℝ)), (f x w : ℝ) ≤ μ / 2 := by
      refine (Finset.sum_le_sum fun w hw => (not_le.mp (Finset.mem_filter.mp hw).2).le).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have : ((W.filter fun w => ¬ μ / (2 * N) ≤ (f x w : ℝ)).card : ℝ) ≤ N :=
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hWN
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h3 : ∑ w ∈ W.filter (fun w => μ / (2 * N) ≤ (f x w : ℝ)), (f x w : ℝ) ≤ (H x).card * a := by
      rw [hH]
      refine (Finset.sum_le_sum fun w _ => hfa x hx w).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hHI : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((H x ∩ H y).card : ℝ) ≤ 4 * b * N / μ := by
    intro x hx y hy hxy
    obtain ⟨t1, t2⟩ := hs x hx y hy hxy
    have hθ2 : θ < 2 := by
      have := norm_sub_le (n x) (n y)
      rw [hn, hn] at this
      linarith
    -- each class in `H x` has a direction near the plane of `x`
    have pl : ∀ x ∈ S, ∀ w ∈ H x, w ∈ W ∧ |inner ℝ w.2 (n x)| ≤ 2 * r := by
      intro x hx w hw
      rw [hH] at hw
      obtain ⟨w1, w2⟩ := Finset.mem_filter.mp hw
      refine ⟨w1, ?_⟩
      have w3 : 0 < (f x w : ℝ) := lt_of_lt_of_le (by positivity) w2
      rw [hf] at w3
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.cast_pos.mp w3)
      obtain ⟨v1, v2⟩ := Finset.mem_filter.mp hv
      have v3 := hTd x hx v v1
      rw [v2] at v3
      rw [hT] at v1
      obtain ⟨v4, v5⟩ := Finset.mem_filter.mp v1
      have e : (inner ℝ w.2 (n x) : ℝ) = inner ℝ v.2 (n x) - inner ℝ (v.2 - w.2) (n x) := by rw [inner_sub_left]; ring
      have v6 := abs_real_inner_le_norm (v.2 - w.2) (n x)
      rw [hn, mul_one] at v6
      rw [e]
      exact (abs_sub _ _).trans (by linarith [hp v v4 x v5])
    rcases (H x ∩ H y).eq_empty_or_nonempty with h0 | ⟨w₀, hw₀⟩
    · rw [h0, Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨c1, c2⟩ := Finset.mem_inter.mp hw₀
    obtain ⟨c3, c4⟩ := pl x hx w₀ c1
    have c5 := (pl y hy w₀ c2).2
    have h1 : ∑ w ∈ H x ∩ H y, (f x w : ℝ) ≤ 2 * b := by
      have s1 : ∑ w ∈ H x ∩ H y, f x w = (((T x).filter fun v => π v ∈ H x ∩ H y)).card := by
        have c0 := Finset.card_eq_sum_card_fiberwise (f := π) (s := (T x).filter fun v => π v ∈ H x ∩ H y) (t := H x ∩ H y)
          fun v hv => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
        rw [c0]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [hf, Finset.filter_filter]
        congr 1
        refine Finset.filter_congr fun v _ => ⟨fun h => ⟨h ▸ hw, h⟩, fun h => h.2⟩
      have s2 : ((T x).filter fun v => π v ∈ H x ∩ H y) ⊆
          (V.filter fun v => x ∈ Y v ∧ ‖v.2 - w₀.2‖ ≤ 20 * r / θ) ∪ V.filter fun v => x ∈ Y v ∧ ‖v.2 - -w₀.2‖ ≤ 20 * r / θ := by
        intro v hv
        obtain ⟨v1, v2⟩ := Finset.mem_filter.mp hv
        obtain ⟨v3, v4⟩ := Finset.mem_inter.mp v2
        obtain ⟨v5, v6⟩ := pl x hx _ v3
        have v7 := (pl y hy _ v4).2
        have v8 := hTd x hx v v1
        rw [hT] at v1
        obtain ⟨v9, v10⟩ := Finset.mem_filter.mp v1
        have k : r ≤ 2 * r / θ := by rw [le_div_iff₀ hθ]; nlinarith
        have k2 : 18 * r / θ + 2 * r / θ = 20 * r / θ := by ring
        rcases trans_caps hr hθ (hn x) (hn y) (hV _ (hWV v5)) (hV _ (hWV c3)) t1 t2 v6 v7 c4 c5 with h | h
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨v9, v10, ?_⟩)
          have := norm_add_le (v.2 - (π v).2) ((π v).2 - w₀.2)
          rw [sub_add_sub_cancel] at this
          linarith
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨v9, v10, ?_⟩)
          have := norm_add_le (v.2 - (π v).2) ((π v).2 + w₀.2)
          rw [show v.2 - (π v).2 + ((π v).2 + w₀.2) = v.2 - -w₀.2 by abel] at this
          linarith
      have s3 : ((∑ w ∈ H x ∩ H y, f x w : ℕ) : ℝ) ≤ (((V.filter fun v => x ∈ Y v ∧ ‖v.2 - w₀.2‖ ≤ 20 * r / θ).card +
          (V.filter fun v => x ∈ Y v ∧ ‖v.2 - -w₀.2‖ ≤ 20 * r / θ).card : ℕ) : ℝ) := by
        rw [s1]
        exact Nat.cast_le.mpr ((Finset.card_le_card s2).trans (Finset.card_union_le _ _))
      push_cast at s3
      have := hb x w₀.2
      have := hb x (-w₀.2)
      linarith
    have h2 : ((H x ∩ H y).card : ℝ) * (μ / (2 * N)) ≤ 2 * b := by
      refine le_trans ?_ h1
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun w hw => ?_
      have := (Finset.mem_inter.mp hw).1
      rw [hH] at this
      exact (Finset.mem_filter.mp this).2
    rw [le_div_iff₀ hμ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h2
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, m = ⌊4 * a * N / μ⌋₊ + 1 := ⟨_, rfl⟩
  have m1 : (m : ℝ) ≤ 4 * a * N / μ + 1 := by
    rw [hm']; push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have m2 : 4 * a * N / μ < m := by rw [hm']; push_cast; exact Nat.lt_floor_add_one _
  have m3 : m ≤ S.card := by
    rw [hm']
    refine Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr ?_)
    rwa [div_lt_iff₀ hμ]
  obtain ⟨S', hS', hc⟩ := Finset.exists_subset_card_eq m3
  have key := few S' W H (μ / (2 * a)) (4 * b * N / μ) N (by positivity) (fun x _ => by rw [hH]; exact Finset.filter_subset _ _)
    (fun x hx => hHc x (hS' hx)) hWN fun x hx y hy hxy => hHI x (hS' hx) y (hS' hy) hxy
  rw [hc] at key
  have m0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) m2
  have m4 : (m : ℝ) ≤ 5 * a * N / μ := by
    have : 1 ≤ a * N / μ := by rw [le_div_iff₀ hμ]; linarith
    have e : 5 * a * N / μ = 4 * a * N / μ + a * N / μ := by ring
    linarith
  have q1 : (m : ℝ) * (4 * b * N / μ) ≤ μ / (4 * a) := by
    refine (mul_le_mul_of_nonneg_right m4 (by positivity)).trans ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ a ^ 2 * N ^ 2 * b := by positivity
    calc 5 * a * N * (4 * b * N) * (4 * a) = 80 * (a ^ 2 * N ^ 2 * b) := by ring
      _ ≤ 160 * a ^ 2 * N ^ 2 * b := by linarith
      _ ≤ μ ^ 3 := hnum
      _ = _ := by ring
  have q2 : μ / (4 * a) ≤ μ / (2 * a) - m * (4 * b * N / μ) := by
    have : μ / (2 * a) = μ / (4 * a) + μ / (4 * a) := by field_simp; ring
    linarith
  have q3 := (mul_le_mul_of_nonneg_left q2 m0.le).trans key
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at q3
  rw [div_lt_iff₀ hμ] at m2
  linarith

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro V Y n r θ a b N μ hr hθ hμ hV hn hp hm ha hb hN hnum z S hS hs
  exact OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1.count V Y n r θ a b N μ hr hθ hμ hV hn hp hm ha hb hN hnum z S hS hs
