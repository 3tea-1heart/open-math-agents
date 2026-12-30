import OMAReductions.R_erdos_301_R1

/-!
A finite divisor test for the upper density of sets avoiding unit fraction sums.

Fix D. For each d coprime to D take all d*s at most N with s dividing D.
These sets are disjoint, and division by d preserves the forbidden equations.
A single set T of divisors records lower bounds on the number of omissions
in every initial segment. A mark s then contributes once for each coprime
d at most N/s, giving it weight proportional to 1/s.

The test does not require that the marked divisors themselves be omitted.
For example, with D = 6 the identity 1/2 = 1/3 + 1/6 allows a mark at 6
regardless of which member of the triple is absent.
-/

namespace OMA.R_erdos_301_R1_H2_R1

open Finset Filter OMA.S_erdos_301

private theorem pullback {A B : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (hA : NoUnitFractionSolution A) (hB : ∀ s ∈ B, d * s ∈ A) :
    NoUnitFractionSolution B := by
  intro a ha C hC hnot heq
  have hinj : Function.Injective (fun s : ℕ => d * s) :=
    fun _ _ h => Nat.mul_left_cancel hd h
  apply hA (d * a) (hB a ha) (C.image (fun s => d * s))
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    exact hB s (hC hs)
  · intro hx
    obtain ⟨s, hs, hsa⟩ := mem_image.mp hx
    exact hnot (hinj hsa ▸ hs)
  · rw [sum_image hinj.injOn]
    have scale (s : ℕ) : (1 : ℚ) / ↑(d * s) = (1 / (s : ℚ)) / d := by
      simp [div_eq_mul_inv, mul_comm]
    simp only [scale, ← Finset.sum_div, heq]

private theorem unique_scale {D d e s t : ℕ} (hd : d.Coprime D) (he : e.Coprime D)
    (hs : s ∈ D.divisors) (ht : t ∈ D.divisors) (h : d * s = e * t) : d = e := by
  apply Nat.dvd_antisymm
  · apply (hd.of_dvd_right (Nat.mem_divisors.mp ht).1).dvd_of_dvd_mul_right
    rw [← h]
    exact dvd_mul_right _ _
  · apply (he.of_dvd_right (Nat.mem_divisors.mp hs).1).dvd_of_dvd_mul_right
    rw [h]
    exact dvd_mul_right _ _

private theorem omissions (D N : ℕ) (T A : Finset ℕ) (hsub : A ⊆ Icc 1 N)
    (hA : NoUnitFractionSolution A)
    (test : ∀ t : ℕ, ∀ B ⊆ D.divisors.filter (fun s => s ≤ t),
      NoUnitFractionSolution B → (T.filter (fun s => s ≤ t)).card + B.card ≤
        (D.divisors.filter (fun s => s ≤ t)).card) :
    (∑ d ∈ (Icc 1 N).filter (fun d => d.Coprime D),
      (T.filter (fun s => s ≤ N / d)).card) + A.card ≤ N := by
  let R := (Icc 1 N).filter (fun d => d.Coprime D)
  let S := fun d => D.divisors.filter (fun s => s ≤ N / d)
  let B := fun d => (S d).filter (fun s => d * s ∈ A)
  let M := fun d => (S d \ B d).image (fun s => d * s)
  have pos {d : ℕ} (hd : d ∈ R) : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have bound : ∀ d ∈ R, (T.filter (fun s => s ≤ N / d)).card ≤ (M d).card := by
    intro d hd
    have hB : B d ⊆ S d := filter_subset _ _
    have free : NoUnitFractionSolution (B d) :=
      pullback (pos hd) hA (fun _ hs => (mem_filter.mp hs).2)
    have h := test (N / d) (B d) hB free
    dsimp only [M]
    rw [card_image_of_injective _ (fun _ _ h' => Nat.mul_left_cancel (pos hd) h'),
      card_sdiff_of_subset hB]
    exact Nat.le_sub_of_add_le h
  have disj : (↑R : Set ℕ).PairwiseDisjoint M := by
    intro d hd e he hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    obtain ⟨t, ht, ht'⟩ := mem_image.mp hy
    exact hne (unique_scale (mem_filter.mp hd).2 (mem_filter.mp he).2
      (mem_filter.mp (mem_sdiff.mp hs).1).1 (mem_filter.mp (mem_sdiff.mp ht).1).1 ht'.symm)
  have cover : R.biUnion M ⊆ Icc 1 N \ A := by
    intro x hx
    obtain ⟨d, hd, hx⟩ := mem_biUnion.mp hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    obtain ⟨hs, hout⟩ := mem_sdiff.mp hs
    obtain ⟨hdiv, hcut⟩ := mem_filter.mp hs
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (pos hd) (Nat.pos_of_mem_divisors hdiv),
      ?_⟩, fun h => hout (mem_filter.mpr ⟨hs, h⟩)⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (pos hd)).mp hcut
  have total := card_le_card cover
  rw [card_biUnion disj, card_sdiff_of_subset hsub] at total
  have hsize := card_le_card hsub
  rw [Nat.card_Icc] at total hsize
  have hsum := (sum_le_sum bound).trans total
  change (∑ d ∈ R, (T.filter (fun s => s ≤ N / d)).card) + A.card ≤ N
  omega

/-- Finite certificates with weighted omission density approaching one half.
For a fixed D only the cutoffs at divisors of D change the test. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ D : ℕ, 0 < D ∧ ∃ T : Finset ℕ, T ⊆ D.divisors ∧
    1 / 2 - δ ≤ ((D.totient : ℝ) / D) * ∑ s ∈ T, (1 : ℝ) / s ∧
    ∀ t : ℕ, ∀ B ⊆ D.divisors.filter (fun s => s ≤ t), NoUnitFractionSolution B →
      (T.filter (fun s => s ≤ t)).card + B.card ≤
        (D.divisors.filter (fun s => s ≤ t)).card

/-- A uniform lower estimate for the number of coprime dilates of marked
divisors. Each mark can lose at most one incomplete period of length D. -/
def H2 : Prop :=
  ∀ D : ℕ, 0 < D → ∀ T : Finset ℕ, T ⊆ D.divisors → ∀ N : ℕ,
    (((D.totient : ℝ) / D) * ∑ s ∈ T, (1 : ℝ) / s) * N ≤
      ((∑ d ∈ (Icc 1 N).filter (fun d => d.Coprime D),
        (T.filter (fun s => s ≤ N / d)).card : ℕ) : ℝ) + D * (T.card : ℝ)

theorem main : H1 → H2 → OMA.R_erdos_301_R1.H2 := by
  intro cert sieve ε hε
  obtain ⟨D, hD, T, hT, weight, test⟩ := cert (ε / 2) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt ((D : ℝ) * T.card / (ε / 2))
  filter_upwards [eventually_ge_atTop K] with N hN
  have err := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp
    (lt_of_lt_of_le hK (Nat.cast_le.mpr hN : (K : ℝ) ≤ N))
  let F := (Icc 1 N).powerset.filter NoUnitFractionSolution
  have hne : F.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by
      intro a ha
      simp at ha⟩⟩
  obtain ⟨A, ha, heq⟩ := exists_mem_eq_sup F hne Finset.card
  obtain ⟨hs, hf⟩ := mem_filter.mp ha
  have count := omissions D N T A (mem_powerset.mp hs) hf test
  have hc := (Nat.cast_le (α := ℝ)).mpr count
  rw [Nat.cast_add] at hc
  change ((F.sup Finset.card : ℕ) : ℝ) ≤ _
  rw [heq]
  linarith only [hc, err, sieve D hD T hT N, mul_le_mul_of_nonneg_right weight
    (Nat.cast_nonneg (α := ℝ) N)]

end OMA.R_erdos_301_R1_H2_R1
