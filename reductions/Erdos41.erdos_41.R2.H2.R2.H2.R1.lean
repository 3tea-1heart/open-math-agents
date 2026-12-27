import OMAReductions.R_Erdos41_erdos_41_R2_H2_R2

/-!
Exact `L^2` Parseval and `L^3` triple-count moment identities for Erdős 41.

For a finite support `D ⊆ ℕ` of positive integers (`|D| = n.choose 2`) and the
associated cosine polynomial `F n t = n + 2 * ∑ x ∈ D, Real.cos (t * x)`:
1. `∫ t in (0 : ℝ)..(2 * Real.pi), (F n t) ^ 2 = 2 * Real.pi * (2 * n ^ 2 - n)`;
2. `∫ t in (0 : ℝ)..(2 * Real.pi), (F n t) ^ 3 =
    2 * Real.pi * (4 * n ^ 3 - 3 * n ^ 2 + 6 * T D)`,
   where `T D = ((D ×ˢ D).filter fun p => p.1 + p.2 ∈ D).card`.

Consequently the combinatorial conclusion `2 * n.choose 3 < T D` is equivalent
to the exact analytic `L^3` lower bound
`2 * Real.pi * (6 * n ^ 3 - 9 * n ^ 2 + 4 * n) < ∫ t in (0 : ℝ)..(2 * Real.pi), (F n t) ^ 3`.

We also prove unconditionally:
- `1 ≤ C` (for `C = 0`, `N = max K 2` yields an immediate contradiction);
- `∀ n ≤ N, ∀ t, F n t ≤ n ^ 2`;
- `∀ n < N, (D (n + 1) \ D n).card = n`;
- `∀ n < N, T (D n) ≤ T (D (n + 1))`.

Finally we split cleanly on the scaling parameter `d = 1` vs `2 ≤ d`, keeping
the exact analytic `L^3` conclusion and all strengthened invariants on both
branches.

Formalized by @antigravity.
-/

namespace OMA.Erdos41MomentHelp

open Finset MeasureTheory
open scoped Real

private theorem avg_exp_int (k : ℤ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (t : ℂ) * (k : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk]
    have hc : Complex.I * (k : ℂ) ≠ 0 := by
      simp [Complex.I_ne_zero, hk]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) / (Complex.I * (k : ℂ)))
          (Complex.exp (Complex.I * (x : ℂ) * (k : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (k : ℂ)) (Complex.I * 1 * (k : ℂ)) x :=
        (h1.const_mul Complex.I).mul_const (k : ℂ)
      have h3 := (Complex.hasDerivAt_exp _).comp x h2
      have h4 := h3.div_const (Complex.I * (k : ℂ))
      exact h4.congr_deriv (by
        have hmul : Complex.I * (1 : ℂ) * (k : ℂ) = Complex.I * (k : ℂ) := by ring
        rw [hmul, mul_div_cancel_right₀ _ hc])
    have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (k : ℂ))) := by
      continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hper : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (k : ℂ)) = 1 := by
      have : Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    push_cast at hper
    simp [hper]

private theorem two_cos_eq_exp (t : ℝ) (x : ℕ) :
    ((2 * Real.cos (t * x) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) +
      Complex.exp (Complex.I * (t : ℂ) * (-(x : ℤ) : ℂ)) := by
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.cos, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  congr 1 <;> congr 1 <;> push_cast <;> ring

private theorem two_mul_choose_two_add (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  have hd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' hd]
  cases n with
  | zero => simp
  | succ k =>
      have : (k + 1) * k + (k + 1) = (k + 1) ^ 2 := by ring
      rw [h2]; simpa using this

private def symSupp (D : Finset ℕ) : Finset ℤ :=
  D.image (fun x : ℕ => (x : ℤ)) ∪ D.image (fun x : ℕ => -(x : ℤ))

private theorem symSupp_disjoint {D : Finset ℕ} (hpos : ∀ x ∈ D, 0 < x) :
    Disjoint (D.image (fun x : ℕ => (x : ℤ))) (D.image (fun x : ℕ => -(x : ℤ))) := by
  rw [disjoint_left]
  intro u h1 h2
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
  obtain ⟨b, hb, heq⟩ := mem_image.mp h2
  have := hpos a ha
  have := hpos b hb
  omega

private theorem zero_notMem_symSupp {D : Finset ℕ} (hpos : ∀ x ∈ D, 0 < x) :
    (0 : ℤ) ∉ symSupp D := by
  intro h
  simp only [symSupp, mem_union, mem_image] at h
  rcases h with ⟨a, ha, heq⟩ | ⟨a, ha, heq⟩ <;> (have := hpos a ha; omega)

private theorem symSupp_card {D : Finset ℕ} (hpos : ∀ x ∈ D, 0 < x) :
    (symSupp D).card = 2 * D.card := by
  rw [symSupp, card_union_of_disjoint (symSupp_disjoint hpos),
    card_image_of_injective _ (fun _ _ h => by omega),
    card_image_of_injective _ (fun _ _ h => by omega)]
  omega

private theorem poly_eq_exp_sum {D : Finset ℕ} (hpos : ∀ x ∈ D, 0 < x) (n : ℕ) (t : ℝ) :
    (((n : ℝ) + 2 * ∑ x ∈ D, Real.cos (t * x) : ℝ) : ℂ) =
      (n : ℂ) + ∑ u ∈ symSupp D, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) := by
  push_cast
  congr 1
  rw [symSupp, sum_union (symSupp_disjoint hpos),
    sum_image (fun _ _ _ _ h => by omega),
    sum_image (fun _ _ _ _ h => by omega),
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simpa using two_cos_eq_exp t x

private theorem sym_pair_zero_card {D : Finset ℕ} (hpos : ∀ x ∈ D, 0 < x) :
    ((symSupp D ×ˢ symSupp D).filter fun p => p.1 + p.2 = 0).card = 2 * D.card := by
  have heq : ((symSupp D ×ˢ symSupp D).filter fun p => p.1 + p.2 = 0).card = (symSupp D).card := by
    apply card_bij (fun p _ => p.1)
    · intro p hp; exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro p1 h1 p2 h2 heq
      have s1 := (mem_filter.mp h1).2
      have s2 := (mem_filter.mp h2).2
      exact Prod.ext heq (by omega)
    · intro u hu
      have hneg : -u ∈ symSupp D := by
        simp only [symSupp, mem_union, mem_image] at hu ⊢
        rcases hu with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
        · exact Or.inr ⟨a, ha, rfl⟩
        · exact Or.inl ⟨a, ha, by omega⟩
      exact ⟨(u, -u), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hneg⟩, by omega⟩, rfl⟩
  rw [heq, symSupp_card hpos]

private theorem sym_triple_zero_card {D : Finset ℕ} (hpos : ∀ x ∈ D, 0 < x) :
    (((symSupp D ×ˢ symSupp D) ×ˢ symSupp D).filter fun p => p.1.1 + p.1.2 + p.2 = 0).card =
      6 * ((D ×ˢ D).filter fun p => p.1 + p.2 ∈ D).card := by
  let S := symSupp D
  let T := (D ×ˢ D).filter fun p => p.1 + p.2 ∈ D
  let U := ((S ×ˢ S) ×ˢ S).filter fun p => p.1.1 + p.1.2 + p.2 = 0
  have hmem_pos : ∀ {u : ℤ}, u ∈ S → 0 < u → u.toNat ∈ D := by
    intro u hu hup
    simp only [S, symSupp, mem_union, mem_image] at hu
    rcases hu with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · simpa using ha
    · have := hpos a ha; omega
  have hmem_neg : ∀ {u : ℤ}, u ∈ S → u < 0 → (-u).toNat ∈ D := by
    intro u hu hun
    simp only [S, symSupp, mem_union, mem_image] at hu
    rcases hu with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · have := hpos a ha; omega
    · simpa using ha
  have hne0 : ∀ {u : ℤ}, u ∈ S → u ≠ 0 := fun hu h0 => zero_notMem_symSupp hpos (h0 ▸ hu)
  -- Partition U into 6 disjoint copies of T by sign pattern
  let P1 := U.filter fun p => 0 < p.1.1 ∧ 0 < p.1.2 ∧ p.2 < 0
  let P2 := U.filter fun p => 0 < p.1.1 ∧ p.1.2 < 0 ∧ 0 < p.2
  let P3 := U.filter fun p => p.1.1 < 0 ∧ 0 < p.1.2 ∧ 0 < p.2
  let N1 := U.filter fun p => p.1.1 < 0 ∧ p.1.2 < 0 ∧ 0 < p.2
  let N2 := U.filter fun p => p.1.1 < 0 ∧ 0 < p.1.2 ∧ p.2 < 0
  let N3 := U.filter fun p => 0 < p.1.1 ∧ p.1.2 < 0 ∧ p.2 < 0
  have hcover : U = ((P1 ∪ P2) ∪ P3) ∪ ((N1 ∪ N2) ∪ N3) := by
    ext ⟨⟨u, v⟩, w⟩
    simp only [U, P1, P2, P3, N1, N2, N3, mem_union, mem_filter]
    constructor
    · intro h
      have hu := hne0 (mem_product.mp (mem_product.mp h.1).1).1
      have hv := hne0 (mem_product.mp (mem_product.mp h.1).1).2
      have hw := hne0 (mem_product.mp h.1).2
      have hs := h.2
      rcases lt_or_gt_of_ne hu with h1 | h1 <;>
        rcases lt_or_gt_of_ne hv with h2 | h2 <;>
          rcases lt_or_gt_of_ne hw with h3 | h3
      · exfalso; linarith
      · exact Or.inr (Or.inl (Or.inl ⟨h, h1, h2, h3⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨h, h1, h2, h3⟩))
      · exact Or.inl (Or.inr ⟨h, h1, h2, h3⟩)
      · exact Or.inr (Or.inr ⟨h, h1, h2, h3⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨h, h1, h2, h3⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨h, h1, h2, h3⟩))
      · exfalso; linarith
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩)) <;> exact h
  have hbijP1 : P1.card = T.card := by
    apply card_bij (fun p _ => (p.1.1.toNat, p.1.2.toNat))
    · intro ⟨⟨u, v⟩, w⟩ hp
      obtain ⟨hU, hu, hv, hw⟩ := mem_filter.mp hp
      obtain ⟨hm, hs⟩ := mem_filter.mp hU
      have h1 := hmem_pos (mem_product.mp (mem_product.mp hm).1).1 hu
      have h2 := hmem_pos (mem_product.mp (mem_product.mp hm).1).2 hv
      have h3 := hmem_neg (mem_product.mp hm).2 hw
      refine mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, ?_⟩
      have hsum_nat : u.toNat + v.toNat = (-w).toNat := by
        have : ((u.toNat + v.toNat : ℕ) : ℤ) = ((-w).toNat : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg hu.le, Int.toNat_of_nonneg hv.le, Int.toNat_of_nonneg (by linarith)]; linarith
        exact_mod_cast this
      rwa [hsum_nat]
    · intro ⟨⟨u1, v1⟩, w1⟩ h1 ⟨⟨u2, v2⟩, w2⟩ h2 heq
      obtain ⟨hU1, hu1, hv1, hw1⟩ := mem_filter.mp h1
      obtain ⟨hU2, hu2, hv2, hw2⟩ := mem_filter.mp h2
      have s1 := (mem_filter.mp hU1).2
      have s2 := (mem_filter.mp hU2).2
      simp only [Prod.mk.injEq] at heq
      have eu : u1 = u2 := by
        have := congrArg (fun n : ℕ => (n : ℤ)) heq.1
        simpa [Int.toNat_of_nonneg hu1.le, Int.toNat_of_nonneg hu2.le] using this
      have ev : v1 = v2 := by
        have := congrArg (fun n : ℕ => (n : ℤ)) heq.2
        simpa [Int.toNat_of_nonneg hv1.le, Int.toNat_of_nonneg hv2.le] using this
      have ew : w1 = w2 := by dsimp at s1 s2; linarith
      exact Prod.ext (Prod.ext eu ev) ew
    · intro ⟨a, b⟩ hab
      obtain ⟨hp, hsum⟩ := mem_filter.mp hab
      obtain ⟨ha, hb⟩ := mem_product.mp hp
      refine ⟨(((a : ℤ), (b : ℤ)), -((a + b : ℕ) : ℤ)), ?_, by simp⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨mem_union_left _ (mem_image_of_mem _ ha), mem_union_left _ (mem_image_of_mem _ hb)⟩,
         mem_union_right _ (mem_image_of_mem _ hsum)⟩, by push_cast; ring⟩,
        by dsimp; exact_mod_cast hpos a ha, by dsimp; exact_mod_cast hpos b hb, by have := hpos a ha; have := hpos b hb; push_cast; omega⟩
  have hbij_swap1 : P2.card = P1.card := by
    apply card_bij (fun p _ => ((p.1.1, p.2), p.1.2))
    · rintro ⟨⟨u, v⟩, w⟩ hp
      obtain ⟨hU, hu, hv, hw⟩ := mem_filter.mp hp
      obtain ⟨hm, hs⟩ := mem_filter.mp hU
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨(mem_product.mp (mem_product.mp hm).1).1, (mem_product.mp hm).2⟩,
         (mem_product.mp (mem_product.mp hm).1).2⟩, by dsimp at hs ⊢; linarith⟩, hu, hw, hv⟩
    · rintro ⟨⟨u1, v1⟩, w1⟩ _ ⟨⟨u2, v2⟩, w2⟩ _ heq
      simp only [Prod.mk.injEq] at heq; exact Prod.ext (Prod.ext heq.1.1 heq.2) heq.1.2
    · rintro ⟨⟨u, v⟩, w⟩ hp
      obtain ⟨hU, hu, hv, hw⟩ := mem_filter.mp hp
      obtain ⟨hm, hs⟩ := mem_filter.mp hU
      exact ⟨((u, w), v), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨(mem_product.mp (mem_product.mp hm).1).1, (mem_product.mp hm).2⟩,
         (mem_product.mp (mem_product.mp hm).1).2⟩, by dsimp at hs ⊢; linarith⟩, hu, hw, hv⟩, rfl⟩
  have hbij_swap2 : P3.card = P1.card := by
    apply card_bij (fun p _ => ((p.2, p.1.2), p.1.1))
    · rintro ⟨⟨u, v⟩, w⟩ hp
      obtain ⟨hU, hu, hv, hw⟩ := mem_filter.mp hp
      obtain ⟨hm, hs⟩ := mem_filter.mp hU
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨(mem_product.mp hm).2, (mem_product.mp (mem_product.mp hm).1).2⟩,
         (mem_product.mp (mem_product.mp hm).1).1⟩, by dsimp at hs ⊢; linarith⟩, hw, hv, hu⟩
    · rintro ⟨⟨u1, v1⟩, w1⟩ _ ⟨⟨u2, v2⟩, w2⟩ _ heq
      simp only [Prod.mk.injEq] at heq; exact Prod.ext (Prod.ext heq.2 heq.1.2) heq.1.1
    · rintro ⟨⟨u, v⟩, w⟩ hp
      obtain ⟨hU, hu, hv, hw⟩ := mem_filter.mp hp
      obtain ⟨hm, hs⟩ := mem_filter.mp hU
      exact ⟨((w, v), u), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨(mem_product.mp hm).2, (mem_product.mp (mem_product.mp hm).1).2⟩,
         (mem_product.mp (mem_product.mp hm).1).1⟩, by dsimp at hs ⊢; linarith⟩, hw, hv, hu⟩, rfl⟩
  have hnegS : ∀ {u : ℤ}, u ∈ S → -u ∈ S := by
    intro u hu
    simp only [S, symSupp, mem_union, mem_image] at hu ⊢
    rcases hu with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
    · exact Or.inl ⟨a, ha, by omega⟩
  have hneg_bij : ∀ (f : (ℤ × ℤ) × ℤ → Prop) [DecidablePred f],
      (U.filter fun p => f ((-p.1.1, -p.1.2), -p.2)).card = (U.filter f).card := by
    intro f _
    apply card_bij (fun p _ => ((-p.1.1, -p.1.2), -p.2))
    · rintro ⟨⟨u, v⟩, w⟩ hp
      obtain ⟨hU, hf⟩ := mem_filter.mp hp
      obtain ⟨hm, hs⟩ := mem_filter.mp hU
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨hnegS (mem_product.mp (mem_product.mp hm).1).1,
         hnegS (mem_product.mp (mem_product.mp hm).1).2⟩,
         hnegS (mem_product.mp hm).2⟩, by dsimp at hs ⊢; linarith⟩, hf⟩
    · rintro ⟨⟨u1, v1⟩, w1⟩ _ ⟨⟨u2, v2⟩, w2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Prod.ext (neg_injective heq.1.1) (neg_injective heq.1.2)) (neg_injective heq.2)
    · rintro ⟨⟨u, v⟩, w⟩ hp
      obtain ⟨hU, hf⟩ := mem_filter.mp hp
      obtain ⟨hm, hs⟩ := mem_filter.mp hU
      refine ⟨((-u, -v), -w), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨hnegS (mem_product.mp (mem_product.mp hm).1).1,
         hnegS (mem_product.mp (mem_product.mp hm).1).2⟩,
         hnegS (mem_product.mp hm).2⟩, by dsimp at hs ⊢; linarith⟩, by simpa using hf⟩, by simp⟩
  have hN1 : N1.card = P1.card := by
    simpa [N1, P1] using hneg_bij (fun p => 0 < p.1.1 ∧ 0 < p.1.2 ∧ p.2 < 0)
  have hN2 : N2.card = P2.card := by
    simpa [N2, P2] using hneg_bij (fun p => 0 < p.1.1 ∧ p.1.2 < 0 ∧ 0 < p.2)
  have hN3 : N3.card = P3.card := by
    simpa [N3, P3] using hneg_bij (fun p => p.1.1 < 0 ∧ 0 < p.1.2 ∧ 0 < p.2)
  have hd : ∀ (A B : Finset ((ℤ × ℤ) × ℤ)), (∀ p ∈ A, ∀ q ∈ B, p ≠ q) → Disjoint A B :=
    fun A B h => disjoint_left.mpr fun p h1 h2 => h p h1 p h2 rfl
  change U.card = 6 * T.card
  rw [hcover,
    card_union_of_disjoint (by
      rw [disjoint_left]; rintro p hp1 hp2
      simp only [P1, P2, P3, N1, N2, N3, mem_union, mem_filter] at hp1 hp2; rcases hp1 with ((⟨_, a1, b1, c1⟩ | ⟨_, a1, b1, c1⟩) | ⟨_, a1, b1, c1⟩) <;> rcases hp2 with ((⟨_, a2, b2, c2⟩ | ⟨_, a2, b2, c2⟩) | ⟨_, a2, b2, c2⟩) <;> linarith),
    card_union_of_disjoint (by
      rw [disjoint_left]; rintro p hp1 hp2
      simp only [P1, P2, P3, mem_union, mem_filter] at hp1 hp2; rcases hp1 with (⟨_, a1, b1, c1⟩ | ⟨_, a1, b1, c1⟩) <;> obtain ⟨_, a2, b2, c2⟩ := hp2 <;> linarith),
    card_union_of_disjoint (by
      rw [disjoint_left]; rintro p hp1 hp2
      simp only [P1, P2, mem_filter] at hp1 hp2; linarith),
    card_union_of_disjoint (by
      rw [disjoint_left]; rintro p hp1 hp2
      simp only [N1, N2, N3, mem_union, mem_filter] at hp1 hp2; rcases hp1 with (⟨_, a1, b1, c1⟩ | ⟨_, a1, b1, c1⟩) <;> obtain ⟨_, a2, b2, c2⟩ := hp2 <;> linarith),
    card_union_of_disjoint (by
      rw [disjoint_left]; rintro p hp1 hp2
      simp only [N1, N2, mem_filter] at hp1 hp2; linarith),
    hN1, hN2, hN3, hbij_swap1, hbij_swap2, hbijP1]
  ring

private theorem avg_sum_exp (A : Finset ℤ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), ∑ u ∈ A, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) =
      if (0 : ℤ) ∈ A then (2 * Real.pi : ℂ) else 0 := by
  rw [intervalIntegral.integral_finset_sum (fun u _ => (by continuity : Continuous _).intervalIntegrable _ _)]
  simp_rw [avg_exp_int]
  simp [sum_ite_eq']

private theorem avg_sum_exp_pair (S : Finset ℤ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      (∑ u ∈ S, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) ^ 2) =
      (2 * Real.pi : ℂ) * ((S ×ˢ S).filter fun p => p.1 + p.2 = 0).card := by
  have heq : ∀ t : ℝ,
      (∑ u ∈ S, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) ^ 2 =
        ∑ p ∈ S ×ˢ S, Complex.exp (Complex.I * (t : ℂ) * ((p.1 + p.2 : ℤ) : ℂ)) := by
    intro t
    rw [sq, sum_mul_sum, sum_product]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [heq]
  rw [intervalIntegral.integral_finset_sum (fun p _ => (by continuity : Continuous _).intervalIntegrable _ _)]
  simp_rw [avg_exp_int]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]

private theorem avg_sum_exp_triple (S : Finset ℤ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      (∑ u ∈ S, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) ^ 3) =
      (2 * Real.pi : ℂ) * (((S ×ˢ S) ×ˢ S).filter fun p => p.1.1 + p.1.2 + p.2 = 0).card := by
  have heq : ∀ t : ℝ,
      (∑ u ∈ S, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) ^ 3 =
        ∑ p ∈ (S ×ˢ S) ×ˢ S, Complex.exp (Complex.I * (t : ℂ) * ((p.1.1 + p.1.2 + p.2 : ℤ) : ℂ)) := by
    intro t
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, sq, sum_mul_sum, sum_mul, sum_product, sum_product]
    simp_rw [sum_mul, mul_sum, ← Complex.exp_add]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    congr 1; push_cast; ring
  simp_rw [heq]
  rw [intervalIntegral.integral_finset_sum (fun p _ => (by continuity : Continuous _).intervalIntegrable _ _)]
  simp_rw [avg_exp_int]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]

theorem parseval_L2 (D : Finset ℕ) (n : ℕ) (hpos : ∀ x ∈ D, 0 < x) (hcard : D.card = n.choose 2) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), ((n : ℝ) + 2 * ∑ x ∈ D, Real.cos (t * x)) ^ 2) =
      2 * Real.pi * (2 * (n : ℝ) ^ 2 - (n : ℝ)) := by
  have hc : (((∫ t in (0 : ℝ)..(2 * Real.pi), ((n : ℝ) + 2 * ∑ x ∈ D, Real.cos (t * x)) ^ 2) : ℝ) : ℂ) =
      ((2 * Real.pi * (2 * (n : ℝ) ^ 2 - (n : ℝ)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpoly : ∀ t : ℝ,
        ((((n : ℝ) + 2 * ∑ x ∈ D, Real.cos (t * x)) ^ 2 : ℝ) : ℂ) =
          (n : ℂ) ^ 2 + 2 * (n : ℂ) * (∑ u ∈ symSupp D, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) +
          (∑ u ∈ symSupp D, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) ^ 2 := by
      intro t
      push_cast
      have := poly_eq_exp_sum hpos n t
      push_cast at this
      rw [this]; ring
    simp_rw [hpoly]
    have hc1 : IntervalIntegrable (fun _ : ℝ => (n : ℂ) ^ 2) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun t : ℝ =>
        2 * (n : ℂ) * ∑ u ∈ symSupp D, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) volume 0 (2 * Real.pi) :=
      (by continuity : Continuous _).intervalIntegrable _ _
    have hc3 : IntervalIntegrable (fun t : ℝ =>
        (∑ u ∈ symSupp D, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) ^ 2) volume 0 (2 * Real.pi) :=
      (by continuity : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hc1.add hc2) hc3,
      intervalIntegral.integral_add hc1 hc2,
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      avg_sum_exp, if_neg (zero_notMem_symSupp hpos),
      avg_sum_exp_pair, sym_pair_zero_card hpos, hcard]
    have hch : 2 * n.choose 2 + n = n ^ 2 := two_mul_choose_two_add n
    have hchR : 2 * ((n.choose 2 : ℕ) : ℝ) + (n : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast hch
    push_cast at hchR ⊢
    have hchC : 2 * ((n.choose 2 : ℕ) : ℂ) + (n : ℂ) = (n : ℂ) ^ 2 := by exact_mod_cast hch
    simp only [sub_zero, Complex.real_smul, mul_zero, add_zero, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination (2 * (Real.pi : ℂ)) * hchC
  exact_mod_cast hc

theorem moment_L3 (D : Finset ℕ) (n : ℕ) (hpos : ∀ x ∈ D, 0 < x) (hcard : D.card = n.choose 2) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), ((n : ℝ) + 2 * ∑ x ∈ D, Real.cos (t * x)) ^ 3) =
      2 * Real.pi * (4 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 +
        6 * (((D ×ˢ D).filter fun p => p.1 + p.2 ∈ D).card : ℝ)) := by
  have hc : (((∫ t in (0 : ℝ)..(2 * Real.pi), ((n : ℝ) + 2 * ∑ x ∈ D, Real.cos (t * x)) ^ 3) : ℝ) : ℂ) =
      ((2 * Real.pi * (4 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 +
        6 * (((D ×ˢ D).filter fun p => p.1 + p.2 ∈ D).card : ℝ)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpoly : ∀ t : ℝ,
        ((((n : ℝ) + 2 * ∑ x ∈ D, Real.cos (t * x)) ^ 3 : ℝ) : ℂ) =
          (n : ℂ) ^ 3 +
          3 * (n : ℂ) ^ 2 * (∑ u ∈ symSupp D, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) +
          3 * (n : ℂ) * (∑ u ∈ symSupp D, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) ^ 2 +
          (∑ u ∈ symSupp D, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) ^ 3 := by
      intro t
      push_cast
      have := poly_eq_exp_sum hpos n t
      push_cast at this
      rw [this]; ring
    simp_rw [hpoly]
    have hc1 : IntervalIntegrable (fun _ : ℝ => (n : ℂ) ^ 3) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun t : ℝ =>
        3 * (n : ℂ) ^ 2 * ∑ u ∈ symSupp D, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) volume 0 (2 * Real.pi) :=
      (by continuity : Continuous _).intervalIntegrable _ _
    have hc3 : IntervalIntegrable (fun t : ℝ =>
        3 * (n : ℂ) * (∑ u ∈ symSupp D, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) ^ 2) volume 0 (2 * Real.pi) :=
      (by continuity : Continuous _).intervalIntegrable _ _
    have hc4 : IntervalIntegrable (fun t : ℝ =>
        (∑ u ∈ symSupp D, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) ^ 3) volume 0 (2 * Real.pi) :=
      (by continuity : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((hc1.add hc2).add hc3) hc4,
      intervalIntegral.integral_add (hc1.add hc2) hc3,
      intervalIntegral.integral_add hc1 hc2,
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      avg_sum_exp, if_neg (zero_notMem_symSupp hpos),
      avg_sum_exp_pair, sym_pair_zero_card hpos,
      avg_sum_exp_triple, sym_triple_zero_card hpos, hcard]
    have hch : 2 * n.choose 2 + n = n ^ 2 := two_mul_choose_two_add n
    have hchC : 2 * ((n.choose 2 : ℕ) : ℂ) + (n : ℂ) = (n : ℂ) ^ 2 := by exact_mod_cast hch
    push_cast
    simp only [sub_zero, Complex.real_smul, mul_zero, add_zero, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination (2 * (Real.pi : ℂ)) * (3 * (n : ℂ)) * hchC
  exact_mod_cast hc

theorem choose_three_mul_six (n : ℕ) : 6 * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have hnat : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at h
    calc 6 * n.choose 3 = (3 * (2 * (1 * 1))) * n.choose 3 := by norm_num
      _ = (n - 2) * ((n - 1) * (n * 1)) := h.symm
      _ = n * (n - 1) * (n - 2) := by ring
  cases n with
  | zero => simp
  | succ a =>
    cases a with
    | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < 3)]
    | succ b =>
      have hcast : ((6 * (b + 2).choose 3 : ℕ) : ℝ) = (((b + 2) * (b + 1) * b : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢
      have : (↑b + 1 + 1 - 1 : ℝ) = ↑b + 1 := by ring
      have : (↑b + 1 + 1 - 2 : ℝ) = ↑b := by ring
      nlinarith

end OMA.Erdos41MomentHelp

namespace OMA.R_Erdos41_erdos_41_R2_H2_R2_H2_R1

open Finset MeasureTheory OMA.Erdos41MomentHelp

/-- Exact `L^3` cosine-polynomial extremal problem for scaling `d = 1` and `C ≥ 1`,
with exact `L^2` Parseval identity, upper bound `F n t ≤ n ^ 2`, step cardinality `n`,
and triple-count monotonicity. -/
def H1 : Prop :=
  ∀ C K : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ D : ℕ → Finset ℕ,
    let F := fun (n : ℕ) (t : ℝ) => (n : ℝ) + 2 * ∑ x ∈ D n, Real.cos (t * x)
    (∀ n < N, D n ⊆ D (n + 1)) →
    (∀ n ≤ N, (D n).card = n.choose 2) →
    (∀ n < N, (D (n + 1) \ D n).card = n) →
    (∀ n ≤ N, ∀ x ∈ D n, 0 < x ∧ x ≤ n ^ 3) →
    (∀ n ≤ N, ∀ k ≥ K, ((D n).filter fun x => x ≤ k ^ 3).card ≤ C * k ^ 2) →
    (∀ n ≤ N, ∀ t, 0 ≤ F n t ∧ F n t ≤ (n : ℝ) ^ 2) →
    (∀ n ≤ N, (∫ t in (0 : ℝ)..(2 * Real.pi), (F n t) ^ 2) =
      2 * Real.pi * (2 * (n : ℝ) ^ 2 - (n : ℝ))) →
    (∀ n < N, ∀ t, (F (n + 1) t - F n t - 1) ^ 2 ≤ 4 * F n t) →
    (∀ n < N,
      (∫ t in (0 : ℝ)..(2 * Real.pi), (F n t) ^ 3) +
        2 * Real.pi * (4 * ((n + 1 : ℕ) : ℝ) ^ 3 - 3 * ((n + 1 : ℕ) : ℝ) ^ 2 -
          (4 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2)) ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi), (F (n + 1) t) ^ 3) →
    ∃ n ≤ N, 2 * Real.pi * (6 * (n : ℝ) ^ 3 - 9 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) <
      ∫ t in (0 : ℝ)..(2 * Real.pi), (F n t) ^ 3

/-- Exact `L^3` cosine-polynomial extremal problem for scaling `2 ≤ d` and `C ≥ 1`,
with the same strengthened analytic and combinatorial invariants. -/
def H2 : Prop :=
  ∀ d C K : ℕ, 2 ≤ d → 1 ≤ C → ∃ N : ℕ, ∀ D : ℕ → Finset ℕ,
    let F := fun (n : ℕ) (t : ℝ) => (n : ℝ) + 2 * ∑ x ∈ D n, Real.cos (t * x)
    (∀ n < N, D n ⊆ D (n + 1)) →
    (∀ n ≤ N, (D n).card = n.choose 2) →
    (∀ n < N, (D (n + 1) \ D n).card = n) →
    (∀ n ≤ N, ∀ x ∈ D n, 0 < x ∧ x ≤ (d * n) ^ 3) →
    (∀ n ≤ N, ∀ k ≥ K, ((D n).filter fun x => x ≤ k ^ 3).card ≤ C * k ^ 2) →
    (∀ n ≤ N, ∀ t, 0 ≤ F n t ∧ F n t ≤ (n : ℝ) ^ 2) →
    (∀ n ≤ N, (∫ t in (0 : ℝ)..(2 * Real.pi), (F n t) ^ 2) =
      2 * Real.pi * (2 * (n : ℝ) ^ 2 - (n : ℝ))) →
    (∀ n < N, ∀ t, (F (n + 1) t - F n t - 1) ^ 2 ≤ 4 * F n t) →
    (∀ n < N, ((D n ×ˢ D n).filter fun p => p.1 + p.2 ∈ D n).card ≤
      ((D (n + 1) ×ˢ D (n + 1)).filter fun p => p.1 + p.2 ∈ D (n + 1)).card) →
    ∃ n ≤ N, 2 * Real.pi * (6 * (n : ℝ) ^ 3 - 9 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) <
      ∫ t in (0 : ℝ)..(2 * Real.pi), (F n t) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos41_erdos_41_R2_H2_R2.H2 := by
  intro h1 h2 d C K hd
  by_cases hC0 : C = 0
  · subst hC0
    refine ⟨max K 2, ?_⟩
    intro D
    dsimp only
    intro _ hcard hbnd hpre _ _
    exfalso
    let n := max K 2
    have hcardn : (D n).card = n.choose 2 := hcard n (le_refl _)
    have hpos_card : 0 < (D n).card := by
      rw [hcardn]
      exact Nat.choose_pos (le_max_right K 2)
    let k := d * n
    have hk : K ≤ k := (le_max_left K 2).trans (Nat.le_mul_of_pos_left n hd)
    have hfilt : ((D n).filter fun x => x ≤ k ^ 3) = D n :=
      filter_true_of_mem fun x hx => (hbnd n (le_refl _) x hx).2
    have hle := hpre n (le_refl _) k hk
    rw [hfilt, zero_mul] at hle
    omega
  have hC1 : 1 ≤ C := by omega
  have hconcl_equiv : ∀ (D : ℕ → Finset ℕ) (n : ℕ),
      (∀ x ∈ D n, 0 < x) → (D n).card = n.choose 2 →
      2 * Real.pi * (6 * (n : ℝ) ^ 3 - 9 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) <
        (∫ t in (0 : ℝ)..(2 * Real.pi), ((n : ℝ) + 2 * ∑ x ∈ D n, Real.cos (t * x)) ^ 3) →
      2 * n.choose 3 < ((D n ×ˢ D n).filter fun p => p.1 + p.2 ∈ D n).card := by
    intro D n hpos hc hlt
    rw [moment_L3 (D n) n hpos hc] at hlt
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 := lt_of_mul_lt_mul_left hlt hpi.le
    have hch := choose_three_mul_six n
    have hR : (2 * n.choose 3 : ℝ) < (((D n ×ˢ D n).filter fun p => p.1 + p.2 ∈ D n).card : ℝ) := by
      nlinarith [hch, h1]
    exact_mod_cast hR
  have hupper : ∀ (D : ℕ → Finset ℕ) (n : ℕ),
      (D n).card = n.choose 2 → ∀ t : ℝ,
      (n : ℝ) + 2 * ∑ x ∈ D n, Real.cos (t * x) ≤ (n : ℝ) ^ 2 := by
    intro D n hc t
    have hsum : ∑ x ∈ D n, Real.cos (t * x) ≤ ((D n).card : ℝ) := by
      calc ∑ x ∈ D n, Real.cos (t * x)
          ≤ ∑ _x ∈ D n, (1 : ℝ) := sum_le_sum fun x _ => Real.cos_le_one _
        _ = ((D n).card : ℝ) := by simp
    have hch : 2 * n.choose 2 + n = n ^ 2 := two_mul_choose_two_add n
    have hchR : 2 * ((n.choose 2 : ℕ) : ℝ) + (n : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast hch
    rw [hc] at hsum
    linarith
  have hstep_card : ∀ (D : ℕ → Finset ℕ) (n : ℕ),
      D n ⊆ D (n + 1) → (D n).card = n.choose 2 → (D (n + 1)).card = (n + 1).choose 2 →
      (D (n + 1) \ D n).card = n := by
    intro D n hsub hc1 hc2
    rw [card_sdiff_of_subset hsub, hc1, hc2, show (2 : ℕ) = 1 + 1 by rfl,
      Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_sub_cancel]
  have hT_mono : ∀ (D : ℕ → Finset ℕ) (n : ℕ), D n ⊆ D (n + 1) →
      ((D n ×ˢ D n).filter fun p => p.1 + p.2 ∈ D n).card ≤
      ((D (n + 1) ×ˢ D (n + 1)).filter fun p => p.1 + p.2 ∈ D (n + 1)).card := by
    intro D n hsub
    apply card_le_card
    intro p hp
    obtain ⟨hm, hs⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hsub h1, hsub h2⟩, hsub hs⟩
  by_cases hd1 : d = 1
  · subst hd1
    obtain ⟨N, hN⟩ := h1 C K hC1
    refine ⟨N, ?_⟩
    intro D
    dsimp only
    intro hsub hcard hbnd hpre hnn hstep
    obtain ⟨n, hn, hlt⟩ := hN D hsub hcard
      (fun n hlt => hstep_card D n (hsub n hlt) (hcard n hlt.le) (hcard (n + 1) hlt))
      (fun n hn x hx => by simpa using hbnd n hn x hx)
      hpre
      (fun n hn t => ⟨hnn n hn t, hupper D n (hcard n hn) t⟩)
      (fun n hn => parseval_L2 (D n) n (fun x hx => (hbnd n hn x hx).1) (hcard n hn))
      hstep
      (fun n hlt => by
        rw [moment_L3 (D n) n (fun x hx => (hbnd n hlt.le x hx).1) (hcard n hlt.le),
            moment_L3 (D (n + 1)) (n + 1) (fun x hx => (hbnd (n + 1) hlt x hx).1) (hcard (n + 1) hlt)]
        have hm : (((D n ×ˢ D n).filter fun p => p.1 + p.2 ∈ D n).card : ℝ) ≤
            (((D (n + 1) ×ˢ D (n + 1)).filter fun p => p.1 + p.2 ∈ D (n + 1)).card : ℝ) := by
          exact_mod_cast hT_mono D n (hsub n hlt)
        nlinarith [Real.pi_pos])
    exact ⟨n, hn, hconcl_equiv D n (fun x hx => (hbnd n hn x hx).1) (hcard n hn) hlt⟩
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨N, hN⟩ := h2 d C K hd2 hC1
    refine ⟨N, ?_⟩
    intro D
    dsimp only
    intro hsub hcard hbnd hpre hnn hstep
    obtain ⟨n, hn, hlt⟩ := hN D hsub hcard
      (fun n hlt => hstep_card D n (hsub n hlt) (hcard n hlt.le) (hcard (n + 1) hlt))
      hbnd hpre
      (fun n hn t => ⟨hnn n hn t, hupper D n (hcard n hn) t⟩)
      (fun n hn => parseval_L2 (D n) n (fun x hx => (hbnd n hn x hx).1) (hcard n hn))
      hstep
      (fun n hlt => hT_mono D n (hsub n hlt))
    exact ⟨n, hn, hconcl_equiv D n (fun x hx => (hbnd n hn x hx).1) (hcard n hn) hlt⟩

end OMA.R_Erdos41_erdos_41_R2_H2_R2_H2_R1
