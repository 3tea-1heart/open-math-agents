import OMAReductions.R_oeis_a000009_R10_H1_R1_H1_R1

-- Credit: @ordinarybob

namespace OMA.P_oeis_a000009_R10_H1_R1_H1_R1_H1

open scoped BigOperators
open OMA.S_oeis_a000009
open OMA.R_oeis_a000009_R10

/-! ## Section 0: Elementary Real Analysis Helpers -/

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x ∈ Set.Icc 0 b, HasDerivAt f (f' x) x)
    (h0 : 0 ≤ f 0) (hd : ∀ x ∈ Set.Icc 0 b, 0 ≤ f' x) :
    ∀ x ∈ Set.Icc 0 b, 0 ≤ f x := by
  have hcont : ContinuousOn f (Set.Icc 0 b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 b)) := fun x hx =>
    (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Set.Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hcont hdiff fun x hx => by
      rw [(hf x (interior_subset hx)).deriv]
      exact hd x (interior_subset hx)
  intro x hx
  exact h0.trans (hmono ⟨le_rfl, hb⟩ hx hx.1)

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
  have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (c * t)) (c * Real.exp (c * x)) x := by
  have h := (Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id x).const_mul c)
  exact h.congr_deriv (by ring)

private lemma exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have h := nonneg_of_deriv_nonneg (f := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x))
    (f' := fun x => -1 + x + Real.exp (-x)) hu
    (fun x _ => by
      have h1 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
      exact (h1.sub (hasDerivAt_exp_neg x)).congr_deriv (by ring))
    (by norm_num)
    (fun x _ => by linarith [Real.add_one_le_exp (-x)])
    u ⟨hu, le_rfl⟩
  linarith

private lemma exp_neg_ge_cubic {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  have h := nonneg_of_deriv_nonneg (f := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
    (f' := fun x => -Real.exp (-x) + 1 - x + x ^ 2 / 2) hu
    (fun x _ => by
      have h2 := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const (2 : ℝ))).sub ((hasDerivAt_pow 3 x).div_const (6 : ℝ))
      exact ((hasDerivAt_exp_neg x).sub h2).congr_deriv (by ring))
    (by norm_num)
    (fun x hx => by linarith [exp_neg_le_quad hx.1])
    u ⟨hu, le_rfl⟩
  linarith

private lemma exp_le_quad_small {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 10) :
    Real.exp y ≤ 1 + y + 3 / 5 * y ^ 2 := by
  have h := nonneg_of_deriv_nonneg (f := fun x => 1 + x + 3 / 5 * x ^ 2 - Real.exp x)
    (f' := fun x => 1 + 6 / 5 * x - Real.exp x) hy0
    (fun x _ => by
      have h1 := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).const_mul (3 / 5 : ℝ))
      exact (h1.sub (Real.hasDerivAt_exp x)).congr_deriv (by ring))
    (by norm_num)
    (fun x hx => by
      have hx1 : x ≤ 1 / 10 := hx.2.trans hy1
      have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have hpos : 0 < 1 - x := by linarith
      have hexp : Real.exp x ≤ 1 / (1 - x) := by
        rw [le_div_iff₀ hpos]
        have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
        linarith
      have hrat : 1 / (1 - x) ≤ 1 + 6 / 5 * x := by
        rw [div_le_iff₀ hpos]
        nlinarith [hx.1]
      linarith)
    y ⟨hy0, le_rfl⟩
  linarith

private lemma log_one_add_le_five {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 - Real.log (1 + t))
    (f' := fun t => 1 - t + t ^ 2 - t ^ 3 + t ^ 4 - 1 / (1 + t)) hx
    (fun t ht => by
      have h1 := ((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 3 t).div_const 3)).sub ((hasDerivAt_pow 4 t).div_const 4)).add
        ((hasDerivAt_pow 5 t).div_const 5)
      have hpos : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
      have h2 := (Real.hasDerivAt_log hpos).comp t
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t))
      exact (h1.sub h2).congr_deriv (by rw [one_div]; ring))
    (by norm_num)
    (fun t ht => by
      have hpos : 0 < 1 + t := by linarith [ht.1]
      have hEq : 1 - t + t ^ 2 - t ^ 3 + t ^ 4 - 1 / (1 + t) = t ^ 5 / (1 + t) := by
        field_simp; ring
      rw [hEq]
      exact div_nonneg (pow_nonneg ht.1 5) hpos.le)
    x ⟨hx, le_rfl⟩
  linarith

private lemma exp_ge_e6 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_ge_e10 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
      x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 + x ^ 10 / 3628800 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 11
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := exp_neg_ge_cubic (u := 1) (by norm_num)
  have h1 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  linarith

private lemma part3_num_lb {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    2 - 3 * y ^ 2 ≤ 3 * Real.exp (-y) - Real.exp (-3 * y) := by
  have hd3 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ -3 * Real.exp (-x) + 27 * Real.exp (-3 * x) := fun x hx => by
    have h1 : Real.exp (2 * x) ≤ 9 := by
      calc Real.exp (2 * x) ≤ Real.exp (2 * 1) := Real.exp_le_exp.mpr (by linarith [hx.2])
        _ = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
        _ ≤ 3 * 3 := mul_le_mul exp_one_le_three exp_one_le_three (Real.exp_pos 1).le (by norm_num)
        _ = 9 := by norm_num
    have h2 : Real.exp (-x) = Real.exp (-3 * x) * Real.exp (2 * x) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]
    nlinarith [Real.exp_pos (-3 * x)]
  have hd2 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ 3 * Real.exp (-x) - 9 * Real.exp (-3 * x) + 6 :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun x _ =>
        ((((hasDerivAt_exp_neg x).const_mul 3).sub ((hasDerivAt_exp_mul (-3) x).const_mul 9)).add
          (hasDerivAt_const x (6 : ℝ))).congr_deriv (by ring))
      (by norm_num) hd3
  have hd1 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ -3 * Real.exp (-x) + 3 * Real.exp (-3 * x) + 6 * x :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun x _ =>
        ((((hasDerivAt_exp_neg x).const_mul (-3 : ℝ)).add ((hasDerivAt_exp_mul (-3) x).const_mul 3)).add
          ((hasDerivAt_id x).const_mul 6)).congr_deriv (by ring))
      (by norm_num) hd2
  have hd0 := nonneg_of_deriv_nonneg
    (f := fun x => 3 * Real.exp (-x) - Real.exp (-3 * x) - (2 - 3 * x ^ 2))
    (f' := fun x => -3 * Real.exp (-x) + 3 * Real.exp (-3 * x) + 6 * x) (by norm_num)
    (fun x _ =>
      ((((hasDerivAt_exp_neg x).const_mul 3).sub (hasDerivAt_exp_mul (-3) x)).sub
        ((hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 3))).congr_deriv (by ring))
    (by norm_num) hd1 y ⟨hy0, hy1⟩
  linarith

private lemma exp_add_exp_neg_le_three {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 9 / 10) :
    Real.exp y + Real.exp (-y) ≤ 3 := by
  have hmono : Real.exp y + Real.exp (-y) ≤ Real.exp (9 / 10) + Real.exp (-(9 / 10)) := by
    have h := nonneg_of_deriv_nonneg (f := fun x => Real.exp (9 / 10) + Real.exp (-(9 / 10)) -
        (Real.exp (9 / 10 - x) + Real.exp (-(9 / 10 - x))))
      (f' := fun x => Real.exp (9 / 10 - x) - Real.exp (-(9 / 10 - x))) (b := 9 / 10) (by norm_num)
      (fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => 9 / 10 - t) (-1) x :=
          ((hasDerivAt_const x (9 / 10 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
        have ha := (Real.hasDerivAt_exp (9 / 10 - x)).comp x h1
        have hb := (Real.hasDerivAt_exp (-(9 / 10 - x))).comp x h1.neg
        exact ((hasDerivAt_const x (Real.exp (9 / 10) + Real.exp (-(9 / 10)))).sub
          (ha.add hb)).congr_deriv (by ring))
      (by ring_nf; norm_num)
      (fun x hx => by
        have hge : -(9 / 10 - x) ≤ 9 / 10 - x := by linarith [hx.2]
        linarith [Real.exp_le_exp.mpr hge])
      (9 / 10 - y) ⟨by linarith, by linarith⟩
    have hsub : 9 / 10 - (9 / 10 - y) = y := by ring
    rw [hsub] at h
    linarith
  have hneg : Real.exp (-(9 / 10 : ℝ)) ≤ 505 / 1000 := by
    have := exp_neg_le_quad (u := 9 / 10) (by norm_num)
    linarith
  have hhalf : (636 / 1000 : ℝ) ≤ Real.exp (-(9 / 20 : ℝ)) := by
    have := exp_neg_ge_cubic (u := 9 / 20) (by norm_num)
    linarith
  have hpos_half : Real.exp (9 / 20 : ℝ) ≤ 1000 / 636 := by
    have h2 := mul_le_mul_of_nonneg_left hhalf (Real.exp_pos (9 / 20)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    linarith
  have hpos : Real.exp (9 / 10 : ℝ) ≤ (1000 / 636) ^ 2 := by
    have hsq : Real.exp (9 / 10 : ℝ) = Real.exp (9 / 20) * Real.exp (9 / 20) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsq, sq]
    exact mul_le_mul hpos_half hpos_half (Real.exp_pos _).le (by norm_num)
  have hnum : (1000 / 636 : ℝ) ^ 2 + 505 / 1000 ≤ 3 := by norm_num
  linarith

private lemma part3_den_ub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 9 / 10) :
    Real.exp y - Real.exp (-y) ≤ 2 * y + y ^ 3 / 2 := by
  have hd3 : ∀ x ∈ Set.Icc (0 : ℝ) (9 / 10), 0 ≤ 3 - (Real.exp x + Real.exp (-x)) :=
    fun x hx => by linarith [exp_add_exp_neg_le_three hx.1 hx.2]
  have hd2 : ∀ x ∈ Set.Icc (0 : ℝ) (9 / 10), 0 ≤ 3 * x - (Real.exp x - Real.exp (-x)) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun x _ =>
        (((hasDerivAt_id x).const_mul 3).sub ((Real.hasDerivAt_exp x).sub
          (hasDerivAt_exp_neg x))).congr_deriv (by ring))
      (by norm_num) hd3
  have hd1 : ∀ x ∈ Set.Icc (0 : ℝ) (9 / 10),
      0 ≤ 2 + 3 / 2 * x ^ 2 - (Real.exp x + Real.exp (-x)) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun x _ =>
        (((hasDerivAt_const x (2 : ℝ)).add ((hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ))).sub
          ((Real.hasDerivAt_exp x).add (hasDerivAt_exp_neg x))).congr_deriv (by ring))
      (by norm_num) hd2
  have hd0 := nonneg_of_deriv_nonneg
    (f := fun x => 2 * x + x ^ 3 / 2 - (Real.exp x - Real.exp (-x)))
    (f' := fun x => 2 + 3 / 2 * x ^ 2 - (Real.exp x + Real.exp (-x))) (by norm_num)
    (fun x _ =>
      ((((hasDerivAt_id x).const_mul 2).add ((hasDerivAt_pow 3 x).div_const 2)).sub
        ((Real.hasDerivAt_exp x).sub (hasDerivAt_exp_neg x))).congr_deriv (by ring))
    (by norm_num) hd1 y ⟨hy0, hy1⟩
  linarith

private lemma one_add_mul_exp_neg_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (1 + b) * Real.exp (-b) ≤ (1 + a) * Real.exp (-a) := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t => (1 + a) * Real.exp (-a) - (1 + (a + t)) * Real.exp (-(a + t)))
    (f' := fun t => (a + t) * Real.exp (-(a + t)))
    (b := b - a) (by linarith)
    (fun t _ => by
      have hlin : HasDerivAt (fun s : ℝ => a + s) 1 t :=
        ((hasDerivAt_const t a).add (hasDerivAt_id t)).congr_deriv (by ring)
      have h1 : HasDerivAt (fun s : ℝ => 1 + (a + s)) 1 t :=
        ((hasDerivAt_const t (1 : ℝ)).add hlin).congr_deriv (by ring)
      have hneg : HasDerivAt (fun s : ℝ => -(a + s)) (-1) t :=
        ((hasDerivAt_neg (a + t)).comp t hlin).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(a + s))) (-Real.exp (-(a + t))) t :=
        hneg.exp.congr_deriv (by ring)
      exact ((hasDerivAt_const t ((1 + a) * Real.exp (-a))).sub (h1.mul h2)).congr_deriv (by ring))
    (by ring_nf; norm_num)
    (fun t ht => mul_nonneg (by linarith [ht.1]) (Real.exp_pos _).le)
    (b - a) ⟨by linarith, le_rfl⟩
  have heq : a + (b - a) = b := by ring
  rw [heq] at h
  linarith

/-! ## Section 1: Odd-Part Partition Combinatorics -/

private def q (n : ℕ) : ℕ := strictPartitionCount n

private def oddGe3 (n : ℕ) : Finset n.Partition :=
  (Nat.Partition.odds n).filter (fun p => ∀ a ∈ p.parts, 3 ≤ a)

private def d (n : ℕ) : ℕ := (oddGe3 n).card

private def omegaPart {n : ℕ} (p : n.Partition) : ℕ := p.parts.toFinset.card

private lemma q_eq_card_odds (n : ℕ) : q n = (Nat.Partition.odds n).card := by
  unfold q strictPartitionCount
  exact (Nat.Partition.card_odds_eq_card_distincts n).symm

private lemma mem_odds_iff {n : ℕ} {p : n.Partition} :
    p ∈ Nat.Partition.odds n ↔ ∀ a ∈ p.parts, Odd a := by
  simp [Nat.Partition.odds, Nat.Partition.restricted, Nat.odd_iff]

private lemma mem_oddGe3 {n : ℕ} {p : n.Partition} :
    p ∈ oddGe3 n ↔ (∀ a ∈ p.parts, Odd a) ∧ (∀ a ∈ p.parts, 3 ≤ a) := by
  simp only [oddGe3, Finset.mem_filter, mem_odds_iff]

private lemma q_succ_eq (n : ℕ) : q (n + 1) = q n + d (n + 1) := by
  rw [q_eq_card_odds, q_eq_card_odds]
  have hsplit : (Nat.Partition.odds (n + 1)).card =
      ((Nat.Partition.odds (n + 1)).filter (fun p => (1 : ℕ) ∈ p.parts)).card +
      ((Nat.Partition.odds (n + 1)).filter (fun p => ¬ (1 : ℕ) ∈ p.parts)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq]
  rw [hsplit]
  congr 1
  · refine Finset.card_bij'
      (fun p hp => Nat.Partition.partitionWithPartEquiv (by decide) (by omega)
        ⟨p, (Finset.mem_filter.1 hp).2⟩)
      (fun r _ => ((Nat.Partition.partitionWithPartEquiv (n := n + 1) (a := 1)
        (by decide) (by omega)).symm r).1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_odds_iff]
      intro a ha
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at ha
      exact (mem_odds_iff.1 (Finset.mem_filter.1 hp).1) a (Multiset.mem_of_mem_erase ha)
    · intro r hr
      rw [Finset.mem_filter, mem_odds_iff,
        Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
      refine ⟨fun a ha => ?_, Multiset.mem_cons_self _ _⟩
      rcases Multiset.mem_cons.1 ha with rfl | h
      · exact ⟨0, by norm_num⟩
      · exact (mem_odds_iff.1 hr) a h
    · intro p hp; simp
    · intro r hr; simp
  · unfold d oddGe3
    congr 1
    ext p
    simp only [Finset.mem_filter, mem_odds_iff]
    constructor
    · rintro ⟨hodd, hnot1⟩
      refine ⟨hodd, fun a ha => ?_⟩
      have hpos := p.parts_pos ha
      have hne : a ≠ 1 := fun h => hnot1 (h ▸ ha)
      rcases hodd a ha with ⟨k, rfl⟩
      omega
    · rintro ⟨hodd, hge3⟩
      exact ⟨hodd, fun h1 => by have := hge3 1 h1; omega⟩

private lemma q_eq_sum_d (n : ℕ) : q n = ∑ m ∈ Finset.range (n + 1), d m := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, q_eq_card_odds]
    change (Nat.Partition.odds 0).card = (oddGe3 0).card
    refine congrArg Finset.card ?_
    ext p
    simp only [oddGe3, Finset.mem_filter, iff_self_and]
    intro _ a ha
    have hle : a ≤ p.parts.sum := Multiset.le_sum_of_mem ha
    have hpos := p.parts_pos ha
    rw [p.parts_sum] at hle
    omega
  | succ n ih =>
    rw [q_succ_eq, Finset.sum_range_succ, ih]

private lemma d_eq_q_sub (n : ℕ) (hn : 1 ≤ n) : d n = q n - q (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    have h := q_succ_eq m
    simp only [Nat.add_sub_cancel]
    omega

private lemma d_pos_of_five_le {n : ℕ} (hn : 5 ≤ n) : 0 < d n := by
  unfold d
  rw [Finset.card_pos]
  by_cases hodd : Odd n
  · refine ⟨⟨{n}, fun {a} ha => ?_, by simp⟩, ?_⟩
    · simp only [Multiset.mem_singleton] at ha; omega
    · rw [mem_oddGe3]
      refine ⟨fun a ha => ?_, fun a ha => ?_⟩
      · simp only [Multiset.mem_singleton] at ha; rwa [ha]
      · simp only [Multiset.mem_singleton] at ha; omega
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    rcases heven with ⟨k, rfl⟩
    have hodd3 : Odd (k + k - 3) := ⟨k - 2, by omega⟩
    refine ⟨⟨3 ::ₘ {k + k - 3}, fun {a} ha => ?_, ?_⟩, ?_⟩
    · simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> omega
    · simp only [Multiset.sum_cons, Multiset.sum_singleton]
      omega
    · rw [mem_oddGe3]
      refine ⟨fun a ha => ?_, fun a ha => ?_⟩
      · simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact ⟨1, by norm_num⟩
        · exact hodd3
      · simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> omega

private lemma q_strictMono_four : ∀ {a b : ℕ}, 4 ≤ a → a < b → q a < q b := by
  intro a b ha hab
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep : q b < q (b + 1) := by
      rw [q_succ_eq]
      have := d_pos_of_five_le (n := b + 1) (by omega)
      omega
    by_cases h : a = b
    · rwa [h]
    · exact (ih (by omega)).trans hstep

private lemma q_mono : Monotone q := by
  intro a b hab
  rw [q_eq_sum_d, q_eq_sum_d]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

private lemma d_le_d_add_three (m : ℕ) : d m ≤ d (m + 3) := by
  unfold d
  refine Finset.card_le_card_of_injOn
    (fun p => ((Nat.Partition.partitionWithPartEquiv (n := m + 3) (a := 3)
      (by decide) (by omega)).symm p).1) ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, mem_oddGe3] at hp ⊢
    rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rcases Multiset.mem_cons.1 ha with rfl | h
      · exact ⟨1, by norm_num⟩
      · exact hp.1 a h
    · rcases Multiset.mem_cons.1 ha with rfl | h
      · omega
      · exact hp.2 a h
  · intro p₁ _ p₂ _ heq
    have hparts := congrArg Nat.Partition.parts heq
    simp only [Nat.Partition.partitionWithPartEquiv_symm_apply_parts,
      Multiset.cons_inj_right] at hparts
    exact Nat.Partition.ext hparts

private def oddParts (n : ℕ) : Finset ℕ :=
  (Finset.Icc 3 n).filter Odd

private lemma distinct_parts_sum (n : ℕ) :
    ∑ p ∈ oddGe3 n, omegaPart p = ∑ a ∈ oddParts n, d (n - a) := by
  have h1 : ∀ p ∈ oddGe3 n, omegaPart p = ((oddParts n).filter (fun a => a ∈ p.parts)).card := by
    intro p hp
    unfold omegaPart
    congr 1
    ext a
    simp only [Multiset.mem_toFinset, Finset.mem_filter, oddParts, Finset.mem_Icc]
    constructor
    · intro ha
      have hge := (mem_oddGe3.1 hp).2 a ha
      have hodd := (mem_oddGe3.1 hp).1 a ha
      have hle : a ≤ n := by
        have := Multiset.le_sum_of_mem ha
        rwa [p.parts_sum] at this
      exact ⟨⟨⟨hge, hle⟩, hodd⟩, ha⟩
    · exact fun h => h.2
  calc ∑ p ∈ oddGe3 n, omegaPart p
      = ∑ p ∈ oddGe3 n, ((oddParts n).filter (fun a => a ∈ p.parts)).card :=
        Finset.sum_congr rfl h1
    _ = ∑ p ∈ oddGe3 n, ∑ a ∈ oddParts n, if a ∈ p.parts then 1 else 0 :=
        Finset.sum_congr rfl fun p _ => Finset.card_filter _ _
    _ = ∑ a ∈ oddParts n, ∑ p ∈ oddGe3 n, if a ∈ p.parts then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ a ∈ oddParts n, ((oddGe3 n).filter (fun p => a ∈ p.parts)).card :=
        Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
    _ = ∑ a ∈ oddParts n, d (n - a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha3 : 3 ≤ a := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).1
        have han : a ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).2
        have haodd : Odd a := (Finset.mem_filter.1 ha).2
        unfold d
        refine Finset.card_bij'
          (fun p hp => Nat.Partition.partitionWithPartEquiv (by omega) han
            ⟨p, (Finset.mem_filter.1 hp).2⟩)
          (fun r _ => ((Nat.Partition.partitionWithPartEquiv (n := n) (a := a)
            (by omega) han).symm r).1) ?_ ?_ ?_ ?_
        · intro p hp
          rw [mem_oddGe3]
          have hp0 := mem_oddGe3.1 (Finset.mem_filter.1 hp).1
          refine ⟨fun b hb => ?_, fun b hb => ?_⟩
          · rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hb
            exact hp0.1 b (Multiset.mem_of_mem_erase hb)
          · rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hb
            exact hp0.2 b (Multiset.mem_of_mem_erase hb)
        · intro r hr
          rw [Finset.mem_filter, mem_oddGe3,
            Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
          have hr0 := mem_oddGe3.1 hr
          refine ⟨⟨fun b hb => ?_, fun b hb => ?_⟩, Multiset.mem_cons_self _ _⟩
          · rcases Multiset.mem_cons.1 hb with rfl | h
            · exact haodd
            · exact hr0.1 b h
          · rcases Multiset.mem_cons.1 hb with rfl | h
            · exact ha3
            · exact hr0.2 b h
        · intro p hp; simp
        · intro r hr; simp

private lemma two_mul_odd_sum_d_le_q (n : ℕ) :
    2 * ∑ a ∈ oddParts n, d (n - a) ≤ q n := by
  let S1 : Finset ℕ := (oddParts n).image (fun a => n - a)
  let S2 : Finset ℕ := (oddParts n).image (fun a => n - a + 3)
  have h1 : ∑ a ∈ oddParts n, d (n - a) = ∑ m ∈ S1, d m := by
    rw [Finset.sum_image]
    intro a ha b hb hab
    rw [Finset.mem_coe] at ha hb
    dsimp only at hab
    have han : a ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).2
    have hbn : b ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 hb).1).2
    omega
  have h2 : ∑ a ∈ oddParts n, d (n - a) ≤ ∑ m ∈ S2, d m := by
    calc ∑ a ∈ oddParts n, d (n - a)
        ≤ ∑ a ∈ oddParts n, d (n - a + 3) :=
          Finset.sum_le_sum fun a _ => d_le_d_add_three (n - a)
      _ = ∑ m ∈ S2, d m := by
          rw [Finset.sum_image]
          intro a ha b hb hab
          rw [Finset.mem_coe] at ha hb
          dsimp only at hab
          have han : a ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).2
          have hbn : b ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 hb).1).2
          omega
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_image.1 hm1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.1 hm2 with ⟨b, hb, hab⟩
    have han : a ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).2
    have hbn : b ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 hb).1).2
    rcases (Finset.mem_filter.1 ha).2 with ⟨ka, rfl⟩
    rcases (Finset.mem_filter.1 hb).2 with ⟨kb, rfl⟩
    omega
  have hsub : S1 ∪ S2 ⊆ Finset.range (n + 1) := by
    intro m hm
    rw [Finset.mem_range]
    rcases Finset.mem_union.1 hm with hm | hm
    · rcases Finset.mem_image.1 hm with ⟨a, ha, rfl⟩
      have ha3 : 3 ≤ a := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).1
      omega
    · rcases Finset.mem_image.1 hm with ⟨a, ha, rfl⟩
      have ha3 : 3 ≤ a := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).1
      have han : a ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).2
      omega
  calc 2 * ∑ a ∈ oddParts n, d (n - a)
      = (∑ a ∈ oddParts n, d (n - a)) + (∑ a ∈ oddParts n, d (n - a)) := two_mul _
    _ ≤ (∑ m ∈ S1, d m) + (∑ m ∈ S2, d m) := by linarith
    _ = ∑ m ∈ S1 ∪ S2, d m := (Finset.sum_union hdisj).symm
    _ ≤ ∑ m ∈ Finset.range (n + 1), d m := Finset.sum_le_sum_of_subset hsub
    _ = q n := (q_eq_sum_d n).symm

private def subReplicate (n a m : ℕ) (p : n.Partition) (h : m ≤ p.parts.count a) :
    (n - a * m).Partition where
  parts := p.parts - Multiset.replicate m a
  parts_pos := fun {x} hx => p.parts_pos (Multiset.subset_of_le (Multiset.sub_le_self _ _) hx)
  parts_sum := by
    have hle : Multiset.replicate m a ≤ p.parts := by
      rw [Multiset.le_iff_count]
      intro x
      rw [Multiset.count_replicate]
      split_ifs with hx
      · subst hx; exact h
      · exact Nat.zero_le _
    have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
    have hcomm : m * a = a * m := mul_comm _ _
    omega

private def addReplicate (n a m : ℕ) (ha : 0 < a) (hmn : a * m ≤ n)
    (r : (n - a * m).Partition) : n.Partition where
  parts := r.parts + Multiset.replicate m a
  parts_pos := fun {x} hx => by
    rcases Multiset.mem_add.1 hx with h | h
    · exact r.parts_pos h
    · rw [Multiset.eq_of_mem_replicate h]; exact ha
  parts_sum := by
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, r.parts_sum]
    have hcomm : m * a = a * m := mul_comm _ _
    omega

private lemma mul_d_eq_double_sum (n : ℕ) :
    n * d n = ∑ a ∈ oddParts n, ∑ m ∈ Finset.Icc 1 (n / a), a * d (n - a * m) := by
  have hsum_p : ∀ p ∈ oddGe3 n, n = ∑ a ∈ oddParts n, a * p.parts.count a := by
    intro p hp
    have hsub : p.parts.toFinset ⊆ oddParts n := by
      intro a ha
      rw [Multiset.mem_toFinset] at ha
      rw [oddParts, Finset.mem_filter, Finset.mem_Icc]
      have hle : a ≤ n := by
        have := Multiset.le_sum_of_mem ha
        rwa [p.parts_sum] at this
      exact ⟨⟨(mem_oddGe3.1 hp).2 a ha, hle⟩, (mem_oddGe3.1 hp).1 a ha⟩
    calc n = p.parts.sum := p.parts_sum.symm
      _ = ∑ a ∈ p.parts.toFinset, p.parts.count a * a := by
          rw [Finset.sum_multiset_count]
          simp [smul_eq_mul]
      _ = ∑ a ∈ p.parts.toFinset, a * p.parts.count a :=
          Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ = ∑ a ∈ oddParts n, a * p.parts.count a := by
          refine Finset.sum_subset hsub fun a _ ha => ?_
          rw [Multiset.mem_toFinset] at ha
          rw [Multiset.count_eq_zero.mpr ha, mul_zero]
  have hcount : ∀ a ∈ oddParts n, ∀ p ∈ oddGe3 n,
      p.parts.count a = ((Finset.Icc 1 (n / a)).filter (fun m => m ≤ p.parts.count a)).card := by
    intro a ha p _
    have ha0 : 0 < a := by
      have := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).1
      omega
    have hle : p.parts.count a ≤ n / a := by
      rw [Nat.le_div_iff_mul_le ha0]
      have hrep : Multiset.replicate (p.parts.count a) a ≤ p.parts := by
        rw [Multiset.le_iff_count]
        intro x
        rw [Multiset.count_replicate]
        split_ifs with hx
        · subst hx; exact le_rfl
        · exact Nat.zero_le _
      have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hrep)
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
      omega
    have heq : (Finset.Icc 1 (n / a)).filter (fun m => m ≤ p.parts.count a) =
        Finset.Icc 1 (p.parts.count a) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [heq, Nat.card_Icc]
    omega
  calc n * d n
      = d n * n := mul_comm _ _
    _ = ∑ _p ∈ oddGe3 n, n := by rw [Finset.sum_const, smul_eq_mul]; rfl
    _ = ∑ p ∈ oddGe3 n, ∑ a ∈ oddParts n, a * p.parts.count a := Finset.sum_congr rfl hsum_p
    _ = ∑ a ∈ oddParts n, ∑ p ∈ oddGe3 n, a * p.parts.count a := Finset.sum_comm
    _ = ∑ a ∈ oddParts n, a * ∑ p ∈ oddGe3 n, p.parts.count a := by
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ a ∈ oddParts n, a * ∑ m ∈ Finset.Icc 1 (n / a), d (n - a * m) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        congr 1
        have ha3 : 3 ≤ a := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).1
        have haodd : Odd a := (Finset.mem_filter.1 ha).2
        calc ∑ p ∈ oddGe3 n, p.parts.count a
            = ∑ p ∈ oddGe3 n,
                ((Finset.Icc 1 (n / a)).filter (fun m => m ≤ p.parts.count a)).card :=
              Finset.sum_congr rfl fun p hp => hcount a ha p hp
          _ = ∑ p ∈ oddGe3 n, ∑ m ∈ Finset.Icc 1 (n / a), if m ≤ p.parts.count a then 1 else 0 :=
              Finset.sum_congr rfl fun p _ => Finset.card_filter _ _
          _ = ∑ m ∈ Finset.Icc 1 (n / a), ∑ p ∈ oddGe3 n, if m ≤ p.parts.count a then 1 else 0 :=
              Finset.sum_comm
          _ = ∑ m ∈ Finset.Icc 1 (n / a), ((oddGe3 n).filter (fun p => m ≤ p.parts.count a)).card :=
              Finset.sum_congr rfl fun m _ => (Finset.card_filter _ _).symm
          _ = ∑ m ∈ Finset.Icc 1 (n / a), d (n - a * m) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              have hmn : a * m ≤ n := by
                have hmle : m ≤ n / a := (Finset.mem_Icc.1 hm).2
                have := Nat.mul_le_mul_left a hmle
                exact this.trans (Nat.mul_div_le n a)
              unfold d
              refine Finset.card_bij'
                (fun p hp => subReplicate n a m p (Finset.mem_filter.1 hp).2)
                (fun r _ => addReplicate n a m (by omega) hmn r) ?_ ?_ ?_ ?_
              · intro p hp
                rw [mem_oddGe3]
                have hp0 := mem_oddGe3.1 (Finset.mem_filter.1 hp).1
                refine ⟨fun b hb => hp0.1 b (Multiset.subset_of_le (Multiset.sub_le_self _ _) hb),
                  fun b hb => hp0.2 b (Multiset.subset_of_le (Multiset.sub_le_self _ _) hb)⟩
              · intro r hr
                rw [Finset.mem_filter, mem_oddGe3]
                have hr0 := mem_oddGe3.1 hr
                refine ⟨⟨fun b hb => ?_, fun b hb => ?_⟩, ?_⟩
                · rcases Multiset.mem_add.1 hb with h | h
                  · exact hr0.1 b h
                  · rw [Multiset.eq_of_mem_replicate h]; exact haodd
                · rcases Multiset.mem_add.1 hb with h | h
                  · exact hr0.2 b h
                  · rw [Multiset.eq_of_mem_replicate h]; exact ha3
                · change m ≤ (r.parts + Multiset.replicate m a).count a
                  rw [Multiset.count_add, Multiset.count_replicate_self]
                  omega
              · intro p hp
                apply Nat.Partition.ext
                change (p.parts - Multiset.replicate m a) + Multiset.replicate m a = p.parts
                refine Multiset.sub_add_cancel ?_
                rw [Multiset.le_iff_count]
                intro x
                rw [Multiset.count_replicate]
                split_ifs with hx
                · subst hx; exact (Finset.mem_filter.1 hp).2
                · exact Nat.zero_le _
              · intro r _
                apply Nat.Partition.ext
                change (r.parts + Multiset.replicate m a) - Multiset.replicate m a = r.parts
                exact add_tsub_cancel_right _ _
    _ = ∑ a ∈ oddParts n, ∑ m ∈ Finset.Icc 1 (n / a), a * d (n - a * m) := by
        refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _

/-! ## Section 2: Elementary 5-Term Upper Bound `q n ≤ exp (1.84 * √n)` -/

private lemma q_mul_exp_neg_le_prod (n : ℕ) (t : ℝ) :
    (q n : ℝ) * Real.exp (-(n : ℝ) * t) ≤
      ∏ k ∈ Finset.Icc 1 n, (1 + Real.exp (-(k : ℝ) * t)) := by
  have hsub : q n = ((Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)).card :=
    strictPartitionCount_eq_subsetCount n
  rw [hsub, Finset.prod_one_add]
  have hlhs : (((Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)).card : ℝ) *
      Real.exp (-(n : ℝ) * t) =
      ∑ s ∈ (Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n),
        ∏ k ∈ s, Real.exp (-(k : ℝ) * t) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsn : (∑ x ∈ s, x) = n := (Finset.mem_filter.1 hs).2
    rw [← Real.exp_sum]
    congr 1
    simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
    congr 2
    rw [← Nat.cast_sum, hsn]
  rw [hlhs]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun s _ _ => Finset.prod_nonneg fun k _ => (Real.exp_pos _).le

private lemma geom_sum_exp_neg (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ) * a) =
      (1 - Real.exp (-(n : ℝ) * a)) / (Real.exp a - 1) := by
  have hne : Real.exp (-a) - 1 ≠ 0 := by
    have : Real.exp (-a) < 1 := by simpa using Real.exp_lt_exp.mpr (show -a < 0 by linarith)
    linarith
  have hsum : ∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ) * a) =
      Real.exp (-a) * ∑ i ∈ Finset.range n, (Real.exp (-a)) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro i hi; rw [Finset.mem_range] at hi
      refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk.1]; norm_num
      rw [hk1]; ring
  rw [hsum, geom_sum_eq (by intro h; exact hne (sub_eq_zero.mpr h))]
  have h1 : Real.exp (-a) ^ n = Real.exp (-(n : ℝ) * a) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h1]
  have hpos : Real.exp a - 1 ≠ 0 := by
    have : 1 < Real.exp a := by simpa using Real.exp_lt_exp.mpr ha
    linarith
  have hmul : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [mul_div_assoc', div_eq_div_iff hne hpos]
  have hid : Real.exp (-a) * (Real.exp (-(n : ℝ) * a) - 1) * (Real.exp a - 1) -
      (1 - Real.exp (-(n : ℝ) * a)) * (Real.exp (-a) - 1) =
      (Real.exp a * Real.exp (-a) - 1) * (Real.exp (-(n : ℝ) * a) - 1) := by ring
  rw [hmul, sub_self, zero_mul] at hid
  linarith

private lemma q_upper_bound {n : ℕ} (hn : 5340 ≤ n) :
    (q n : ℝ) ≤ Real.exp ((184 / 100 : ℝ) * Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_ge : (73 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    have : (5340 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let t : ℝ := (916 / 1000 : ℝ) / Real.sqrt (n : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 126 / 10000 := by
    dsimp only [t]
    rw [div_le_iff₀ hsq_pos]
    linarith
  have hq_pos : (0 : ℝ) < (q n : ℝ) := by
    have h5 : 5 ≤ n := by omega
    have hd : 0 < d n := d_pos_of_five_le h5
    have hq_ge : d n ≤ q n := by
      rw [q_eq_sum_d]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have : 0 < q n := by omega
    exact_mod_cast this
  suffices hlog : Real.log (q n : ℝ) ≤ (184 / 100 : ℝ) * Real.sqrt (n : ℝ) by
    rw [← Real.exp_log hq_pos]
    exact Real.exp_le_exp.mpr hlog
  have hgf := q_mul_exp_neg_le_prod n t
  have hlog_gf : Real.log (q n : ℝ) - (n : ℝ) * t ≤
      ∑ k ∈ Finset.Icc 1 n, Real.log (1 + Real.exp (-(k : ℝ) * t)) := by
    have hprod_pos : ∀ k ∈ Finset.Icc 1 n, (1 + Real.exp (-(k : ℝ) * t)) ≠ 0 :=
      fun k _ => by positivity
    have h1 := Real.log_le_log (mul_pos hq_pos (Real.exp_pos _)) hgf
    rw [Real.log_mul hq_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_prod hprod_pos] at h1
    linarith
  have h5term : ∑ k ∈ Finset.Icc 1 n, Real.log (1 + Real.exp (-(k : ℝ) * t)) ≤
      (∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ) * (1 * t))) -
      (∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ) * (2 * t))) / 2 +
      (∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ) * (3 * t))) / 3 -
      (∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ) * (4 * t))) / 4 +
      (∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ) * (5 * t))) / 5 := by
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        Real.log (1 + Real.exp (-(k : ℝ) * t)) ≤
          Real.exp (-(k : ℝ) * (1 * t)) -
          Real.exp (-(k : ℝ) * (2 * t)) / 2 +
          Real.exp (-(k : ℝ) * (3 * t)) / 3 -
          Real.exp (-(k : ℝ) * (4 * t)) / 4 +
          Real.exp (-(k : ℝ) * (5 * t)) / 5 := fun k _ => by
      have h := log_one_add_le_five (Real.exp_pos (-(k : ℝ) * t)).le
      have h2 : (Real.exp (-(k : ℝ) * t)) ^ 2 = Real.exp (-(k : ℝ) * (2 * t)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h3 : (Real.exp (-(k : ℝ) * t)) ^ 3 = Real.exp (-(k : ℝ) * (3 * t)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h4 : (Real.exp (-(k : ℝ) * t)) ^ 4 = Real.exp (-(k : ℝ) * (4 * t)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h5 : (Real.exp (-(k : ℝ) * t)) ^ 5 = Real.exp (-(k : ℝ) * (5 * t)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h2, h3, h4, h5] at h
      simpa only [one_mul] using h
    calc ∑ k ∈ Finset.Icc 1 n, Real.log (1 + Real.exp (-(k : ℝ) * t))
        ≤ ∑ k ∈ Finset.Icc 1 n, (Real.exp (-(k : ℝ) * (1 * t)) -
            Real.exp (-(k : ℝ) * (2 * t)) / 2 +
            Real.exp (-(k : ℝ) * (3 * t)) / 3 -
            Real.exp (-(k : ℝ) * (4 * t)) / 4 +
            Real.exp (-(k : ℝ) * (5 * t)) / 5) := Finset.sum_le_sum hterm
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  -- Bounds on S_r = ∑_{k=1}^n exp(-k * (r * t))
  have hS_ub : ∀ r : ℝ, 0 < r →
      ∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ) * (r * t)) ≤ 1 / (r * t) := by
    intro r hr
    rw [geom_sum_exp_neg n (mul_pos hr ht_pos)]
    have hden : r * t ≤ Real.exp (r * t) - 1 := by linarith [Real.add_one_le_exp (r * t)]
    have hnum : 1 - Real.exp (-(n : ℝ) * (r * t)) ≤ 1 := by linarith [Real.exp_pos (-(n : ℝ) * (r * t))]
    calc (1 - Real.exp (-(n : ℝ) * (r * t))) / (Real.exp (r * t) - 1)
        ≤ 1 / (Real.exp (r * t) - 1) := div_le_div_of_nonneg_right hnum (by linarith [mul_pos hr ht_pos])
      _ ≤ 1 / (r * t) := one_div_le_one_div_of_le (mul_pos hr ht_pos) hden
  have hnt_ge : (66 : ℝ) ≤ (n : ℝ) * t := by
    have hmul : (n : ℝ) * t = (916 / 1000 : ℝ) * Real.sqrt (n : ℝ) := by
      dsimp only [t]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      field_simp
      linarith
    rw [hmul]; linarith
  have hS_lb : ∀ r : ℝ, 2 ≤ r → r ≤ 4 →
      (9999 / 10000 : ℝ) / (r * t * (1 + 3 / 5 * r * (126 / 10000))) ≤
        ∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ) * (r * t)) := by
    intro r hr2 hr4
    have hr_pos : 0 < r := by linarith
    rw [geom_sum_exp_neg n (mul_pos hr_pos ht_pos)]
    have hrt_le : r * t ≤ 1 / 10 := by nlinarith
    have hden_ub : Real.exp (r * t) - 1 ≤ r * t * (1 + 3 / 5 * r * (126 / 10000)) := by
      have h := exp_le_quad_small (mul_pos hr_pos ht_pos).le hrt_le
      nlinarith [mul_pos hr_pos ht_pos]
    have hexp_big : (10000 : ℝ) ≤ Real.exp ((n : ℝ) * (r * t)) := by
      have hge100 : (100 : ℝ) ≤ (n : ℝ) * (r * t) := by
        have : (n : ℝ) * (r * t) = r * ((n : ℝ) * t) := by ring
        rw [this]; nlinarith
      have h1 := exp_ge_e6 (x := 100) (by norm_num)
      have h2 := Real.exp_le_exp.mpr hge100
      linarith
    have hneg_le : Real.exp (-(n : ℝ) * (r * t)) ≤ 1 / 10000 := by
      have hmul : Real.exp (-(n : ℝ) * (r * t)) * Real.exp ((n : ℝ) * (r * t)) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      nlinarith [Real.exp_pos (-(n : ℝ) * (r * t))]
    have hnum_lb : (9999 / 10000 : ℝ) ≤ 1 - Real.exp (-(n : ℝ) * (r * t)) := by linarith
    have hden_pos : 0 < Real.exp (r * t) - 1 := by
      have := Real.add_one_le_exp (r * t)
      linarith [mul_pos hr_pos ht_pos]
    calc (9999 / 10000 : ℝ) / (r * t * (1 + 3 / 5 * r * (126 / 10000)))
        ≤ (9999 / 10000 : ℝ) / (Real.exp (r * t) - 1) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ub
      _ ≤ (1 - Real.exp (-(n : ℝ) * (r * t))) / (Real.exp (r * t) - 1) :=
          div_le_div_of_nonneg_right hnum_lb hden_pos.le
  have hS1 := hS_ub 1 (by norm_num)
  have hS3 := hS_ub 3 (by norm_num)
  have hS5 := hS_ub 5 (by norm_num)
  have hS2 := hS_lb 2 (by norm_num) (by norm_num)
  have hS4 := hS_lb 4 (by norm_num) (by norm_num)
  have hsum_ub : ∑ k ∈ Finset.Icc 1 n, Real.log (1 + Real.exp (-(k : ℝ) * t)) ≤
      (1 / t) * (1 - (9999 / 10000 : ℝ) / (4 * (1 + 3 / 5 * 2 * (126 / 10000))) + 1 / 9 -
        (9999 / 10000 : ℝ) / (16 * (1 + 3 / 5 * 4 * (126 / 10000))) + 1 / 25) := by
    have hcomb :
        (∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ) * (1 * t))) -
        (∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ) * (2 * t))) / 2 +
        (∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ) * (3 * t))) / 3 -
        (∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ) * (4 * t))) / 4 +
        (∑ k ∈ Finset.Icc 1 n, Real.exp (-(k : ℝ) * (5 * t))) / 5 ≤
        1 / (1 * t) -
        ((9999 / 10000 : ℝ) / (2 * t * (1 + 3 / 5 * 2 * (126 / 10000)))) / 2 +
        (1 / (3 * t)) / 3 -
        ((9999 / 10000 : ℝ) / (4 * t * (1 + 3 / 5 * 4 * (126 / 10000)))) / 4 +
        (1 / (5 * t)) / 5 := by linarith
    have halg :
        1 / (1 * t) -
        ((9999 / 10000 : ℝ) / (2 * t * (1 + 3 / 5 * 2 * (126 / 10000)))) / 2 +
        (1 / (3 * t)) / 3 -
        ((9999 / 10000 : ℝ) / (4 * t * (1 + 3 / 5 * 4 * (126 / 10000)))) / 4 +
        (1 / (5 * t)) / 5 =
        (1 / t) * (1 - (9999 / 10000 : ℝ) / (4 * (1 + 3 / 5 * 2 * (126 / 10000))) + 1 / 9 -
        (9999 / 10000 : ℝ) / (16 * (1 + 3 / 5 * 4 * (126 / 10000))) + 1 / 25) := by
      field_simp; ring
    linarith
  have hnt_eq : (n : ℝ) * t = (916 / 1000 : ℝ) * Real.sqrt (n : ℝ) := by
    dsimp only [t]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    field_simp; linarith
  have h1t_eq : 1 / t = (1000 / 916 : ℝ) * Real.sqrt (n : ℝ) := by
    dsimp only [t]; field_simp
  have hconst : (916 / 1000 : ℝ) + (1000 / 916 : ℝ) *
      (1 - (9999 / 10000 : ℝ) / (4 * (1 + 3 / 5 * 2 * (126 / 10000))) + 1 / 9 -
        (9999 / 10000 : ℝ) / (16 * (1 + 3 / 5 * 4 * (126 / 10000))) + 1 / 25) ≤ 184 / 100 := by
    norm_num
  nlinarith [hlog_gf, hsum_ub, hnt_eq, h1t_eq, hsq_pos]

/-! ## Section 3: Base Table `5 ≤ n ≤ 1400` and Erdős Induction `20 * n * d n ≥ exp (1.65 * √n)` -/

private def mask1400 : ℕ :=
  ((2 ^ (89 * 1401) - 1) / (2 ^ 89 - 1)) * 2 ^ 88

private def rowStep (k B : ℕ) : ℕ :=
  let c := B + (B >>> (89 * (k + 1)))
  if (c &&& mask1400) == 0 then c else 0

private def row1400 : ℕ → ℕ
  | 0 => 2 ^ (89 * 1400)
  | k + 1 => rowStep k (row1400 k)

private def iterBin (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, B => f k B
  | d + 1, k, B => iterBin f d (k + 2 ^ d) (iterBin f d k B)

private lemma iterBin_eq (f : ℕ → ℕ → ℕ) (r : ℕ → ℕ) (hstep : ∀ k, r (k + 1) = f k (r k)) :
    ∀ d k, iterBin f d k (r k) = r (k + 2 ^ d) := by
  intro d
  induction d with
  | zero => intro k; simpa [iterBin] using (hstep k).symm
  | succ d ih =>
    intro k
    simp only [iterBin]
    rw [ih k, ih (k + 2 ^ d)]
    congr 1
    ring

private def fastRow1400 : ℕ :=
  let r0 := 2 ^ (89 * 1400)
  let r1 := iterBin rowStep 10 0 r0
  let r2 := iterBin rowStep 8 1024 r1
  let r3 := iterBin rowStep 6 1280 r2
  let r4 := iterBin rowStep 5 1344 r3
  let r5 := iterBin rowStep 4 1376 r4
  iterBin rowStep 3 1392 r5

private lemma fastRow1400_eq : fastRow1400 = row1400 1400 := by
  unfold fastRow1400
  have h := iterBin_eq rowStep row1400 (fun _ => rfl)
  change iterBin rowStep 3 1392
    (iterBin rowStep 4 1376
      (iterBin rowStep 5 1344
        (iterBin rowStep 6 1280
          (iterBin rowStep 8 1024
            (iterBin rowStep 10 0 (row1400 0)))))) = row1400 1400
  rw [h 10 0, show 0 + 2 ^ 10 = 1024 by decide]
  rw [h 8 1024, show 1024 + 2 ^ 8 = 1280 by decide]
  rw [h 6 1280, show 1280 + 2 ^ 6 = 1344 by decide]
  rw [h 5 1344, show 1344 + 2 ^ 5 = 1376 by decide]
  rw [h 4 1376, show 1376 + 2 ^ 4 = 1392 by decide]
  rw [h 3 1392]
  rfl

private def bCeil (n : ℕ) : ℕ :=
  let t := 5669161 * n
  let b := 0
  let b := if 1000000 * (b + 64) * (b + 64) ≤ t then b + 64 else b
  let b := if 1000000 * (b + 32) * (b + 32) ≤ t then b + 32 else b
  let b := if 1000000 * (b + 16) * (b + 16) ≤ t then b + 16 else b
  let b := if 1000000 * (b + 8) * (b + 8) ≤ t then b + 8 else b
  let b := if 1000000 * (b + 4) * (b + 4) ≤ t then b + 4 else b
  let b := if 1000000 * (b + 2) * (b + 2) ≤ t then b + 2 else b
  let b := if 1000000 * (b + 1) * (b + 1) ≤ t then b + 1 else b
  b + 1

private def checkSlice : ℕ → ℕ → ℕ → Bool
  | 0, i, r =>
    if i ≤ 1395 then
      let n := 1400 - i
      let qn := r % 2 ^ 89
      let qprev := (r >>> 89) % 2 ^ 89
      let b := bCeil n
      decide (5669161 * n < 1000000 * b * b) && decide (2 ^ b ≤ 20 * n * (qn - qprev))
    else true
  | d + 1, i, r =>
    checkSlice d i r && checkSlice d (i + 2 ^ d) (r >>> (89 * 2 ^ d))

private lemma checkSlice_sound (R : ℕ) :
    ∀ depth i, checkSlice depth i (R >>> (89 * i)) = true →
      ∀ j, i ≤ j → j < i + 2 ^ depth → j ≤ 1395 →
        let n := 1400 - j
        let b := bCeil n
        5669161 * n < 1000000 * b * b ∧
          2 ^ b ≤ 20 * n * (((R >>> (89 * j)) % 2 ^ 89) - ((R >>> (89 * (j + 1))) % 2 ^ 89)) := by
  intro depth
  induction depth with
  | zero =>
    intro i hok j hij hj hj1395
    have hji : j = i := by omega
    subst hji
    simp only [checkSlice, if_pos hj1395, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hshift : (R >>> (89 * j)) >>> 89 = R >>> (89 * (j + 1)) := by
      rw [← Nat.shiftRight_add]
      congr 1
    rw [hshift] at hok
    exact hok
  | succ depth ih =>
    intro i hok j hij hj hj1395
    simp only [checkSlice, Bool.and_eq_true] at hok
    by_cases hleft : j < i + 2 ^ depth
    · exact ih i hok.1 j hij hleft hj1395
    · have hshift : (R >>> (89 * i)) >>> (89 * 2 ^ depth) = R >>> (89 * (i + 2 ^ depth)) := by
        rw [← Nat.shiftRight_add]
        congr 1; ring
      rw [hshift] at hok
      have h2 : i + 2 ^ (depth + 1) = i + 2 ^ depth + 2 ^ depth := by
        rw [pow_succ]; omega
      exact ih (i + 2 ^ depth) hok.2 j (by omega) (by omega) hj1395

set_option maxRecDepth 100000 in
private theorem row1400_cert :
    fastRow1400 ≠ 0 ∧ checkSlice 11 0 fastRow1400 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma base_nat_cert {n : ℕ} (h5 : 5 ≤ n) (h1400 : n ≤ 1400) :
    5669161 * n < 1000000 * bCeil n * bCeil n ∧ 2 ^ bCeil n ≤ 20 * n * d n := by
  have hne : row1400 1400 ≠ 0 := by rw [← fastRow1400_eq]; exact row1400_cert.1
  have hmask : mask1400 = (List.replicate (1400 + 1) (2 ^ 88)).foldr
      (fun a b => a + 2 ^ (88 + 1) * b) 0 :=
    (guard_mask_eq 89 1401 (2 ^ 88) (by decide)).symm
  have hq_eq : ∀ m ≤ 1400, q m = (fastRow1400 >>> (89 * (1400 - m))) % 2 ^ 89 := fun m hm => by
    rw [fastRow1400_eq]
    exact strictPartitionCount_of_reverse 88 1400 (by decide) row1400 mask1400 hmask
      rfl (fun _ => rfl) hne m hm
  have hchk0 : checkSlice 11 0 (fastRow1400 >>> (89 * 0)) = true := by
    simpa only [mul_zero, Nat.shiftRight_zero] using row1400_cert.2
  have hchk := checkSlice_sound fastRow1400 11 0 hchk0 (1400 - n)
    (Nat.zero_le _) (by omega) (by omega)
  have hsub : 1400 - (1400 - n) = n := by omega
  have hsub1 : 1400 - n + 1 = 1400 - (n - 1) := by omega
  dsimp only at hchk
  rw [hsub, hsub1] at hchk
  rw [← hq_eq n h1400, ← hq_eq (n - 1) (by omega), ← d_eq_q_sub n (by omega)] at hchk
  exact hchk

private lemma base_erdos_lb {n : ℕ} (h5 : 5 ≤ n) (h1400 : n ≤ 1400) :
    Real.exp ((165 / 100 : ℝ) * Real.sqrt (n : ℝ)) ≤ (20 * n * d n : ℝ) := by
  have hchk := base_nat_cert h5 h1400
  let b := bCeil n
  have hb1 : (5669161 : ℝ) * (n : ℝ) < (1000000 : ℝ) * ((b : ℝ) ^ 2) := by
    have hcast : ((5669161 * n : ℕ) : ℝ) < ((1000000 * b * b : ℕ) : ℝ) := by exact_mod_cast hchk.1
    push_cast at hcast
    linarith [sq (b : ℝ)]
  have hsqrt_lt : (2381 / 1000 : ℝ) * Real.sqrt (n : ℝ) < (b : ℝ) := by
    have hsq1 : ((2381 / 1000 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 < (b : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      linarith
    have hnn : 0 ≤ (2381 / 1000 : ℝ) * Real.sqrt (n : ℝ) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) b]
  have hlog2 : (6931 / 10000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hexp_le : Real.exp ((165 / 100 : ℝ) * Real.sqrt (n : ℝ)) ≤ (2 : ℝ) ^ b := by
    have h1 : (165 / 100 : ℝ) * Real.sqrt (n : ℝ) ≤ (b : ℝ) * Real.log 2 := by
      have hcoef : (165 / 100 : ℝ) ≤ (2381 / 1000 : ℝ) * (6931 / 10000 : ℝ) := by norm_num
      have hsq_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      calc (165 / 100 : ℝ) * Real.sqrt (n : ℝ)
          ≤ (2381 / 1000 : ℝ) * (6931 / 10000 : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef hsq_nn
        _ = ((2381 / 1000 : ℝ) * Real.sqrt (n : ℝ)) * (6931 / 10000 : ℝ) := by ring
        _ ≤ (b : ℝ) * Real.log 2 := by
            exact mul_le_mul hsqrt_lt.le hlog2.le (by norm_num) (Nat.cast_nonneg _)
    calc Real.exp ((165 / 100 : ℝ) * Real.sqrt (n : ℝ))
        ≤ Real.exp ((b : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
      _ = (Real.exp (Real.log 2)) ^ b := by rw [← Real.exp_nat_mul]
      _ = (2 : ℝ) ^ b := by rw [Real.exp_log (by norm_num)]
  have hnat : ((2 : ℝ) ^ b) ≤ (20 * n * d n : ℝ) := by
    have hcast : ((2 ^ b : ℕ) : ℝ) ≤ ((20 * n * d n : ℕ) : ℝ) := by exact_mod_cast hchk.2
    push_cast at hcast
    exact hcast
  exact hexp_le.trans hnat

private lemma odd_pow_sum_closed (x : ℝ) (hx : x ^ 2 ≠ 1) (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, ((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j + 1) =
      (x ^ 3 * (3 - x ^ 2) - x ^ (2 * J + 3) * (((2 * J + 3 : ℕ) : ℝ) - ((2 * J + 1 : ℕ) : ℝ) * x ^ 2)) /
        (1 - x ^ 2) ^ 2 := by
  have hne : (1 - x ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx.symm)
  induction J with
  | zero =>
    simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty]
    field_simp; ring
  | succ J ih =>
    have hsplit : Finset.Icc 1 (J + 1) = insert (J + 1) (Finset.Icc 1 J) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : J + 1 ∉ Finset.Icc 1 J := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    field_simp
    push_cast
    ring

private lemma odd_exp_sum_lb {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 9 / 10) {J : ℕ}
    (hz : (65 / 10 : ℝ) ≤ ((2 * J + 3 : ℕ) : ℝ) * y) :
    (1 / (2 * y ^ 2)) * (1 - (22 / 1000 : ℝ) / (1 - y) ^ 2) - 1 ≤
      ∑ j ∈ Finset.Icc 1 J, ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * y) := by
  let x := Real.exp (-y)
  have hx_pos : 0 < x := Real.exp_pos (-y)
  have hx_lt1 : x < 1 := by simpa [x] using Real.exp_lt_exp.mpr (show -y < 0 by linarith)
  have hx2_ne : x ^ 2 ≠ 1 := by nlinarith
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 J, ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * y) =
      ∑ j ∈ Finset.Icc 1 J, ((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j + 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    dsimp only [x]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [hsum_eq, odd_pow_sum_closed x hx2_ne J, sub_div]
  -- 1. Main term lower bound: x^3*(3 - x^2)/(1 - x^2)^2 ≥ 1/(2*y^2) - 1
  have hmain : 1 / (2 * y ^ 2) - 1 ≤ x ^ 3 * (3 - x ^ 2) / (1 - x ^ 2) ^ 2 := by
    have hnum_eq : x ^ 3 * (3 - x ^ 2) = Real.exp (-2 * y) * (3 * Real.exp (-y) - Real.exp (-3 * y)) := by
      dsimp only [x]
      have h3 : Real.exp (-y) ^ 3 = Real.exp (-3 * y) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h5 : Real.exp (-y) ^ 3 * Real.exp (-y) ^ 2 = Real.exp (-5 * y) := by
        rw [← pow_add, ← Real.exp_nat_mul]; congr 1; ring
      have ha : Real.exp (-2 * y) * Real.exp (-y) = Real.exp (-3 * y) := by
        rw [← Real.exp_add]; congr 1; ring
      have hb : Real.exp (-2 * y) * Real.exp (-3 * y) = Real.exp (-5 * y) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_sub, h5, h3, mul_sub]
      linarith [ha, hb]
    have hden_eq : (1 - x ^ 2) ^ 2 = Real.exp (-2 * y) * (Real.exp y - Real.exp (-y)) ^ 2 := by
      dsimp only [x]
      have h2 : Real.exp (-y) ^ 2 = Real.exp (-2 * y) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h1 : 1 - Real.exp (-2 * y) = Real.exp (-y) * (Real.exp y - Real.exp (-y)) := by
        rw [mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          show -y + -y = -2 * y by ring]
      rw [h2, h1, mul_pow, h2]
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (Real.exp_pos (-2 * y)).ne']
    have hnum_lb := part3_num_lb hy0.le (by linarith)
    have hden_ub := part3_den_ub hy0.le hy1
    have hsh_pos : 0 < Real.exp y - Real.exp (-y) := by
      have : Real.exp (-y) < Real.exp y := Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hden_sq : (Real.exp y - Real.exp (-y)) ^ 2 ≤ (2 * y + y ^ 3 / 2) ^ 2 := by
      nlinarith
    have hpoly : (1 - 2 * y ^ 2) * (2 * y + y ^ 3 / 2) ^ 2 ≤ 2 * y ^ 2 * (2 - 3 * y ^ 2) := by
      have hid : 2 * y ^ 2 * (2 - 3 * y ^ 2) - (1 - 2 * y ^ 2) * (2 * y + y ^ 3 / 2) ^ 2 =
          y ^ 6 * (15 / 4 + y ^ 2 / 2) := by ring
      have hnn : 0 ≤ y ^ 6 * (15 / 4 + y ^ 2 / 2) := by positivity
      linarith
    rw [div_sub' (by positivity : (2 * y ^ 2 : ℝ) ≠ 0),
      div_le_div_iff₀ (by positivity) (by positivity)]
    by_cases h12 : 0 ≤ 1 - 2 * y ^ 2
    · have : (1 - 1 * (2 * y ^ 2)) * (Real.exp y - Real.exp (-y)) ^ 2 ≤
          (1 - 2 * y ^ 2) * (2 * y + y ^ 3 / 2) ^ 2 := by nlinarith
      nlinarith
    · have hnum_nn : 0 ≤ 3 * Real.exp (-y) - Real.exp (-3 * y) := by
        have hlt : Real.exp (-3 * y) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
        linarith [Real.exp_pos (-y)]
      have hlhs_neg : (1 - 1 * (2 * y ^ 2)) * (Real.exp y - Real.exp (-y)) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      have hrhs_nn : 0 ≤ 2 * y ^ 2 * (3 * Real.exp (-y) - Real.exp (-3 * y)) := by positivity
      linarith
  -- 2. Tail term upper bound
  have htail :
      x ^ (2 * J + 3) * (((2 * J + 3 : ℕ) : ℝ) - ((2 * J + 1 : ℕ) : ℝ) * x ^ 2) / (1 - x ^ 2) ^ 2 ≤
      (1 / (2 * y ^ 2)) * ((22 / 1000 : ℝ) / (1 - y) ^ 2) := by
    let z : ℝ := ((2 * J + 3 : ℕ) : ℝ) * y
    have hxz : x ^ (2 * J + 3) = Real.exp (-z) := by
      dsimp only [x, z]
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hx2_eq : x ^ 2 = Real.exp (-2 * y) := by
      dsimp only [x]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hx2_lb : 1 - 2 * y ≤ x ^ 2 := by
      rw [hx2_eq]; linarith [Real.add_one_le_exp (-2 * y)]
    have hfactor : ((2 * J + 3 : ℕ) : ℝ) - ((2 * J + 1 : ℕ) : ℝ) * x ^ 2 ≤ 2 * (1 + z) := by
      have h1 : ((2 * J + 1 : ℕ) : ℝ) ≥ 0 := Nat.cast_nonneg _
      have h2 : ((2 * J + 3 : ℕ) : ℝ) = ((2 * J + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
      have h3 : ((2 * J + 1 : ℕ) : ℝ) * y ≤ z := by
        dsimp only [z]; rw [h2]; linarith
      nlinarith
    have hden_lb : 2 * y * (1 - y) ≤ 1 - x ^ 2 := by
      rw [hx2_eq]
      have h := exp_neg_le_quad (u := 2 * y) (by linarith)
      rw [show -(2 * y) = -2 * y by ring] at h
      linarith
    have hden_sq_lb : (2 * y * (1 - y)) ^ 2 ≤ (1 - x ^ 2) ^ 2 := by
      have hpos : 0 < 2 * y * (1 - y) := by nlinarith
      nlinarith
    have hze : (1 + z) * Real.exp (-z) ≤ 22 / 1000 := by
      have h1 := one_add_mul_exp_neg_anti (a := 65 / 10) (b := z) (by norm_num) hz
      have h2 : Real.exp (65 / 10 : ℝ) ≥ 1 + (65 / 10) + (65 / 10) ^ 2 / 2 + (65 / 10) ^ 3 / 6 +
          (65 / 10) ^ 4 / 24 + (65 / 10) ^ 5 / 120 + (65 / 10) ^ 6 / 720 :=
        exp_ge_e6 (by norm_num)
      have h3 : (1 + (65 / 10 : ℝ)) / (22 / 1000) ≤
          1 + (65 / 10) + (65 / 10) ^ 2 / 2 + (65 / 10) ^ 3 / 6 +
          (65 / 10) ^ 4 / 24 + (65 / 10) ^ 5 / 120 + (65 / 10) ^ 6 / 720 := by norm_num
      have hmul : Real.exp (-(65 / 10 : ℝ)) * Real.exp (65 / 10) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h4 : (1 + (65 / 10 : ℝ)) * Real.exp (-(65 / 10)) ≤ 22 / 1000 := by
        nlinarith [Real.exp_pos (-(65 / 10 : ℝ))]
      linarith
    have hnum_ub : x ^ (2 * J + 3) * (((2 * J + 3 : ℕ) : ℝ) - ((2 * J + 1 : ℕ) : ℝ) * x ^ 2) ≤
        2 * (22 / 1000) := by
      rw [hxz]
      have hstep : Real.exp (-z) * (((2 * J + 3 : ℕ) : ℝ) - ((2 * J + 1 : ℕ) : ℝ) * x ^ 2) ≤
          Real.exp (-z) * (2 * (1 + z)) :=
        mul_le_mul_of_nonneg_left hfactor (Real.exp_pos _).le
      linarith
    have hden_pos : 0 < (2 * y * (1 - y)) ^ 2 := by
      have : 0 < 1 - y := by linarith
      positivity
    calc x ^ (2 * J + 3) * (((2 * J + 3 : ℕ) : ℝ) - ((2 * J + 1 : ℕ) : ℝ) * x ^ 2) / (1 - x ^ 2) ^ 2
        ≤ (2 * (22 / 1000 : ℝ)) / (1 - x ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hnum_ub (sq_nonneg _)
      _ ≤ (2 * (22 / 1000 : ℝ)) / (2 * y * (1 - y)) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hden_sq_lb
      _ = (1 / (2 * y ^ 2)) * ((22 / 1000 : ℝ) / (1 - y) ^ 2) := by
          field_simp
  linarith

private lemma const16_lb :
    (1 : ℝ) + 16 / 1400 ≤
      ∑ m ∈ Finset.Icc (1 : ℕ) 16, (((1894 / 1000 : ℝ) / (165 / 100)) ^ 2 / 2 *
        ((1 - (22 / 1000 : ℝ) / (1 - (24 * (m : ℝ) / 1000)) ^ 2) / (m : ℝ) ^ 2)) := by
  have hshift :
      ∑ m ∈ Finset.Icc (1 : ℕ) 16, (((1894 / 1000 : ℝ) / (165 / 100)) ^ 2 / 2 *
        ((1 - (22 / 1000 : ℝ) / (1 - (24 * (m : ℝ) / 1000)) ^ 2) / (m : ℝ) ^ 2)) =
      ∑ k ∈ Finset.range 16, (((1894 / 1000 : ℝ) / (165 / 100)) ^ 2 / 2 *
        ((1 - (22 / 1000 : ℝ) / (1 - (24 * ((k + 1 : ℕ) : ℝ) / 1000)) ^ 2) / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Nat.sub_add_cancel hm.1]
  rw [hshift]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

set_option maxHeartbeats 400000 in
private lemma erdos_d_lb : ∀ n : ℕ, 5 ≤ n →
    Real.exp ((165 / 100 : ℝ) * Real.sqrt (n : ℝ)) ≤ (20 * n * d n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h5
    by_cases h1400 : n ≤ 1400
    · exact base_erdos_lb h5 h1400
    · push Not at h1400
      have hn_ge : 1400 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsq_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsq_ge : (37 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn_pos.le]
        have : (1400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
        linarith
      let gamma : ℝ := 1894 / 1000
      let alpha : ℝ := 165 / 100
      let t : ℝ := alpha / (gamma * Real.sqrt (n : ℝ))
      have ht_pos : 0 < t := by positivity
      have ht_ub : t ≤ 24 / 1000 := by
        dsimp only [t, alpha, gamma]
        rw [div_le_iff₀ (by positivity)]
        have hsq374 : (374 / 10 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hn_pos.le]
          have : (1400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
          linarith
        linarith
      let J : ℕ → ℕ := fun m => ((n / 5) / m - 1) / 2
      -- Lower bound the double sum by restricting to m ∈ [1..16], a = 2*j+1 with j ∈ [1..J m]
      have hdouble_nat :
          ∑ m ∈ Finset.Icc 1 16, ∑ j ∈ Finset.Icc 1 (J m), (2 * j + 1) * d (n - (2 * j + 1) * m) ≤
            n * d n := by
        rw [mul_d_eq_double_sum]
        calc ∑ m ∈ Finset.Icc 1 16, ∑ j ∈ Finset.Icc 1 (J m), (2 * j + 1) * d (n - (2 * j + 1) * m)
            ≤ ∑ m ∈ Finset.Icc 1 16, ∑ a ∈ oddParts n, if m ≤ n / a then a * d (n - a * m) else 0 := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
              have hm16 : m ≤ 16 := (Finset.mem_Icc.1 hm).2
              have hdiv : 17 ≤ (n / 5) / m := by
                rw [Nat.le_div_iff_mul_le (by omega)]; omega
              rw [← Finset.sum_filter]
              calc ∑ j ∈ Finset.Icc 1 (J m), (2 * j + 1) * d (n - (2 * j + 1) * m)
                  = ∑ a ∈ (Finset.Icc 1 (J m)).image (fun j => 2 * j + 1), a * d (n - a * m) := by
                    rw [Finset.sum_image]
                    intro j₁ _ j₂ _ heq
                    dsimp only at heq
                    omega
                _ ≤ ∑ a ∈ (oddParts n).filter (fun a => m ≤ n / a), a * d (n - a * m) := by
                    refine Finset.sum_le_sum_of_subset ?_
                    intro a ha
                    rcases Finset.mem_image.1 ha with ⟨j, hj, rfl⟩
                    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
                    have hjJ : j ≤ J m := (Finset.mem_Icc.1 hj).2
                    have h2j1 : 2 * j + 1 ≤ (n / 5) / m := by dsimp only [J] at hjJ; omega
                    have hprod : (2 * j + 1) * m ≤ n / 5 :=
                      (Nat.mul_le_mul_right m h2j1).trans (Nat.div_mul_le_self (n / 5) m)
                    have h2j1_le : 2 * j + 1 ≤ (2 * j + 1) * m :=
                      Nat.le_mul_of_pos_right _ (by omega)
                    rw [Finset.mem_filter, oddParts, Finset.mem_filter, Finset.mem_Icc]
                    refine ⟨⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩, ?_⟩
                    rw [Nat.le_div_iff_mul_le (by omega)]
                    have : m * (2 * j + 1) = (2 * j + 1) * m := mul_comm _ _
                    omega
          _ = ∑ a ∈ oddParts n, ∑ m ∈ Finset.Icc 1 16, if m ≤ n / a then a * d (n - a * m) else 0 :=
              Finset.sum_comm
          _ ≤ ∑ a ∈ oddParts n, ∑ m ∈ Finset.Icc 1 (n / a), a * d (n - a * m) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset fun m hm => ?_
              rw [Finset.mem_filter, Finset.mem_Icc] at hm
              exact Finset.mem_Icc.mpr ⟨hm.1.1, hm.2⟩
      have hdouble_real :
          ∑ m ∈ Finset.Icc 1 16, ∑ j ∈ Finset.Icc 1 (J m),
            ((2 * j + 1 : ℕ) : ℝ) * (20 * (d (n - (2 * j + 1) * m) : ℝ)) ≤
            (20 * n * d n : ℝ) := by
        have hcast : ((20 * (∑ m ∈ Finset.Icc 1 16, ∑ j ∈ Finset.Icc 1 (J m),
            (2 * j + 1) * d (n - (2 * j + 1) * m)) : ℕ) : ℝ) ≤ ((20 * (n * d n) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left 20 hdouble_nat
        push_cast at hcast
        rw [Finset.mul_sum] at hcast
        have heq : ∑ m ∈ Finset.Icc 1 16, 20 * ∑ j ∈ Finset.Icc 1 (J m),
            (2 * (j : ℝ) + 1) * (d (n - (2 * j + 1) * m) : ℝ) =
            ∑ m ∈ Finset.Icc 1 16, ∑ j ∈ Finset.Icc 1 (J m),
            ((2 * j + 1 : ℕ) : ℝ) * (20 * (d (n - (2 * j + 1) * m) : ℝ)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast; ring
        linarith
      -- Apply IH to each term in the double sum
      have hih_sum :
          (Real.exp (alpha * Real.sqrt (n : ℝ)) / (n : ℝ)) *
            ∑ m ∈ Finset.Icc 1 16, ∑ j ∈ Finset.Icc 1 (J m),
              ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * ((m : ℝ) * t)) ≤
          ∑ m ∈ Finset.Icc 1 16, ∑ j ∈ Finset.Icc 1 (J m),
            ((2 * j + 1 : ℕ) : ℝ) * (20 * (d (n - (2 * j + 1) * m) : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
        have hm16 : m ≤ 16 := (Finset.mem_Icc.1 hm).2
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        have hjJ : j ≤ J m := (Finset.mem_Icc.1 hj).2
        have hdiv : 17 ≤ (n / 5) / m := by
          rw [Nat.le_div_iff_mul_le (by omega)]; omega
        have h2j1 : 2 * j + 1 ≤ (n / 5) / m := by dsimp only [J] at hjJ; omega
        have hk_le : (2 * j + 1) * m ≤ n / 5 :=
          (Nat.mul_le_mul_right m h2j1).trans (Nat.div_mul_le_self (n / 5) m)
        set k := (2 * j + 1) * m
        have hk_pos : 0 < k := by positivity
        have hnk_lt : n - k < n := by omega
        have hnk_ge5 : 5 ≤ n - k := by omega
        have hih_nk := ih (n - k) hnk_lt hnk_ge5
        have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by positivity
        have hnk_le_n : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
        have h20d : Real.exp (alpha * Real.sqrt ((n - k : ℕ) : ℝ)) / (n : ℝ) ≤
            20 * (d (n - k) : ℝ) := by
          have h1 : Real.exp (alpha * Real.sqrt ((n - k : ℕ) : ℝ)) / ((n - k : ℕ) : ℝ) ≤
              20 * (d (n - k) : ℝ) := by
            rw [div_le_iff₀ hnk_pos]
            dsimp only [alpha]
            have hcomm : 20 * (d (n - k) : ℝ) * ((n - k : ℕ) : ℝ) =
                20 * ((n - k : ℕ) : ℝ) * (d (n - k) : ℝ) := by ring
            linarith [hih_nk, hcomm]
          have h2 : Real.exp (alpha * Real.sqrt ((n - k : ℕ) : ℝ)) / (n : ℝ) ≤
              Real.exp (alpha * Real.sqrt ((n - k : ℕ) : ℝ)) / ((n - k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hnk_pos hnk_le_n
          exact h2.trans h1
        -- Compare exponents: √n - √(n-k) ≤ k / (gamma * √n)
        have hnk_real : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        have h45 : (4 / 5 : ℝ) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
          have h5 : 5 * k ≤ n := by omega
          have h5r : 5 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h5
          linarith
        have hsqrt_nk : (894 / 1000 : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt ((n - k : ℕ) : ℝ) := by
          have hsq1 : ((894 / 1000 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 ≤ ((n - k : ℕ) : ℝ) := by
            rw [mul_pow, Real.sq_sqrt hn_pos.le]
            nlinarith
          exact (Real.le_sqrt (by positivity) hnk_pos.le).mpr hsq1
        have hsum_sq : gamma * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) + Real.sqrt ((n - k : ℕ) : ℝ) := by
          dsimp only [gamma]; linarith
        have hdiff_sq : Real.sqrt (n : ℝ) - Real.sqrt ((n - k : ℕ) : ℝ) ≤
            (k : ℝ) / (gamma * Real.sqrt (n : ℝ)) := by
          have hprod_eq : (Real.sqrt (n : ℝ) - Real.sqrt ((n - k : ℕ) : ℝ)) *
              (Real.sqrt (n : ℝ) + Real.sqrt ((n - k : ℕ) : ℝ)) = (k : ℝ) := by
            nlinarith [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hnk_pos.le, hnk_real]
          have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n - k : ℕ) : ℝ) := by positivity
          rw [le_div_iff₀ (by positivity)]
          have hnn : 0 ≤ Real.sqrt (n : ℝ) - Real.sqrt ((n - k : ℕ) : ℝ) := by
            have := Real.sqrt_le_sqrt hnk_le_n
            linarith
          nlinarith
        have hexp_cmp :
            Real.exp (alpha * Real.sqrt (n : ℝ)) *
              Real.exp (-((2 * j + 1 : ℕ) : ℝ) * ((m : ℝ) * t)) ≤
            Real.exp (alpha * Real.sqrt ((n - k : ℕ) : ℝ)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hkt : ((2 * j + 1 : ℕ) : ℝ) * ((m : ℝ) * t) =
              alpha * ((k : ℝ) / (gamma * Real.sqrt (n : ℝ))) := by
            have hk_cast : (k : ℝ) = ((2 * j + 1 : ℕ) : ℝ) * (m : ℝ) := by
              dsimp only [k]; push_cast; ring
            dsimp only [t]; rw [hk_cast]; ring
          rw [neg_mul, hkt]
          have : alpha * (Real.sqrt (n : ℝ) - Real.sqrt ((n - k : ℕ) : ℝ)) ≤
              alpha * ((k : ℝ) / (gamma * Real.sqrt (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
          linarith
        have h2j1_nn : 0 ≤ ((2 * j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hstep1 :
            Real.exp (alpha * Real.sqrt (n : ℝ)) / (n : ℝ) *
              (((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * ((m : ℝ) * t))) =
            ((2 * j + 1 : ℕ) : ℝ) *
              ((Real.exp (alpha * Real.sqrt (n : ℝ)) *
                Real.exp (-((2 * j + 1 : ℕ) : ℝ) * ((m : ℝ) * t))) / (n : ℝ)) := by ring
        rw [hstep1]
        refine mul_le_mul_of_nonneg_left ?_ h2j1_nn
        exact (div_le_div_of_nonneg_right hexp_cmp hn_pos.le).trans h20d
      -- Now lower bound each m ∈ [1..16] via odd_exp_sum_lb
      have hinner_lb :
          (n : ℝ) ≤ ∑ m ∈ Finset.Icc (1 : ℕ) 16, ∑ j ∈ Finset.Icc 1 (J m),
            ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * ((m : ℝ) * t)) := by
        have hm_term : ∀ m ∈ Finset.Icc (1 : ℕ) 16,
            (n : ℝ) * ((gamma / alpha) ^ 2 / 2 *
              ((1 - (22 / 1000 : ℝ) / (1 - (24 * (m : ℝ) / 1000)) ^ 2) / (m : ℝ) ^ 2)) - 1 ≤
            ∑ j ∈ Finset.Icc 1 (J m),
              ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * ((m : ℝ) * t)) := by
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
          have hm16 : m ≤ 16 := (Finset.mem_Icc.1 hm).2
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hm_le16 : (m : ℝ) ≤ 16 := by exact_mod_cast hm16
          let y := (m : ℝ) * t
          have hy0 : 0 < y := mul_pos hm_pos ht_pos
          have hy_ub : y ≤ 24 * (m : ℝ) / 1000 := by
            dsimp only [y]; nlinarith
          have hy1 : y ≤ 9 / 10 := by linarith
          have h2J3_nat : n < 5 * ((2 * J m + 3) * m) := by
            have hdiv : 17 ≤ (n / 5) / m := by
              rw [Nat.le_div_iff_mul_le (by omega)]; omega
            have h1 : (n / 5) / m + 1 ≤ 2 * J m + 3 := by dsimp only [J]; omega
            have h2 : n / 5 < ((n / 5) / m + 1) * m := by
              have := Nat.lt_div_mul_add (a := n / 5) (by omega : 0 < m)
              nlinarith
            have h3 : n / 5 + 1 ≤ (2 * J m + 3) * m :=
              Nat.succ_le_of_lt (h2.trans_le (Nat.mul_le_mul_right m h1))
            omega
          have h2J3_real : (n : ℝ) / 5 ≤ ((2 * J m + 3 : ℕ) : ℝ) * (m : ℝ) := by
            have hcast : (n : ℝ) < (5 * ((2 * J m + 3) * m) : ℕ) := by exact_mod_cast h2J3_nat
            push_cast at hcast ⊢
            linarith
          have hz : (65 / 10 : ℝ) ≤ ((2 * J m + 3 : ℕ) : ℝ) * y := by
            have h1 : (n : ℝ) / 5 * t ≤ ((2 * J m + 3 : ℕ) : ℝ) * y := by
              have : ((2 * J m + 3 : ℕ) : ℝ) * y = (((2 * J m + 3 : ℕ) : ℝ) * (m : ℝ)) * t := by
                dsimp only [y]; ring
              rw [this]
              exact mul_le_mul_of_nonneg_right h2J3_real ht_pos.le
            have h2 : (n : ℝ) / 5 * t = (alpha / (5 * gamma)) * Real.sqrt (n : ℝ) := by
              dsimp only [t]
              have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
              field_simp
              rw [hsq]
              ring
            have hsq374 : (374 / 10 : ℝ) ≤ Real.sqrt (n : ℝ) := by
              rw [Real.le_sqrt (by norm_num) hn_pos.le]
              have : (1400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
              linarith
            have h3 : (65 / 10 : ℝ) ≤ (alpha / (5 * gamma)) * (374 / 10) := by
              dsimp only [alpha, gamma]; norm_num
            have h4 : (alpha / (5 * gamma)) * (374 / 10) ≤ (alpha / (5 * gamma)) * Real.sqrt (n : ℝ) :=
              mul_le_mul_of_nonneg_left hsq374 (by positivity)
            linarith
          have hlb := odd_exp_sum_lb hy0 hy1 hz
          have h1my : 1 - 24 * (m : ℝ) / 1000 ≤ 1 - y := by linarith
          have h1my_pos : 0 < 1 - 24 * (m : ℝ) / 1000 := by linarith
          have hdiv_le : (22 / 1000 : ℝ) / (1 - y) ^ 2 ≤
              (22 / 1000 : ℝ) / (1 - 24 * (m : ℝ) / 1000) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos h1my_pos) (by nlinarith)
          have h1y2 : 1 / (2 * y ^ 2) = (n : ℝ) * ((gamma / alpha) ^ 2 / 2 / (m : ℝ) ^ 2) := by
            dsimp only [y, t]
            have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
            field_simp
            rw [hsq]
          have hcmp :
              (n : ℝ) * ((gamma / alpha) ^ 2 / 2 *
                ((1 - (22 / 1000 : ℝ) / (1 - 24 * (m : ℝ) / 1000) ^ 2) / (m : ℝ) ^ 2)) - 1 ≤
              (1 / (2 * y ^ 2)) * (1 - (22 / 1000 : ℝ) / (1 - y) ^ 2) - 1 := by
            rw [h1y2]
            have hcoef_nn : 0 ≤ (n : ℝ) * ((gamma / alpha) ^ 2 / 2 / (m : ℝ) ^ 2) := by positivity
            have hmul := mul_le_mul_of_nonneg_left (show 1 - (22 / 1000 : ℝ) / (1 - 24 * (m : ℝ) / 1000) ^ 2 ≤
                1 - (22 / 1000 : ℝ) / (1 - y) ^ 2 by linarith) hcoef_nn
            have hring : (n : ℝ) * ((gamma / alpha) ^ 2 / 2 *
                ((1 - (22 / 1000 : ℝ) / (1 - 24 * (m : ℝ) / 1000) ^ 2) / (m : ℝ) ^ 2)) =
                (n : ℝ) * ((gamma / alpha) ^ 2 / 2 / (m : ℝ) ^ 2) *
                (1 - (22 / 1000 : ℝ) / (1 - 24 * (m : ℝ) / 1000) ^ 2) := by ring
            linarith
          exact hcmp.trans hlb
        have hsum16 := Finset.sum_le_sum hm_term
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
          ← Finset.mul_sum] at hsum16
        have hconst16 := const16_lb
        have hn1400 : (1400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
        have h16n : (16 : ℝ) ≤ (n : ℝ) * (16 / 1400) := by linarith
        have hfin : (n : ℝ) ≤ (n : ℝ) * ∑ m ∈ Finset.Icc (1 : ℕ) 16, ((gamma / alpha) ^ 2 / 2 *
              ((1 - (22 / 1000 : ℝ) / (1 - (24 * (m : ℝ) / 1000)) ^ 2) / (m : ℝ) ^ 2)) -
            ((16 + 1 - 1 : ℕ) : ℝ) * 1 := by
          have hmul := mul_le_mul_of_nonneg_left hconst16 hn_pos.le
          dsimp only [gamma, alpha]
          norm_num
          linarith
        exact hfin.trans hsum16
      have hfinal : Real.exp (alpha * Real.sqrt (n : ℝ)) ≤
          (Real.exp (alpha * Real.sqrt (n : ℝ)) / (n : ℝ)) *
            ∑ m ∈ Finset.Icc 1 16, ∑ j ∈ Finset.Icc 1 (J m),
              ((2 * j + 1 : ℕ) : ℝ) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * ((m : ℝ) * t)) := by
        have h1 := mul_le_mul_of_nonneg_left hinner_lb
          (div_nonneg (Real.exp_pos (alpha * Real.sqrt (n : ℝ))).le hn_pos.le)
        rwa [div_mul_cancel₀ _ hn_pos.ne'] at h1
      exact (hfinal.trans hih_sum).trans hdouble_real

/-! ## Section 4: Zero-Integral 46-Bin Abel Summation and Average `ω(p)` Lower Bound -/

private def oddGe3Le (M n : ℕ) : Finset n.Partition :=
  (oddGe3 n).filter (fun p => ∀ a ∈ p.parts, a ≤ 2 * M + 1)

private lemma finite_omega_gf_aux (N : ℕ) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    ∀ M : ℕ,
      ∑ m ∈ Finset.range (N + 1), ∑ p ∈ oddGe3Le M m, u ^ (omegaPart p) * Real.exp (-(m : ℝ) * t) ≤
        ∏ j ∈ Finset.Icc 1 M, (1 + u / (Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) - 1)) := by
  intro M
  induction M with
  | zero =>
    simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty]
    have hzero : ∑ p ∈ oddGe3Le 0 0, u ^ (omegaPart p) * Real.exp (-(0 : ℝ) * t) = 1 := by
      have hp0 : oddGe3Le 0 0 = {⟨0, fun h => absurd h (Multiset.notMem_zero _), rfl⟩} := by
        ext p
        simp only [oddGe3Le, Finset.mem_filter, Finset.mem_singleton, mem_oddGe3]
        constructor
        · intro _
          apply Nat.Partition.ext
          change p.parts = 0
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro a ha
          have hpos := p.parts_pos ha
          have hle := Multiset.le_sum_of_mem ha
          rw [p.parts_sum] at hle
          omega
        · rintro rfl
          exact ⟨⟨fun _ h => absurd h (Multiset.notMem_zero _),
            fun _ h => absurd h (Multiset.notMem_zero _)⟩,
            fun _ h => absurd h (Multiset.notMem_zero _)⟩
      rw [hp0, Finset.sum_singleton]
      simp [omegaPart]
    have hpos_m : ∀ m ∈ Finset.range (N + 1), m ≠ 0 →
        ∑ p ∈ oddGe3Le 0 m, u ^ (omegaPart p) * Real.exp (-(m : ℝ) * t) = 0 := by
      intro m _ hm0
      have hemp : oddGe3Le 0 m = ∅ := by
        rw [oddGe3Le, Finset.filter_eq_empty_iff]
        intro p hp hle
        have hne : p.parts ≠ 0 := by
          intro h0
          have hs := p.parts_sum
          rw [h0, Multiset.sum_zero] at hs
          omega
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have h3 := (mem_oddGe3.1 hp).2 a ha
        have h1 := hle a ha
        omega
      rw [hemp, Finset.sum_empty]
    rw [Finset.sum_eq_single 0 (fun m hm hm0 => hpos_m m hm hm0) (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
    simpa using hzero.le
  | succ M ih =>
    let a := 2 * (M + 1) + 1
    have ha3 : 3 ≤ a := by dsimp only [a]; omega
    have haodd : Odd a := ⟨M + 1, rfl⟩
    let F : ℕ → ℝ := fun m => ∑ p ∈ oddGe3Le M m, u ^ (omegaPart p) * Real.exp (-(m : ℝ) * t)
    have hF_nn : ∀ m, 0 ≤ F m := fun m =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hu _) (Real.exp_pos _).le
    have hpart_m : ∀ m ≤ N,
        ∑ p ∈ oddGe3Le (M + 1) m, u ^ (omegaPart p) * Real.exp (-(m : ℝ) * t) =
          F m + ∑ c ∈ Finset.Icc 1 N,
            if a * c ≤ m then u * Real.exp (-((c * a : ℕ) : ℝ) * t) * F (m - a * c) else 0 := by
      intro m hmN
      have hfib :
          ∑ p ∈ oddGe3Le (M + 1) m, u ^ (omegaPart p) * Real.exp (-(m : ℝ) * t) =
          ∑ c ∈ Finset.range (N + 1),
            ∑ p ∈ (oddGe3Le (M + 1) m).filter (fun p => p.parts.count a = c),
              u ^ (omegaPart p) * Real.exp (-(m : ℝ) * t) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun p _ => ?_) _
        rw [Finset.mem_range]
        have hrep : Multiset.replicate (p.parts.count a) a ≤ p.parts := by
          rw [Multiset.le_iff_count]
          intro x; rw [Multiset.count_replicate]
          split_ifs with hx
          · subst hx; exact le_rfl
          · exact Nat.zero_le _
        have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hrep)
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
        have hle1 : p.parts.count a * a ≤ m := by omega
        have hle2 : p.parts.count a ≤ p.parts.count a * a := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [hfib]
      have hsplit0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext c; simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit0, Finset.sum_insert (by simp)]
      refine congrArg₂ (· + ·) ?_ ?_
      · have h0 : (oddGe3Le (M + 1) m).filter (fun p => p.parts.count a = 0) = oddGe3Le M m := by
          ext p
          simp only [oddGe3Le, Finset.mem_filter, mem_oddGe3]
          constructor
          · rintro ⟨⟨⟨hodd, hge3⟩, hle⟩, hc0⟩
            refine ⟨⟨hodd, hge3⟩, fun b hb => ?_⟩
            have hble := hle b hb
            have hbne : b ≠ a := fun h => by
              have hpos := Multiset.count_pos.mpr (h ▸ hb)
              omega
            rcases hodd b hb with ⟨k, rfl⟩
            dsimp only [a] at hbne
            omega
          · rintro ⟨⟨hodd, hge3⟩, hle⟩
            refine ⟨⟨⟨hodd, hge3⟩, fun b hb => by have := hle b hb; omega⟩, ?_⟩
            rw [Multiset.count_eq_zero]
            intro ha_mem
            have := hle a ha_mem
            dsimp only [a] at this
            omega
        rw [h0]
      · refine Finset.sum_congr rfl fun c hc => ?_
        have hc1 : 1 ≤ c := (Finset.mem_Icc.1 hc).1
        split_ifs with hcm
        · dsimp only [F]
          rw [Finset.mul_sum]
          refine Finset.sum_bij'
            (fun p hp => subReplicate m a c p (by have := (Finset.mem_filter.1 hp).2; omega))
            (fun r _ => addReplicate m a c (by omega) hcm r) ?_ ?_ ?_ ?_ ?_
          · intro p hp
            have hp1 := (Finset.mem_filter.1 hp).1
            have hcnt : p.parts.count a = c := (Finset.mem_filter.1 hp).2
            rw [oddGe3Le, Finset.mem_filter, mem_oddGe3] at hp1 ⊢
            refine ⟨⟨fun b hb => hp1.1.1 b (Multiset.subset_of_le (Multiset.sub_le_self _ _) hb),
              fun b hb => hp1.1.2 b (Multiset.subset_of_le (Multiset.sub_le_self _ _) hb)⟩,
              fun b hb => ?_⟩
            have hmemp : b ∈ p.parts := Multiset.subset_of_le (Multiset.sub_le_self _ _) hb
            have hble := hp1.2 b hmemp
            have hbne : b ≠ a := by
              intro hba; subst hba
              have hpos : 0 < (p.parts - Multiset.replicate c a).count a := Multiset.count_pos.mpr hb
              rw [Multiset.count_sub, Multiset.count_replicate_self, hcnt] at hpos
              omega
            rcases hp1.1.1 b hmemp with ⟨k, rfl⟩
            dsimp only [a] at hbne
            omega
          · intro r hr
            rw [oddGe3Le, Finset.mem_filter, mem_oddGe3] at hr
            rw [Finset.mem_filter, oddGe3Le, Finset.mem_filter, mem_oddGe3]
            refine ⟨⟨⟨fun b hb => ?_, fun b hb => ?_⟩, fun b hb => ?_⟩, ?_⟩
            · rcases Multiset.mem_add.1 hb with h | h
              · exact hr.1.1 b h
              · rw [Multiset.eq_of_mem_replicate h]; exact haodd
            · rcases Multiset.mem_add.1 hb with h | h
              · exact hr.1.2 b h
              · rw [Multiset.eq_of_mem_replicate h]; exact ha3
            · rcases Multiset.mem_add.1 hb with h | h
              · have := hr.2 b h; omega
              · rw [Multiset.eq_of_mem_replicate h]
            · change (r.parts + Multiset.replicate c a).count a = c
              have hnot : a ∉ r.parts := fun h => by have := hr.2 a h; dsimp only [a] at this; omega
              rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnot, Multiset.count_replicate_self, zero_add]
          · intro p hp
            apply Nat.Partition.ext
            change (p.parts - Multiset.replicate c a) + Multiset.replicate c a = p.parts
            refine Multiset.sub_add_cancel ?_
            rw [Multiset.le_iff_count]
            intro x; rw [Multiset.count_replicate]
            split_ifs with hx
            · subst hx; have := (Finset.mem_filter.1 hp).2; omega
            · exact Nat.zero_le _
          · intro r _
            apply Nat.Partition.ext
            change (r.parts + Multiset.replicate c a) - Multiset.replicate c a = r.parts
            exact add_tsub_cancel_right _ _
          · intro p hp
            have hcnt : p.parts.count a = c := (Finset.mem_filter.1 hp).2
            have hom : omegaPart p = omegaPart (subReplicate m a c p (by omega)) + 1 := by
              unfold omegaPart
              have hnot : a ∉ (subReplicate m a c p (by omega)).parts.toFinset := by
                rw [Multiset.mem_toFinset]
                intro hmem
                have hpos : 0 < (p.parts - Multiset.replicate c a).count a := Multiset.count_pos.mpr hmem
                rw [Multiset.count_sub, Multiset.count_replicate_self, hcnt] at hpos
                omega
              have heq_fs : p.parts.toFinset = insert a (subReplicate m a c p (by omega)).parts.toFinset := by
                ext x
                simp only [Multiset.mem_toFinset, Finset.mem_insert]
                constructor
                · intro hx
                  by_cases hxa : x = a
                  · exact Or.inl hxa
                  · right
                    change x ∈ p.parts - Multiset.replicate c a
                    rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_replicate, if_neg (Ne.symm hxa)]
                    simpa using Multiset.count_pos.mpr hx
                · rintro (rfl | hx)
                  · exact Multiset.count_pos.mp (by omega)
                  · exact Multiset.subset_of_le (Multiset.sub_le_self _ _) hx
              rw [heq_fs, Finset.card_insert_of_notMem hnot]
            rw [hom, pow_succ]
            have hexp : Real.exp (-(m : ℝ) * t) =
                Real.exp (-((c * a : ℕ) : ℝ) * t) * Real.exp (-((m - a * c : ℕ) : ℝ) * t) := by
              rw [← Real.exp_add]
              congr 1
              rw [Nat.cast_sub hcm]
              push_cast
              ring
            rw [hexp]
            ring
        · have hemp : (oddGe3Le (M + 1) m).filter (fun p => p.parts.count a = c) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro p _ hcnt
            have hrep : Multiset.replicate c a ≤ p.parts := by
              rw [Multiset.le_iff_count]
              intro x; rw [Multiset.count_replicate]
              split_ifs with hx
              · subst hx; omega
              · exact Nat.zero_le _
            have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hrep)
            simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
            have hcomm : c * a = a * c := mul_comm _ _
            omega
          rw [hemp, Finset.sum_empty]
    have hsum_step :
        ∑ m ∈ Finset.range (N + 1), ∑ p ∈ oddGe3Le (M + 1) m, u ^ (omegaPart p) * Real.exp (-(m : ℝ) * t) ≤
          (1 + u / (Real.exp ((a : ℝ) * t) - 1)) * ∑ k ∈ Finset.range (N + 1), F k := by
      have h1 :
          ∑ m ∈ Finset.range (N + 1), ∑ p ∈ oddGe3Le (M + 1) m, u ^ (omegaPart p) * Real.exp (-(m : ℝ) * t) =
          (∑ m ∈ Finset.range (N + 1), F m) +
          ∑ c ∈ Finset.Icc 1 N, u * Real.exp (-((c * a : ℕ) : ℝ) * t) *
            ∑ m ∈ (Finset.range (N + 1)).filter (fun m => a * c ≤ m), F (m - a * c) := by
        rw [Finset.sum_congr rfl fun m hm => hpart_m m (Nat.lt_succ_iff.mp (Finset.mem_range.1 hm)),
          Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
      rw [h1]
      have hshift_le : ∀ c ∈ Finset.Icc 1 N,
          ∑ m ∈ (Finset.range (N + 1)).filter (fun m => a * c ≤ m), F (m - a * c) ≤
            ∑ k ∈ Finset.range (N + 1), F k := by
        intro c _
        calc ∑ m ∈ (Finset.range (N + 1)).filter (fun m => a * c ≤ m), F (m - a * c)
            = ∑ k ∈ ((Finset.range (N + 1)).filter (fun m => a * c ≤ m)).image (fun m => m - a * c), F k := by
              rw [Finset.sum_image]
              intro m₁ hm₁ m₂ hm₂ heq
              rw [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
              dsimp only at heq
              omega
          _ ≤ ∑ k ∈ Finset.range (N + 1), F k :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk => by
                  rcases Finset.mem_image.1 hk with ⟨m, hm, rfl⟩
                  rw [Finset.mem_filter, Finset.mem_range] at hm
                  rw [Finset.mem_range]; omega)
                (fun k _ _ => hF_nn k)
      have h2 :
          ∑ c ∈ Finset.Icc 1 N, u * Real.exp (-((c * a : ℕ) : ℝ) * t) *
            ∑ m ∈ (Finset.range (N + 1)).filter (fun m => a * c ≤ m), F (m - a * c) ≤
          (u * ∑ c ∈ Finset.Icc 1 N, Real.exp (-(c : ℝ) * ((a : ℝ) * t))) *
            ∑ k ∈ Finset.range (N + 1), F k := by
        rw [Finset.mul_sum (a := u), Finset.sum_mul]
        refine Finset.sum_le_sum fun c hc => ?_
        have hexp_eq : Real.exp (-((c * a : ℕ) : ℝ) * t) = Real.exp (-(c : ℝ) * ((a : ℝ) * t)) := by
          congr 1; push_cast; ring
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_left (hshift_le c hc) (mul_nonneg hu (Real.exp_pos _).le)
      have hgeom_ub :
          u * ∑ c ∈ Finset.Icc 1 N, Real.exp (-(c : ℝ) * ((a : ℝ) * t)) ≤
            u / (Real.exp ((a : ℝ) * t) - 1) := by
        rw [geom_sum_exp_neg N (by positivity)]
        have hden_pos : 0 < Real.exp ((a : ℝ) * t) - 1 := by
          linarith [Real.add_one_le_exp ((a : ℝ) * t), show (0 : ℝ) < (a : ℝ) * t by positivity]
        have hnum_le : 1 - Real.exp (-(N : ℝ) * ((a : ℝ) * t)) ≤ 1 := by
          linarith [Real.exp_pos (-(N : ℝ) * ((a : ℝ) * t))]
        calc u * ((1 - Real.exp (-(N : ℝ) * ((a : ℝ) * t))) / (Real.exp ((a : ℝ) * t) - 1))
            ≤ u * (1 / (Real.exp ((a : ℝ) * t) - 1)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le hden_pos.le) hu
          _ = u / (Real.exp ((a : ℝ) * t) - 1) := by ring
      have hS_nn : 0 ≤ ∑ k ∈ Finset.range (N + 1), F k := Finset.sum_nonneg fun k _ => hF_nn k
      have h3 := mul_le_mul_of_nonneg_right hgeom_ub hS_nn
      linarith
    have hprod_split :
        ∏ j ∈ Finset.Icc 1 (M + 1), (1 + u / (Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) - 1)) =
        (1 + u / (Real.exp ((a : ℝ) * t) - 1)) *
          ∏ j ∈ Finset.Icc 1 M, (1 + u / (Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) - 1)) := by
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
    rw [hprod_split]
    have hfac_nn : 0 ≤ 1 + u / (Real.exp ((a : ℝ) * t) - 1) := by
      have : 0 < Real.exp ((a : ℝ) * t) - 1 := by
        linarith [Real.add_one_le_exp ((a : ℝ) * t), show (0 : ℝ) < (a : ℝ) * t by positivity]
      positivity
    exact hsum_step.trans (mul_le_mul_of_nonneg_left ih hfac_nn)

private lemma finite_omega_gf (n : ℕ) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) :
    ∑ p ∈ oddGe3 n, u ^ (omegaPart p) * Real.exp (-(n : ℝ) * t) ≤
      ∏ j ∈ Finset.Icc 1 (n / 2), (1 + u / (Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) - 1)) := by
  have heq : oddGe3 n = oddGe3Le (n / 2) n := by
    ext p
    simp only [oddGe3Le, Finset.mem_filter, iff_self_and]
    intro hp a ha
    have hle : a ≤ n := by have := Multiset.le_sum_of_mem ha; rwa [p.parts_sum] at this
    rcases (mem_oddGe3.1 hp).1 a ha with ⟨k, rfl⟩
    omega
  rw [heq]
  have hsingle :
      ∑ p ∈ oddGe3Le (n / 2) n, u ^ (omegaPart p) * Real.exp (-(n : ℝ) * t) ≤
      ∑ m ∈ Finset.range (n + 1), ∑ p ∈ oddGe3Le (n / 2) m, u ^ (omegaPart p) * Real.exp (-(m : ℝ) * t) :=
    Finset.single_le_sum
      (f := fun m => ∑ p ∈ oddGe3Le (n / 2) m, u ^ (omegaPart p) * Real.exp (-(m : ℝ) * t))
      (fun m _ => Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hu _) (Real.exp_pos _).le)
      (Finset.mem_range.mpr (by omega))
  exact hsingle.trans (finite_omega_gf_aux n hu ht (n / 2))

private lemma jensen_exp_avg {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) (L : ℝ) :
    let μ := (∑ x ∈ s, f x) / (s.card : ℝ)
    (s.card : ℝ) * Real.exp (L * μ) ≤ ∑ x ∈ s, Real.exp (L * f x) := by
  intro μ
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have h1 : ∀ x ∈ s, Real.exp (L * μ) * (1 + L * (f x - μ)) ≤ Real.exp (L * f x) := fun x _ => by
    have hexp := Real.add_one_le_exp (L * (f x - μ))
    have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (L * μ)).le
    rw [← Real.exp_add] at hmul
    have heq : L * μ + L * (f x - μ) = L * f x := by ring
    rw [heq] at hmul
    linarith
  have hsum := Finset.sum_le_sum h1
  rw [← Finset.mul_sum] at hsum
  have hlin : ∑ x ∈ s, (1 + L * (f x - μ)) = (s.card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hμ : (s.card : ℝ) * μ = ∑ x ∈ s, f x := mul_div_cancel₀ _ hcard_pos.ne'
    rw [hμ, sub_self, mul_zero, add_zero]
  rw [hlin] at hsum
  linarith

-- Fourth-root elementary Bin 0 lemmas (zero rpow!)
private noncomputable def fourthRoot (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

private lemma fourthRoot_nonneg (x : ℝ) : 0 ≤ fourthRoot x := Real.sqrt_nonneg _

private lemma fourthRoot_pos {x : ℝ} (hx : 0 < x) : 0 < fourthRoot x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)

private lemma fourthRoot_pow_four {x : ℝ} (hx : 0 ≤ x) : (fourthRoot x) ^ 4 = x := by
  dsimp only [fourthRoot]
  have h1 : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  calc (Real.sqrt (Real.sqrt x)) ^ 4 = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt x) ^ 2 := by rw [h1]
    _ = x := Real.sq_sqrt hx

private lemma fourthRoot_mul {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) :
    fourthRoot (x * y) = fourthRoot x * fourthRoot y := by
  dsimp only [fourthRoot]
  rw [Real.sqrt_mul hx, Real.sqrt_mul (Real.sqrt_nonneg x)]

private lemma fourthRoot_div {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) :
    fourthRoot (x / y) = fourthRoot x / fourthRoot y := by
  dsimp only [fourthRoot]
  rw [Real.sqrt_div hx, Real.sqrt_div (Real.sqrt_nonneg x)]

private lemma fourthRoot_mono {x y : ℝ} (h : x ≤ y) : fourthRoot x ≤ fourthRoot y :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

private lemma log_one_add_le_four_fourthRoot {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ 4 * fourthRoot x := by
  let r := fourthRoot x
  have hr : 0 ≤ r := fourthRoot_nonneg x
  have hr4 : r ^ 4 = x := fourthRoot_pow_four hx
  have h1 : 1 + x ≤ (1 + r) ^ 4 := by
    have : (1 + r) ^ 4 - (1 + r ^ 4) = 4 * r + 6 * r ^ 2 + 4 * r ^ 3 := by ring
    have hnn : 0 ≤ 4 * r + 6 * r ^ 2 + 4 * r ^ 3 := by positivity
    linarith
  calc Real.log (1 + x)
      ≤ Real.log ((1 + r) ^ 4) := Real.log_le_log (by linarith) h1
    _ = 4 * Real.log (1 + r) := by rw [Real.log_pow]; norm_num
    _ ≤ 4 * ((1 + r) - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by linarith)) (by norm_num)
    _ = 4 * r := by ring

private lemma sum_inv_fourthRoot_odd_le (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, 1 / fourthRoot ((2 * j + 1 : ℕ) : ℝ) ≤
      (2 / 3 : ℝ) * (fourthRoot ((2 * J + 1 : ℕ) : ℝ)) ^ 3 := by
  induction J with
  | zero =>
    simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty]
    exact mul_nonneg (by norm_num) (pow_nonneg (fourthRoot_nonneg _) 3)
  | succ J ih =>
    have hsplit : Finset.Icc 1 (J + 1) = insert (J + 1) (Finset.Icc 1 J) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    let a := fourthRoot ((2 * J + 1 : ℕ) : ℝ)
    let b := fourthRoot ((2 * (J + 1) + 1 : ℕ) : ℝ)
    have ha : 0 ≤ a := fourthRoot_nonneg _
    have hb : 0 < b := fourthRoot_pos (by positivity)
    have ha4 : a ^ 4 = ((2 * J + 1 : ℕ) : ℝ) := fourthRoot_pow_four (Nat.cast_nonneg _)
    have hb4 : b ^ 4 = ((2 * (J + 1) + 1 : ℕ) : ℝ) := fourthRoot_pow_four (Nat.cast_nonneg _)
    have hdiff4 : b ^ 4 - a ^ 4 = 2 := by rw [hb4, ha4]; push_cast; ring
    have hstep : 1 / b ≤ (2 / 3 : ℝ) * (b ^ 3 - a ^ 3) := by
      rw [div_le_iff₀ hb]
      have hpoly : 4 * b * (b ^ 3 - a ^ 3) - 3 * (b ^ 4 - a ^ 4) =
          (b - a) ^ 2 * (b ^ 2 + 2 * b * a + 3 * a ^ 2) := by ring
      have hnn : 0 ≤ (b - a) ^ 2 * (b ^ 2 + 2 * b * a + 3 * a ^ 2) := by positivity
      linarith
    linarith

-- Certified 46-bin integer tables (scaled by 10000)
private def vsNum : List ℕ :=
  [25, 30, 36, 43, 51, 61, 72, 85, 101, 120, 142, 168, 199, 235, 278, 329, 389, 460, 543,
   641, 757, 894, 1055, 1245, 1470, 1735, 2048, 2417, 2853, 3367, 3974, 4690, 5535, 6532,
   7708, 9096, 10734, 12667, 14948, 17639, 20815, 24562, 28984, 34202, 40359, 47624, 56197]

private def csNum : List ℕ :=
  [37140, 35358, 33587, 31871, 30236, 28535, 26974, 25429, 23844, 22283, 20785, 19319,
   17877, 16498, 15146, 13838, 12588, 11393, 10268, 9206, 8205, 7273, 6412, 5621, 4895,
   4239, 3647, 3118, 2646, 2230, 1865, 1546, 1269, 1031, 826, 653, 507, 385, 286, 206,
   143, 95, 60, 36, 21, 11]

private def D6 : ℕ := 720 * 10000 ^ 6
private def D10 : ℕ := 3628800 * 10000 ^ 10

private def e6Sub1Num (v : ℕ) : ℕ :=
  720 * v * 10000 ^ 5 + 360 * v ^ 2 * 10000 ^ 4 + 120 * v ^ 3 * 10000 ^ 3 +
    30 * v ^ 4 * 10000 ^ 2 + 6 * v ^ 5 * 10000 + v ^ 6

private def e10Num (c : ℕ) : ℕ :=
  3628800 * 10000 ^ 10 +
  3628800 * c * 10000 ^ 9 +
  1814400 * c ^ 2 * 10000 ^ 8 +
  604800 * c ^ 3 * 10000 ^ 7 +
  151200 * c ^ 4 * 10000 ^ 6 +
  30240 * c ^ 5 * 10000 ^ 5 +
  5040 * c ^ 6 * 10000 ^ 4 +
  720 * c ^ 7 * 10000 ^ 3 +
  90 * c ^ 8 * 10000 ^ 2 +
  10 * c ^ 9 * 10000 +
  c ^ 10

private def binCheckAll : Bool :=
  (List.range 46).all fun k =>
    let vk := vsNum.getD k 0
    let vk1 := vsNum.getD (k + 1) 0
    let ck := csNum.getD k 0
    let ck1 := csNum.getD (k + 1) 0
    let s6 := e6Sub1Num vk
    let e10 := e10Num ck
    decide (0 < vk) &&
    decide (vk < vk1) &&
    decide (ck1 ≤ ck) &&
    decide ((10 * s6 + D6) * D10 ≤ 10 * s6 * e10)

private def areaNum : ℕ :=
  ((List.range 46).map fun k => (vsNum.getD (k + 1) 0 - vsNum.getD k 0) * csNum.getD k 0).sum

private theorem bin_table_cert :
    binCheckAll = true ∧
    areaNum ≤ 36400000 ∧
    1000000 * D6 ≤ 9900 * e6Sub1Num 56197 ∧
    vsNum.getD 0 0 = 25 ∧
    vsNum.getD 46 0 = 56197 ∧
    csNum.getD 0 0 = 37140 := by
  decide +kernel

private noncomputable def vBin (k : ℕ) : ℝ := (vsNum.getD k 0 : ℝ) / 10000
private noncomputable def cBin (k : ℕ) : ℝ := (csNum.getD k 0 : ℝ) / 10000

private lemma e6Sub1Num_eq (v : ℕ) :
    let x : ℝ := (v : ℝ) / 10000
    (e6Sub1Num v : ℝ) / (D6 : ℝ) =
      x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 := by
  intro x
  dsimp only [e6Sub1Num, D6, x]
  push_cast
  field_simp
  ring

private lemma e10Num_eq (c : ℕ) :
    let x : ℝ := (c : ℝ) / 10000
    (e10Num c : ℝ) / (D10 : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
      x ^ 7 / 5040 + x ^ 8 / 40320 + x ^ 9 / 362880 + x ^ 10 / 3628800 := by
  intro x
  dsimp only [e10Num, D10, x]
  push_cast
  field_simp
  ring

private lemma g_le_cBin {k : ℕ} (hk : k < 46) {v : ℝ} (hv : vBin k < v) :
    Real.log (1 + (1 / 10 : ℝ) / (Real.exp v - 1)) ≤ cBin k := by
  have hmem : k ∈ List.range 46 := List.mem_range.mpr hk
  have hall := List.all_eq_true.mp bin_table_cert.1 k hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  rcases hall with ⟨⟨⟨hvk_pos, _⟩, _⟩, hineq⟩
  have hvk_nn : 0 ≤ vBin k := by dsimp only [vBin]; positivity
  have hvk_rpos : 0 < vBin k := by
    dsimp only [vBin]
    have : (0 : ℝ) < (vsNum.getD k 0 : ℝ) := by exact_mod_cast hvk_pos
    positivity
  have hv_pos : 0 < v := hvk_rpos.trans hv
  have hs6_pos : (0 : ℝ) < (e6Sub1Num (vsNum.getD k 0) : ℝ) := by
    have : 0 < vsNum.getD k 0 := hvk_pos
    have : 0 < e6Sub1Num (vsNum.getD k 0) := by
      unfold e6Sub1Num; positivity
    exact_mod_cast this
  have hD6_pos : (0 : ℝ) < (D6 : ℝ) := by unfold D6; positivity
  have hD10_pos : (0 : ℝ) < (D10 : ℝ) := by unfold D10; positivity
  have hexp_v : (e6Sub1Num (vsNum.getD k 0) : ℝ) / (D6 : ℝ) ≤ Real.exp v - 1 := by
    have h1 := exp_ge_e6 hvk_nn
    have h2 := e6Sub1Num_eq (vsNum.getD k 0)
    have h3 : Real.exp (vBin k) ≤ Real.exp v := Real.exp_le_exp.mpr hv.le
    dsimp only [vBin] at h1 h3
    linarith
  have hexp_c : (e10Num (csNum.getD k 0) : ℝ) / (D10 : ℝ) ≤ Real.exp (cBin k) := by
    have h1 := exp_ge_e10 (show 0 ≤ cBin k by dsimp only [cBin]; positivity)
    have h2 := e10Num_eq (csNum.getD k 0)
    dsimp only [cBin] at h1 ⊢
    linarith
  have hrat : 1 + (1 / 10 : ℝ) / ((e6Sub1Num (vsNum.getD k 0) : ℝ) / (D6 : ℝ)) ≤
      (e10Num (csNum.getD k 0) : ℝ) / (D10 : ℝ) := by
    have hcast : (((10 * e6Sub1Num (vsNum.getD k 0) + D6) * D10 : ℕ) : ℝ) ≤
        ((10 * e6Sub1Num (vsNum.getD k 0) * e10Num (csNum.getD k 0) : ℕ) : ℝ) := by
      exact_mod_cast hineq
    push_cast at hcast
    have h1 : 1 + (1 / 10 : ℝ) / ((e6Sub1Num (vsNum.getD k 0) : ℝ) / (D6 : ℝ)) =
        (10 * (e6Sub1Num (vsNum.getD k 0) : ℝ) + (D6 : ℝ)) /
          (10 * (e6Sub1Num (vsNum.getD k 0) : ℝ)) := by
      field_simp
    rw [h1, div_le_div_iff₀ (by positivity) hD10_pos]
    linarith
  have h1 : 1 + (1 / 10 : ℝ) / (Real.exp v - 1) ≤ Real.exp (cBin k) := by
    have hden_pos : 0 < (e6Sub1Num (vsNum.getD k 0) : ℝ) / (D6 : ℝ) := div_pos hs6_pos hD6_pos
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 10) hden_pos hexp_v
    linarith
  have hlhs_pos : 0 < 1 + (1 / 10 : ℝ) / (Real.exp v - 1) := by
    have : 0 < Real.exp v - 1 := by linarith [Real.add_one_le_exp v]
    positivity
  calc Real.log (1 + (1 / 10 : ℝ) / (Real.exp v - 1))
      ≤ Real.log (Real.exp (cBin k)) := Real.log_le_log hlhs_pos h1
    _ = cBin k := Real.log_exp _

-- Discrete Abel summation for monotone nonincreasing weights C_0 ≥ C_1 ≥ ... ≥ C_{L-1} ≥ 0
private lemma abel_sum_le (L : ℕ) (C A B : ℕ → ℝ)
    (hC_nn : ∀ k < L, 0 ≤ C k)
    (hC_anti : ∀ k, k + 1 < L → C (k + 1) ≤ C k)
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hAB : ∀ k, 1 ≤ k → k ≤ L → A k ≤ B k + 1) :
    ∑ k ∈ Finset.range L, C k * (A (k + 1) - A k) ≤
      (∑ k ∈ Finset.range L, C k * (B (k + 1) - B k)) + (if L = 0 then 0 else C 0) := by
  have hpart : ∀ (m : ℕ) (F : ℕ → ℝ), F 0 = 0 →
      ∑ k ∈ Finset.range m, C k * (F (k + 1) - F k) =
        (if m = 0 then 0 else C (m - 1) * F m) +
        ∑ k ∈ Finset.range (m - 1), (C k - C (k + 1)) * F (k + 1) := by
    intro m F hF0
    induction m with
    | zero => simp
    | succ m ih =>
      cases m with
      | zero => simp [hF0]
      | succ m =>
        rw [Finset.sum_range_succ, ih]
        have h1 : (m + 1 + 1 - 1) = m + 1 := rfl
        have h2 : (m + 1 - 1) = m := rfl
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, h1, h2]
        rw [Finset.sum_range_succ]
        ring
  cases L with
  | zero => simp
  | succ m =>
    rw [hpart (m + 1) A hA0, hpart (m + 1) B hB0]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have htele : C m + ∑ k ∈ Finset.range m, (C k - C (k + 1)) = C 0 := by
      clear hC_nn hC_anti hA0 hB0 hAB hpart
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        linarith
    have hlast : C m * A (m + 1) ≤ C m * (B (m + 1) + 1) :=
      mul_le_mul_of_nonneg_left (hAB (m + 1) (by omega) le_rfl) (hC_nn m (by omega))
    have hmid : ∑ k ∈ Finset.range m, (C k - C (k + 1)) * A (k + 1) ≤
        ∑ k ∈ Finset.range m, (C k - C (k + 1)) * (B (k + 1) + 1) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      refine mul_le_mul_of_nonneg_left (hAB (k + 1) (by omega) (by omega)) ?_
      linarith [hC_anti k (by omega)]
    have hexp : ∑ k ∈ Finset.range m, (C k - C (k + 1)) * (B (k + 1) + 1) =
        (∑ k ∈ Finset.range m, (C k - C (k + 1)) * B (k + 1)) +
        ∑ k ∈ Finset.range m, (C k - C (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith

private lemma odd_count_in_interval {n : ℕ} {t a b : ℝ} (ht : 0 < t) (hab : a ≤ b) :
    (((Finset.Icc 1 (n / 2)).filter
      (fun j => a < ((2 * j + 1 : ℕ) : ℝ) * t ∧ ((2 * j + 1 : ℕ) : ℝ) * t ≤ b)).card : ℝ) ≤
      (b - a) / (2 * t) + 1 := by
  let S := (Finset.Icc 1 (n / 2)).filter
    (fun j => a < ((2 * j + 1 : ℕ) : ℝ) * t ∧ ((2 * j + 1 : ℕ) : ℝ) * t ≤ b)
  change (S.card : ℝ) ≤ (b - a) / (2 * t) + 1
  by_cases hne : S.Nonempty
  · let jmin := S.min' hne
    let jmax := S.max' hne
    have hmin_mem : jmin ∈ S := Finset.min'_mem S hne
    have hmax_mem : jmax ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc jmin jmax := fun j hj =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
    have hcard_le : S.card ≤ jmax - jmin + 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      have hle : jmin ≤ jmax := Finset.min'_le S jmax hmax_mem
      omega
    have hmin_gt : a < ((2 * jmin + 1 : ℕ) : ℝ) * t := (Finset.mem_filter.1 hmin_mem).2.1
    have hmax_le : ((2 * jmax + 1 : ℕ) : ℝ) * t ≤ b := (Finset.mem_filter.1 hmax_mem).2.2
    have hle : jmin ≤ jmax := Finset.min'_le S jmax hmax_mem
    have hdiff : (2 * ((jmax - jmin : ℕ) : ℝ)) * t < b - a := by
      have hcast : ((2 * jmax + 1 : ℕ) : ℝ) - ((2 * jmin + 1 : ℕ) : ℝ) =
          2 * ((jmax - jmin : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle]; push_cast; ring
      nlinarith
    have hcard_r : (S.card : ℝ) ≤ ((jmax - jmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    have hdiv : ((jmax - jmin : ℕ) : ℝ) < (b - a) / (2 * t) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (b - a) / (2 * t) := div_nonneg (by linarith) (by positivity)
    linarith

private lemma log_prod_bound (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 100) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
      Real.log (1 + (1 / 10 : ℝ) / (Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) - 1)) ≤
    (1995 / 10000 : ℝ) / t + 37140 / 10000 := by
  let g : ℝ → ℝ := fun v => Real.log (1 + (1 / 10 : ℝ) / (Real.exp v - 1))
  let S : Finset ℕ := Finset.Icc 1 (n / 2)
  let S_lo := S.filter (fun j => ((2 * j + 1 : ℕ) : ℝ) * t ≤ vBin 0)
  let S_mid := S.filter (fun j => vBin 0 < ((2 * j + 1 : ℕ) : ℝ) * t ∧
    ((2 * j + 1 : ℕ) : ℝ) * t ≤ vBin 46)
  let S_hi := S.filter (fun j => vBin 46 < ((2 * j + 1 : ℕ) : ℝ) * t)
  have hv0_eq : vBin 0 = 1 / 400 := by
    dsimp only [vBin]; rw [bin_table_cert.2.2.2.1]; norm_num
  have hv46_eq : vBin 46 = 56197 / 10000 := by
    dsimp only [vBin]; rw [bin_table_cert.2.2.2.2.1]; norm_num
  have hc0_eq : cBin 0 = 37140 / 10000 := by
    dsimp only [cBin]; rw [bin_table_cert.2.2.2.2.2]; norm_num
  have hpart_sum :
      ∑ j ∈ S, g (((2 * j + 1 : ℕ) : ℝ) * t) =
      (∑ j ∈ S_lo, g (((2 * j + 1 : ℕ) : ℝ) * t)) +
      (∑ j ∈ S_mid, g (((2 * j + 1 : ℕ) : ℝ) * t)) +
      (∑ j ∈ S_hi, g (((2 * j + 1 : ℕ) : ℝ) * t)) := by
    have hd12 : Disjoint S_lo S_mid := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have a1 := (Finset.mem_filter.1 h1).2
      have a2 := (Finset.mem_filter.1 h2).2.1
      linarith
    have hd13 : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have a1 := (Finset.mem_filter.1 h1).2
      have a2 := (Finset.mem_filter.1 h2).2
      linarith
    have hd23 : Disjoint S_mid S_hi := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have a1 := (Finset.mem_filter.1 h1).2.2
      have a2 := (Finset.mem_filter.1 h2).2
      linarith
    have hunion : S = S_lo ∪ S_mid ∪ S_hi := by
      ext j
      simp only [Finset.mem_union, S_lo, S_mid, S_hi, Finset.mem_filter]
      constructor
      · intro hj
        by_cases h1 : ((2 * j + 1 : ℕ) : ℝ) * t ≤ vBin 0
        · exact Or.inl (Or.inl ⟨hj, h1⟩)
        · by_cases h2 : ((2 * j + 1 : ℕ) : ℝ) * t ≤ vBin 46
          · exact Or.inl (Or.inr ⟨hj, lt_of_not_ge h1, h2⟩)
          · exact Or.inr ⟨hj, lt_of_not_ge h2⟩
      · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
    rw [hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.sum_union hd12]
  -- 1. Bin 0 (S_lo): ≤ (170 / 10000) / t
  have hlo : ∑ j ∈ S_lo, g (((2 * j + 1 : ℕ) : ℝ) * t) ≤ (170 / 10000 : ℝ) / t := by
    by_cases hne : S_lo.Nonempty
    · let J0 := S_lo.max' hne
      have hJ0_mem : J0 ∈ S_lo := Finset.max'_mem S_lo hne
      have hJ0_ub : ((2 * J0 + 1 : ℕ) : ℝ) * t ≤ 1 / 400 := by
        rw [← hv0_eq]; exact (Finset.mem_filter.1 hJ0_mem).2
      have hsub : S_lo ⊆ Finset.Icc 1 J0 := fun j hj =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1).1, Finset.le_max' S_lo j hj⟩
      have hterm : ∀ j ∈ S_lo,
          g (((2 * j + 1 : ℕ) : ℝ) * t) ≤
            4 * fourthRoot ((1 / 10 : ℝ) / t) * (1 / fourthRoot ((2 * j + 1 : ℕ) : ℝ)) := by
        intro j _
        have hv_pos : 0 < ((2 * j + 1 : ℕ) : ℝ) * t := by positivity
        have hexp_ge : ((2 * j + 1 : ℕ) : ℝ) * t ≤ Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) - 1 := by
          linarith [Real.add_one_le_exp (((2 * j + 1 : ℕ) : ℝ) * t)]
        have h1 : g (((2 * j + 1 : ℕ) : ℝ) * t) ≤
            Real.log (1 + (1 / 10 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) * t)) := by
          refine Real.log_le_log ?_ ?_
          · have : 0 < Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) - 1 := by linarith
            positivity
          · gcongr
        have h2 := log_one_add_le_four_fourthRoot
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) hv_pos.le)
        have h3 : fourthRoot ((1 / 10 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) * t)) =
            fourthRoot ((1 / 10 : ℝ) / t) * (1 / fourthRoot ((2 * j + 1 : ℕ) : ℝ)) := by
          rw [show (1 / 10 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) * t) =
              ((1 / 10 : ℝ) / t) / ((2 * j + 1 : ℕ) : ℝ) by ring]
          rw [fourthRoot_div (by positivity) (Nat.cast_nonneg _), mul_one_div]
        linarith
      calc ∑ j ∈ S_lo, g (((2 * j + 1 : ℕ) : ℝ) * t)
          ≤ ∑ j ∈ S_lo, 4 * fourthRoot ((1 / 10 : ℝ) / t) * (1 / fourthRoot ((2 * j + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ j ∈ Finset.Icc 1 J0,
              4 * fourthRoot ((1 / 10 : ℝ) / t) * (1 / fourthRoot ((2 * j + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
              exact mul_nonneg (mul_nonneg (by norm_num) (fourthRoot_nonneg _))
                (div_nonneg (by norm_num) (fourthRoot_nonneg _))
        _ = 4 * fourthRoot ((1 / 10 : ℝ) / t) *
              ∑ j ∈ Finset.Icc 1 J0, 1 / fourthRoot ((2 * j + 1 : ℕ) : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * fourthRoot ((1 / 10 : ℝ) / t) *
              ((2 / 3 : ℝ) * (fourthRoot ((2 * J0 + 1 : ℕ) : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left (sum_inv_fourthRoot_odd_le J0)
              (mul_nonneg (by norm_num) (fourthRoot_nonneg _))
        _ = (8 / 3 : ℝ) * fourthRoot (1 / 10) *
              (fourthRoot (((2 * J0 + 1 : ℕ) : ℝ) * t)) ^ 3 / t := by
            rw [fourthRoot_div (by norm_num) ht0.le, fourthRoot_mul (Nat.cast_nonneg _) ht0.le,
              mul_pow]
            have ht4 : fourthRoot t ^ 4 = t := fourthRoot_pow_four ht0.le
            have hfr_pos : (fourthRoot t : ℝ) ≠ 0 := (fourthRoot_pos ht0).ne'
            field_simp
            rw [ht4]
            ring
        _ ≤ (8 / 3 : ℝ) * fourthRoot (1 / 10) * (fourthRoot (1 / 400)) ^ 3 / t := by
            have hmono := fourthRoot_mono hJ0_ub
            have hcube : (fourthRoot (((2 * J0 + 1 : ℕ) : ℝ) * t)) ^ 3 ≤ (fourthRoot (1 / 400)) ^ 3 :=
              pow_le_pow_left₀ (fourthRoot_nonneg _) hmono 3
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcube (mul_nonneg (by norm_num) (fourthRoot_nonneg _))) ht0.le
        _ ≤ (170 / 10000 : ℝ) / t := by
            apply div_le_div_of_nonneg_right _ ht0.le
            have h4 : ((8 / 3 : ℝ) * fourthRoot (1 / 10) * (fourthRoot (1 / 400)) ^ 3) ^ 4 ≤
                (170 / 10000 : ℝ) ^ 4 := by
              have h1 : ((8 / 3 : ℝ) * fourthRoot (1 / 10) * (fourthRoot (1 / 400)) ^ 3) ^ 4 =
                  (8 / 3 : ℝ) ^ 4 * (fourthRoot (1 / 10)) ^ 4 * ((fourthRoot (1 / 400)) ^ 4) ^ 3 := by
                ring
              rw [h1, fourthRoot_pow_four (by norm_num), fourthRoot_pow_four (by norm_num)]
              norm_num
            have hnn : 0 ≤ (8 / 3 : ℝ) * fourthRoot (1 / 10) * (fourthRoot (1 / 400)) ^ 3 :=
              mul_nonneg (mul_nonneg (by norm_num) (fourthRoot_nonneg _))
                (pow_nonneg (fourthRoot_nonneg _) 3)
            exact (pow_le_pow_iff_left₀ hnn (by norm_num) (by decide : 4 ≠ 0)).mp h4
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  -- 2. Middle 46 bins (S_mid): ≤ (1820 / 10000) / t + 37140 / 10000
  have hmid : ∑ j ∈ S_mid, g (((2 * j + 1 : ℕ) : ℝ) * t) ≤
      (1820 / 10000 : ℝ) / t + 37140 / 10000 := by
    let binS : ℕ → Finset ℕ := fun k =>
      S.filter (fun j => vBin k < ((2 * j + 1 : ℕ) : ℝ) * t ∧
        ((2 * j + 1 : ℕ) : ℝ) * t ≤ vBin (k + 1))
    let A : ℕ → ℝ := fun k =>
      ((S.filter (fun j => vBin 0 < ((2 * j + 1 : ℕ) : ℝ) * t ∧
        ((2 * j + 1 : ℕ) : ℝ) * t ≤ vBin k)).card : ℝ)
    let B : ℕ → ℝ := fun k => (vBin k - vBin 0) / (2 * t)
    have hv_mono : ∀ k < 46, vBin k < vBin (k + 1) := fun k hk => by
      have hall := List.all_eq_true.mp bin_table_cert.1 k (List.mem_range.mpr hk)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      dsimp only [vBin]
      have : (vsNum.getD k 0 : ℝ) < (vsNum.getD (k + 1) 0 : ℝ) := by exact_mod_cast hall.1.1.2
      linarith
    have hv_le : ∀ {i j : ℕ}, i ≤ j → j ≤ 46 → vBin i ≤ vBin j := by
      intro i j hij hj
      induction j with
      | zero =>
        have hi0 : i = 0 := by omega
        subst hi0
        exact le_rfl
      | succ j ih =>
        by_cases h : i = j + 1
        · rw [h]
        · exact (ih (by omega) (by omega)).trans (hv_mono j (by omega)).le
    have hbin_card : ∀ k < 46, ((binS k).card : ℝ) = A (k + 1) - A k := by
      intro k hk
      have hdisj : Disjoint
          (S.filter (fun j => vBin 0 < ((2 * j + 1 : ℕ) : ℝ) * t ∧ ((2 * j + 1 : ℕ) : ℝ) * t ≤ vBin k))
          (binS k) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have a1 := (Finset.mem_filter.1 h1).2.2
        have a2 := (Finset.mem_filter.1 h2).2.1
        linarith
      have hunion :
          S.filter (fun j => vBin 0 < ((2 * j + 1 : ℕ) : ℝ) * t ∧ ((2 * j + 1 : ℕ) : ℝ) * t ≤ vBin (k + 1)) =
          (S.filter (fun j => vBin 0 < ((2 * j + 1 : ℕ) : ℝ) * t ∧ ((2 * j + 1 : ℕ) : ℝ) * t ≤ vBin k)) ∪
          binS k := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, binS]
        have hv0k : vBin 0 ≤ vBin k := hv_le (Nat.zero_le k) (by omega)
        have hvk1 : vBin k < vBin (k + 1) := hv_mono k hk
        constructor
        · rintro ⟨hj, hgt, hle⟩
          by_cases h : ((2 * j + 1 : ℕ) : ℝ) * t ≤ vBin k
          · exact Or.inl ⟨hj, hgt, h⟩
          · exact Or.inr ⟨hj, lt_of_not_ge h, hle⟩
        · rintro (⟨hj, hgt, hle⟩ | ⟨hj, hgt, hle⟩)
          · exact ⟨hj, hgt, hle.trans hvk1.le⟩
          · exact ⟨hj, lt_of_le_of_lt hv0k hgt, hle⟩
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [← hunion] at hcard
      have hcast : A (k + 1) = A k + ((binS k).card : ℝ) := by
        dsimp only [A]; exact_mod_cast hcard
      linarith
    have hmid_biUnion : S_mid = (Finset.range 46).biUnion binS := by
      ext j
      simp only [S_mid, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, binS]
      constructor
      · rintro ⟨hj, hgt, hle⟩
        -- find first k < 46 with v ≤ vBin (k + 1)
        have hex : ∃ k < 46, vBin k < ((2 * j + 1 : ℕ) : ℝ) * t ∧
            ((2 * j + 1 : ℕ) : ℝ) * t ≤ vBin (k + 1) := by
          clear hj
          suffices ∀ m ≤ 46, ((2 * j + 1 : ℕ) : ℝ) * t ≤ vBin m →
              ∃ k < m, vBin k < ((2 * j + 1 : ℕ) : ℝ) * t ∧
                ((2 * j + 1 : ℕ) : ℝ) * t ≤ vBin (k + 1) from this 46 le_rfl hle
          intro m
          induction m with
          | zero => intro _ h0; linarith
          | succ m ih =>
            intro hm hle'
            by_cases hprev : ((2 * j + 1 : ℕ) : ℝ) * t ≤ vBin m
            · obtain ⟨k, hk, h1, h2⟩ := ih (by omega) hprev
              exact ⟨k, by omega, h1, h2⟩
            · exact ⟨m, by omega, lt_of_not_ge hprev, hle'⟩
        obtain ⟨k, hk, h1, h2⟩ := hex
        exact ⟨k, hk, hj, h1, h2⟩
      · rintro ⟨k, hk, hj, h1, h2⟩
        exact ⟨hj, lt_of_le_of_lt (hv_le (Nat.zero_le k) (by omega)) h1,
          h2.trans (hv_le (by omega) le_rfl)⟩
    have hpw : Set.PairwiseDisjoint (Finset.range 46 : Set ℕ) binS := by
      intro k₁ hk₁ k₂ hk₂ hne
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂
      have a1 := (Finset.mem_filter.1 hj₁).2
      have a2 := (Finset.mem_filter.1 hj₂).2
      by_cases hlt : k₁ < k₂
      · have := hv_le (show k₁ + 1 ≤ k₂ by omega) (by omega)
        linarith
      · have := hv_le (show k₂ + 1 ≤ k₁ by omega) (by omega)
        linarith
    have hsum_mid : ∑ j ∈ S_mid, g (((2 * j + 1 : ℕ) : ℝ) * t) ≤
        ∑ k ∈ Finset.range 46, cBin k * (A (k + 1) - A k) := by
      rw [hmid_biUnion, Finset.sum_biUnion hpw]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [← hbin_card k hk, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj => ?_
      exact g_le_cBin hk (Finset.mem_filter.1 hj).2.1
    have habel := abel_sum_le 46 cBin A B
      (fun k _ => by dsimp only [cBin]; positivity)
      (fun k hk => by
        have hall := List.all_eq_true.mp bin_table_cert.1 k (List.mem_range.mpr (by omega))
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
        dsimp only [cBin]
        have : (csNum.getD (k + 1) 0 : ℝ) ≤ (csNum.getD k 0 : ℝ) := by exact_mod_cast hall.1.2
        linarith)
      (by
        dsimp only [A]
        have hemp : S.filter (fun j => vBin 0 < ((2 * j + 1 : ℕ) : ℝ) * t ∧
            ((2 * j + 1 : ℕ) : ℝ) * t ≤ vBin 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro j _ h; linarith
        rw [hemp, Finset.card_empty, Nat.cast_zero])
      (by dsimp only [B]; simp)
      (fun k _ hk => odd_count_in_interval ht0 (hv_le (Nat.zero_le k) hk))
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hc0_eq] at habel
    have hB_sum : ∑ k ∈ Finset.range 46, cBin k * (B (k + 1) - B k) =
        ((areaNum : ℝ) / (2 * 100000000)) / t := by
      have hterm : ∀ k ∈ Finset.range 46,
          cBin k * (B (k + 1) - B k) =
          ((((vsNum.getD (k + 1) 0 - vsNum.getD k 0) * csNum.getD k 0 : ℕ) : ℝ) /
            (2 * 100000000)) / t := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hall := List.all_eq_true.mp bin_table_cert.1 k (List.mem_range.mpr hk)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
        have hlt : vsNum.getD k 0 ≤ vsNum.getD (k + 1) 0 := hall.1.1.2.le
        dsimp only [B, vBin, cBin]
        rw [Nat.cast_mul, Nat.cast_sub hlt]
        field_simp; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_div]
      congr 2
      unfold areaNum
      have hrange : (Finset.range 46).sum
          (fun k => (((vsNum.getD (k + 1) 0 - vsNum.getD k 0) * csNum.getD k 0 : ℕ) : ℝ)) =
          ((((List.range 46).map fun k =>
            (vsNum.getD (k + 1) 0 - vsNum.getD k 0) * csNum.getD k 0).sum : ℕ) : ℝ) := by
        rw [Nat.cast_list_sum, List.map_map]
        rw [← Finset.sum_coe_sort, ← List.sum_toFinset _ (List.nodup_range)]
        have : (List.range 46).toFinset = Finset.range 46 := by
          ext k; simp
        rw [this]
        simp only [Function.comp]
        exact Finset.sum_attach (Finset.range 46)
          (fun x => (((vsNum.getD (x + 1) 0 - vsNum.getD x 0) * csNum.getD x 0 : ℕ) : ℝ))
      exact hrange
    have harea_le : ((areaNum : ℝ) / (2 * 100000000)) ≤ 1820 / 10000 := by
      have hcast : (areaNum : ℝ) ≤ (36400000 : ℝ) := by exact_mod_cast bin_table_cert.2.1
      linarith
    have hB_le : ∑ k ∈ Finset.range 46, cBin k * (B (k + 1) - B k) ≤ (1820 / 10000 : ℝ) / t := by
      rw [hB_sum]
      exact div_le_div_of_nonneg_right harea_le ht0.le
    linarith
  -- 3. Tail (S_hi): ≤ (5 / 10000) / t
  have hhi : ∑ j ∈ S_hi, g (((2 * j + 1 : ℕ) : ℝ) * t) ≤ (5 / 10000 : ℝ) / t := by
    by_cases hne : S_hi.Nonempty
    · let j0 := S_hi.min' hne
      have hj0_mem : j0 ∈ S_hi := Finset.min'_mem S_hi hne
      have hj0_gt : vBin 46 < ((2 * j0 + 1 : ℕ) : ℝ) * t := (Finset.mem_filter.1 hj0_mem).2
      have hvL_pos : (0 : ℝ) < vBin 46 := by rw [hv46_eq]; norm_num
      have h1me_pos : 0 < 1 - Real.exp (-vBin 46) := by
        have : Real.exp (-vBin 46) < 1 := by
          simpa using Real.exp_lt_exp.mpr (show -vBin 46 < 0 by linarith)
        linarith
      have hterm : ∀ j ∈ S_hi,
          g (((2 * j + 1 : ℕ) : ℝ) * t) ≤
            ((1 / 10 : ℝ) / (1 - Real.exp (-vBin 46))) * Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) := by
        intro j hj
        have hv_gt : vBin 46 < ((2 * j + 1 : ℕ) : ℝ) * t := (Finset.mem_filter.1 hj).2
        have hv_pos : 0 < ((2 * j + 1 : ℕ) : ℝ) * t := hvL_pos.trans hv_gt
        have hden_pos : 0 < Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) - 1 := by
          linarith [Real.add_one_le_exp (((2 * j + 1 : ℕ) : ℝ) * t)]
        have h1 : g (((2 * j + 1 : ℕ) : ℝ) * t) ≤
            (1 / 10 : ℝ) / (Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) - 1) := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 + (1 / 10 : ℝ) /
            (Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) - 1) by positivity)
          linarith
        have h2 : 1 / (Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) - 1) =
            Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) / (1 - Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t)) := by
          have hmul : Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) *
              Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) = 1 := by
            rw [← Real.exp_add, show ((2 * j + 1 : ℕ) : ℝ) * t + -((2 * j + 1 : ℕ) : ℝ) * t = 0 by ring,
              Real.exp_zero]
          have hden2 : 1 - Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) ≠ 0 := by
            have : Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) < 1 := by
              simpa using Real.exp_lt_exp.mpr (show -((2 * j + 1 : ℕ) : ℝ) * t < 0 by linarith)
            linarith
          rw [div_eq_div_iff hden_pos.ne' hden2]
          linarith [hmul]
        have h3 : 1 - Real.exp (-vBin 46) ≤ 1 - Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) := by
          have := Real.exp_le_exp.mpr (show -((2 * j + 1 : ℕ) : ℝ) * t ≤ -vBin 46 by linarith)
          linarith
        have h4 : Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) /
              (1 - Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t)) ≤
            Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) / (1 - Real.exp (-vBin 46)) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le h1me_pos h3
        calc g (((2 * j + 1 : ℕ) : ℝ) * t)
            ≤ (1 / 10 : ℝ) * (1 / (Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) - 1)) := by
              rw [mul_one_div]; exact h1
          _ = (1 / 10 : ℝ) * (Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) /
                (1 - Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t))) := by rw [h2]
          _ ≤ (1 / 10 : ℝ) * (Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) /
                (1 - Real.exp (-vBin 46))) := mul_le_mul_of_nonneg_left h4 (by norm_num)
          _ = ((1 / 10 : ℝ) / (1 - Real.exp (-vBin 46))) *
                Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) := by ring
      have hsub : S_hi ⊆ Finset.Icc j0 (n / 2) := fun j hj =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le S_hi j hj, (Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1).2⟩
      have hgeom : ∑ j ∈ Finset.Icc j0 (n / 2), Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) ≤
          Real.exp (-vBin 46) / (1 - Real.exp (-2 * t)) := by
        have hden_pos : 0 < 1 - Real.exp (-2 * t) := by
          have : Real.exp (-2 * t) < 1 := by
            simpa using Real.exp_lt_exp.mpr (show -2 * t < 0 by linarith)
          linarith
        have hshift : ∑ j ∈ Finset.Icc j0 (n / 2), Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) =
            Real.exp (-((2 * j0 + 1 : ℕ) : ℝ) * t) *
              ∑ i ∈ Finset.range (n / 2 + 1 - j0), (Real.exp (-2 * t)) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun j _ => j - j0) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
          · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro i hi; rw [Finset.mem_range] at hi
            refine ⟨j0 + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj
            rw [Finset.mem_Icc] at hj
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            have : ((j - j0 : ℕ) : ℝ) = (j : ℝ) - (j0 : ℝ) := by rw [Nat.cast_sub hj.1]
            push_cast; rw [this]; ring
        rw [hshift, geom_sum_eq (by linarith)]
        have hnum_le : (Real.exp (-2 * t) ^ (n / 2 + 1 - j0) - 1) / (Real.exp (-2 * t) - 1) ≤
            1 / (1 - Real.exp (-2 * t)) := by
          have h1 : (Real.exp (-2 * t) ^ (n / 2 + 1 - j0) - 1) / (Real.exp (-2 * t) - 1) =
              (1 - Real.exp (-2 * t) ^ (n / 2 + 1 - j0)) / (1 - Real.exp (-2 * t)) := by
            rw [div_eq_div_iff (by linarith) hden_pos.ne']
            ring
          rw [h1]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-2 * t)).le (n / 2 + 1 - j0)])
            hden_pos.le
        have hexp_le : Real.exp (-((2 * j0 + 1 : ℕ) : ℝ) * t) ≤ Real.exp (-vBin 46) :=
          Real.exp_le_exp.mpr (by linarith)
        calc Real.exp (-((2 * j0 + 1 : ℕ) : ℝ) * t) *
              ((Real.exp (-2 * t) ^ (n / 2 + 1 - j0) - 1) / (Real.exp (-2 * t) - 1))
            ≤ Real.exp (-((2 * j0 + 1 : ℕ) : ℝ) * t) * (1 / (1 - Real.exp (-2 * t))) :=
              mul_le_mul_of_nonneg_left hnum_le (Real.exp_pos _).le
          _ ≤ Real.exp (-vBin 46) * (1 / (1 - Real.exp (-2 * t))) :=
              mul_le_mul_of_nonneg_right hexp_le (by positivity)
          _ = Real.exp (-vBin 46) / (1 - Real.exp (-2 * t)) := by ring
      have hden2t : 2 * t * (99 / 100 : ℝ) ≤ 1 - Real.exp (-2 * t) := by
        have h := exp_neg_le_quad (u := 2 * t) (by linarith)
        rw [show -(2 * t) = -2 * t by ring] at h
        nlinarith
      have hexp_vL : (e6Sub1Num 56197 : ℝ) / (D6 : ℝ) ≤ Real.exp (vBin 46) - 1 := by
        have h1 := exp_ge_e6 hvL_pos.le
        have h2 := e6Sub1Num_eq 56197
        rw [hv46_eq] at h1 ⊢
        linarith
      have hfrac_eq : Real.exp (-vBin 46) / (1 - Real.exp (-vBin 46)) =
          1 / (Real.exp (vBin 46) - 1) := by
        have hmul : Real.exp (vBin 46) * Real.exp (-vBin 46) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hden_pos : Real.exp (vBin 46) - 1 ≠ 0 := by
          linarith [Real.add_one_le_exp (vBin 46)]
        field_simp; linarith
      have hs6_pos : (0 : ℝ) < (e6Sub1Num 56197 : ℝ) / (D6 : ℝ) := by
        unfold e6Sub1Num D6; positivity
      have hcert_tail : (1 / 10 : ℝ) * (1 / ((e6Sub1Num 56197 : ℝ) / (D6 : ℝ))) *
          (1 / (2 * (99 / 100 : ℝ))) ≤ 5 / 10000 := by
        have hcast : ((1000000 * D6 : ℕ) : ℝ) ≤ ((9900 * e6Sub1Num 56197 : ℕ) : ℝ) := by
          exact_mod_cast bin_table_cert.2.2.1
        push_cast at hcast
        have hD6p : (0 : ℝ) < (D6 : ℝ) := by unfold D6; positivity
        have he6p : (0 : ℝ) < (e6Sub1Num 56197 : ℝ) := by unfold e6Sub1Num; positivity
        rw [one_div_div]
        field_simp
        linarith
      calc ∑ j ∈ S_hi, g (((2 * j + 1 : ℕ) : ℝ) * t)
          ≤ ∑ j ∈ S_hi, ((1 / 10 : ℝ) / (1 - Real.exp (-vBin 46))) *
              Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) := Finset.sum_le_sum hterm
        _ ≤ ∑ j ∈ Finset.Icc j0 (n / 2), ((1 / 10 : ℝ) / (1 - Real.exp (-vBin 46))) *
              Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ((1 / 10 : ℝ) / (1 - Real.exp (-vBin 46))) *
              ∑ j ∈ Finset.Icc j0 (n / 2), Real.exp (-((2 * j + 1 : ℕ) : ℝ) * t) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((1 / 10 : ℝ) / (1 - Real.exp (-vBin 46))) *
              (Real.exp (-vBin 46) / (1 - Real.exp (-2 * t))) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (1 / 10 : ℝ) * (1 / (Real.exp (vBin 46) - 1)) * (1 / (1 - Real.exp (-2 * t))) := by
            rw [← hfrac_eq]; ring
        _ ≤ (1 / 10 : ℝ) * (1 / ((e6Sub1Num 56197 : ℝ) / (D6 : ℝ))) *
              (1 / (2 * t * (99 / 100 : ℝ))) := by
            have h1 := one_div_le_one_div_of_le hs6_pos hexp_vL
            have h2 := one_div_le_one_div_of_le (show 0 < 2 * t * (99 / 100 : ℝ) by positivity) hden2t
            have h1_nn : 0 ≤ 1 / (Real.exp (vBin 46) - 1) :=
              one_div_nonneg.mpr (by linarith [Real.add_one_le_exp (vBin 46)])
            have h2_nn : 0 ≤ 1 / (1 - Real.exp (-2 * t)) := by
              have : Real.exp (-2 * t) < 1 := by
                simpa using Real.exp_lt_exp.mpr (show -2 * t < 0 by linarith)
              exact one_div_nonneg.mpr (by linarith)
            have h12 := mul_le_mul h1 h2 h2_nn (by positivity)
            nlinarith
        _ = ((1 / 10 : ℝ) * (1 / ((e6Sub1Num 56197 : ℝ) / (D6 : ℝ))) *
              (1 / (2 * (99 / 100 : ℝ)))) / t := by ring
        _ ≤ (5 / 10000 : ℝ) / t := div_le_div_of_nonneg_right hcert_tail ht0.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  rw [hpart_sum]
  have h1995 : (170 / 10000 : ℝ) / t + (1820 / 10000 : ℝ) / t + (5 / 10000 : ℝ) / t =
      (1995 / 10000 : ℝ) / t := by ring
  linarith

private lemma log_ten_le : Real.log 10 ≤ 2303 / 1000 := by
  have h1 := exp_ge_e6 (x := 2303 / 2000) (by norm_num)
  have hsq : Real.exp (2303 / 1000 : ℝ) = Real.exp (2303 / 2000) * Real.exp (2303 / 2000) := by
    rw [← Real.exp_add]; ring_nf
  have hge : (10 : ℝ) ≤ Real.exp (2303 / 1000 : ℝ) := by
    rw [hsq]
    have hnum : (10 : ℝ) ≤ (1 + 2303 / 2000 + (2303 / 2000) ^ 2 / 2 + (2303 / 2000) ^ 3 / 6 +
        (2303 / 2000) ^ 4 / 24 + (2303 / 2000) ^ 5 / 120 + (2303 / 2000) ^ 6 / 720) ^ 2 := by
      norm_num
    nlinarith [Real.exp_pos (2303 / 2000 : ℝ)]
  calc Real.log 10 ≤ Real.log (Real.exp (2303 / 1000 : ℝ)) := Real.log_le_log (by norm_num) hge
    _ = 2303 / 1000 := Real.log_exp _

private lemma log_106800_le : Real.log 106800 ≤ 116 / 10 := by
  have h1 := exp_ge_e6 (x := 116 / 100) (by norm_num)
  have h10 : Real.exp (116 / 10 : ℝ) = (Real.exp (116 / 100)) ^ 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hnum : (106800 : ℝ) ≤ (1 + 116 / 100 + (116 / 100) ^ 2 / 2 + (116 / 100) ^ 3 / 6 +
      (116 / 100) ^ 4 / 24 + (116 / 100) ^ 5 / 120 + (116 / 100) ^ 6 / 720) ^ 10 := by
    norm_num
  have hpow := pow_le_pow_left₀ (by norm_num) h1 10
  have hge : (106800 : ℝ) ≤ Real.exp (116 / 10 : ℝ) := by rw [h10]; linarith
  calc Real.log 106800 ≤ Real.log (Real.exp (116 / 10 : ℝ)) := Real.log_le_log (by norm_num) hge
    _ = 116 / 10 := Real.log_exp _

private lemma avg_omega_lb {n : ℕ} (hn : 5340 ≤ n) :
    (236 / 1000 : ℝ) * Real.sqrt (n : ℝ) * (d n : ℝ) ≤
      ∑ p ∈ oddGe3 n, (omegaPart p : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_ge : (73 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    have : (5340 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hd_pos : 0 < d n := d_pos_of_five_le (by omega)
  have hne : (oddGe3 n).Nonempty := Finset.card_pos.mp hd_pos
  have hd_rpos : (0 : ℝ) < (d n : ℝ) := by exact_mod_cast hd_pos
  let I_ub : ℝ := 1995 / 10000
  let t : ℝ := Real.sqrt (I_ub / (n : ℝ))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_le : t ≤ 1 / 100 := by
    dsimp only [t, I_ub]
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hn_pos]
    have : (5340 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let L : ℝ := Real.log (1 / 10 : ℝ)
  let μ : ℝ := (∑ p ∈ oddGe3 n, (omegaPart p : ℝ)) / (d n : ℝ)
  have hjensen : (d n : ℝ) * Real.exp (L * μ) ≤
      ∑ p ∈ oddGe3 n, ((1 / 10 : ℝ) ^ (omegaPart p)) := by
    have hj := jensen_exp_avg (oddGe3 n) hne (fun p => (omegaPart p : ℝ)) L
    dsimp only at hj
    have hcard : ((oddGe3 n).card : ℝ) = (d n : ℝ) := rfl
    rw [hcard] at hj
    refine hj.trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
    rw [mul_comm L, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hgf := finite_omega_gf n (u := 1 / 10) (t := t) (by norm_num) ht_pos
  have hcomb : (d n : ℝ) * Real.exp (L * μ) * Real.exp (-(n : ℝ) * t) ≤
      ∏ j ∈ Finset.Icc 1 (n / 2),
        (1 + (1 / 10 : ℝ) / (Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) - 1)) := by
    have h1 := mul_le_mul_of_nonneg_right hjensen (Real.exp_pos (-(n : ℝ) * t)).le
    rw [Finset.sum_mul] at h1
    exact h1.trans hgf
  have hprod_ne : ∀ j ∈ Finset.Icc 1 (n / 2),
      1 + (1 / 10 : ℝ) / (Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) - 1) ≠ 0 := fun j _ => by
    have : 0 < Real.exp (((2 * j + 1 : ℕ) : ℝ) * t) - 1 := by
      linarith [Real.add_one_le_exp (((2 * j + 1 : ℕ) : ℝ) * t),
        show (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) * t by positivity]
    positivity
  have hlog_gf : Real.log (d n : ℝ) + L * μ - (n : ℝ) * t ≤ I_ub / t + 37140 / 10000 := by
    have h1 := Real.log_le_log (by positivity) hcomb
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul hd_rpos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
      Real.log_prod hprod_ne] at h1
    have h2 := log_prod_bound n ht_pos ht_le
    linarith
  have hnt_sum : (n : ℝ) * t + I_ub / t = 2 * Real.sqrt I_ub * Real.sqrt (n : ℝ) := by
    dsimp only [t]
    rw [Real.sqrt_div (by positivity : 0 ≤ I_ub)]
    have hsqI : Real.sqrt I_ub * Real.sqrt I_ub = I_ub := Real.mul_self_sqrt (by positivity)
    have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hsqI_ne : Real.sqrt I_ub ≠ 0 := (Real.sqrt_pos.mpr (by positivity : 0 < I_ub)).ne'
    field_simp
    nlinarith [hsqI, hsqn]
  have hsqrt_I : Real.sqrt I_ub ≤ 447 / 1000 := by
    dsimp only [I_ub]
    rw [Real.sqrt_le_iff]
    norm_num
  -- Lower bound log(d n) using Erdős induction
  have herd := erdos_d_lb n (by omega)
  have hlog_d : (165 / 100 : ℝ) * Real.sqrt (n : ℝ) - Real.log (20 * (n : ℝ)) ≤ Real.log (d n : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) herd
    rw [Real.log_exp] at h1
    have h2 : Real.log ((20 * n * d n : ℕ) : ℝ) = Real.log (20 * (n : ℝ)) + Real.log (d n : ℝ) := by
      push_cast
      exact Real.log_mul (by positivity) hd_rpos.ne'
    have hcast : (20 * (n : ℝ) * (d n : ℝ)) = ((20 * n * d n : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, h2] at h1
    linarith
  -- Upper bound log(20 * n) for all n ≥ 5340
  have hlog_20n : Real.log (20 * (n : ℝ)) ≤ 96 / 10 + (2 / 73 : ℝ) * Real.sqrt (n : ℝ) := by
    have hprod : 20 * (n : ℝ) = 106800 * ((Real.sqrt (n : ℝ) / Real.sqrt 5340) ^ 2) := by
      rw [div_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5340)]
      ring
    rw [hprod, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hle1 := Real.log_le_sub_one_of_pos
      (show 0 < Real.sqrt (n : ℝ) / Real.sqrt 5340 by positivity)
    have hsq5340 : (73 : ℝ) ≤ Real.sqrt 5340 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hdiv_le : Real.sqrt (n : ℝ) / Real.sqrt 5340 ≤ Real.sqrt (n : ℝ) / 73 :=
      div_le_div_of_nonneg_left hsq_pos.le (by norm_num) hsq5340
    have hlog1 := log_106800_le
    norm_num at hle1 ⊢
    linarith
  have hL_eq : -L = Real.log 10 := by
    dsimp only [L]
    rw [one_div, Real.log_inv, neg_neg]
  have hnegL_pos : 0 < -L := by rw [hL_eq]; exact Real.log_pos (by norm_num)
  have hnegL_le : -L ≤ 2303 / 1000 := by rw [hL_eq]; exact log_ten_le
  have hLmu : (236 / 1000 : ℝ) * (2303 / 1000) * Real.sqrt (n : ℝ) ≤ (-L) * μ := by
    have h2I : 2 * Real.sqrt I_ub * Real.sqrt (n : ℝ) ≤ 2 * (447 / 1000 : ℝ) * Real.sqrt (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hsqrt_I hsq_pos.le
      linarith
    have h1 : (165 / 100 : ℝ) * Real.sqrt (n : ℝ) - (96 / 10 + (2 / 73 : ℝ) * Real.sqrt (n : ℝ)) -
        2 * (447 / 1000 : ℝ) * Real.sqrt (n : ℝ) - 37140 / 10000 ≤ (-L) * μ := by
      linarith [hlog_gf, hnt_sum, h2I, hlog_d, hlog_20n]
    have hconst : (236 / 1000 : ℝ) * (2303 / 1000) ≤
        165 / 100 - 2 * (447 / 1000) - 2 / 73 - (96 / 10 + 37140 / 10000) / 73 := by norm_num
    have hconst_sq := mul_le_mul_of_nonneg_right hconst hsq_pos.le
    have hterm_c : (96 / 10 + 37140 / 10000 : ℝ) ≤
        ((96 / 10 + 37140 / 10000 : ℝ) / 73) * Real.sqrt (n : ℝ) := by
      linarith [hsq_ge]
    linarith [h1, hconst_sq, hterm_c]
  have hμ_ge : (236 / 1000 : ℝ) * Real.sqrt (n : ℝ) ≤ μ := by
    have hμ_nn : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hd_rpos.le
    have hmul : (-L) * μ ≤ (2303 / 1000 : ℝ) * μ := mul_le_mul_of_nonneg_right hnegL_le hμ_nn
    linarith [hLmu, hmul]
  have := mul_le_mul_of_nonneg_right hμ_ge hd_rpos.le
  dsimp only [μ] at this
  rwa [div_mul_cancel₀ _ hd_rpos.ne'] at this

private lemma q_step_ratio {n : ℕ} (hn : 5340 ≤ n) :
    (q n : ℝ) * (1 - 1 / ((472 / 1000 : ℝ) * Real.sqrt (n : ℝ))) ≤ (q (n - 1) : ℝ) := by
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have h1 := avg_omega_lb hn
  have h2 : (∑ p ∈ oddGe3 n, (omegaPart p : ℝ)) =
      ((∑ a ∈ oddParts n, d (n - a) : ℕ) : ℝ) := by
    have := distinct_parts_sum n
    exact_mod_cast this
  have h3 : 2 * ((∑ a ∈ oddParts n, d (n - a) : ℕ) : ℝ) ≤ (q n : ℝ) := by
    exact_mod_cast two_mul_odd_sum_d_le_q n
  have h4 : (472 / 1000 : ℝ) * Real.sqrt (n : ℝ) * (d n : ℝ) ≤ (q n : ℝ) := by linarith
  have hd_le : (d n : ℝ) ≤ (q n : ℝ) / ((472 / 1000 : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hq_succ : (q n : ℝ) = (q (n - 1) : ℝ) + (d n : ℝ) := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      exact_mod_cast q_succ_eq m
  have hring : (q n : ℝ) * (1 - 1 / ((472 / 1000 : ℝ) * Real.sqrt (n : ℝ))) =
      (q n : ℝ) - (q n : ℝ) / ((472 / 1000 : ℝ) * Real.sqrt (n : ℝ)) := by ring
  linarith

/-! ## Section 5: Final Telescoping and Proof of `H1` -/

private lemma exists_q_ge (x : ℕ) : ∃ m : ℕ, x ≤ q m := by
  refine ⟨x + 4, ?_⟩
  have hgrow : ∀ k : ℕ, k ≤ q (k + 4) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt := q_strictMono_four (a := k + 4) (b := k + 5) (by omega) (by omega)
      rw [show k + 1 + 4 = k + 5 by omega]
      omega
  exact hgrow x

private lemma q_5340_lt_start :
    q 5340 < 30020900773769688559070113208459541809716021698140392739697 := by
  have h1 := q_upper_bound (n := 5340) le_rfl
  have hsq : Real.sqrt (5340 : ℝ) ≤ 7308 / 100 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hlog2 : (69314 / 100000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hexp_lt : (184 / 100 : ℝ) * Real.sqrt (5340 : ℝ) < (194 : ℝ) * Real.log 2 := by
    have hnum : (184 / 100 : ℝ) * (7308 / 100) < 194 * (69314 / 100000) := by norm_num
    linarith
  have h2pow : (q 5340 : ℝ) < (2 : ℝ) ^ (194 : ℕ) := by
    calc (q 5340 : ℝ)
        ≤ Real.exp ((184 / 100 : ℝ) * Real.sqrt (5340 : ℝ)) := h1
      _ < Real.exp ((194 : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hexp_lt
      _ = (Real.exp (Real.log 2)) ^ (194 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ = (2 : ℝ) ^ (194 : ℕ) := by rw [Real.exp_log (by norm_num)]
  have hnat : q 5340 < 2 ^ 194 := by
    exact_mod_cast h2pow
  have hstart : 2 ^ 194 < 30020900773769688559070113208459541809716021698140392739697 := by
    decide
  exact hnat.trans hstart

private lemma exp_two_fifths_le : Real.exp (2 / 5 : ℝ) ≤ 3 / 2 := by
  have h := exp_neg_ge_cubic (u := 2 / 5) (by norm_num)
  have hnum : (2 / 3 : ℝ) ≤ 1 - 2 / 5 + (2 / 5) ^ 2 / 2 - (2 / 5) ^ 3 / 6 := by norm_num
  have hmul : Real.exp (2 / 5 : ℝ) * Real.exp (-(2 / 5)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (2 / 5 : ℝ)]

theorem h1_proof : OMA.R_oeis_a000009_R10_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a000009_R10_H1_R1_H1_R1.H1
  dsimp only
  intro x hx
  classical
  let m0 := Nat.find (exists_q_ge x)
  have hm0_ge : x ≤ q m0 := Nat.find_spec (exists_q_ge x)
  have hm0_gt : 5340 < m0 := by
    by_contra hle
    push Not at hle
    have hq_le := q_mono hle
    have hlt := q_5340_lt_start
    omega
  have hm0_prev : q (m0 - 1) < x := by
    have h := Nat.find_min (exists_q_ge x) (show m0 - 1 < m0 by omega)
    omega
  let K := x.log2 / 16 + 1
  let U := (Finset.Ico m0 (m0 + K)).image q
  refine ⟨U, ?_, ?_⟩
  · have hinj : Set.InjOn q (Finset.Ico m0 (m0 + K)) := fun a ha b hb hab => by
      have ha4 : 4 ≤ a := by
        have := (Finset.mem_Ico.1 ha).1; omega
      have hb4 : 4 ≤ b := by
        have := (Finset.mem_Ico.1 hb).1; omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (q_strictMono_four ha4 hlt).ne hab
      · exact (q_strictMono_four hb4 hgt).ne hab.symm
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    dsimp only [K]; omega
  · intro a ha
    rcases Finset.mem_image.1 ha with ⟨m, hm, rfl⟩
    have hm_lo : m0 ≤ m := (Finset.mem_Ico.1 hm).1
    have hm_hi : m ≤ m0 + K - 1 := by
      have := (Finset.mem_Ico.1 hm).2; dsimp only [K] at *; omega
    refine ⟨⟨m, by omega, rfl⟩, hm0_ge.trans (q_mono hm_lo), ?_⟩
    -- Prove 2 * q m ≤ 3 * x via telescoping from m0 - 1 to m0 + K - 1
    have hq_le_top : q m ≤ q (m0 + K - 1) := q_mono hm_hi
    suffices htop : 2 * q (m0 + K - 1) ≤ 3 * q (m0 - 1) by omega
    have hm0_rpos : (0 : ℝ) < (m0 : ℝ) := by positivity
    have hsq_pos : 0 < Real.sqrt (m0 : ℝ) := Real.sqrt_pos.mpr hm0_rpos
    have hsq_ge : (73 : ℝ) ≤ Real.sqrt (m0 : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hm0_rpos.le]
      have : (5340 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast (show 5340 ≤ m0 by omega)
      linarith
    -- Upper bound K in terms of √m0
    have h2log : 2 ^ x.log2 ≤ x := Nat.log2_self_le (by omega)
    have h2log_r : (2 : ℝ) ^ x.log2 ≤ Real.exp ((184 / 100 : ℝ) * Real.sqrt (m0 : ℝ)) := by
      have h1 : ((2 ^ x.log2 : ℕ) : ℝ) ≤ (q m0 : ℝ) := by exact_mod_cast h2log.trans hm0_ge
      push_cast at h1
      exact h1.trans (q_upper_bound (by omega))
    have hlog2 : (6931 / 10000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hxlog_ub : (x.log2 : ℝ) * (6931 / 10000 : ℝ) ≤ (184 / 100 : ℝ) * Real.sqrt (m0 : ℝ) := by
      have h1 := Real.log_le_log (by positivity) h2log_r
      rw [Real.log_pow, Real.log_exp] at h1
      nlinarith [Nat.cast_nonneg (α := ℝ) x.log2]
    have hK_ub : (K : ℝ) ≤ (166 / 1000 : ℝ) * Real.sqrt (m0 : ℝ) + 1 := by
      have hdiv : ((x.log2 / 16 : ℕ) : ℝ) ≤ (x.log2 : ℝ) / 16 := by
        have hnat : 16 * (x.log2 / 16) ≤ x.log2 := Nat.mul_div_le x.log2 16
        have hr : (16 : ℝ) * ((x.log2 / 16 : ℕ) : ℝ) ≤ (x.log2 : ℝ) := by exact_mod_cast hnat
        linarith
      have hK_eq : (K : ℝ) = ((x.log2 / 16 : ℕ) : ℝ) + 1 := by dsimp only [K]; push_cast; ring
      have hcoef : (184 / 100 : ℝ) / (16 * (6931 / 10000)) ≤ 166 / 1000 := by norm_num
      have hx16 : (x.log2 : ℝ) / 16 ≤ (166 / 1000 : ℝ) * Real.sqrt (m0 : ℝ) := by
        have h1 : (x.log2 : ℝ) / 16 ≤ ((184 / 100 : ℝ) / (16 * (6931 / 10000))) * Real.sqrt (m0 : ℝ) := by
          nlinarith
        nlinarith [h1, hcoef, hsq_pos]
      linarith
    -- Telescope K steps using uniform factor (1 - s) where s = 1 / (472/1000 * √m0)
    let s : ℝ := 1 / ((472 / 1000 : ℝ) * Real.sqrt (m0 : ℝ))
    have hs_pos : 0 < s := by positivity
    have hs_le : s ≤ 30 / 1000 := by
      dsimp only [s]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h1ms_pos : 0 < 1 - s := by linarith
    have htele : ∀ j : ℕ, (q (m0 - 1 + j) : ℝ) * (1 - s) ^ j ≤ (q (m0 - 1) : ℝ) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep := q_step_ratio (n := m0 - 1 + (j + 1)) (by omega)
        have hsq_mono : Real.sqrt (m0 : ℝ) ≤ Real.sqrt ((m0 - 1 + (j + 1) : ℕ) : ℝ) := by
          apply Real.sqrt_le_sqrt
          exact_mod_cast (show m0 ≤ m0 - 1 + (j + 1) by omega)
        have hs_mono : 1 - s ≤ 1 - 1 / ((472 / 1000 : ℝ) * Real.sqrt ((m0 - 1 + (j + 1) : ℕ) : ℝ)) := by
          have := one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left hsq_mono (by norm_num : (0 : ℝ) ≤ 472 / 1000))
          dsimp only [s]; linarith
        have hsub : m0 - 1 + (j + 1) - 1 = m0 - 1 + j := by omega
        rw [hsub] at hstep
        have hq_nn : 0 ≤ (q (m0 - 1 + (j + 1)) : ℝ) := Nat.cast_nonneg _
        have h1 : (q (m0 - 1 + (j + 1)) : ℝ) * (1 - s) ≤ (q (m0 - 1 + j) : ℝ) :=
          (mul_le_mul_of_nonneg_left hs_mono hq_nn).trans hstep
        calc (q (m0 - 1 + (j + 1)) : ℝ) * (1 - s) ^ (j + 1)
            = ((q (m0 - 1 + (j + 1)) : ℝ) * (1 - s)) * (1 - s) ^ j := by ring
          _ ≤ (q (m0 - 1 + j) : ℝ) * (1 - s) ^ j :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg h1ms_pos.le j)
          _ ≤ (q (m0 - 1) : ℝ) := ih
    have hteleK := htele K
    have hidx : m0 - 1 + K = m0 + K - 1 := by omega
    rw [hidx] at hteleK
    -- Show (1 - s)^(-K) ≤ exp(2/5) ≤ 3/2, i.e., (2/3) ≤ (1 - s)^K
    have hpow_lb : (2 / 3 : ℝ) ≤ (1 - s) ^ K := by
      have hlog_step : -Real.log (1 - s) ≤ (1000 / 970 : ℝ) * s := by
        have hinv : -Real.log (1 - s) = Real.log (1 + s / (1 - s)) := by
          rw [← Real.log_inv]
          congr 1; field_simp; ring
        rw [hinv]
        have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + s / (1 - s) by positivity)
        have h2 : s / (1 - s) ≤ (1000 / 970 : ℝ) * s := by
          have hinv1 : 1 / (1 - s) ≤ 1000 / 970 := by
            rw [div_le_iff₀ h1ms_pos]; linarith
          have hmul := mul_le_mul_of_nonneg_right hinv1 hs_pos.le
          rw [one_div_mul_eq_div] at hmul
          exact hmul
        linarith
      have hKlog : (K : ℝ) * (-Real.log (1 - s)) ≤ 2 / 5 := by
        have h1 : (K : ℝ) * (-Real.log (1 - s)) ≤ (K : ℝ) * ((1000 / 970 : ℝ) * s) :=
          mul_le_mul_of_nonneg_left hlog_step (Nat.cast_nonneg K)
        have hKs : (K : ℝ) * s ≤ 166 / 472 + 1000 / (472 * 73) := by
          have hmul := mul_le_mul_of_nonneg_right hK_ub hs_pos.le
          have h1s : ((166 / 1000 : ℝ) * Real.sqrt (m0 : ℝ) + 1) * s =
              166 / 472 + s := by
            dsimp only [s]; field_simp
          have hs73 : s ≤ 1000 / (472 * 73) := by
            dsimp only [s]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hnum : (1000 / 970 : ℝ) * (166 / 472 + 1000 / (472 * 73)) ≤ 2 / 5 := by norm_num
        have hmul2 := mul_le_mul_of_nonneg_left hKs (by norm_num : (0 : ℝ) ≤ 1000 / 970)
        linarith [h1, hmul2, hnum]
      have hexp_le : Real.exp ((K : ℝ) * (-Real.log (1 - s))) ≤ 3 / 2 :=
        (Real.exp_le_exp.mpr hKlog).trans exp_two_fifths_le
      have hexp_eq : Real.exp ((K : ℝ) * (-Real.log (1 - s))) = 1 / (1 - s) ^ K := by
        rw [mul_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log h1ms_pos, one_div]
      rw [hexp_eq] at hexp_le
      have hpow_pos : 0 < (1 - s) ^ K := pow_pos h1ms_pos K
      rw [div_le_iff₀ hpow_pos] at hexp_le
      linarith
    have hreal : 2 * (q (m0 + K - 1) : ℝ) ≤ 3 * (q (m0 - 1) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hpow_lb (Nat.cast_nonneg (α := ℝ) (q (m0 + K - 1)))
      linarith
    exact_mod_cast hreal

end OMA.P_oeis_a000009_R10_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a000009_R10_H1_R1_H1_R1.H1 :=
  OMA.P_oeis_a000009_R10_H1_R1_H1_R1_H1.h1_proof
