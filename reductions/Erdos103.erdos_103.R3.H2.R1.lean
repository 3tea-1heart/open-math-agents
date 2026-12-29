import OMAReductions.R_Erdos103_erdos_103_R3

-- Reduction Erdos103.erdos_103.R3.H2.R1 of step Erdos103.erdos_103.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos103_erdos_103_R3_H2_R1

open Filter Finset Erdos103 EuclideanGeometry
open scoped Classical Topology RealInnerProductSpace

/-
The pocket-switch construction in §6 of https://hexagonmath.org/2612.00324v1
motivates looking at local alternatives. Here the substitute for controlling
shell symmetries is a quadratic invariant. A switch can move an entire group
of points, but must change its vector sum. No growth rate in n is required.
-/

private theorem pair_test {n k : ℕ} (X : Fin n → ℝ²) (V : Fin k → Fin n → ℝ²)
    {D : ℝ} (hd : ∀ i j, i ≠ j → ∀ a, V i a = 0 ∨ V j a = 0)
    (h : ∀ U : Finset (Fin k), U.card ≤ 2 → ∀ a b,
      let d := dist (X a + ∑ i ∈ U, V i a) (X b + ∑ i ∈ U, V i b)
      (a ≠ b → 1 ≤ d) ∧ d ≤ D)
    (S : Finset (Fin k)) (a b : Fin n) :
    let d := dist (X a + ∑ i ∈ S, V i a) (X b + ∑ i ∈ S, V i b)
    (a ≠ b → 1 ≤ d) ∧ d ≤ D := by
  let M (u : Fin n) := S.filter (fun i => V i u ≠ 0)
  have hm (u) : (M u).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    by_contra he
    exact (hd i j he u).elim (mem_filter.mp hi).2 (mem_filter.mp hj).2
  let U := M a ∪ M b
  have hc : U.card ≤ 2 := (card_union_le _ _).trans (Nat.add_le_add (hm a) (hm b))
  have hsub : U ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have eq (u) (hu : M u ⊆ U) : (∑ i ∈ U, V i u) = ∑ i ∈ S, V i u :=
    sum_subset hsub (fun i hi hni => by
      by_contra hne
      exact hni (hu (mem_filter.mpr ⟨hi,hne⟩)))
  have ht := h U hc a b
  rw [eq a subset_union_left, eq b subset_union_right] at ht
  exact ht

private theorem spread {n : ℕ} (Y : Fin n → ℝ²) :
    (∑ a, ∑ b, dist (Y a) (Y b) ^ 2) =
    2 * ((n:ℝ) * (∑ a, ‖Y a‖ ^ 2) - ‖∑ a, Y a‖ ^ 2) := by
  simp only [dist_eq_norm, norm_sub_sq_real, sum_add_distrib, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  ring

private theorem sparse_value {k : ℕ} (Z : Fin k → ℝ²)
    (h : ∀ i j, i ≠ j → Z i = 0 ∨ Z j = 0) (S : Finset (Fin k)) (x : ℝ²) :
    ‖x + ∑ i ∈ S, Z i‖ ^ 2 =
      ‖x‖ ^ 2 + ∑ i ∈ S, (‖x + Z i‖ ^ 2 - ‖x‖ ^ 2) := by
  by_cases hz : ∀ i ∈ S, Z i = 0
  · rw [sum_eq_zero hz, sum_eq_zero (fun i hi => by rw [hz i hi,add_zero,sub_self]),add_zero,add_zero]
  push Not at hz
  obtain ⟨i,hi,hne⟩ := hz
  have ht (j) (_ : j ∈ S) (hji : j ≠ i) := (h i j (Ne.symm hji)).resolve_left hne
  rw [sum_eq_single_of_mem i hi ht, sum_eq_single_of_mem i hi (fun j hj hji => by
    rw [ht j hj hji,add_zero,sub_self])]
  ring

private theorem switch_spread {n k : ℕ} (X : Fin n → ℝ²) (V : Fin k → Fin n → ℝ²)
    (hd : ∀ i j, i ≠ j → ∀ a, V i a = 0 ∨ V j a = 0) (S : Finset (Fin k)) :
    (∑ a, ∑ b, dist (X a + ∑ i ∈ S, V i a) (X b + ∑ i ∈ S, V i b) ^ 2) =
    2 * ((n:ℝ) * (∑ a, ‖X a‖ ^ 2) +
      ((∑ i ∈ S, (n:ℝ) * ∑ a, (‖X a + V i a‖ ^ 2 - ‖X a‖ ^ 2)) -
        ‖(∑ a, X a) + ∑ i ∈ S, ∑ a, V i a‖ ^ 2)) := by
  rw [spread (fun a => X a + ∑ i ∈ S, V i a)]
  have eq (a) := sparse_value (fun i => V i a) (fun i j h => hd i j h a) S (X a)
  simp_rw [eq]
  rw [sum_add_distrib, sum_add_distrib, sum_comm (s := univ) (t := S),
    sum_comm (s := univ) (t := S), ← mul_sum]
  ring

private theorem compare_exact {n : ℕ} {A : Finset ℝ²}
    (hn : 0 < n) (hA : IsMinimiser n A) (P : Fin n → ℝ²)
    (hP : ∀ a b, a ≠ b → 1 ≤ dist (P a) (P b)) :
    ∃ a b, Metric.diam (A : Set ℝ²) ≤ dist (P a) (P b) := by
  have hi : Function.Injective P := by
    intro a b he
    by_contra h
    have hh := hP a b h
    rw [he, dist_self] at hh
    exact one_pos.not_ge hh
  let B := univ.image P
  have hb : B ∈ separatedSets n := by
    refine ⟨by simp [B, card_image_of_injective _ hi], ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
    exact hP a b (fun e => hxy (congrArg _ e))
  let z : Fin n := ⟨0, hn⟩
  obtain ⟨⟨a,b⟩, _, hm⟩ := exists_max_image univ
    (fun p : Fin n × Fin n => dist (P p.1) (P p.2)) ⟨(z,z), mem_univ _⟩
  refine ⟨a, b, le_trans (hA.2 hb) ?_⟩
  change Metric.diam (B : Set ℝ²) ≤ dist (P a) (P b)
  apply Metric.diam_le_of_forall_dist_le dist_nonneg
  intro x hx y hy
  obtain ⟨u, _, rfl⟩ := mem_image.mp hx
  obtain ⟨v, _, rfl⟩ := mem_image.mp hy
  exact hm (u,v) (mem_univ _)

private theorem diameter_budget {n : ℕ} {A : Finset ℝ²}
    (hn : 0 < n) (hA : IsMinimiser n A) :
    Metric.diam (A : Set ℝ²) ≤ (n : ℝ) := by
  let v : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  let P : Fin n → ℝ² := fun a => (a.val : ℝ) • v
  have hd (a b : Fin n) : dist (P a) (P b) = |(a.val : ℝ) - b.val| := by
    unfold P
    rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
  have hl (a b : Fin n) (hab : a ≠ b) : 1 ≤ dist (P a) (P b) := by
    rw [hd, le_abs]
    rcases lt_or_gt_of_ne hab with h|h
    · right
      have hh : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
    · left
      have hh : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
  obtain ⟨a, b, h⟩ := compare_exact hn hA P hl
  refine h.trans ?_
  rw [hd, abs_le]
  have ha : (a.val : ℝ) < n := by exact_mod_cast a.isLt
  have hb : (b.val : ℝ) < n := by exact_mod_cast b.isLt
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.val, Nat.cast_nonneg (α := ℝ) b.val]

private theorem compare_relaxed {n : ℕ} {A : Finset ℝ²}
    (hn : 0 < n) (hA : IsMinimiser n A) {s : ℝ} (hs : 0 < s) (ht : s ≤ 1/4)
    (P : Fin n → ℝ²) (hP : ∀ a b, a ≠ b → 1 - 2*s ≤ dist (P a) (P b)) :
    ∃ a b, Metric.diam (A : Set ℝ²) + 2*s ≤ dist (P a) (P b) + 2*((n:ℝ)+1)*s := by
  have hc : 0 < 1 - 2*s := by linarith
  let Q : Fin n → ℝ² := fun a => (1 - 2*s)⁻¹ • P a
  have hd (a b : Fin n) : dist (Q a) (Q b) = dist (P a) (P b) / (1 - 2*s) := by
    unfold Q
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), div_eq_inv_mul]
  have hQ (a b : Fin n) (hab : a ≠ b) : 1 ≤ dist (Q a) (Q b) := by
    rw [hd, le_div_iff₀ hc, one_mul]
    exact hP a b hab
  obtain ⟨a,b,h⟩ := compare_exact hn hA Q hQ
  rw [hd, le_div_iff₀ hc] at h
  exact ⟨a,b,by linarith only [h,mul_le_mul_of_nonneg_right (diameter_budget hn hA) hs.le]⟩

private theorem finite_gap {m n : ℕ} (G : Fin m → Fin n → ℝ²)
    (he : Function.Injective (fun i => ∑ a, ∑ b, dist (G i a) (G i b) ^ 2)) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → ∀ σ : Equiv.Perm (Fin n), ∃ a b,
      r ≤ |dist (G i a) (G i b) - dist (G j (σ a)) (G j (σ b))| := by
  let L := univ.image (fun t : Fin m × Fin n × Fin n => dist (G t.1 t.2.1) (G t.1 t.2.2))
  let M := (L ×ˢ L).image (fun p => |p.1 - p.2|)
  let R := insert (1:ℝ) (M.filter (0 < ·))
  obtain ⟨r,hr,hmin⟩ := exists_min_image R id ⟨1, mem_insert_self _ _⟩
  have hpos : 0 < r := by
    rcases mem_insert.mp hr with h|h
    · exact h.symm ▸ one_pos
    · exact (mem_filter.mp h).2
  refine ⟨r,hpos,?_⟩
  intro i j hij σ
  by_contra! hf
  have mem (u a b) : dist (G u a) (G u b) ∈ L :=
    mem_image.mpr ⟨(u,a,b),mem_univ _,rfl⟩
  have eqd (a b) : dist (G i a) (G i b) = dist (G j (σ a)) (G j (σ b)) := by
    by_contra h
    apply (hf a b).not_ge
    apply hmin _
    apply mem_insert_of_mem
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(_, _), mem_product.mpr
      ⟨mem i a b,mem j (σ a) (σ b)⟩,rfl⟩,abs_pos.mpr (sub_ne_zero.mpr h)⟩
  apply hij
  apply he
  dsimp only
  simp_rw [eqd]
  trans ∑ a, ∑ b, dist (G j (σ a)) (G j b) ^ 2
  · exact sum_congr rfl fun a _ => Equiv.sum_comp σ (fun b => dist (G j (σ a)) (G j b) ^ 2)
  · exact Equiv.sum_comp σ (fun a => ∑ b, dist (G j a) (G j b) ^ 2)

private theorem round_family {m n : ℕ} {A : Finset ℝ²}
    (hn : 0 < n) (hA : IsMinimiser n A) (G : Fin m → Fin n → ℝ²)
    (hl : ∀ i a b, a ≠ b → 1 ≤ dist (G i a) (G i b))
    (hu : ∀ i a b, dist (G i a) (G i b) ≤ Metric.diam (A : Set ℝ²))
    (he : Function.Injective (fun i => ∑ a, ∑ b, dist (G i a) (G i b) ^ 2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → ∃ s : ℝ, 0 < s ∧ s ≤ η ∧
      ∀ T : Finset ℝ², (∀ y ∈ T, ‖y‖ ≤ (n:ℝ)) →
      (∀ x : ℝ², ‖x‖ ≤ (n:ℝ) → ∃ y ∈ T, dist x y < s) →
      ∃ F : Fin m → Fin n → ℝ², (∀ i a, F i a ∈ T) ∧
        (∀ i a b, a ≠ b → 1 - 2*s ≤ dist (F i a) (F i b)) ∧
        (∀ i a b, dist (F i a) (F i b) ≤ (n:ℝ) + 2*s ∧
          ∀ P : Fin n → ℝ², (∀ k, P k ∈ T) →
          (∀ u v, u ≠ v → 1 - 2*s ≤ dist (P u) (P v)) →
          ∃ u v, dist (F i a) (F i b) ≤ dist (P u) (P v) + 2*((n:ℝ)+1)*s) ∧
        ∀ i j, i ≠ j → ∀ σ : Equiv.Perm (Fin n), ∃ a b,
          δ ≤ |dist (F i a) (F i b) - dist (F j (σ a)) (F j (σ b))| := by
  obtain ⟨r,hr,hgap⟩ := finite_gap G he
  refine ⟨r/2, by positivity, ?_⟩
  intro η hη
  let s := min η (min (1/4) (r/8))
  have hs : 0 < s := by unfold s; positivity
  have ht : s ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hg : s ≤ r/8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨s,hs,min_le_left _ _,?_⟩
  intro T _ hcover
  let z : Fin n := ⟨0,hn⟩
  let X := fun i a => G i a - G i z
  have hx (i a) : ‖X i a‖ ≤ n := by
    unfold X
    rw [← dist_eq_norm]
    exact (hu i a z).trans (diameter_budget hn hA)
  choose F hF hc using fun i a => hcover (X i a) (hx i a)
  have err (i a b) :
      |dist (G i a) (G i b) - dist (F i a) (F i b)| < 2*s := by
    have h := (dist_dist_dist_le _ _ _ _).trans_lt (add_lt_add (hc i a) (hc i b))
    have hd : dist (X i a) (X i b) = dist (G i a) (G i b) := by
      unfold X
      rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_right]
    rw [hd, Real.dist_eq] at h
    rwa [two_mul]
  refine ⟨F,hF,?_,?_,?_⟩
  · intro i a b hab
    linarith only [hl i a b hab,(abs_lt.mp (err i a b)).2]
  · intro i a b
    have hmax : dist (F i a) (F i b) ≤ Metric.diam (A : Set ℝ²) + 2*s := by
      linarith only [hu i a b,(abs_lt.mp (err i a b)).1]
    refine ⟨hmax.trans (add_le_add_left (diameter_budget hn hA) _),?_⟩
    intro P _ hP
    obtain ⟨u,v,hv⟩ := compare_relaxed hn hA hs ht P hP
    exact ⟨u,v,hmax.trans hv⟩
  · intro i j hij σ
    obtain ⟨a,b,hab⟩ := hgap i j hij σ
    refine ⟨a,b,?_⟩
    have h1 := abs_lt.mp (err i a b)
    have h2 := abs_lt.mp (err j (σ a) (σ b))
    rw [le_abs] at hab ⊢
    rcases hab with h|h
    · left; linarith only [hg,h,h1.2,h2.1]
    · right; linarith only [hg,h,h1.1,h2.2]

/-- Geometry. Each point moves under at most one switch. Only configurations
with zero, one or two switches turned on need to be tested for feasibility. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
    (∀ A : Finset ℝ², IsMinimiser n A → 1 < Metric.diam (A : Set ℝ²) →
      ∀ S : Finset ℝ², S ⊆ A → S.Nonempty → (A \ S).Nonempty →
      ∀ v : ℝ², v ≠ 0 → ∃ x ∈ S, ∃ y ∈ A \ S,
        (dist x y = 1 ∧ inner ℝ (x-y) v < 0) ∨
        (dist x y = Metric.diam (A : Set ℝ²) ∧ 0 < inner ℝ (x-y) v)) →
    ∃ (A : Finset ℝ²) (X : Fin n → ℝ²) (V : Fin k → Fin n → ℝ²),
      IsMinimiser n A ∧
      (∀ i, (∑ a, V i a) ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ a, V i a = 0 ∨ V j a = 0) ∧
      ∀ U : Finset (Fin k), U.card ≤ 2 → ∀ a b,
        let d := dist (X a + ∑ i ∈ U, V i a) (X b + ∑ i ∈ U, V i b)
        (a ≠ b → 1 ≤ d) ∧ d ≤ Metric.diam (A : Set ℝ²)

/-- Finite planar question. An affine cost minus the squared norm of a
subset sum takes unboundedly many values as the number of nonzero steps
increases, even with arbitrary linear costs and initial position. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ k : ℕ, ∀ (v : Fin k → ℝ²), (∀ i, v i ≠ 0) →
    ∀ (c : Fin k → ℝ) (z : ℝ²), ∃ S : Fin m → Finset (Fin k),
      Function.Injective (fun j => (∑ i ∈ S j, c i) - ‖z + ∑ i ∈ S j, v i‖ ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos103_erdos_103_R3.H2 := by
  intro hgeom hvalues m
  obtain ⟨k,hk⟩ := hvalues m
  filter_upwards [hgeom k, eventually_ge_atTop 1] with n hg hn
  intro hblocked
  obtain ⟨A,X,V,hA,hv,hd,hsmall⟩ := hg hblocked
  let v : Fin k → ℝ² := fun i => ∑ a, V i a
  let c : Fin k → ℝ := fun i => (n:ℝ) * ∑ a, (‖X a + V i a‖ ^ 2 - ‖X a‖ ^ 2)
  obtain ⟨S,hS⟩ := hk v hv c (∑ a, X a)
  let G := fun j a => X a + ∑ i ∈ S j, V i a
  have hpair (j a b) := pair_test X V hd hsmall (S j) a b
  refine round_family hn hA G (fun j a b => (hpair j a b).1)
    (fun j a b => (hpair j a b).2) ?_
  intro i j heq
  apply hS
  dsimp only [G] at heq
  rw [switch_spread X V hd (S i), switch_spread X V hd (S j)] at heq
  exact add_left_cancel (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) heq)

end OMA.R_Erdos103_erdos_103_R3_H2_R1
