import OMAReductions.R_wp_kusner_conjecture_R2_H2_R1

/-!
# Two finite separation problems for nested cuts

Replace each coordinate by its chain of integer threshold cuts and retain
only the distinct sets for the certificate tests. Repetitions are kept
when evaluating a certificate. Neither test depends on the grid size.

If two extrema coincide we price the edges of the complete graph directly.
If all extrema are different, the unique unused label gives an origin.
Orient each cut away from this origin. Every remaining label lies in
twice as many blocks as each pair, counted with multiplicity. The second
test separates this prescribed incidence matrix by pricing cliques.
-/

namespace OMA.R_wp_kusner_conjecture_R2_H2_R1_H1_R1

open Finset OMA.S_wp_kusner_conjecture

/-- A repeated extremum. Every triple must be separable in all three ways.
Find signed edge weights with negative total and nonnegative cut sums. -/
def H1 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (α : Type) [Fintype α] [DecidableEq α],
    Fintype.card α = 2*d+1 →
    ∀ (C : Fin d → Finset (Finset α)) (e : Fin d × Bool → α),
    (∀ i, ∀ A ∈ C i, ∀ B ∈ C i, A ⊆ B ∨ B ⊆ A) →
    (∀ i, ∀ A ∈ C i, (A.Nonempty → e (i,false) ∈ A) ∧
      (A ≠ univ → e (i,true) ∉ A)) →
    ¬ Function.Injective e →
    (∀ a x y : α, x ≠ a → y ≠ a → x ≠ y → ∃ i, ∃ A ∈ C i,
      (x ∈ A ↔ a ∉ A) ∧ (y ∈ A ↔ a ∉ A)) →
    ∃ w : α → α → ℤ, (∑ x, ∑ y, if x = y then 0 else w x y) < 0 ∧
      ∀ i, ∀ A ∈ C i, 0 ≤ ∑ x, ∑ y, if (x ∈ A ↔ y ∈ A) then 0 else w x y

/-- Distinct extrema. The blocks away from the unused label cover every
pair. Price the induced cliques against the matrix with diagonal two and
off-diagonal one on the remaining labels. -/
def H2 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (α : Type) [Fintype α] [DecidableEq α],
    Fintype.card α = 2*d+1 →
    ∀ (C : Fin d → Finset (Finset α)) (e : Fin d × Bool → α),
    (∀ i, ∀ A ∈ C i, ∀ B ∈ C i, A ⊆ B ∨ B ⊆ A) →
    (∀ i, ∀ A ∈ C i, (A.Nonempty → e (i,false) ∈ A) ∧
      (A ≠ univ → e (i,true) ∉ A)) →
    Function.Injective e →
    ∀ a : α, a ∉ Set.range e →
    (∀ x y : α, x ≠ a → y ≠ a → ∃ i, ∃ A ∈ C i,
      (x ∈ A ↔ a ∉ A) ∧ (y ∈ A ↔ a ∉ A)) →
    ∃ w : α → α → ℤ,
      (∑ x, ∑ y, if x = a ∨ y = a then 0 else if x = y then 2*w x y else w x y) < 0 ∧
      ∀ i, ∀ A ∈ C i, 0 ≤ ∑ x, ∑ y,
        if (x ∈ A ↔ a ∉ A) ∧ (y ∈ A ↔ a ∉ A) then w x y else 0

section Proof

variable {α ι : Type} [Fintype α] [Fintype ι]

private lemma separate (M : ι → α → α → ℤ) (w : α → α → ℤ)
    (h : ∀ i, 0 ≤ ∑ x, ∑ y, M i x y * w x y) :
    0 ≤ ∑ x, ∑ y, (∑ i, M i x y) * w x y := by
  simp_rw [sum_mul]
  simp_rw [sum_comm (s := (univ : Finset α)) (t := (univ : Finset ι))]
  exact sum_nonneg fun i _ => h i

private lemma grid (b c n : ℕ) (hb : b ≤ n) (hc : c ≤ n) :
    (∑ t ∈ range n, if (b ≤ t ↔ c ≤ t) then (0 : ℤ) else 1) = |(b : ℤ)-c| := by
  have count (p : ℕ) (hp : p ≤ n) :
      (∑ t ∈ range n, if t < p then (1 : ℤ) else 0) = p := by
    rw [← sum_filter, show (range n).filter (fun t => t < p) = range p by
      ext t; simp only [mem_filter, mem_range]; omega]
    simp
  rcases le_total b c with h | h
  · have f (t : ℕ) : (if (b ≤ t ↔ c ≤ t) then (0 : ℤ) else 1) =
        (if t < c then (1 : ℤ) else 0) - (if t < b then 1 else 0) := by
      split_ifs <;> omega
    simp_rw [f, sum_sub_distrib, count b hb, count c hc]
    rw [abs_of_nonpos (by omega)]
    omega
  · have f (t : ℕ) : (if (b ≤ t ↔ c ≤ t) then (0 : ℤ) else 1) =
        (if t < b then (1 : ℤ) else 0) - (if t < c then 1 else 0) := by
      split_ifs <;> omega
    simp_rw [f, sum_sub_distrib, count b hb, count c hc]
    rw [abs_of_nonneg (by omega)]

private lemma test [DecidableEq α] {d k : ℕ} (hd : 3 ≤ d) (hk : 0 < k)
    (hs : Fintype.card α = 2*d+1) (z : Fin d → α → ℕ)
    (hb : ∀ i x, z i x ≤ 2*k)
    (he : ∀ x y, x ≠ y → (∑ i, |(z i x : ℤ)-z i y|) = 2*(k : ℤ))
    (h₁ : H1) (h₂ : H2) : False := by
  let : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let U (i : Fin d) (t : Fin (2*k)) := univ.filter (fun x => z i x ≤ t.val)
  let C (i : Fin d) := univ.image (U i)
  have chain : ∀ i, ∀ A ∈ C i, ∀ B ∈ C i, A ⊆ B ∨ B ⊆ A := by
    intro i A hA B hB
    obtain ⟨t, _, rfl⟩ := mem_image.mp hA
    obtain ⟨u, _, rfl⟩ := mem_image.mp hB
    rcases le_total t.val u.val with h | h
    · exact Or.inl (fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans h⟩)
    · exact Or.inr (fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans h⟩)
  choose l _ hl using fun i => exists_min_image univ (z i) univ_nonempty
  choose r _ hr using fun i => exists_max_image univ (z i) univ_nonempty
  let e (j : Fin d × Bool) := if j.2 then r j.1 else l j.1
  have ends : ∀ i, ∀ A ∈ C i, (A.Nonempty → e (i,false) ∈ A) ∧
      (A ≠ univ → e (i,true) ∉ A) := by
    intro i A hA
    obtain ⟨t, _, rfl⟩ := mem_image.mp hA
    constructor
    · rintro ⟨x,hx⟩
      exact mem_filter.mpr ⟨mem_univ _, (hl i x (mem_univ _)).trans (mem_filter.mp hx).2⟩
    · intro hne hm
      apply hne
      exact eq_univ_iff_forall.mpr fun x =>
        mem_filter.mpr ⟨mem_univ _, (hr i x (mem_univ _)).trans (mem_filter.mp hm).2⟩
  let J := Fin d × Fin (2*k)
  let A (j : J) := U j.1 j.2
  have mem (j : J) : A j ∈ C j.1 := mem_image_of_mem _ (mem_univ _)
  let D (j : J) (x y : α) : ℤ := if (x ∈ A j ↔ y ∈ A j) then 0 else 1
  have dist (x y : α) : (∑ j, D j x y) = if x = y then 0 else 2*(k : ℤ) := by
    by_cases h : x = y
    · simp [D,h]
    rw [if_neg h, ← he x y h]
    unfold J at *
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    have ht := grid _ _ _ (hb i x) (hb i y)
    rw [← Fin.sum_univ_eq_sum_range] at ht
    simpa [D,A,U] using ht
  let B (a : α) (j : J) (x y : α) : ℤ :=
    if (x ∈ A j ↔ a ∉ A j) ∧ (y ∈ A j ↔ a ∉ A j) then 1 else 0
  have gram (a x y : α) : (∑ j, B a j x y) =
      if x = a ∨ y = a then 0 else if x = y then 2*(k : ℤ) else k := by
    have eq (j : J) : 2 * B a j x y = D j x a + D j y a - D j x y := by
      unfold B D
      by_cases hx : x ∈ A j <;> by_cases hy : y ∈ A j <;>
        by_cases ha : a ∈ A j <;> simp [hx,hy,ha]
    have h := congrArg (fun f : J → ℤ => ∑ j, f j) (funext eq)
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, dist, dist, dist] at h
    split_ifs at * <;> grind
  have cover (a x y : α) (hx : x ≠ a) (hy : y ≠ a) :
      ∃ i, ∃ T ∈ C i, (x ∈ T ↔ a ∉ T) ∧ (y ∈ T ↔ a ∉ T) := by
    by_contra hn
    have hz : (∑ j, B a j x y) = 0 := by
      apply sum_eq_zero
      intro j _
      exact if_neg fun h => hn ⟨_,_,mem j,h⟩
    rw [gram, if_neg (not_or.mpr ⟨hx,hy⟩)] at hz
    split at hz <;> omega
  by_cases hi : Function.Injective e
  · obtain ⟨a,ha⟩ : ∃ a, a ∉ Set.range e := by
      by_contra! hn
      have hc := Fintype.card_le_of_surjective e (show Function.Surjective e from hn)
      simp [hs] at hc
      omega
    obtain ⟨w,hw,hpos⟩ := h₂ d hd α hs C e chain ends hi a ha (cover a)
    have h := separate (B a) w (fun j => by
      simpa only [B, ite_mul, one_mul, zero_mul] using hpos _ _ (mem j))
    simp_rw [gram] at h
    have hn := mul_neg_of_pos_of_neg (show (0 : ℤ) < k by omega) hw
    simp only [mul_sum] at hn
    exact hn.not_ge (h.trans (sum_le_sum fun x _ => sum_le_sum fun y _ => by
      split_ifs <;> exact le_of_eq (by ring)))
  · obtain ⟨w,hw,hpos⟩ := h₁ d hd α hs C e chain ends hi (fun a x y hx hy _ => cover a x y hx hy)
    have h := separate D w (fun j => by
      simpa only [D, ite_mul, one_mul, zero_mul] using hpos _ _ (mem j))
    simp_rw [dist] at h
    have hn := mul_neg_of_pos_of_neg (show (0 : ℤ) < 2*k by omega) hw
    simp only [mul_sum] at hn
    exact hn.not_ge (h.trans (sum_le_sum fun x _ => sum_le_sum fun y _ => by
      split_ifs <;> exact le_of_eq (by ring)))

open OMA.R_wp_kusner_conjecture_R2_H2_R1

theorem main : H1 → H2 → OMA.R_wp_kusner_conjecture_R2_H2_R1.H1 := by
  intro h₁ h₂ d hd S hs _ k hk hg he
  rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | h
  · have := kusner_one S ⟨_,he⟩
    omega
  · have := kusner_two S ⟨_,he⟩
    omega
  choose f hf using fun (x : S) i => hg x.val x.property i
  refine test (α := S) (k := k) h (by omega) (by simpa using hs)
    (fun i x => (f x i).val) (fun i x => Nat.le_of_lt_succ (f x i).isLt) ?_ h₁ h₂
  intro x y hxy
  have hdist := he _ x.property _ y.property (fun h => hxy (Subtype.ext h))
  unfold l1dist at hdist
  simp_rw [hf x, hf y] at hdist
  exact_mod_cast hdist

end Proof

end OMA.R_wp_kusner_conjecture_R2_H2_R1_H1_R1
