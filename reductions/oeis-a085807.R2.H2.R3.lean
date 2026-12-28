import OMAReductions.R_oeis_a085807_R2

/-!
# A085807. A stationary point test with one and two deleted rows

-- Credit: @qtyan0721 (OpenAI Codex, GPT-6)
The owner selected the problem. Codex developed and formalized the argument.
The conclusion of the reduction is the unit-off-first branch of Spezia's
minimum problem. The two conditions also suffice for every other profile
in the same orders. No assertion is made here that either holds in general.

Interpolate the actual entries linearly. First use a discrete antiderivative
of the natural cofactor totals to certify the initial slope simultaneously
for all band permutations. Then use continuous induction on the sign of the
slope. Only exact zeros of the one-row sum require a two-row inequality.
All unmarked factors are at the very same point of the segment. In particular
no truncation of the permanent at degree two or three is involved.
-/

namespace OMA.R_oeis_a085807_R2_H2_R3
open Finset OMA.S_oeis_a085807 Filter Topology

/-- For an arbitrary twice differentiable path, a first passage to negative
slope would force a balanced point with nonpositive second derivative. -/
lemma no_downcrossing (P L Q : ℝ → ℝ)
    (hp : ∀ t, HasDerivAt P (L t) t) (hl : ∀ t, HasDerivAt L (Q t) t)
    (h0 : 0 ≤ L 0) (hz : ∀ t ∈ Set.Ico (0 : ℝ) 1, L t = 0 → 0 < Q t) :
    P 0 ≤ P 1 := by
  have hc : Continuous L := continuous_iff_continuousAt.mpr fun t => (hl t).continuousAt
  have hpos : Set.Icc (0 : ℝ) 1 ⊆ {t | 0 ≤ L t} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((isClosed_le continuous_const hc).inter isClosed_Icc) h0 ?_
    rintro t ⟨ht, ht'⟩
    change 0 ≤ L t at ht
    rcases ht.eq_or_lt with he | hg
    · have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp (hl t)).2
      have hu := hs.eventually (lt_mem_nhds (hz t ht' he.symm))
      filter_upwards [hu, self_mem_nhdsWithin] with y hy hyt
      change t < y at hyt
      change 0 < slope L t y at hy
      rw [slope_def_field, ← he, sub_zero, lt_div_iff₀ (sub_pos.mpr hyt), zero_mul] at hy
      exact hy.le
    · exact ((hc.continuousAt (x := t)).continuousWithinAt (s := Set.Ioi t)).eventually
        (le_mem_nhds hg)
  have hm : MonotoneOn P (Set.Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := L) (convex_Icc _ _)
      (fun t _ => (hp t).continuousAt.continuousWithinAt)
      (fun t _ => (hp t).hasDerivWithinAt)
      (fun _ ht => hpos (interior_subset ht))
  exact hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

/-- Integrate the nonincreasing prices discretely and use bijectivity.
The prices need only be compared at consecutive positive integers. -/
lemma initial_order {n : ℕ} {f : ℕ → ℕ}
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
    (G : ℕ → ℝ) (hg : ∀ d, 1 ≤ d → d+1 < n → G (d+1) ≤ G d) :
    0 ≤ ∑ d ∈ Ico 1 n, G d * ((f d : ℝ) - d) := by
  let W := fun i => ∑ j ∈ range i, G j
  have dec (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < n) : G b ≤ G a := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact (hg b (ha.trans hab) hb).trans (ih (by omega))
  have val (a b : ℕ) (ha : 1 ≤ a) (hna : a < n) (hb : 1 ≤ b) (hnb : b < n) :
      W b - W a ≤ G a * ((b : ℝ) - a) := by
    rcases le_total a b with h | h
    · have hsum : (∑ j ∈ Ico a b, G j) ≤ ∑ _j ∈ Ico a b, G a := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
        exact dec a j ha h₁ (h₂.trans hnb)
      rw [sum_Ico_eq_sub G h, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h,
        mul_comm] at hsum
      exact hsum
    · have hsum : (∑ _j ∈ Ico b a, G a) ≤ ∑ j ∈ Ico b a, G j := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
        exact dec j a (hb.trans h₁) h₂.le hna
      rw [sum_Ico_eq_sub G h, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h] at hsum
      unfold W
      linarith only [hsum]
  have total : (∑ d ∈ Ico 1 n, W (f d)) = ∑ d ∈ Ico 1 n, W d := by
    apply sum_bij (fun d _ => f d)
    · exact fun _ hd => mem_Ico.mpr (hf.mapsTo (mem_Ico.mp hd))
    · exact fun _ hd _ he => hf.injOn (mem_Ico.mp hd) (mem_Ico.mp he)
    · intro e he
      obtain ⟨d, hd, rfl⟩ := hf.surjOn (mem_Ico.mp he)
      exact ⟨d, mem_Ico.mpr hd, rfl⟩
    · exact fun _ _ => rfl
  calc
    0 = ∑ d ∈ Ico 1 n, (W (f d) - W d) := by rw [sum_sub_distrib, total, sub_self]
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hd
      obtain ⟨h₃,h₄⟩ := hf.mapsTo (show d ∈ Set.Ico 1 n from ⟨h₁,h₂⟩)
      exact val d (f d) h₁ h₂ h₃ h₄

/-- One and two deleted factors. Products may vanish, including on the
diagonal. No log derivative or division by an entry is used. -/
lemma path_derivatives {n : ℕ} (D E : Fin n → Fin n → ℝ) (t : ℝ) :
    let A := fun (u : ℝ) (i j : Fin n) => D i j + u * E i j
    let P := fun u => ∑ σ : Equiv.Perm (Fin n), ∏ i, A u i (σ i)
    let L := fun u => ∑ σ : Equiv.Perm (Fin n), ∑ i,
      (∏ k ∈ univ.erase i, A u k (σ k)) * E i (σ i)
    let Q := fun u => ∑ σ : Equiv.Perm (Fin n), ∑ i,
      (∑ j ∈ univ.erase i, (∏ k ∈ (univ.erase i).erase j, A u k (σ k)) * E j (σ j)) *
        E i (σ i)
    HasDerivAt P (L t) t ∧ HasDerivAt L (Q t) t := by
  intro A P L Q
  have row (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
      HasDerivAt (fun u => ∏ i ∈ s, A u i (σ i))
        (∑ i ∈ s, (∏ j ∈ s.erase i, A t j (σ j)) * E i (σ i)) t := by
    have h (i : Fin n) : HasDerivAt (fun u => A u i (σ i)) (E i (σ i)) t := by
      simpa only [A, one_mul] using
        (((hasDerivAt_id' t).mul_const (E i (σ i))).const_add (D i (σ i)))
    simpa only [smul_eq_mul] using
      HasDerivAt.fun_finsetProd (u := s) (f := fun i u => A u i (σ i))
        (f' := fun i => E i (σ i)) (fun i _ => h i)
  constructor
  · exact HasDerivAt.fun_sum fun σ _ => row σ univ
  · exact HasDerivAt.fun_sum fun σ _ =>
      HasDerivAt.fun_sum fun i _ => (row σ (univ.erase i)).mul_const (E i (σ i))

/-- Group the first derivative at zero by distance. -/
lemma band_sum {n : ℕ} (f : ℕ → ℕ) (hf : f 0 = 0)
    (D : Fin n → Fin n → ℕ) (hd : ∀ i j, D i j < n)
    (W : Equiv.Perm (Fin n) → Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), ∑ i, W σ i * ((f (D i (σ i)) : ℝ) - D i (σ i))) =
      ∑ d ∈ Ico 1 n, (∑ σ : Equiv.Perm (Fin n), ∑ i,
        if D i (σ i) = d then W σ i else 0) * ((f d : ℝ) - d) := by
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := Ico 1 n)]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm (s := Ico 1 n)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq]
  by_cases he : D i (σ i) = 0
  · simp [he, hf]
  · rw [if_pos (mem_Ico.mpr ⟨Nat.pos_of_ne_zero he, hd _ _⟩)]

/-- Adjacent band cofactor totals for the natural profile only. -/
def H1 : Prop := ∀ n : ℕ, 6 < n →
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if D i (σ i) = d then (∏ k ∈ univ.erase i, (D k (σ k) : ℝ)) else 0
  ∀ d, 1 ≤ d → d+1 < n → G (d+1) ≤ G d

/-- Only points of exact cancellation in the one-deletion sum are tested.
The two-deletion sum counts ordered pairs. The endpoint t = 1 is unnecessary. -/
def H2 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) → (∃ d ∈ Ico 1 n, f d ≠ d) →
  ∀ t ∈ Set.Ico (0 : ℝ) 1,
    let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
    let E (i j : Fin n) := (f (D i j) : ℝ) - D i j
    let A (i j : Fin n) := (D i j : ℝ) + t * E i j
    (∑ σ : Equiv.Perm (Fin n), ∑ i, (∏ k ∈ univ.erase i, A k (σ k)) * E i (σ i)) = 0 →
    0 < ∑ σ : Equiv.Perm (Fin n), ∑ i,
      (∑ j ∈ univ.erase i, (∏ k ∈ (univ.erase i).erase j, A k (σ k)) * E j (σ j)) *
        E i (σ i)

/-- These conditions imply the full comparison at every order above six,
including when band one is fixed. -/
theorem all_profiles (hg : H1) (hz : H2)
    (n : ℕ) (f : ℕ → ℕ) (hn : 6 < n) (hf : f 0 = 0)
    (hb : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) :
    a n ≤ matrixPerm (toeplitzMatrix n f) := by
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  have hd (i j : Fin n) : D i j < n := by unfold D; omega
  by_cases he : ∃ d ∈ Ico 1 n, f d ≠ d
  · let E (i j : Fin n) := (f (D i j) : ℝ) - D i j
    let A (u : ℝ) (i j : Fin n) := (D i j : ℝ) + u * E i j
    let P (u : ℝ) := ∑ σ : Equiv.Perm (Fin n), ∏ i, A u i (σ i)
    let L (u : ℝ) := ∑ σ : Equiv.Perm (Fin n), ∑ i,
      (∏ k ∈ univ.erase i, A u k (σ k)) * E i (σ i)
    let Q (u : ℝ) := ∑ σ : Equiv.Perm (Fin n), ∑ i,
      (∑ j ∈ univ.erase i, (∏ k ∈ (univ.erase i).erase j, A u k (σ k)) * E j (σ j)) *
        E i (σ i)
    have hdiff (u : ℝ) : HasDerivAt P (L u) u ∧ HasDerivAt L (Q u) u :=
      path_derivatives (fun i j => (D i j : ℝ)) E u
    have h0 : 0 ≤ L 0 := by
      simp only [L, A, E, zero_mul, add_zero]
      rw [band_sum f hf D hd (fun σ i => ∏ k ∈ univ.erase i, (D k (σ k) : ℝ))]
      exact initial_order hb _ (hg n hn)
    have hle := no_downcrossing P L Q (fun u => (hdiff u).1) (fun u => (hdiff u).2)
      h0 (hz n f hn hf hb he)
    have hleft : P 0 = (a n : ℝ) := by
      simp [P, A, D, a, matrixPerm, toeplitzMatrix]
    have hright : P 1 = (matrixPerm (toeplitzMatrix n f) : ℝ) := by
      simp [P, A, E, D, matrixPerm, toeplitzMatrix]
    rw [hleft, hright] at hle
    exact_mod_cast hle
  · have hmat : toeplitzMatrix n f = toeplitzMatrix n id := by
      ext i j
      change (f (D i j) : ℤ) = (D i j : ℤ)
      by_cases h : D i j = 0
      · rw [h, hf]
      · have h' : f (D i j) = D i j :=
          Classical.byContradiction fun hh => he ⟨_, mem_Ico.mpr ⟨Nat.pos_of_ne_zero h, hd _ _⟩, hh⟩
        rw [h']
    rw [hmat]
    exact le_rfl

theorem main : H1 → H2 → OMA.R_oeis_a085807_R2.H2 := by
  intro hg hz n f hn hf hb _ _ _ _
  exact all_profiles hg hz n f hn hf hb

end OMA.R_oeis_a085807_R2_H2_R3
