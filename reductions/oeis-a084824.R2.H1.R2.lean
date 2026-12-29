import OMAReductions.R_oeis_a084824_R2

-- Credit: @dchaplinsky
-- Credit: @mdunn416 for packing_cells and the lower bounds from Packomania
-- Source: https://oeis.org/A084824
-- Source: https://packomania.com/scu/scu.html
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/156850

/-!
# Excluding 15 and 16 spheres by integer box subdivisions

Use 6144 bins along each axis and group them into thirds. The thresholds
below are larger than 3 * 2048^2, so the occupied coarse cells form a
subset, with no repetitions. Normalize the subset under all 48 isometries
of the cube and sort it by its base-three indices. For each representative
the remaining task is to give a finite binary tree of interval cuts.
A leaf exhibits two points that cannot be far enough apart even by using
the full coordinate ranges. P is arbitrary, so we can express the tree
certificate using just its two inference rules.

I found trees for both hypotheses by an exhaustive integer search outside
the kernel. The two tree checks remain as Lean obligations. For replication,
enumerate k-subsets of the 27 cells and retain the least bit mask in each
orbit. The cell i with index x + 3*y + 9*z gives the three initial ranges
[2048*u,2048*u+2047] for u = x,y,z. The results are

  k   threshold      subsets     minimal masks
 15   15289371      17383860          368072
 16   14370567      13037895          276646

At a node, for each pair compute d_t = max(b_it-a_jt,b_jt-a_it) and
S = sum_t (1+d_t)^2. If S < threshold the node is a leaf. Otherwise
for each t let R = threshold - S + (1+d_t)^2. When R > 1, any pair
needs absolute difference at least w = ceil(sqrt(R))-1 on axis t.
If b_it-a_jt < w, tighten a_jt to at least a_it+w and b_it to at
most b_jt-w. Interchange i,j for the reverse test. Each tightening
is one cut whose discarded side is a leaf witnessed by the same pair.
Repeat to stability. Then bisect a remaining interval at its integer
midpoint and recurse on both sides. One choice is the widest axis
of a point having many pairs whose lower distance bound is small.
Only the two cut and leaf rules matter for verification.
-/

namespace OMA.R_oeis_a084824_R2_H1_R2

open Finset OMA.S_oeis_a084824 OMA.R_oeis_a084824_R2
open scoped Classical


def H1 : Prop :=
  ∀ s : Fin 15 → Fin 3 → ℕ, (∀ i t, s i t < 3) →
  StrictMono (fun i => ∑ t, 3^t.val * s i t) →
  (∀ (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool),
    (∑ i, (2:ℕ) ^ (∑ t, 3^t.val * s i t)) ≤
      ∑ i, (2:ℕ) ^ (∑ t, 3^t.val *
        (if f t then 2 - s i (σ t) else s i (σ t)))) →
  ∀ P : (Fin 15 → Fin 3 → ℕ) → (Fin 15 → Fin 3 → ℕ) → Prop,
  (∀ (a b : Fin 15 → Fin 3 → ℕ) (i j : Fin 15), i ≠ j →
    (∑ t, (max (b i t - a j t) (b j t - a i t) + 1)^2) < 15289371 → P a b) →
  (∀ (a b : Fin 15 → Fin 3 → ℕ) (i : Fin 15) (t : Fin 3) (m : ℕ),
    P a (fun x y => if x = i ∧ y = t then m else b x y) →
    P (fun x y => if x = i ∧ y = t then m+1 else a x y) b → P a b) →
  P (fun i t => s i t * 2048) (fun i t => s i t * 2048 + 2047)

def H2 : Prop :=
  ∀ s : Fin 16 → Fin 3 → ℕ, (∀ i t, s i t < 3) →
  StrictMono (fun i => ∑ t, 3^t.val * s i t) →
  (∀ (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool),
    (∑ i, (2:ℕ) ^ (∑ t, 3^t.val * s i t)) ≤
      ∑ i, (2:ℕ) ^ (∑ t, 3^t.val *
        (if f t then 2 - s i (σ t) else s i (σ t)))) →
  ∀ P : (Fin 16 → Fin 3 → ℕ) → (Fin 16 → Fin 3 → ℕ) → Prop,
  (∀ (a b : Fin 16 → Fin 3 → ℕ) (i j : Fin 16), i ≠ j →
    (∑ t, (max (b i t - a j t) (b j t - a i t) + 1)^2) < 14370567 → P a b) →
  (∀ (a b : Fin 16 → Fin 3 → ℕ) (i : Fin 16) (t : Fin 3) (m : ℕ),
    P a (fun x y => if x = i ∧ y = t then m else b x y) →
    P (fun x y => if x = i ∧ y = t then m+1 else a x y) b → P a b) →
  P (fun i t => s i t * 2048) (fun i t => s i t * 2048 + 2047)

theorem canonical180 {k D : ℕ} (hD : 3*2048^2 < D) (p : Fin k → Fin 3 → Fin 6144)
    (hp : ∀ i j, i ≠ j → D ≤ ∑ t, (Nat.dist (p i t).val (p j t).val + 1)^2) :
    ∃ q : Fin k → Fin 3 → Fin 6144,
      (∀ i j, i ≠ j → D ≤ ∑ t, (Nat.dist (q i t).val (q j t).val + 1)^2) ∧
      Function.Injective (fun i t => (q i t).val / 2048) ∧
      ∀ (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool),
        (∑ i, (2:ℕ) ^ (∑ t, 3^t.val * ((q i t).val/2048))) ≤
          ∑ i, (2:ℕ) ^ (∑ t, 3^t.val *
            (if f t then 2 - (q i (σ t)).val / 2048 else (q i (σ t)).val/2048)) := by
  let good (q : Fin k → Fin 3 → Fin 6144) : Prop :=
    ∀ i j, i ≠ j → D ≤ ∑ t, (Nat.dist (q i t).val (q j t).val + 1)^2
  let mask (q : Fin k → Fin 3 → Fin 6144) : ℕ :=
    ∑ i, (2:ℕ) ^ (∑ t, 3^t.val * ((q i t).val/2048))
  have exists_mask : ∃ n : ℕ, ∃ q, good q ∧ mask q = n := ⟨mask p,p,hp,rfl⟩
  obtain ⟨q,hq,eq⟩ := Nat.find_spec exists_mask
  refine ⟨q,hq,?_,?_⟩
  · intro i j same
    by_contra ne
    apply (not_lt_of_ge ((hq i j ne).trans ?_)) hD
    calc
      _ ≤ ∑ _t : Fin 3, (2048:ℕ)^2 := by
        apply sum_le_sum
        intro t _
        have cell : (q i t).val/2048 = (q j t).val/2048 := congrFun same t
        apply Nat.pow_le_pow_left
        unfold Nat.dist
        omega
      _ = 3*2048^2 := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  · intro σ f
    let flip (t : Fin 3) (x : Fin 6144) : Fin 6144 :=
      ⟨if f t then 6143-x.val else x.val, by split <;> omega⟩
    let other (i : Fin k) (t : Fin 3) := flip t (q i (σ t))
    have hg : good other := by
      intro i j ne
      apply (hq i j ne).trans
      rw [← Equiv.sum_comp σ (fun t => (Nat.dist (q i t).val (q j t).val + 1)^2)]
      apply le_of_eq
      apply sum_congr rfl
      intro t _
      have e : Nat.dist (other i t).val (other j t).val =
          Nat.dist (q i (σ t)).val (q j (σ t)).val := by
        dsimp only [other,flip,Nat.dist]
        split <;> omega
      rw [e]
    change mask q ≤ _
    rw [eq]
    refine Nat.find_min' exists_mask ⟨other,hg,?_⟩
    unfold mask
    apply sum_congr rfl
    intro i _
    congr 1
    apply sum_congr rfl
    intro t _
    have e : (other i t).val/2048 =
        (if f t then 2 - (q i (σ t)).val/2048 else (q i (σ t)).val/2048) := by
      dsimp only [other, flip]
      split <;> omega
    rw [e]

theorem exclude180 {k D : ℕ} (hD : 3*2048^2 < D) (cover :
  ∀ s : Fin k → Fin 3 → ℕ, (∀ i t, s i t < 3) →
  StrictMono (fun i => ∑ t, 3^t.val * s i t) →
  (∀ (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool),
    (∑ i, (2:ℕ) ^ (∑ t, 3^t.val * s i t)) ≤
      ∑ i, (2:ℕ) ^ (∑ t, 3^t.val *
        (if f t then 2 - s i (σ t) else s i (σ t)))) →
  ∀ P : (Fin k → Fin 3 → ℕ) → (Fin k → Fin 3 → ℕ) → Prop,
  (∀ (a b : Fin k → Fin 3 → ℕ) (i j : Fin k), i ≠ j →
    (∑ t, (max (b i t - a j t) (b j t - a i t) + 1)^2) < D → P a b) →
  (∀ (a b : Fin k → Fin 3 → ℕ) (i : Fin k) (t : Fin 3) (m : ℕ),
    P a (fun x y => if x = i ∧ y = t then m else b x y) →
    P (fun x y => if x = i ∧ y = t then m+1 else a x y) b → P a b) →
  P (fun i t => s i t * 2048) (fun i t => s i t * 2048 + 2047)
    ) (p : Fin k → Fin 3 → Fin 6144)
    (hp : ∀ i j, i ≠ j → D ≤ ∑ t, (Nat.dist (p i t).val (p j t).val + 1)^2) : False := by
  obtain ⟨q,hq,inj,hmin⟩ := canonical180 hD p hp
  let cell (i : Fin k) (t : Fin 3) := (q i t).val / 2048
  let word (i : Fin k) := ∑ t, 3^t.val * cell i t
  let π := Tuple.sort word
  let s (i : Fin k) := cell (π i)
  have size (i : Fin k) (t : Fin 3) : s i t < 3 := by
    dsimp only [s,cell]
    omega
  have unique : Function.Injective word := by
    intro i j e
    unfold word at e
    simp only [Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,
      pow_zero,pow_one,one_mul] at e
    apply inj
    have hh (a : Fin k) (b : Fin 3) : cell a b < 3 := by unfold cell; omega
    have h0 := hh i 0
    have h1 := hh i 1
    have h2 := hh i 2
    have h3 := hh j 0
    have h4 := hh j 1
    have h5 := hh j 2
    change cell i = cell j
    funext t
    norm_num at e
    fin_cases t
    · change cell i 0 = cell j 0
      omega
    · change cell i 1 = cell j 1
      omega
    · change cell i 2 = cell j 2
      omega
  have order : StrictMono (fun i => ∑ t, 3^t.val * s i t) :=
    (Tuple.monotone_sort word).strictMono_of_injective (unique.comp π.injective)
  specialize cover s size order
  have perms : ∀ (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool),
      (∑ i, (2:ℕ) ^ (∑ t, 3^t.val * s i t)) ≤
        ∑ i, (2:ℕ) ^ (∑ t, 3^t.val *
          (if f t then 2 - s i (σ t) else s i (σ t))) := by
    intro σ f
    dsimp only [s]
    rw [Equiv.sum_comp π (fun i => (2:ℕ) ^ (∑ t, 3^t.val * cell i t)),
      Equiv.sum_comp π (fun i => (2:ℕ) ^ (∑ t, 3^t.val *
        (if f t then 2 - cell i (σ t) else cell i (σ t))))]
    exact hmin σ f
  let y (i : Fin k) (t : Fin 3) := (q (π i) t).val
  let P (a b : Fin k → Fin 3 → ℕ) := (∀ i t, a i t ≤ y i t ∧ y i t ≤ b i t) → False
  apply cover perms P
  · intro a b i j ne bad box
    apply not_lt_of_ge ((hq (π i) (π j) (π.injective.ne ne)).trans ?_) bad
    apply sum_le_sum
    intro t _
    apply Nat.pow_le_pow_left
    change Nat.dist (y i t) (y j t) + 1 ≤ _
    have := box i t
    have hj := box j t
    unfold Nat.dist
    omega
  · intro a b i t m l r box
    by_cases h : y i t ≤ m
    · apply l
      intro x z
      dsimp only
      split
      · next eq => obtain ⟨rfl,rfl⟩ := eq; exact ⟨(box x z).1,h⟩
      · exact box x z
    · apply r
      intro x z
      dsimp only
      split
      · next eq => obtain ⟨rfl,rfl⟩ := eq; exact ⟨by omega,(box x z).2⟩
      · exact box x z
  · intro i t
    dsimp only [s,cell,y]
    omega

theorem grid180 {n k D : ℕ} (W : ℝ) (hw : 0 < W)
    (hc : (n : ℝ) ≤ (1+W)^3)
    (hs : W^2 * (D-1 : ℕ) < (6144:ℝ)^2)
    (pack : Packable ((n : ℝ) ^ (1 / 3 : ℝ)) k) :
    ∃ p : Fin k → Fin 3 → Fin 6144, ∀ i j, i ≠ j →
      D ≤ ∑ t, (Nat.dist (p i t).val (p j t).val + 1)^2 := by
  have he : (n : ℝ) ^ (1 / 3 : ℝ) ≤ 1 + W := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).1
    have e : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
      simpa only [one_div, Nat.cast_ofNat] using
        Real.rpow_inv_natCast_pow (x := (n : ℝ)) (by positivity) (by decide : (3 : ℕ) ≠ 0)
    rwa [e]
  obtain ⟨p,hp⟩ := packing_cells (show 0 < 6144 by decide) hw he pack
  refine ⟨p,?_⟩
  intro i j ne
  by_contra! h
  have small : (∑ t, (Nat.dist (p i t).val (p j t).val + 1)^2) ≤ D-1 := by omega
  have hs' := (hp i j ne)
  simp only [Nat.cast_ofNat] at hs'
  apply not_lt_of_ge (hs'.trans ?_) hs
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact_mod_cast small


theorem main : H1 → H2 → OMA.R_oeis_a084824_R2.H1 := by
  intro h₁ h₂ v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · intro pack
    change Packable (((17 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) 15 at pack
    obtain ⟨p,hp⟩ := grid180 (n := 17) (D := 15289371) (1571282/1000000)
      (by norm_num) (by norm_num) (by norm_num) pack
    exact exclude180 (k := 15) (D := 15289371) (by decide) h₁ p hp
  · intro pack
    change Packable (((18 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) 16 at pack
    obtain ⟨p,hp⟩ := grid180 (n := 18) (D := 14370567) (1620742/1000000)
      (by norm_num) (by norm_num) (by norm_num) pack
    exact exclude180 (k := 16) (D := 14370567) (by decide) h₂ p hp

end OMA.R_oeis_a084824_R2_H1_R2
