import OMAReductions.R_oeis_a084824_R2

-- Credit: @dchaplinsky
-- Credit: @mdunn416 for packing_cells, the source of the fine grid bound
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/156850
-- Source: https://oeis.org/A084824
-- Source: https://packomania.com/scu/scu.html

/-!
# Saturated integer packings in a cube

Use 24576 bins on each axis. A point has a coarse cell in the 3-by-3-by-3
grid, obtained by dividing its coordinates by 8192. For each of the eight
volumes it suffices to rule out configurations satisfying four constraints.

* Sort the points by their coarse cell.
* Each cell has capacity one, two or four depending on the volume. Three
  points in a cell have sum of coordinate gaps at most 2*8191 on any
  axis. Five force a pair in the same half of both of the first two axes.
* The base-five occupancy number is least among all 48 symmetries.
* Each positive coordinate of each point is blocked from below. If moving
  it down one bin breaks separation, a point lower on that axis has
  squared separation score at most D + twice the difference in that
  coordinate. For each axis these witnesses give descending paths to zero.

First minimize the occupancy number over all feasible labelings. Then
minimize the sum of all fine coordinates among the minimizers. Decreasing
any one coordinate cannot increase the occupancy number, so each unit
decrease must break feasibility. The contact rule applies even across a
coarse cell boundary. It is checked against the fine coordinates.

At volume 20 an external integer search also gives an exclusion. For
each 19-subset of 27 coarse cells up to symmetry, start all coordinate
ranges at those of the selected cells. Tighten any forced pair gaps and
bisect a remaining range, checking both halves. The sum of squared
maximum gaps (each augmented by one bin) lying strictly below D suffices
for rejection. Grouping fine bins in fours gives the sufficient coarser
threshold 12842875. This excludes all 48086 symmetry classes externally.
The corresponding Lean obligation is H1.
-/

namespace OMA.R_oeis_a084824_R2_H2_R2

open Finset OMA.S_oeis_a084824 OMA.R_oeis_a084824_R2
open scoped Classical


def H1 : Prop :=
  ∀ p : Fin 19 → Fin 3 → Fin 24576,
    let s (i : Fin 19) (t : Fin 3) := (p i t).val / 8192
    let E (i j : Fin 19) := ∑ t, (Nat.dist (p i t).val (p j t).val + 1)^2
    Monotone (fun i => ∑ t, 3^t.val * s i t) →
    (∀ z : Fin 3 → Fin 3, (Finset.univ.filter fun i => ∀ t, s i t = (z t).val).card ≤ 1) →
    (∀ (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool),
      (∑ i, (5:ℕ) ^ (∑ t, 3^t.val * s i t)) ≤
        ∑ i, (5:ℕ) ^ (∑ t, 3^t.val * (if f t then 2 - s i (σ t) else s i (σ t)))) →
    (∀ i t, 0 < (p i t).val → ∃ j, (p j t).val < (p i t).val ∧
      E i j ≤ 205486000 + 2*((p i t).val - (p j t).val)) →
    ∃ i j, i ≠ j ∧ E i j < 205486000

def H2 : Prop :=
  ∀ p : Fin 20 → Fin 3 → Fin 24576,
    let s (i : Fin 20) (t : Fin 3) := (p i t).val / 8192
    let E (i j : Fin 20) := ∑ t, (Nat.dist (p i t).val (p j t).val + 1)^2
    Monotone (fun i => ∑ t, 3^t.val * s i t) →
    (∀ z : Fin 3 → Fin 3, (Finset.univ.filter fun i => ∀ t, s i t = (z t).val).card ≤ 2) →
    (∀ (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool),
      (∑ i, (5:ℕ) ^ (∑ t, 3^t.val * s i t)) ≤
        ∑ i, (5:ℕ) ^ (∑ t, 3^t.val * (if f t then 2 - s i (σ t) else s i (σ t)))) →
    (∀ i t, 0 < (p i t).val → ∃ j, (p j t).val < (p i t).val ∧
      E i j ≤ 185989533 + 2*((p i t).val - (p j t).val)) →
    ∃ i j, i ≠ j ∧ E i j < 185989533

def H3 : Prop :=
  ∀ k D : ℕ, (k,D) ∈ ([(22, 170068626), (24, 163153057), (25, 156817310), (28, 136016246)] : List (ℕ × ℕ)) →
  ∀ p : Fin k → Fin 3 → Fin 24576,
    let s (i : Fin k) (t : Fin 3) := (p i t).val / 8192
    let E (i j : Fin k) := ∑ t, (Nat.dist (p i t).val (p j t).val + 1)^2
    Monotone (fun i => ∑ t, 3^t.val * s i t) →
    (∀ z : Fin 3 → Fin 3, (Finset.univ.filter fun i => ∀ t, s i t = (z t).val).card ≤ 2) →
    (∀ (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool),
      (∑ i, (5:ℕ) ^ (∑ t, 3^t.val * s i t)) ≤
        ∑ i, (5:ℕ) ^ (∑ t, 3^t.val * (if f t then 2 - s i (σ t) else s i (σ t)))) →
    (∀ i t, 0 < (p i t).val → ∃ j, (p j t).val < (p i t).val ∧
      E i j ≤ D + 2*((p i t).val - (p j t).val)) →
    ∃ i j, i ≠ j ∧ E i j < D

def H4 : Prop :=
  ∀ k D : ℕ, (k,D) ∈ ([(33, 123936651), (34, 120409409)] : List (ℕ × ℕ)) →
  ∀ p : Fin k → Fin 3 → Fin 24576,
    let s (i : Fin k) (t : Fin 3) := (p i t).val / 8192
    let E (i j : Fin k) := ∑ t, (Nat.dist (p i t).val (p j t).val + 1)^2
    Monotone (fun i => ∑ t, 3^t.val * s i t) →
    (∀ z : Fin 3 → Fin 3, (Finset.univ.filter fun i => ∀ t, s i t = (z t).val).card ≤ 4) →
    (∀ (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool),
      (∑ i, (5:ℕ) ^ (∑ t, 3^t.val * s i t)) ≤
        ∑ i, (5:ℕ) ^ (∑ t, 3^t.val * (if f t then 2 - s i (σ t) else s i (σ t)))) →
    (∀ i t, 0 < (p i t).val → ∃ j, (p j t).val < (p i t).val ∧
      E i j ≤ D + 2*((p i t).val - (p j t).val)) →
    ∃ i j, i ≠ j ∧ E i j < D


theorem canonical181 {k D : ℕ} (p : Fin k → Fin 3 → Fin 24576)
    (hp : ∀ i j, i ≠ j → D ≤ ∑ t, (Nat.dist (p i t).val (p j t).val + 1)^2) :
    ∃ q : Fin k → Fin 3 → Fin 24576,
      (∀ i j, i ≠ j → D ≤ ∑ t, (Nat.dist (q i t).val (q j t).val + 1)^2) ∧
      (∀ r : Fin k → Fin 3 → Fin 24576, (∀ i t, r i t ≤ q i t) →
        (∀ i j, i ≠ j → D ≤ ∑ t, (Nat.dist (r i t).val (r j t).val + 1)^2) →
        (∑ i, ∑ t, (q i t).val) ≤ ∑ i, ∑ t, (r i t).val) ∧
      ∀ (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool),
        (∑ i, (5:ℕ) ^ (∑ t, 3^t.val * ((q i t).val/8192))) ≤
          ∑ i, (5:ℕ) ^ (∑ t, 3^t.val *
            (if f t then 2 - (q i (σ t)).val / 8192 else (q i (σ t)).val/8192)) := by
  let good (q : Fin k → Fin 3 → Fin 24576) : Prop :=
    ∀ i j, i ≠ j → D ≤ ∑ t, (Nat.dist (q i t).val (q j t).val + 1)^2
  let mask (q : Fin k → Fin 3 → Fin 24576) : ℕ :=
    ∑ i, (5:ℕ) ^ (∑ t, 3^t.val * ((q i t).val/8192))
  have exists_mask : ∃ n : ℕ, ∃ q, good q ∧ mask q = n := ⟨mask p,p,hp,rfl⟩
  let low := Nat.find exists_mask
  obtain ⟨p₀,h₀,e₀⟩ := Nat.find_spec exists_mask
  have tight : ∃ n : ℕ, ∃ q, good q ∧ mask q = low ∧ (∑ i, ∑ t, (q i t).val) = n :=
    ⟨_,p₀,h₀,e₀,rfl⟩
  obtain ⟨q,hq,eq,em⟩ := Nat.find_spec tight
  refine ⟨q,hq,?_,?_⟩
  · intro r hr hr'
    have hm : mask r ≤ mask q := by
      unfold mask
      apply sum_le_sum
      intro i _
      apply Nat.pow_le_pow_right (by decide)
      apply sum_le_sum
      intro t _
      exact Nat.mul_le_mul_left _ (Nat.div_le_div_right (hr i t))
    have same := le_antisymm (hm.trans_eq eq)
      (Nat.find_min' exists_mask (show ∃ r', good r' ∧ mask r' = mask r from ⟨r,hr',rfl⟩))
    rw [em]
    exact Nat.find_min' tight ⟨r,hr',same,rfl⟩
  · intro σ f
    let flip (t : Fin 3) (x : Fin 24576) : Fin 24576 :=
      ⟨if f t then 24575-x.val else x.val, by split <;> omega⟩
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
    have e : (other i t).val/8192 =
        (if f t then 2 - (q i (σ t)).val/8192 else (q i (σ t)).val/8192) := by
      dsimp only [other, flip]
      split <;> omega
    rw [e]

theorem contact181 {k D : ℕ} (p : Fin k → Fin 3 → Fin 24576)
    (hp : ∀ i j, i ≠ j → D ≤ ∑ t, (Nat.dist (p i t).val (p j t).val + 1)^2)
    (hmin : ∀ q : Fin k → Fin 3 → Fin 24576, (∀ i t, q i t ≤ p i t) →
      (∀ i j, i ≠ j → D ≤ ∑ t, (Nat.dist (q i t).val (q j t).val + 1)^2) →
      (∑ i, ∑ t, (p i t).val) ≤ ∑ i, ∑ t, (q i t).val) :
    ∀ i t, 0 < (p i t).val → ∃ j, (p j t).val < (p i t).val ∧
      (∑ u, (Nat.dist (p i u).val (p j u).val + 1)^2) ≤ D + 2*((p i t).val - (p j t).val) := by
  intro i t pos
  let q (j : Fin k) (u : Fin 3) : Fin 24576 :=
    if j = i ∧ u = t then ⟨(p j u).val - 1, by omega⟩ else p j u
  have le (j u) : q j u ≤ p j u := by
    unfold q
    split
    · exact Nat.sub_le _ _
    exact le_rfl
  have change_t : (q i t).val = (p i t).val - 1 := by simp [q]
  have stay (j) (hj : j ≠ i) : q j = p j := by
    funext u
    simp [q,hj]
  have strict : (∑ j, ∑ u, (q j u).val) < ∑ j, ∑ u, (p j u).val := by
    refine sum_lt_sum (fun j _ => sum_le_sum (fun u _ => le j u)) ⟨i,mem_univ _,?_⟩
    exact sum_lt_sum (fun u _ => le i u) ⟨t,mem_univ _,by omega⟩
  obtain ⟨j,hj,bad⟩ : ∃ j, j ≠ i ∧
      (∑ u, (Nat.dist (q i u).val (p j u).val + 1)^2) < D := by
    by_contra! h
    apply (not_lt_of_ge (hmin q le ?_)) strict
    intro a b ab
    by_cases ai : a = i
    · subst a
      rw [stay b ab.symm]
      exact h b ab.symm
    rw [stay a ai]
    by_cases bi : b = i
    · subst b
      simpa only [Nat.dist_comm] using h a ai
    rw [stay b bi]
    exact hp a b ab
  have rest :
      (∑ u ∈ univ.erase t, (Nat.dist (q i u).val (p j u).val + 1)^2) =
      (∑ u ∈ univ.erase t, (Nat.dist (p i u).val (p j u).val + 1)^2) := by
    refine sum_congr rfl ?_
    intro u hu
    simp [q,(mem_erase.mp hu).1]
  have before := hp i j hj.symm
  rw [← add_sum_erase _ _ (mem_univ t), rest] at bad
  rw [← add_sum_erase _ _ (mem_univ t)] at before
  have lower : (p j t).val < (p i t).val := by
    by_contra! h
    have d : Nat.dist (p i t).val (p j t).val + 1 ≤ Nat.dist (q i t).val (p j t).val + 1 := by
      unfold Nat.dist
      omega
    have := Nat.pow_le_pow_left d 2
    omega
  refine ⟨j,lower,?_⟩
  have eq : Nat.dist (q i t).val (p j t).val + 1 = (p i t).val - (p j t).val := by
    unfold Nat.dist
    omega
  rw [eq] at bad
  rw [← add_sum_erase _ _ (mem_univ t), Nat.dist_eq_sub_of_le_right lower.le, add_sq]
  omega

lemma coordinate181 {x y : ℕ} (same : x/8192 = y/8192) :
    Nat.dist x y + 1 ≤ 8192 := by
  unfold Nat.dist
  omega

lemma triangle181 {x y z : ℕ} (xy : x/8192 = y/8192) (yz : y/8192 = z/8192) :
    (Nat.dist x y + 1)^2 + (Nat.dist y z + 1)^2 + (Nat.dist x z + 1)^2 ≤
      2*8192^2 + 8192 := by
  have a := coordinate181 xy
  have b := coordinate181 yz
  have c := coordinate181 (xy.trans yz)
  have total : (Nat.dist x y + 1) + (Nat.dist y z + 1) + (Nat.dist x z + 1) ≤
      2*8192+1 := by
    unfold Nat.dist at *
    omega
  calc
    _ ≤ (Nat.dist x y + 1)*8192 + (Nat.dist y z + 1)*8192 + (Nat.dist x z + 1)*8192 := by
      simp only [sq]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ a)
        (Nat.mul_le_mul_left _ b)) (Nat.mul_le_mul_left _ c)
    _ ≤ (2*8192+1)*8192 := by
      rw [← Nat.add_mul,← Nat.add_mul]
      exact Nat.mul_le_mul_right _ total
    _ = _ := by decide

theorem cap181 {k D m : ℕ}
    (hm : (m = 1 ∧ 3*8192^2 < D) ∨ (m = 2 ∧ 3*(2*8192^2+8192) < 3*D) ∨
      (m = 4 ∧ 2*4096^2+8192^2 < D))
    (p : Fin k → Fin 3 → Fin 24576)
    (hp : ∀ i j, i ≠ j → D ≤ ∑ t, (Nat.dist (p i t).val (p j t).val + 1)^2)
    (z : Fin 3 → ℕ) :
    (Finset.univ.filter fun i => ∀ t, (p i t).val/8192 = z t).card ≤ m := by
  let S := univ.filter fun i => ∀ t, (p i t).val/8192 = z t
  change S.card ≤ m
  have same {i j : Fin k} (hi : i ∈ S) (hj : j ∈ S) (t : Fin 3) :
      (p i t).val/8192 = (p j t).val/8192 :=
    ((mem_filter.mp hi).2 t).trans ((mem_filter.mp hj).2 t).symm
  rcases hm with ⟨rfl,high⟩ | ⟨rfl,high⟩ | ⟨rfl,high⟩
  · apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    apply high.not_ge
    refine (hp i j ne).trans ?_
    calc
      _ ≤ ∑ _t : Fin 3, (8192:ℕ)^2 :=
        sum_le_sum fun t _ => Nat.pow_le_pow_left (coordinate181 (same hi hj t)) _
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  · by_contra! big
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    have ci := card_erase_of_mem hi
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (S.erase i).card by omega)
    have cj := card_erase_of_mem hj
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < ((S.erase i).erase j).card by omega)
    obtain ⟨ji,hj⟩ := mem_erase.mp hj
    obtain ⟨lj,hl⟩ := mem_erase.mp hl
    obtain ⟨li,hl⟩ := mem_erase.mp hl
    apply high.not_ge
    rw [show 3*D = D+D+D by omega]
    refine (Nat.add_le_add (Nat.add_le_add (hp l j lj) (hp j i ji)) (hp l i li)).trans ?_
    rw [← sum_add_distrib,← sum_add_distrib]
    calc
      _ ≤ ∑ _t : Fin 3, (2*8192^2+8192 : ℕ) :=
        sum_le_sum fun t _ => triangle181 (same hl hj t) (same hj hi t)
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  · let f (i : Fin k) := ((p i 0).val/4096%2,(p i 1).val/4096%2)
    have sub : ∀ i ∈ S, f i ∈ range 2 ×ˢ range 2 := fun _ _ =>
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
        mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    refine (card_le_card_of_injOn f sub ?_).trans_eq (by rw [card_product,card_range])
    intro i hi j hj eq
    by_contra ne
    have half (t : Fin 3) (e : (p i t).val/4096%2 = (p j t).val/4096%2) :
        Nat.dist (p i t).val (p j t).val + 1 ≤ 4096 := by
      have := same hi hj t
      unfold Nat.dist
      omega
    apply high.not_ge
    refine (hp i j ne).trans ?_
    rw [Fin.sum_univ_three,two_mul]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.pow_le_pow_left (half 0 (congrArg Prod.fst eq)) _)
      (Nat.pow_le_pow_left (half 1 (congrArg Prod.snd eq)) _))
      (Nat.pow_le_pow_left (coordinate181 (same hi hj 2)) _)

theorem grid181 {n k D : ℕ} (W : ℝ) (hw : 0 < W)
    (hc : (n : ℝ) ≤ (1+W)^3)
    (hs : W^2 * (D-1 : ℕ) < (24576:ℝ)^2)
    (pack : Packable ((n : ℝ) ^ (1 / 3 : ℝ)) k) :
    ∃ p : Fin k → Fin 3 → Fin 24576, ∀ i j, i ≠ j →
      D ≤ ∑ t, (Nat.dist (p i t).val (p j t).val + 1)^2 := by
  have he : (n : ℝ) ^ (1 / 3 : ℝ) ≤ 1 + W := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).1
    have e : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
      simpa only [one_div, Nat.cast_ofNat] using
        Real.rpow_inv_natCast_pow (x := (n : ℝ)) (by positivity) (by decide : (3 : ℕ) ≠ 0)
    rwa [e]
  obtain ⟨p,hp⟩ := packing_cells (show 0 < 24576 by decide) hw he pack
  refine ⟨p,?_⟩
  intro i j ne
  by_contra! h
  have small : (∑ t, (Nat.dist (p i t).val (p j t).val + 1)^2) ≤ D-1 := by omega
  have hs' := (hp i j ne)
  simp only [Nat.cast_ofNat] at hs'
  apply not_lt_of_ge (hs'.trans ?_) hs
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact_mod_cast small


theorem obstruct181 {n k D m : ℕ} (W : ℝ) (hw : 0 < W)
    (hc : (n : ℝ) ≤ (1+W)^3)
    (hs : W^2 * (D-1 : ℕ) < (24576:ℝ)^2)
    (hm : (m = 1 ∧ 3*8192^2 < D) ∨ (m = 2 ∧ 3*(2*8192^2+8192) < 3*D) ∨
      (m = 4 ∧ 2*4096^2+8192^2 < D))
    (stop :
  ∀ p : Fin k → Fin 3 → Fin 24576,
    let s (i : Fin k) (t : Fin 3) := (p i t).val / 8192
    let E (i j : Fin k) := ∑ t, (Nat.dist (p i t).val (p j t).val + 1)^2
    Monotone (fun i => ∑ t, 3^t.val * s i t) →
    (∀ z : Fin 3 → Fin 3, (Finset.univ.filter fun i => ∀ t, s i t = (z t).val).card ≤ m) →
    (∀ (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool),
      (∑ i, (5:ℕ) ^ (∑ t, 3^t.val * s i t)) ≤
        ∑ i, (5:ℕ) ^ (∑ t, 3^t.val * (if f t then 2 - s i (σ t) else s i (σ t)))) →
    (∀ i t, 0 < (p i t).val → ∃ j, (p j t).val < (p i t).val ∧
      E i j ≤ D + 2*((p i t).val - (p j t).val)) →
    ∃ i j, i ≠ j ∧ E i j < D
    ) : ¬ Packable ((n : ℝ) ^ (1 / 3 : ℝ)) k := by
  intro pack
  obtain ⟨p,hp⟩ := grid181 W hw hc hs pack
  obtain ⟨q,hq,ht,hmn⟩ := canonical181 p hp
  have tight := contact181 q hq ht
  let c (i : Fin k) (t : Fin 3) := (q i t).val / 8192
  let word (i : Fin k) := ∑ t, 3^t.val * c i t
  let π := Tuple.sort word
  let y (i : Fin k) := q (π i)
  have hy : ∀ i j, i ≠ j → D ≤ ∑ t, (Nat.dist (y i t).val (y j t).val + 1)^2 :=
    fun i j ne => hq _ _ (π.injective.ne ne)
  have perm : ∀ (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Bool),
      (∑ i, (5:ℕ) ^ (∑ t, 3^t.val * c (π i) t)) ≤
        ∑ i, (5:ℕ) ^ (∑ t, 3^t.val *
          (if f t then 2 - c (π i) (σ t) else c (π i) (σ t))) := by
    intro σ f
    rw [Equiv.sum_comp π (fun i => (5:ℕ) ^ (∑ t, 3^t.val * c i t)),
      Equiv.sum_comp π (fun i => (5:ℕ) ^ (∑ t, 3^t.val *
        (if f t then 2 - c i (σ t) else c i (σ t))))]
    exact hmn σ f
  have block : ∀ i t, 0 < (y i t).val → ∃ j, (y j t).val < (y i t).val ∧
      (∑ u, (Nat.dist (y i u).val (y j u).val + 1)^2) ≤ D + 2*((y i t).val - (y j t).val) := by
    intro i t pos
    obtain ⟨j,hj,h⟩ := tight (π i) t pos
    obtain ⟨b,rfl⟩ := π.surjective j
    exact ⟨b,hj,h⟩
  obtain ⟨i,j,ne,bad⟩ := stop y (Tuple.monotone_sort word)
    (fun z => cap181 hm y hy (fun t => (z t).val)) perm block
  exact not_lt_of_ge (hy i j ne) bad

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a084824_R2.H2 := by
  intro h₁ h₂ h₃ h₄ v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact obstruct181 (n := 20) (k := 19) (D := 205486000) (m := 1) (1714418/1000000)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (h₁)
  · exact obstruct181 (n := 22) (k := 20) (D := 185989533) (m := 2) (1802040/1000000)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (h₂)
  · exact obstruct181 (n := 24) (k := 22) (D := 170068626) (m := 2) (1884500/1000000)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (h₃ 22 170068626 (by decide))
  · exact obstruct181 (n := 25) (k := 24) (D := 163153057) (m := 2) (1924018/1000000)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (h₃ 24 163153057 (by decide))
  · exact obstruct181 (n := 26) (k := 25) (D := 156817310) (m := 2) (1962497/1000000)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (h₃ 25 156817310 (by decide))
  · exact obstruct181 (n := 30) (k := 28) (D := 136016246) (m := 2) (2107233/1000000)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (h₃ 28 136016246 (by decide))
  · exact obstruct181 (n := 33) (k := 33) (D := 123936651) (m := 4) (2207535/1000000)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (h₄ 33 123936651 (by decide))
  · exact obstruct181 (n := 34) (k := 34) (D := 120409409) (m := 4) (2239612/1000000)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (h₄ 34 120409409 (by decide))

end OMA.R_oeis_a084824_R2_H2_R2
