import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1
import Mathlib

-- Reduction Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H2.R1 of step Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H2
-- Credit: @AvPrince26

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

/-!
Let B be an independent set of maximum size b, let R be its complement,
and write p for the sum of degrees on B, q = m - p for the internal edge
count on R. Two different averages over R are useful. Write t for degree
within R, d for total degree, and w for maximum independent-set weight.

* Summing neighborhood weights gives sum(t*d) + sum_B(d^2) at most |R|*w.
* Move the profitable vertices of each independent neighborhood in R to
  B. If all cuts fail, sum(t*(2*t-d)_+) is at most |R|*(q-26).

The second average compensates for possible negative correlation of t
and d. Combining both by an integer supporting inequality excludes b=13.
For b=12 a near-equality argument modulo 60 excludes q=28, leaving only
q=26,27 with w=m-26. The two remaining cut problems use B alone.
-/

/-- Exactly 26 edges remain on the thirteen outside vertices. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (B : Finset (Fin 25)),
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    B.card = 12 → (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 12 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∑ x ∈ B, G.degree x) + 26 = G.edgeFinset.card →
    (∀ x ∈ B, G.degree x ≤ 8) → (∃ x ∈ Bᶜ, 10 ≤ G.degree x) →
    (∀ I : Finset (Fin 25), I ⊆ Bᶜ → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ x ∈ I, (2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x)) ≤ 0) →
    ∃ S : Finset (Fin 25), G.edgeFinset.card ≤ 25 + ∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card

/-- Exactly 27 edges remain on the thirteen outside vertices. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (B : Finset (Fin 25)),
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    B.card = 12 → (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 12 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∑ x ∈ B, G.degree x) + 27 = G.edgeFinset.card →
    (∀ x ∈ B, G.degree x ≤ 8) → (∃ x ∈ Bᶜ, 11 ≤ G.degree x) →
    (∀ I : Finset (Fin 25), I ⊆ Bᶜ → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ x ∈ I, (2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x)) ≤ 1) →
    ∃ S : Finset (Fin 25), G.edgeFinset.card ≤ 25 + ∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card

lemma sum_flip (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X Y : Finset (Fin 25)) :
    (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) = ∑ y ∈ Y, (G.neighborFinset y ∩ X).card := by
  simp_rw [inter_comm (G.neighborFinset _), ← filter_mem_eq_inter, card_filter,
    mem_neighborFinset]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by simp [adj_comm]

lemma weighted_flip (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X Y : Finset (Fin 25)) (f : Fin 25 → ℕ) :
    (∑ x ∈ X, ∑ y ∈ G.neighborFinset x ∩ Y, f y) =
      ∑ y ∈ Y, (G.neighborFinset y ∩ X).card * f y := by
  simp_rw [inter_comm (G.neighborFinset _), ← filter_mem_eq_inter, sum_filter,
    card_filter, mem_neighborFinset, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [adj_comm, ite_mul]

lemma independent_neighbors (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) (v) : ∀ x ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, ¬ G.Adj x y := by
  intro x hx y hy xy
  rw [mem_neighborFinset] at hx hy
  exact tf {v,x,y} (is3Clique_triple_iff.mpr ⟨hx,hy,xy⟩)

lemma all_outside (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) (x) (hx : x ∈ B) :
    G.neighborFinset x ⊆ Bᶜ := by
  intro y hy
  rw [mem_neighborFinset] at hy
  exact mem_compl.mpr fun h => bi x hx y h hy

lemma weighted_bound (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (w : ℕ) (bound : ∀ v, (∑ x ∈ G.neighborFinset v, G.degree x) ≤ w) :
    (∑ x ∈ Bᶜ, (G.neighborFinset x ∩ Bᶜ).card * G.degree x) +
      11 * (∑ x ∈ B, G.degree x) ≤ Bᶜ.card * w + 30 * B.card := by
  have up : (∑ x ∈ Bᶜ, ∑ y ∈ G.neighborFinset x ∩ univ, G.degree y) ≤ ∑ _x ∈ Bᶜ, w := by
    simp only [inter_univ]
    exact sum_le_sum fun x _ => bound x
  rw [weighted_flip, ← sum_add_sum_compl B, sum_const, smul_eq_mul] at up
  have low : (∑ x ∈ B, 11 * G.degree x) ≤
      ∑ x ∈ B, ((G.neighborFinset x ∩ Bᶜ).card * G.degree x + 30) := by
    refine sum_le_sum fun x hx => ?_
    rw [inter_eq_left.mpr (all_outside G B bi x hx), card_neighborFinset_eq_degree]
    rcases Nat.lt_or_ge (G.degree x) 6 with h|h
    · have h' : G.degree x ≤ 5 := by omega
      nlinarith
    · nlinarith
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_comm B.card] at low
  omega

lemma transfer_cut (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (A S : Finset (Fin 25)) (ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (good : G.edgeFinset.card ≤ 25 + ∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) :
    ∃ T : Finset (Fin 25), Disjoint A T ∧ 2 * T.card ≤ 25 - A.card ∧
      G.edgeFinset.card + 2 * (∑ x ∈ T, (G.neighborFinset x ∩ A).card) +
        (∑ x ∈ T, (G.neighborFinset x ∩ T).card) ≤
      25 + (∑ x ∈ A, G.degree x) + (∑ x ∈ T, G.degree x) +
        (∑ a ∈ A, (2 * (G.neighborFinset a ∩ T).card - G.degree a)) := by
  obtain ⟨P, small, win⟩ : ∃ P : Finset (Fin 25), 2 * (P \ A).card ≤ 25 - A.card ∧
      G.edgeFinset.card ≤ 25 + ∑ x ∈ P, (G.neighborFinset x ∩ Pᶜ).card := by
    by_cases h : 2 * (S \ A).card ≤ 25 - A.card
    · exact ⟨S, h, good⟩
    refine ⟨Sᶜ, ?_, ?_⟩
    · have h₁ : Aᶜ ∩ S = S \ A := by ext x; simp [and_comm]
      have h₂ : Aᶜ \ S = Sᶜ \ A := by ext x; simp [and_comm]
      have hs := card_sdiff_add_card_inter Aᶜ S
      rw [h₁, h₂, Finset.card_compl, Fintype.card_fin] at hs
      omega
    · rw [compl_compl, sum_flip G Sᶜ S]
      exact good
  let T := P \ A
  have dis : Disjoint A T := disjoint_left.mpr fun _ h hT => (mem_sdiff.mp hT).2 h
  refine ⟨T, dis, small, ?_⟩
  apply (OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1.cut_score G A T dis).mp
  have parts (U V : Finset (Fin 25)) (f : Fin 25 → ℕ) :
      (∑ x ∈ U \ V, f x) + (∑ x ∈ U ∩ V, f x) = ∑ x ∈ U, f x := by
    rw [← sum_union (disjoint_sdiff_inter U V), sdiff_union_inter]
  have outside : (∑ x ∈ T, (G.neighborFinset x ∩ Pᶜ).card) =
      (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card) +
      (∑ a ∈ A \ P, (G.neighborFinset a ∩ T).card) := by
    rw [← sum_flip G T (A \ P), ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have h₁ : (G.neighborFinset x ∩ Pᶜ) \ A = G.neighborFinset x \ (A ∪ T) := by
      ext y
      simp only [T, mem_sdiff, mem_inter, mem_compl, mem_union]
      tauto
    have h₂ : (G.neighborFinset x ∩ Pᶜ) ∩ A = G.neighborFinset x ∩ (A \ P) := by
      ext y
      simp only [mem_sdiff, mem_inter, mem_compl]
      tauto
    rw [← h₁, ← h₂, card_sdiff_add_card_inter]
  let loss := fun a => min (G.neighborFinset a ∩ T).card (G.neighborFinset a \ T).card
  have left : (∑ a ∈ A \ P, (G.neighborFinset a ∩ T).card) +
      (∑ a ∈ A \ P, loss a) ≤ ∑ a ∈ A \ P, G.degree a := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have h := card_sdiff_add_card_inter (G.neighborFinset a) T
    rw [card_neighborFinset_eq_degree] at h
    dsimp [loss]
    omega
  have right : (∑ a ∈ A ∩ P, (G.neighborFinset a ∩ Pᶜ).card) +
      (∑ a ∈ A ∩ P, loss a) ≤ ∑ a ∈ A ∩ P, G.degree a := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun a ha => ?_
    have eq : G.neighborFinset a ∩ Pᶜ = G.neighborFinset a \ T := by
      ext y
      by_cases hy : y ∈ G.neighborFinset a
      · have hn := fun hA : y ∈ A => ind a (mem_inter.mp ha).1 y hA (by simpa only [mem_neighborFinset] using hy)
        simp only [T, mem_inter, mem_compl, mem_sdiff]
        tauto
      · simp only [mem_inter, mem_sdiff]
        tauto
    rw [eq]
    have h := card_sdiff_add_card_inter (G.neighborFinset a) T
    rw [card_neighborFinset_eq_degree] at h
    dsimp [loss]
    omega
  rw [← parts P A (fun x => (G.neighborFinset x ∩ Pᶜ).card), inter_comm P A, outside] at win
  change G.edgeFinset.card + (∑ a ∈ A, loss a) ≤
    25 + (∑ a ∈ A, G.degree a) + (∑ x ∈ T, (G.neighborFinset x \ (A ∪ T)).card)
  rw [← parts A P loss, ← parts A P (fun x => G.degree x)]
  omega

lemma moves (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (bad : ∀ S : Finset (Fin 25), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (I : Finset (Fin 25)) (sub : I ⊆ Bᶜ) (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    (∑ x ∈ I, (2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x)) +
      (∑ x ∈ B, G.degree x) + 26 ≤ G.edgeFinset.card := by
  let T := I.filter fun x => G.degree x < 2 * (G.neighborFinset x ∩ Bᶜ).card
  have ti : T ⊆ I := filter_subset _ _
  have dis : Disjoint B T := disjoint_left.mpr fun x hx ht => mem_compl.mp (sub (ti ht)) hx
  have old : (∑ x ∈ B, (G.neighborFinset x ∩ (B ∪ T)ᶜ).card) +
      (∑ x ∈ T, (G.neighborFinset x ∩ B).card) = ∑ x ∈ B, G.degree x := by
    rw [sum_flip G T B, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have eq : G.neighborFinset x ∩ (B ∪ T)ᶜ = G.neighborFinset x \ T := by
      ext y
      have h : y ∈ G.neighborFinset x → y ∉ B := fun hy => mem_compl.mp (all_outside G B bi x hx hy)
      simp only [mem_inter, mem_compl, mem_union, mem_sdiff]
      tauto
    rw [eq, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
  have gain : (∑ x ∈ I, (2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x)) +
      (∑ x ∈ T, (G.neighborFinset x ∩ B).card) =
      (∑ x ∈ T, (G.neighborFinset x ∩ (B ∪ T)ᶜ).card) := by
    have same : (∑ x ∈ T, (2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x)) =
        ∑ x ∈ I, (2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x) := by
      refine sum_subset ti fun x hx hn => Nat.sub_eq_zero_of_le (le_of_not_gt ?_)
      exact fun h => hn (mem_filter.mpr ⟨hx,h⟩)
    rw [← same, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have eq : G.neighborFinset x ∩ (B ∪ T)ᶜ = G.neighborFinset x ∩ Bᶜ := by
      ext y
      have h : y ∈ G.neighborFinset x → y ∉ T :=
        fun hy ht => ind x (ti hx) y (ti ht) (by simpa only [mem_neighborFinset] using hy)
      simp only [mem_inter, mem_compl, mem_union]
      tauto
    have split := card_sdiff_add_card_inter (G.neighborFinset x) B
    have e : G.neighborFinset x \ B = G.neighborFinset x ∩ Bᶜ := by ext; simp
    rw [e, card_neighborFinset_eq_degree] at split
    rw [eq]
    have := (mem_filter.mp hx).2
    omega
  have h := bad (B ∪ T)
  rw [sum_union dis] at h
  omega

lemma balance (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) (tf : G.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 25), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) :
    (∑ x ∈ Bᶜ, (G.neighborFinset x ∩ Bᶜ).card *
        (2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x)) ≤
      Bᶜ.card * (G.edgeFinset.card - (∑ x ∈ B, G.degree x) - 26) := by
  rw [← weighted_flip G Bᶜ Bᶜ (fun x => 2 * (G.neighborFinset x ∩ Bᶜ).card - G.degree x),
    ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun v _ => ?_
  have h := moves G B bi bad (G.neighborFinset v ∩ Bᶜ) inter_subset_right
    (fun x hx y hy => independent_neighbors G tf v x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
  omega

/- The arithmetic of the two neighborhood averages. Each pointwise
check is over degrees at most 13, independent of the graph. -/
set_option maxHeartbeats 1600000 in
lemma profile (R : Finset (Fin 25)) (t d : Fin 25 → ℕ) (b m p w : ℕ)
    (size : b = 12 ∨ b = 13) (order : R.card + b = 25)
    (lo : 97 ≤ m) (hi : m ≤ 99) (pw : p ≤ w) (up : w + 26 ≤ m)
    (lt : ∀ x ∈ R, t x < d x) (cap : ∀ x ∈ R, d x ≤ b)
    (ts : (∑ x ∈ R, t x) + 2 * p = 2 * m)
    (ds : (∑ x ∈ R, d x) + p = 2 * m)
    (wt : (∑ x ∈ R, t x * d x) + 11 * p ≤ R.card * w + 30 * b)
    (gain : (∑ x ∈ R, t x * (2 * t x - d x)) ≤ R.card * (m - p - 26)) :
    b = 12 ∧ w + 26 = m ∧
    ((p + 26 = m ∧ ∃ x ∈ R, 10 ≤ d x) ∨ (p + 27 = m ∧ ∃ x ∈ R, 11 ≤ d x)) := by
  let g (x) := t x * (2 * t x - d x)
  change (∑ x ∈ R, g x) ≤ _ at gain
  have line (D : ℕ) (hD : D ≤ 13) (bound : ∀ x ∈ R, d x ≤ D)
      (a z c k : ℕ) (check : ∀ i j : Fin 14, i.val < j.val → j.val ≤ D →
        a * i.val + z * j.val ≤ c + k * (i.val * j.val) + i.val * (2 * i.val - j.val)) :
      a * (∑ x ∈ R, t x) + z * (∑ x ∈ R, d x) ≤
        R.card * c + k * (∑ x ∈ R, t x * d x) + (∑ x ∈ R, g x) := by
    have h : (∑ x ∈ R, (a * t x + z * d x)) ≤
        ∑ x ∈ R, (c + k * (t x * d x) + g x) := by
      refine sum_le_sum fun x hx => ?_
      have ht := lt x hx
      have hd := bound x hx
      exact check ⟨t x, by omega⟩ ⟨d x, by omega⟩ ht hd
    simpa only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] using h
  have twelve : b = 12 := by
    rcases size with h | h
    · exact h
    have u := line 13 le_rfl (fun x hx => (cap x hx).trans h.le) 34 10 130 3 (by decide)
    have hr : R.card = 12 := by omega
    rw [hr] at wt gain u
    omega
  have hr : R.card = 13 := by omega
  have bound : ∀ x ∈ R, d x ≤ 12 := fun x hx => (cap x hx).trans twelve.le
  rw [hr] at wt gain
  let f (x) := 120 + 3 * (t x * d x) + g x - (34 * t x + 10 * d x)
  let k (x) : ℕ := if d x = 12 then 1 else 0
  have local_bound (x) (hx : x ∈ R) :
      34 * t x + 10 * d x + f x = 120 + 3 * (t x * d x) + g x ∧
      2 * (g x + 5 * d x) ≤ 20 * t x + 120 * k x + 11 * f x ∧
      20 * t x + 120 * k x ≤ 2 * (g x + 5 * d x) + 11 * f x := by
    have ht := lt x hx
    have hd := bound x hx
    have check : ∀ i j : Fin 13, i.val < j.val →
        let u := i.val
        let v := j.val
        let G := u * (2 * u - v)
        let F := 120 + 3 * (u * v) + G - (34 * u + 10 * v)
        let K : ℕ := if v = 12 then 1 else 0
        34 * u + 10 * v + F = 120 + 3 * (u * v) + G ∧
        2 * (G + 5 * v) ≤ 20 * u + 120 * K + 11 * F ∧
        20 * u + 120 * K ≤ 2 * (G + 5 * v) + 11 * F := by decide
    exact check ⟨t x, by omega⟩ ⟨d x, by omega⟩ ht
  have eq := sum_congr (show R = R from rfl) (fun x hx => (local_bound x hx).1)
  have plus := sum_le_sum (s := R) (fun x hx => (local_bound x hx).2.1)
  have minus := sum_le_sum (s := R) (fun x hx => (local_bound x hx).2.2)
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hr] at eq plus minus
  -- For q = 28 the summed slack is at most four. The last two
  -- inequalities would force a multiple of 60 strictly between 60 and 120.
  have tight : p + 26 = m ∨ p + 27 = m := by
    have slack : (∑ x ∈ R, f x) + 32 * (m - p) + 43 * m ≤ 2302 + 39 * w := by omega
    by_contra hn
    have q : p + 28 = m := by omega
    have tiny : (∑ x ∈ R, f x) ≤ 4 := by omega
    have many : 22 ≤ (∑ x ∈ R, g x) := by omega
    by_cases count : (∑ x ∈ R, k x) ≤ 1 <;> omega
  refine ⟨twelve, by omega, ?_⟩
  rcases tight with h|h
  · left
    refine ⟨h, ?_⟩
    by_contra hsmall
    push Not at hsmall
    have low : (∑ x ∈ R, d x) ≤ ∑ _x ∈ R, 9 :=
      sum_le_sum fun x hx => Nat.le_of_lt_succ (hsmall x hx)
    rw [sum_const, smul_eq_mul, hr] at low
    omega
  · right
    refine ⟨h, ?_⟩
    by_contra hsmall
    push Not at hsmall
    have u := line 10 (by decide) (fun x hx => Nat.le_of_lt_succ (hsmall x hx))
      50 20 200 5 (by decide)
    rw [hr] at u
    omega

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro one two G _ A tf cn lo hi sparse ind best _ up _ _ B bi big _ _ choices _
  let m := G.edgeFinset.card
  let w := ∑ x ∈ A, G.degree x
  let p := ∑ x ∈ B, G.degree x
  let t (x) := (G.neighborFinset x ∩ Bᶜ).card
  change w + 26 ≤ m at up
  suffices exists_cut : ∃ S : Finset (Fin 25), m ≤ 25 + ∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card by
    obtain ⟨S, h⟩ := exists_cut
    exact transfer_cut G A S ind h
  by_contra fail
  have bad (S : Finset (Fin 25)) : (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ m := by
    exact Nat.le_of_not_gt fun h => fail ⟨S, by omega⟩
  have cap (v) : G.degree v ≤ B.card := by
    simpa only [card_neighborFinset_eq_degree] using big _ (independent_neighbors G tf v)
  have weight (v) : (∑ x ∈ G.neighborFinset v, G.degree x) ≤ w :=
    best _ (independent_neighbors G tf v)
  have lt (x) (hx : x ∈ Bᶜ) : t x < G.degree x := by
    have nx := mem_compl.mp hx
    have h : ∃ y ∈ B, G.Adj x y := by
      by_contra hn
      have mx : (insert x B).card ≤ B.card := by
        apply big
        intro a ha b hb ab
        rcases mem_insert.mp ha with haX | haB <;> rcases mem_insert.mp hb with hbX | hbB
        · exact ab.ne (haX.trans hbX.symm)
        · exact hn ⟨b, hbB, haX ▸ ab⟩
        · exact hn ⟨a, haB, hbX ▸ ab.symm⟩
        · exact bi a haB b hbB ab
      rw [card_insert_of_notMem nx] at mx
      omega
    obtain ⟨y,hy,xy⟩ := h
    rw [← card_neighborFinset_eq_degree]
    apply card_lt_card
    refine ⟨inter_subset_left, fun hsub => ?_⟩
    exact mem_compl.mp (mem_inter.mp (hsub (show y ∈ G.neighborFinset x by
      rw [mem_neighborFinset]
      exact xy))).2 hy
  have ts : (∑ x ∈ Bᶜ, t x) + 2 * p = 2 * m := by
    have cross : (∑ x ∈ Bᶜ, (G.neighborFinset x ∩ B).card) = p := by
      rw [sum_flip G Bᶜ B]
      exact sum_congr rfl fun x hx => by
        rw [inter_eq_left.mpr (all_outside G B bi x hx), card_neighborFinset_eq_degree]
    have s : (∑ x ∈ Bᶜ, t x) + (∑ x ∈ Bᶜ, (G.neighborFinset x ∩ B).card) =
        ∑ x ∈ Bᶜ, G.degree x := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have e : G.neighborFinset x ∩ Bᶜ = G.neighborFinset x \ B := by ext; simp
      unfold t
      rw [e, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
    rw [cross] at s
    have total := sum_add_sum_compl B (fun v => G.degree v)
    rw [sum_degrees_eq_twice_card_edges] at total
    change p + _ = 2 * m at total
    omega
  have ds : (∑ x ∈ Bᶜ, G.degree x) + p = 2 * m := by
    rw [add_comm, show p = ∑ x ∈ B, G.degree x from rfl, sum_add_sum_compl,
      sum_degrees_eq_twice_card_edges]
  have ord : Bᶜ.card + B.card = 25 := by
    rw [card_compl, Fintype.card_fin]
    have h := card_le_univ B
    rw [Fintype.card_fin] at h
    omega
  have sz : B.card = 12 ∨ B.card = 13 := by rcases choices with h|h <;> omega
  obtain ⟨b, tight, rem⟩ := profile Bᶜ t (fun v => G.degree v) B.card m p w sz ord lo hi
    (best B bi) up lt (fun x _ => cap x) ts ds (weighted_bound G B bi w weight)
    (balance G B bi tf bad)
  have allI (I : Finset (Fin 25)) (h : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
      I.card ≤ 12 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ m :=
    ⟨(big I h).trans b.le, (Nat.add_le_add_right (best I h) 26).trans up⟩
  have small (v) (hv : v ∈ B) : G.degree v ≤ 8 := by
    let U := B ∪ G.neighborFinset v
    have dis : Disjoint B (G.neighborFinset v) :=
      disjoint_left.mpr fun x hx h => mem_compl.mp (all_outside G B bi v hv h) hx
    have ucard : U.card = 12 + G.degree v := by
      unfold U
      rw [card_union_of_disjoint dis, b, card_neighborFinset_eq_degree]
    have cm : Uᶜ.card + U.card = 25 := by
      rw [card_compl, Fintype.card_fin]
      have h := card_le_univ U
      rw [Fintype.card_fin] at h
      omega
    have outside : (∑ x ∈ Uᶜ, G.degree x) ≤ ∑ _x ∈ Uᶜ, 12 :=
      sum_le_sum fun x _ => (cap x).trans b.le
    rw [sum_const, smul_eq_mul] at outside
    have total := sum_add_sum_compl U (fun x => G.degree x)
    rw [sum_degrees_eq_twice_card_edges] at total
    have split : (∑ x ∈ U, G.degree x) = p + ∑ x ∈ G.neighborFinset v, G.degree x :=
      sum_union dis
    rw [split] at total
    have pw : p ≤ w := best B bi
    have wt := weight v
    change _ = 2 * m at total
    omega
  apply fail
  rcases rem with ⟨eq,h⟩ | ⟨eq,h⟩
  · apply one G B tf cn lo hi sparse b bi allI eq small h
    intro I sub indep
    have u := moves G B bi bad I sub indep
    change _ + p + 26 ≤ m at u
    omega
  · apply two G B tf cn lo hi sparse b bi allI eq small h
    intro I sub indep
    have u := moves G B bi bad I sub indep
    change _ + p + 26 ≤ m at u
    omega

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H2_R1

namespace Child0

-- Credit: @AvPrince26

open SimpleGraph Finset
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H2_R1

namespace Outer26

lemma local_best (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X Y : Finset (Fin 25)) (dis : Disjoint X Y) :
    ∃ S : Finset (Fin 25), X ⊆ S ∧ Y ⊆ Sᶜ ∧ ∀ z ∈ (X ∪ Y)ᶜ,
      (if z ∈ S then (G.neighborFinset z ∩ S).card
       else (G.neighborFinset z ∩ Sᶜ).card) ≤ G.degree z / 2 := by
  let cut := fun U : Finset (Fin 25) => ∑ x ∈ U, (G.neighborFinset x ∩ Uᶜ).card
  have inv (U : Finset (Fin 25)) : cut Uᶜ = cut U := by
    dsimp only [cut]
    rw [compl_compl, sum_flip G Uᶜ U]
  have stable (U : Finset (Fin 25)) (z : Fin 25) (hz : z ∈ U)
      (opt : cut (U.erase z) ≤ cut U) :
      (G.neighborFinset z ∩ U).card ≤ G.degree z / 2 := by
    have co : (U.erase z)ᶜ = insert z Uᶜ := by
      ext w
      by_cases hw : w = z <;> simp [hw]
    have out : z ∉ Uᶜ := fun h => mem_compl.mp h hz
    have same : G.neighborFinset z ∩ U.erase z = G.neighborFinset z ∩ U := by
      ext w
      by_cases hw : w = z
      · subst w
        simp [G.notMem_neighborFinset_self z]
      · simp [hw]
    dsimp only [cut] at opt
    rw [sum_flip G (U.erase z) (U.erase z)ᶜ, co, sum_insert out, same,
      sum_flip G Uᶜ (U.erase z)] at opt
    have old := sum_erase_add U (fun x => (G.neighborFinset x ∩ Uᶜ).card) hz
    have split := card_sdiff_add_card_inter (G.neighborFinset z) U
    have eq : G.neighborFinset z \ U = G.neighborFinset z ∩ Uᶜ := by
      ext w
      simp
    rw [eq, card_neighborFinset_eq_degree] at split
    omega
  let A := univ.filter fun U : Finset (Fin 25) => X ⊆ U ∧ Y ⊆ Uᶜ
  have hx : X ∈ A := mem_filter.mpr ⟨mem_univ _, fun _ h => h,
    fun _ hy => mem_compl.mpr fun h => disjoint_left.mp dis h hy⟩
  obtain ⟨S, hS, best⟩ := exists_max_image A cut ⟨X, hx⟩
  obtain ⟨xs, ys⟩ := (mem_filter.mp hS).2
  refine ⟨S, xs, ys, ?_⟩
  intro z hz
  have nx : z ∉ X := fun h => mem_compl.mp hz (mem_union_left _ h)
  have ny : z ∉ Y := fun h => mem_compl.mp hz (mem_union_right _ h)
  by_cases h : z ∈ S
  · rw [if_pos h]
    apply stable S z h
    apply best
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact fun w hw => mem_erase.mpr ⟨fun e => nx (e ▸ hw), xs hw⟩
    · exact fun w hw => mem_compl.mpr fun hw' => mem_compl.mp (ys hw) (mem_erase.mp hw').2
  · rw [if_neg h]
    apply stable Sᶜ z (mem_compl.mpr h)
    rw [← inv (Sᶜ.erase z), inv S]
    apply best
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact fun w hw => mem_compl.mpr fun hw' => mem_compl.mp (mem_erase.mp hw').2 (xs hw)
    · rw [compl_compl]
      exact fun w hw => mem_erase.mpr ⟨fun e => ny (e ▸ hw), ys hw⟩

lemma local_count (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (X Y S : Finset (Fin 25))
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y)
    (xs : X ⊆ S) (ys : Y ⊆ Sᶜ)
    (localbound : ∀ z ∈ (X ∪ Y)ᶜ,
      (if z ∈ S then (G.neighborFinset z ∩ S).card
       else (G.neighborFinset z ∩ Sᶜ).card) ≤ G.degree z / 2) :
    G.edgeFinset.card ≤ (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) +
      ∑ z ∈ (X ∪ Y)ᶜ, G.degree z / 2 := by
  have side (T U : Finset (Fin 25)) (sub : U ⊆ T)
      (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y)
      (pay : ∀ z ∈ T \ U, (G.neighborFinset z ∩ T).card ≤ G.degree z / 2) :
      (∑ z ∈ T, G.degree z) ≤ (∑ z ∈ T, (G.neighborFinset z ∩ Tᶜ).card) +
        2 * ∑ z ∈ T \ U, G.degree z / 2 := by
    have split : (∑ z ∈ T, G.degree z) =
        (∑ z ∈ T, (G.neighborFinset z ∩ T).card) +
        (∑ z ∈ T, (G.neighborFinset z ∩ Tᶜ).card) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [← Finset.sdiff_eq_inter_compl (G.neighborFinset z) T, card_inter_add_card_sdiff,
        card_neighborFinset_eq_degree]
    have outside : (∑ z ∈ T \ U, (G.neighborFinset z ∩ T).card) ≤
        ∑ z ∈ T \ U, G.degree z / 2 := sum_le_sum pay
    have inside : (∑ x ∈ U, (G.neighborFinset x ∩ T).card) ≤
        ∑ z ∈ T \ U, G.degree z / 2 := by
      have eq : (∑ x ∈ U, (G.neighborFinset x ∩ T).card) =
          ∑ x ∈ U, (G.neighborFinset x ∩ (T \ U)).card := by
        refine sum_congr rfl fun x hx => congrArg Finset.card ?_
        ext y
        simp only [mem_inter, mem_sdiff, mem_neighborFinset]
        exact ⟨fun h => ⟨h.1, h.2, fun hy => ind x hx y hy h.1⟩,
          fun h => ⟨h.1, h.2.1⟩⟩
      rw [eq, sum_flip G U (T \ U)]
      refine le_trans ?_ outside
      refine sum_le_sum fun z _ => card_le_card ?_
      exact fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1, sub (mem_inter.mp h).2⟩
    rw [← sum_sdiff sub (f := fun z => (G.neighborFinset z ∩ T).card)] at split
    omega
  have cover : (S \ X) ∪ (Sᶜ \ Y) ⊆ (X ∪ Y)ᶜ := by
    intro z hz
    refine mem_compl.mpr fun h => ?_
    rcases mem_union.mp hz with h₁ | h₂
    · obtain ⟨hzS, hzX⟩ := mem_sdiff.mp h₁
      exact (mem_union.mp h).elim hzX (fun hy => mem_compl.mp (ys hy) hzS)
    · obtain ⟨hzS, hzY⟩ := mem_sdiff.mp h₂
      exact (mem_union.mp h).elim (fun hx => mem_compl.mp hzS (xs hx)) hzY
  have left := side S X xs xi (by
    intro z hz
    have h := localbound z (cover (mem_union.mpr (Or.inl hz)))
    rwa [if_pos (mem_sdiff.mp hz).1] at h)
  have right := side Sᶜ Y ys yi (by
    intro z hz
    have h := localbound z (cover (mem_union.mpr (Or.inr hz)))
    rwa [if_neg (mem_compl.mp (mem_sdiff.mp hz).1)] at h)
  rw [compl_compl, sum_flip G Sᶜ S] at right
  have dis : Disjoint (S \ X) (Sᶜ \ Y) :=
    disjoint_left.mpr fun _ h k => mem_compl.mp (mem_sdiff.mp k).1 (mem_sdiff.mp h).1
  have bound : (∑ z ∈ S \ X, G.degree z / 2) + (∑ z ∈ Sᶜ \ Y, G.degree z / 2) ≤
      ∑ z ∈ (X ∪ Y)ᶜ, G.degree z / 2 := by
    rw [← sum_union dis]
    exact sum_le_sum_of_subset cover
  have whole := sum_add_sum_compl S (fun z => G.degree z)
  rw [sum_degrees_eq_twice_card_edges] at whole
  omega

lemma parity (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (R : Finset (Fin 25)) (tf : G.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 25), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤
      G.edgeFinset.card)
    (tot : (∑ x ∈ R, (G.neighborFinset x ∩ R).card) = 52) :
    (∑ x ∈ R, (G.neighborFinset x ∩ R).card * (∑ y ∈ G.neighborFinset x, G.degree y / 2)) +
      26 * 26 ≤ 26 * (∑ x, G.degree x / 2) := by
  let F := fun x : Fin 25 => ∑ y ∈ G.neighborFinset x, G.degree y / 2
  let D := ∑ x, G.degree x / 2
  have edge (x y : Fin 25) (hy : y ∈ G.neighborFinset x) : 26 + F x + F y ≤ D := by
    have dis : Disjoint (G.neighborFinset x) (G.neighborFinset y) :=
      disjoint_left.mpr fun z hxz hyz =>
        independent_neighbors G tf x y hy z hxz ((G.mem_neighborFinset y z).mp hyz)
    obtain ⟨S, xs, ys, opt⟩ := local_best G (G.neighborFinset x) (G.neighborFinset y) dis
    have h := (bad S).trans (local_count G (G.neighborFinset x) (G.neighborFinset y) S
      (independent_neighbors G tf x) (independent_neighbors G tf y) xs ys opt)
    have parts := sum_add_sum_compl (G.neighborFinset x ∪ G.neighborFinset y)
      (fun z => G.degree z / 2)
    rw [sum_union dis] at parts
    dsimp only [F, D]
    omega
  have agg : (∑ x ∈ R, ((G.neighborFinset x ∩ R).card * 26 +
      (G.neighborFinset x ∩ R).card * F x + ∑ y ∈ G.neighborFinset x ∩ R, F y)) ≤
      ∑ x ∈ R, (G.neighborFinset x ∩ R).card * D := by
    refine sum_le_sum fun x _ => ?_
    have row : (∑ y ∈ G.neighborFinset x ∩ R, (26 + F x + F y)) ≤
        ∑ _y ∈ G.neighborFinset x ∩ R, D :=
      sum_le_sum fun y hy => edge x y (mem_inter.mp hy).1
    rw [sum_add_distrib, sum_add_distrib] at row
    simpa only [sum_const, smul_eq_mul] using row
  rw [sum_add_distrib, sum_add_distrib, weighted_flip G R R F] at agg
  simp only [← sum_mul, tot] at agg
  change (∑ x ∈ R, (G.neighborFinset x ∩ R).card * F x) + 26 * 26 ≤ 26 * D
  omega

lemma remove_isolated (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25))
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    ∃ R K : Finset (Fin 25), Disjoint R K ∧ R ∪ K = Bᶜ ∧
      (∀ x ∈ R, 0 < (G.neighborFinset x ∩ R).card) ∧
      (∀ x ∈ K, G.neighborFinset x = B) ∧
      (∀ b ∈ B, (G.neighborFinset b ∩ R).card + K.card = G.degree b) ∧
      (∀ x ∈ R, G.neighborFinset x ∩ Bᶜ = G.neighborFinset x ∩ R) := by
  let K := (Bᶜ).filter fun x => G.neighborFinset x ⊆ B
  let R := Bᶜ \ K
  have ks : K ⊆ Bᶜ := filter_subset _ _
  have full (x) (hx : x ∈ K) : G.neighborFinset x = B := by
    obtain ⟨hxB, sub⟩ := mem_filter.mp hx
    refine Subset.antisymm sub ?_
    intro b hb
    rw [mem_neighborFinset]
    by_contra hn
    have hne : x ≠ b := fun h => mem_compl.mp hxB (h.symm ▸ hb)
    obtain ⟨z, hxz, hbz⟩ := sat x b hne hn
    exact bi b hb z (sub ((G.mem_neighborFinset x z).mpr hxz)) hbz
  have same (x) (hx : x ∈ R) :
      G.neighborFinset x ∩ Bᶜ = G.neighborFinset x ∩ R := by
    refine Subset.antisymm ?_ ?_
    · intro y hy
      obtain ⟨hxy, hyB⟩ := mem_inter.mp hy
      refine mem_inter.mpr ⟨hxy, mem_sdiff.mpr ⟨hyB, fun hyK => ?_⟩⟩
      have h : x ∈ G.neighborFinset y :=
        (G.mem_neighborFinset y x).mpr ((G.mem_neighborFinset x y).mp hxy).symm
      rw [full y hyK] at h
      exact mem_compl.mp (mem_sdiff.mp hx).1 h
    · intro y hy
      obtain ⟨hxy, hyR⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨hxy, (mem_sdiff.mp hyR).1⟩
  have dis : Disjoint R K :=
    disjoint_left.mpr fun _ hr hk => (mem_sdiff.mp hr).2 hk
  refine ⟨R, K, dis, sdiff_union_of_subset ks, ?_, full, ?_, same⟩
  · intro x hx
    rw [← same x hx]
    by_contra hn
    apply (mem_sdiff.mp hx).2
    refine mem_filter.mpr ⟨(mem_sdiff.mp hx).1, ?_⟩
    intro y hy
    by_contra hyB
    exact hn (card_pos.mpr ⟨y, mem_inter.mpr ⟨hy, mem_compl.mpr hyB⟩⟩)
  · intro b hb
    have kn : K ⊆ G.neighborFinset b := by
      intro x hx
      have h : b ∈ G.neighborFinset x := by rwa [full x hx]
      exact (G.mem_neighborFinset b x).mpr ((G.mem_neighborFinset x b).mp h).symm
    have eq : G.neighborFinset b ∩ R = G.neighborFinset b \ K := by
      ext y
      simp only [R, mem_inter, mem_sdiff]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h =>
        ⟨h.1, all_outside G B bi b hb h.1, h.2⟩⟩
    rw [eq, card_sdiff_add_card_eq_card kn, card_neighborFinset_eq_degree]

lemma swap_edges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (R B : Finset (Fin 25)) (F : Fin 25 → Fin 25 → ℕ) :
    (∑ x ∈ R, ∑ y ∈ G.neighborFinset x ∩ B, F x y) =
      ∑ y ∈ B, ∑ x ∈ G.neighborFinset y ∩ R, F x y := by
  simp_rw [inter_comm (G.neighborFinset _), ← filter_mem_eq_inter, sum_filter,
    mem_neighborFinset]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [adj_comm]

lemma outer_edges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (R : Finset (Fin 25)) (U : Fin 25 → ℕ) (L : Fin 25 → Fin 25 → ℕ) (A : ℕ)
    (bound : ∀ x ∈ R, ∀ y ∈ G.neighborFinset x ∩ R,
      U x + U y ≤ L x y + L y x + 2 * A) :
    (∑ x ∈ R, (G.neighborFinset x ∩ R).card * U x) ≤
      (∑ x ∈ R, ∑ y ∈ G.neighborFinset x ∩ R, L x y) +
      (∑ x ∈ R, (G.neighborFinset x ∩ R).card) * A := by
  have agg : (∑ x ∈ R, ∑ y ∈ G.neighborFinset x ∩ R, (U x + U y)) ≤
      ∑ x ∈ R, ∑ y ∈ G.neighborFinset x ∩ R, (L x y + L y x + 2 * A) :=
    sum_le_sum fun x hx => sum_le_sum fun y hy => bound x hx y hy
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at agg
  rw [weighted_flip G R R U, ← swap_edges G R R L, ← sum_mul, two_mul A, mul_add] at agg
  omega

lemma cross_edges (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (R B : Finset (Fin 25)) (V C E g : Fin 25 → ℕ)
    (L : Fin 25 → Fin 25 → ℕ) (D : ℕ)
    (bound : ∀ x ∈ R, ∀ b ∈ G.neighborFinset x ∩ B,
      V x + C b ≤ L x b + E b * g x + D)
    (flip : ∀ b ∈ B, (∑ x ∈ G.neighborFinset b ∩ R, g x) ≤ G.degree b) :
    (∑ x ∈ R, (G.neighborFinset x ∩ B).card * V x) +
      (∑ b ∈ B, (G.neighborFinset b ∩ R).card * C b) ≤
    (∑ x ∈ R, ∑ b ∈ G.neighborFinset x ∩ B, L x b) +
      (∑ b ∈ B, E b * G.degree b) + (∑ x ∈ R, (G.neighborFinset x ∩ B).card) * D := by
  have total : (∑ x ∈ R, ∑ b ∈ G.neighborFinset x ∩ B, (V x + C b)) ≤
      ∑ x ∈ R, ∑ b ∈ G.neighborFinset x ∩ B, (L x b + E b * g x + D) :=
    sum_le_sum fun x hx => sum_le_sum (bound x hx)
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at total
  rw [weighted_flip G R B C, swap_edges G R B (fun x b => E b * g x)] at total
  have charge : (∑ b ∈ B, ∑ x ∈ G.neighborFinset b ∩ R, E b * g x) ≤
      ∑ b ∈ B, E b * G.degree b := by
    refine sum_le_sum fun b hb => ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left (E b) (flip b hb)
  rw [sum_mul]
  exact total.trans (Nat.add_le_add (Nat.add_le_add (le_refl _) charge) (le_refl _))

-- Delete b before making profitable moves inside its neighborhood.
lemma one_flip (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (tf : G.CliqueFree 3)
    (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (bad : ∀ S : Finset (Fin 25), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤
      G.edgeFinset.card)
    (eq : (∑ b ∈ B, G.degree b) + 26 = G.edgeFinset.card)
    (b : Fin 25) (hb : b ∈ B) :
    (∑ x ∈ G.neighborFinset b, (2 * (G.neighborFinset x ∩ Bᶜ).card + 2 - G.degree x)) ≤
      G.degree b := by
  let A := B.erase b
  let I := G.neighborFinset b
  have ab : A ⊆ B := erase_subset b B
  have ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y :=
    fun x hx y hy => bi x (ab hx) y (ab hy)
  have ii : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := independent_neighbors G tf b
  have ib : I ⊆ Bᶜ := all_outside G B bi b hb
  have sub : I ⊆ Aᶜ := fun x hx => mem_compl.mpr fun h => mem_compl.mp (ib hx) (ab h)
  have bound := moves G A ai bad I sub ii
  have refund : (∑ x ∈ G.neighborFinset b,
      (2 * (G.neighborFinset x ∩ Bᶜ).card + 2 - G.degree x)) =
      ∑ x ∈ I, (2 * (G.neighborFinset x ∩ Aᶜ).card - G.degree x) := by
    refine sum_congr rfl fun x hx => ?_
    have hxb : b ∈ G.neighborFinset x :=
      (G.mem_neighborFinset x b).mpr ((G.mem_neighborFinset b x).mp hx).symm
    have ins : G.neighborFinset x ∩ Aᶜ = insert b (G.neighborFinset x ∩ Bᶜ) := by
      ext y
      by_cases h : y = b
      · subst y
        exact iff_of_true (mem_inter.mpr ⟨hxb, mem_compl.mpr (notMem_erase b B)⟩)
          (mem_insert_self _ _)
      · simp [A, h]
    have out : b ∉ G.neighborFinset x ∩ Bᶜ :=
      fun h => mem_compl.mp (mem_inter.mp h).2 hb
    rw [ins, card_insert_of_notMem out]
    omega
  have paid : (∑ x ∈ A, G.degree x) + G.degree b = ∑ x ∈ B, G.degree x :=
    sum_erase_add B (fun x => G.degree x) hb
  rw [refund]
  omega

/- The rows are indexed by (s,t), the numbers of neighbors in B and R.
   U is charged to an end of an edge in R, V and C to the ends of a
   crossing edge. W prices the independent neighborhood bound, E the
   single-vertex move. The offsets 1000, 100, 300 keep all entries natural. -/
structure Prices where
  U : ℕ → ℕ → ℕ
  V : ℕ → ℕ → ℕ
  C : ℕ → ℕ
  W : ℕ → ℕ
  E : ℕ → ℕ
  d : ℕ
  e : ℕ

def charge (P : Prices) (s t j : ℕ) : ℕ :=
  P.W (s+t) * j + 3 * (t * (j / 2))

abbrev PairTest (P : Prices) :=
  ∀ T : Fin 7, ∀ S : Fin 12,
    let t := T.val
    let s := S.val
    0 < t → t ≤ s → s+t ≤ 12 →
    ∀ J : Fin 7, ∀ I : Fin 12,
      let j := J.val
      let i := I.val
      0 < j → j ≤ i → i+j ≤ 12 → s+i ≤ 12 →
      P.U s t + P.U i j ≤ charge P s t (i+j) + charge P i j (s+t) + 2 * 1000

abbrev CrossTest (P : Prices) (k : ℕ) :=
  ∀ T : Fin 7, ∀ S : Fin 12,
    let t := T.val
    let s := S.val
    0 < t → t ≤ s → s+t ≤ 12 →
    ∀ J : Fin 9, let j := J.val
    k < j →
    P.V s t + P.C j ≤ charge P s t j + P.E j * (2*t+2-(s+t)) + 400

abbrev InsideTest (P : Prices) (k : ℕ) :=
  ∀ J : Fin 9, let j := J.val
    k ≤ j → P.d * j + P.E j * j + 78 * (j / 2) ≤ (j-k) * P.C j + P.e

abbrev RowTest (P : Prices) (p a c : ℕ) :=
  ∀ T : Fin 7, ∀ S : Fin 12,
    let t := T.val
    let s := S.val
    0 < t → t ≤ s → s+t ≤ 12 →
    a * t + 100 * s + P.W (s+t) * p + 78 * ((s+t) / 2) ≤ t * P.U s t + s * P.V s t + c

abbrev GapTest (P : Prices) (p k a c : ℕ) :=
  52 * 1000 + (p-12*k) * 400 + (13-k) * c + 12 * P.e + 78 * (k*6) <
    a * 52 + 100 * (p-12*k) + P.d * p + 3 * (26 * 26)

/- Sum the row and column inequalities. The edge inequalities charge
   their variable terms to three available bounds. These are precisely
   the neighborhood weights, the moves after deleting one vertex of B,
   and the parity bound on constrained cuts. -/
set_option maxHeartbeats 1600000 in
lemma price_bound (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (R B : Finset (Fin 25)) (p k : ℕ) (s t : Fin 25 → ℕ)
    (se : ∀ x, (G.neighborFinset x ∩ B).card = s x)
    (te : ∀ x, (G.neighborFinset x ∩ R).card = t x)
    (sz : R.card = 13 - k) (nb : B.card = 12)
    (bp : (∑ b ∈ B, G.degree b) = p)
    (tt : (∑ x ∈ R, t x) = 52) (ss : (∑ x ∈ R, s x) = p - 12*k)
    (shape : ∀ x ∈ R, 0 < t x ∧ t x ≤ s x ∧ s x + t x ≤ 12 ∧ G.degree x = s x + t x)
    (supports : ∀ x ∈ R, ∀ y ∈ G.neighborFinset x ∩ R, s x + s y ≤ 12)
    (cols : ∀ b ∈ B, (G.neighborFinset b ∩ R).card + k = G.degree b ∧ G.degree b ≤ 8)
    (nbhd : ∀ x ∈ R, G.neighborFinset x ∩ Bᶜ = G.neighborFinset x ∩ R)
    (wt : ∀ x ∈ R, (∑ y ∈ G.neighborFinset x, G.degree y) ≤ p)
    (flip : ∀ b ∈ B, (∑ x ∈ G.neighborFinset b ∩ R, (2*t x+2-G.degree x)) ≤ G.degree b)
    (par : (∑ x ∈ R, t x * (∑ y ∈ G.neighborFinset x, G.degree y / 2)) + 26 * 26 ≤
      26 * ((∑ x ∈ R, G.degree x / 2) + (∑ b ∈ B, G.degree b / 2) + k*6))
    (P : Prices) (a c : ℕ)
    (rr : PairTest P) (rb : CrossTest P k) (bb : InsideTest P k)
    (test : RowTest P p a c ∧ GapTest P p k a c) : False := by
  let L := fun x y => charge P (s x) (t x) (G.degree y)
  let U := fun x => P.U (s x) (t x)
  let V := fun x => P.V (s x) (t x)
  let C := fun b => P.C (G.degree b)
  let E := fun b => P.E (G.degree b)
  have payR : (∑ x ∈ R, (G.neighborFinset x ∩ R).card * U x) ≤
      (∑ x ∈ R, ∑ y ∈ G.neighborFinset x ∩ R, L x y) +
      (∑ x ∈ R, (G.neighborFinset x ∩ R).card) * 1000 := by
    refine outer_edges G R U L 1000 ?_
    intro x hx y hy
    obtain ⟨o,h,l,d⟩ := shape x hx
    obtain ⟨o',h',l',d'⟩ := shape y (mem_inter.mp hy).2
    dsimp only [U,L]
    rw [d,d']
    exact rr ⟨t x, by omega⟩ ⟨s x, by omega⟩ o h l
      ⟨t y, by omega⟩ ⟨s y, by omega⟩ o' h' l' (supports x hx y hy)
  have payB := cross_edges G R B V C E (fun x => 2*t x+2-G.degree x) L 400 (by
    intro x hx b hb
    obtain ⟨o,h,l,d⟩ := shape x hx
    obtain ⟨e,ub⟩ := cols b (mem_inter.mp hb).2
    have pos : 0 < (G.neighborFinset b ∩ R).card :=
      card_pos.mpr ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset b x).mpr
        ((G.mem_neighborFinset x b).mp (mem_inter.mp hb).1).symm, hx⟩⟩
    dsimp only [V,C,E,L]
    rw [d]
    exact rb ⟨t x, by omega⟩ ⟨s x, by omega⟩ o h l ⟨G.degree b, by omega⟩ (by
      change k < G.degree b
      omega)) flip
  have prices : (∑ x ∈ R, ∑ y ∈ G.neighborFinset x ∩ R, L x y) +
      (∑ x ∈ R, ∑ b ∈ G.neighborFinset x ∩ B, L x b) ≤
      (∑ x ∈ R, P.W (s x + t x) * p) +
      3 * ∑ x ∈ R, t x * (∑ y ∈ G.neighborFinset x, G.degree y / 2) := by
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have dis : Disjoint (G.neighborFinset x ∩ Bᶜ) (G.neighborFinset x ∩ B) :=
      disjoint_left.mpr fun _ h h' => mem_compl.mp (mem_inter.mp h).2 (mem_inter.mp h').2
    have split : (G.neighborFinset x ∩ Bᶜ) ∪ (G.neighborFinset x ∩ B) = G.neighborFinset x := by
      ext y
      by_cases hy : y ∈ B <;> simp [hy]
    rw [← nbhd x hx, ← sum_union dis, split]
    dsimp only [L, charge]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (wt x hx)) _
  have rows : (∑ x ∈ R, (a*t x + 100*s x + P.W (s x + t x)*p + 78*(G.degree x/2))) ≤
      ∑ x ∈ R, (t x * U x + s x * V x + c) := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨o,h,l,d⟩ := shape x hx
    rw [d]
    exact test.1 ⟨t x, by omega⟩ ⟨s x, by omega⟩ o h l
  have columns : (∑ b ∈ B, (P.d * G.degree b + E b * G.degree b + 78 * (G.degree b / 2))) ≤
      ∑ b ∈ B, ((G.neighborFinset b ∩ R).card * C b + P.e) := by
    refine sum_le_sum fun b hb => ?_
    obtain ⟨eq,ub⟩ := cols b hb
    rw [show (G.neighborFinset b ∩ R).card = G.degree b - k by omega]
    exact bb ⟨G.degree b, by omega⟩ (by change k ≤ G.degree b; omega)
  simp only [se,te,tt,ss] at payR payB columns
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, tt, ss, sz, nb, bp]
    at rows columns
  have gap := test.2
  unfold GapTest at gap
  omega

-- At fixed t, the s indices in each row run from t to 12-t.
def entry (m : List (List ℕ)) (s t : ℕ) : ℕ :=
  (m.getD (t-1) []).getD (s-t) 0

def clear : Prices where
  U := entry
    [[281, 343, 489, 551, 691, 753, 893, 976, 1089, 1103, 1195],
     [797, 824, 892, 917, 981, 1029, 1091, 1092, 1132],
     [961, 976, 1019, 1054, 1107, 1105, 1128],
     [1037, 1073, 1119, 1115, 1131],
     [1131, 1128, 1143],
     [1146]]
  V := entry
    [[44, 41, 38, 38, 38, 38, 38, 62, 86, 86, 86],
     [56, 53, 50, 50, 50, 74, 98, 98, 98],
     [68, 65, 62, 86, 107, 107, 107],
     [80, 98, 116, 116, 116],
     [124, 123, 120],
     [130]]
  C := fun j => [300, 286, 307, 313, 326, 338, 356, 362, 374].getD j 0
  W := fun j => if j < 9 then 0 else if j = 9 then 3 else 6
  E := fun j => [0, 5, 4, 4, 0, 1, 0, 3, 3].getD j 0
  d := 377
  e := 360

set_option maxHeartbeats 6000000 in
lemma clear_pair : PairTest clear := by
  unfold PairTest
  decide

set_option maxHeartbeats 6000000 in
lemma clear_cross : CrossTest clear 0 := by
  unfold CrossTest
  decide

set_option maxHeartbeats 6000000 in
lemma clear_inside : InsideTest clear 0 := by
  unfold InsideTest
  decide

lemma clear_71 : RowTest clear 71 1203 1056 ∧ GapTest clear 71 0 1203 1056 := by
  unfold RowTest GapTest
  decide

lemma clear_72 : RowTest clear 72 1203 1062 ∧ GapTest clear 72 0 1203 1062 := by
  unfold RowTest GapTest
  decide

lemma clear_73 : RowTest clear 73 1203 1068 ∧ GapTest clear 73 0 1203 1068 := by
  unfold RowTest GapTest
  decide

def single : Prices where
  U := entry
    [[59, 99, 253, 293, 411, 451, 569, 645, 737, 697, 735],
     [717, 740, 820, 834, 887, 935, 1007, 982, 996],
     [929, 946, 1001, 1040, 1106, 1087, 1093],
     [1028, 1078, 1160, 1143, 1146],
     [1172, 1168, 1184],
     [1189]]
  V := entry
    [[96, 78, 60, 60, 60, 60, 60, 92, 140, 140, 140],
     [108, 90, 72, 72, 72, 104, 150, 150, 150],
     [120, 102, 84, 116, 159, 159, 159],
     [132, 144, 168, 168, 168],
     [201, 188, 175],
     [207]]
  C := fun j => [300, 300, 68, 202, 281, 305, 328, 336, 352].getD j 0
  W := fun j => if j < 9 then 0 else if j = 9 then 4 else 10
  E := fun j => [0, 0, 0, 0, 6, 13, 12, 16, 18].getD j 0
  d := 336
  e := 682

set_option maxHeartbeats 6000000 in
lemma single_pair : PairTest single := by
  unfold PairTest
  decide

set_option maxHeartbeats 6000000 in
lemma single_cross : CrossTest single 1 := by
  unfold CrossTest
  decide

set_option maxHeartbeats 6000000 in
lemma single_inside : InsideTest single 1 := by
  unfold InsideTest
  decide

lemma single_71 : RowTest single 71 1335 1412 ∧ GapTest single 71 1 1335 1412 := by
  unfold RowTest GapTest
  decide

lemma single_72 : RowTest single 72 1326 1376 ∧ GapTest single 72 1 1326 1376 := by
  unfold RowTest GapTest
  decide

lemma single_73 : RowTest single 73 1317 1340 ∧ GapTest single 73 1 1317 1340 := by
  unfold RowTest GapTest
  decide

end Outer26

open Outer26

set_option maxHeartbeats 1600000 in
theorem result : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  intro G _ B tf sat lo hi _sparse nb bi independent eq small _large move
  by_contra fail
  have bad (S : Finset (Fin 25)) :
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card :=
    Nat.le_of_not_gt fun h => fail ⟨S, by omega⟩
  obtain ⟨R,K,dis,part,pos,full,cols,same⟩ := remove_isolated G B sat bi
  let p := ∑ b ∈ B, G.degree b
  let s (x : Fin 25) := (G.neighborFinset x ∩ B).card
  let t (x : Fin 25) := (G.neighborFinset x ∩ R).card
  change p + 26 = G.edgeFinset.card at eq
  have sz : R.card = 13 - K.card := by
    have h := congrArg Finset.card part
    rw [card_union_of_disjoint dis, card_compl, Fintype.card_fin, nb] at h
    omega
  have shape (x) (hx : x ∈ R) :
      0 < t x ∧ t x ≤ s x ∧ s x + t x ≤ 12 ∧ G.degree x = s x + t x := by
    have deg : G.degree x = s x + t x := by
      unfold s t
      rw [← same x hx, ← sdiff_eq_inter_compl, card_inter_add_card_sdiff,
        card_neighborFinset_eq_degree]
    have up := (independent _ (independent_neighbors G tf x)).1
    rw [card_neighborFinset_eq_degree] at up
    have hx' : x ∈ Bᶜ := by rw [← part]; exact mem_union.mpr (Or.inl hx)
    have one := move {x} (singleton_subset_iff.mpr hx') (by simp)
    rw [sum_singleton, same x hx] at one
    change 2 * t x - G.degree x ≤ 0 at one
    exact ⟨pos x hx, by omega, by omega, deg⟩
  have wt (x) (_hx : x ∈ R) : (∑ y ∈ G.neighborFinset x, G.degree y) ≤ p := by
    have h := (independent _ (independent_neighbors G tf x)).2
    omega
  have supports (x) (_hx : x ∈ R) (y) (hy : y ∈ G.neighborFinset x ∩ R) :
      s x + s y ≤ 12 := by
    have sep : Disjoint (G.neighborFinset x ∩ B) (G.neighborFinset y ∩ B) :=
      disjoint_left.mpr fun z hxz hyz =>
        independent_neighbors G tf x y (mem_inter.mp hy).1 z (mem_inter.mp hxz).1
          ((G.mem_neighborFinset y z).mp (mem_inter.mp hyz).1)
    have h := card_le_card (show (G.neighborFinset x ∩ B) ∪ (G.neighborFinset y ∩ B) ⊆ B from
      union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint sep, nb] at h
    exact h
  have cross : (∑ x ∈ R, s x) + 12 * K.card = p := by
    unfold s p
    rw [sum_flip, ← nb, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun b hb => cols b hb
  have iso (x) (hx : x ∈ K) : G.degree x = 12 := by
    rw [← card_neighborFinset_eq_degree, full x hx, nb]
  have tt : (∑ x ∈ R, t x) = 52 := by
    have whole := sum_add_sum_compl B (fun v => G.degree v)
    have isolated : (∑ x ∈ K, G.degree x) = K.card * 12 := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_congr rfl iso
    have rows : (∑ x ∈ R, G.degree x) = (∑ x ∈ R, s x) + (∑ x ∈ R, t x) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x hx => (shape x hx).2.2.2
    rw [sum_degrees_eq_twice_card_edges, ← part, sum_union dis, isolated, rows] at whole
    change p + _ = _ at whole
    omega
  have par : (∑ x ∈ R, t x * (∑ y ∈ G.neighborFinset x, G.degree y / 2)) + 26 * 26 ≤
      26 * ((∑ x ∈ R, G.degree x / 2) + (∑ b ∈ B, G.degree b / 2) + K.card*6) := by
    have isolated : (∑ x ∈ K, G.degree x / 2) = K.card * 6 := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun x hx => ?_
      rw [iso x hx]
    have h := parity G R tf bad tt
    rw [← sum_add_sum_compl B, ← part, sum_union dis, isolated] at h
    unfold t
    omega
  have flip (b) (hb : b ∈ B) :
      (∑ x ∈ G.neighborFinset b ∩ R, (2*t x+2-G.degree x)) ≤ G.degree b := by
    refine le_trans ?_ (one_flip G B tf bi bad eq b hb)
    have sub : G.neighborFinset b ∩ R ⊆ G.neighborFinset b := inter_subset_left
    refine le_trans ?_ (sum_le_sum_of_subset sub)
    apply le_of_eq
    refine sum_congr rfl fun x hx => ?_
    rw [same x (mem_inter.mp hx).2]
  have st : (∑ x ∈ R, t x) ≤ ∑ x ∈ R, s x :=
    sum_le_sum fun x hx => (shape x hx).2.1
  have finish := price_bound G R B p K.card s t (fun _ => rfl) (fun _ => rfl)
    sz nb rfl tt (by omega) shape supports (fun b hb => ⟨cols b hb, small b hb⟩)
    same wt flip par
  have cases : p = 71 ∨ p = 72 ∨ p = 73 := by omega
  rcases (show K.card = 0 ∨ K.card = 1 by omega) with hk | hk
  · rw [hk] at finish
    rcases cases with hp | hp | hp
    · rw [hp] at finish
      exact finish clear _ _ clear_pair clear_cross clear_inside clear_71
    · rw [hp] at finish
      exact finish clear _ _ clear_pair clear_cross clear_inside clear_72
    · rw [hp] at finish
      exact finish clear _ _ clear_pair clear_cross clear_inside clear_73
  · rw [hk] at finish
    rcases cases with hp | hp | hp
    · rw [hp] at finish
      exact finish single _ _ single_pair single_cross single_inside single_71
    · rw [hp] at finish
      exact finish single _ _ single_pair single_cross single_inside single_72
    · rw [hp] at finish
      exact finish single _ _ single_pair single_cross single_inside single_73

end Child0

namespace Child1

-- Credit: @AvPrince26

/-!
A contradiction from the exterior degree profile. Write R = Bᶜ, t for
degree inside R, s for degree into B and d = t + s. The thirteen rows
have totals 54 for t and m + 27 for d. The neighborhood weight bound
is w = m - 26.

In addition to the total weight of the exterior neighborhoods, we use
their excess over the reference weights 6 on B and c on R. For each
row this excess is paid by the shortfalls of its neighbors. This yields
two inequalities, for c = 9 and c = 10. On each exterior edge the two
supports in B are disjoint, giving a further moment inequality.

The vertices with a profitable single move form a clique, so their
total profit is at most two. We also try removing one vertex b from
B before moving a subset of its neighbors. Finally sum integer
inequalities for the finitely many local degree types. Separate
certificates cover the cases with and without an isolated vertex in R.
-/

open SimpleGraph Finset
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H2_R1

namespace Outer27

lemma few_gains (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (R : Finset (Fin 25))
    (tf : G.CliqueFree 3)
    (move : ∀ I : Finset (Fin 25), I ⊆ R →
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ x ∈ I, (2 * (G.neighborFinset x ∩ R).card - G.degree x)) ≤ 1) :
    (∑ x ∈ R, (2 * (G.neighborFinset x ∩ R).card - G.degree x)) ≤ 2 := by
  let g : Fin 25 → ℕ := fun x => 2 * (G.neighborFinset x ∩ R).card - G.degree x
  change (∑ x ∈ R, g x) ≤ 2
  by_cases h : ∃ x ∈ R, g x ≠ 0
  · obtain ⟨x, hx, hg⟩ := h
    have one : g x ≤ 1 := by
      have h₁ : (∑ y ∈ ({x} : Finset (Fin 25)), g y) ≤ 1 :=
        move {x} (singleton_subset_iff.mpr hx) (by simp)
      rwa [sum_singleton] at h₁
    have rest : (∑ y ∈ R \ G.neighborFinset x, g y) = g x := by
      refine sum_eq_single_of_mem x (mem_sdiff.mpr ⟨hx, G.notMem_neighborFinset_self x⟩) ?_
      intro y hy hyx
      obtain ⟨hyR, hyN⟩ := mem_sdiff.mp hy
      have hxy : ¬ G.Adj x y := fun e => hyN ((G.mem_neighborFinset x y).mpr e)
      have hyx' : ¬ G.Adj y x := fun e => hxy e.symm
      have sub : ({y, x} : Finset (Fin 25)) ⊆ R :=
        insert_subset_iff.mpr ⟨hyR, singleton_subset_iff.mpr hx⟩
      have pair : (∑ z ∈ ({y, x} : Finset (Fin 25)), g z) ≤ 1 := by
        refine move {y, x} sub ?_
        intro a ha b hb
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        all_goals first | exact G.irrefl | assumption
      rw [sum_insert (show y ∉ ({x} : Finset (Fin 25)) by simpa using hyx),
        sum_singleton] at pair
      omega
    have near : (∑ y ∈ R ∩ G.neighborFinset x, g y) ≤ 1 := by
      refine move (R ∩ G.neighborFinset x) (fun _ hy => (mem_inter.mp hy).1) ?_
      intro a ha b hb
      exact independent_neighbors G tf x a (mem_inter.mp ha).2 b (mem_inter.mp hb).2
    have split : (∑ y ∈ R \ G.neighborFinset x, g y) +
        (∑ y ∈ R ∩ G.neighborFinset x, g y) = ∑ y ∈ R, g y := by
      rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
    rw [← split, rest]
    exact Nat.add_le_add one near
  · have zero : ∀ x ∈ R, g x = 0 := fun x hx => by
      by_contra hn
      exact h ⟨x, hx, hn⟩
    rw [sum_eq_zero zero]
    exact Nat.zero_le _

-- Delete b before making profitable moves inside its neighborhood.
lemma one_flip (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (tf : G.CliqueFree 3)
    (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (bad : ∀ S : Finset (Fin 25), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤
      G.edgeFinset.card)
    (eq : (∑ b ∈ B, G.degree b) + 27 = G.edgeFinset.card)
    (b : Fin 25) (hb : b ∈ B) :
    (∑ x ∈ G.neighborFinset b, (2 * (G.neighborFinset x ∩ Bᶜ).card + 2 - G.degree x)) ≤
      G.degree b + 1 := by
  let A := B.erase b
  let I := G.neighborFinset b
  have ab : A ⊆ B := erase_subset b B
  have ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y :=
    fun x hx y hy => bi x (ab hx) y (ab hy)
  have ii : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := independent_neighbors G tf b
  have ib : I ⊆ Bᶜ := all_outside G B bi b hb
  have sub : I ⊆ Aᶜ := fun x hx => mem_compl.mpr fun h => mem_compl.mp (ib hx) (ab h)
  have bound := moves G A ai bad I sub ii
  have refund : (∑ x ∈ G.neighborFinset b,
      (2 * (G.neighborFinset x ∩ Bᶜ).card + 2 - G.degree x)) =
      ∑ x ∈ I, (2 * (G.neighborFinset x ∩ Aᶜ).card - G.degree x) := by
    refine sum_congr rfl fun x hx => ?_
    have hxb : b ∈ G.neighborFinset x :=
      (G.mem_neighborFinset x b).mpr ((G.mem_neighborFinset b x).mp hx).symm
    have ins : G.neighborFinset x ∩ Aᶜ = insert b (G.neighborFinset x ∩ Bᶜ) := by
      ext y
      by_cases h : y = b
      · subst y
        exact iff_of_true (mem_inter.mpr ⟨hxb, mem_compl.mpr (notMem_erase b B)⟩)
          (mem_insert_self _ _)
      · simp [A, h]
    have out : b ∉ G.neighborFinset x ∩ Bᶜ :=
      fun h => mem_compl.mp (mem_inter.mp h).2 hb
    rw [ins, card_insert_of_notMem out]
    omega
  have paid : (∑ x ∈ A, G.degree x) + G.degree b = ∑ x ∈ B, G.degree x :=
    sum_erase_add B (fun x => G.degree x) hb
  rw [refund]
  omega

lemma reference (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (w c : ℕ) (bound : ∀ v, (∑ y ∈ G.neighborFinset v, G.degree y) ≤ w) :
    (∑ x ∈ Bᶜ, (6 * (G.neighborFinset x ∩ B).card +
      c * (G.neighborFinset x ∩ Bᶜ).card - w)) ≤
    (∑ x ∈ Bᶜ, (G.neighborFinset x ∩ Bᶜ).card * (c - G.degree x)) +
    (∑ x ∈ B, G.degree x * (6 - G.degree x)) := by
  have whole (b : Fin 25) (hb : b ∈ B) :
      (G.neighborFinset b ∩ Bᶜ).card = G.degree b := by
    rw [inter_eq_left.mpr (all_outside G B bi b hb), card_neighborFinset_eq_degree]
  have same : (∑ x ∈ B, G.degree x * (6 - G.degree x)) =
      (∑ x ∈ B, (G.neighborFinset x ∩ Bᶜ).card * (6 - G.degree x)) := by
    refine sum_congr rfl fun x hx => ?_
    rw [whole x hx]
  rw [same, ← weighted_flip G Bᶜ Bᶜ (fun x => c - G.degree x),
    ← weighted_flip G Bᶜ B (fun x => 6 - G.degree x), ← sum_add_distrib]
  refine sum_le_sum fun x _ => Nat.sub_le_iff_le_add.mpr ?_
  have split : (∑ y ∈ G.neighborFinset x ∩ Bᶜ, G.degree y) +
      (∑ y ∈ G.neighborFinset x ∩ B, G.degree y) ≤ w := by
    rw [← sum_union (disjoint_left.mpr fun y hy hz =>
      mem_compl.mp (mem_inter.mp hy).2 (mem_inter.mp hz).2)]
    exact le_trans (sum_le_sum_of_subset (union_subset inter_subset_left inter_subset_left)) (bound x)
  have pay (U : Finset (Fin 25)) (a : ℕ) :
      a * U.card ≤ (∑ y ∈ U, (a - G.degree y)) + ∑ y ∈ U, G.degree y := by
    rw [Nat.mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    omega
  have left := pay (G.neighborFinset x ∩ B) 6
  have right := pay (G.neighborFinset x ∩ Bᶜ) c
  omega

lemma supports (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (B : Finset (Fin 25))
    (tf : G.CliqueFree 3) (size : B.card = 12) :
    (∑ x ∈ Bᶜ, (G.neighborFinset x ∩ Bᶜ).card * ((G.neighborFinset x ∩ B).card - 8)^2) ≤
      ∑ x ∈ Bᶜ, (G.neighborFinset x ∩ Bᶜ).card * (4 - (G.neighborFinset x ∩ B).card)^2 := by
  rw [← weighted_flip G Bᶜ Bᶜ (fun x => ((G.neighborFinset x ∩ B).card - 8)^2)]
  refine sum_le_sum fun x _ => ?_
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hy => Nat.pow_le_pow_left ?_ 2
  have hxy := (G.mem_neighborFinset x y).mp (mem_inter.mp hy).1
  have sep : Disjoint (G.neighborFinset y ∩ B) (G.neighborFinset x ∩ B) := by
    refine disjoint_left.mpr fun z hyz hxz => ?_
    exact tf {x,y,z} (is3Clique_triple_iff.mpr ⟨hxy,
      (G.mem_neighborFinset x z).mp (mem_inter.mp hxz).1,
      (G.mem_neighborFinset y z).mp (mem_inter.mp hyz).1⟩)
  have h := card_le_card (show (G.neighborFinset y ∩ B) ∪ (G.neighborFinset x ∩ B) ⊆ B from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint sep, size] at h
  omega

/- The checks are over t = 0,...,6 and d = 0,...,12, not over graphs. -/
set_option maxHeartbeats 2400000 in
lemma obstruction (R B : Finset (Fin 25)) (t s d : Fin 25 → ℕ) (m : ℕ)
    (lo : 97 ≤ m) (hi : m ≤ 99) (nr : R.card = 13) (nb : B.card = 12)
    (total : (∑ x ∈ R, t x) = 54) (degR : (∑ x ∈ R, d x) = m + 27)
    (degB : (∑ x ∈ B, d x) + 27 = m)
    (bounded : ∀ x ∈ B, d x ≤ 8)
    (types : ∀ x ∈ R, t x ≤ d x ∧ d x ≤ 12 ∧ 2 * t x ≤ d x + 1 ∧ s x + t x = d x)
    (wt : (∑ x ∈ R, t x * d x) + (∑ x ∈ B, d x * d x) ≤ 13 * (m - 26))
    (prof : (∑ x ∈ R, (2 * t x - d x)) ≤ 2)
    (swap : (∑ x ∈ R, s x * (2 * t x + 2 - d x)) ≤ m - 15)
    (ref : ∀ c : ℕ, (∑ x ∈ R, (6 * s x + c * t x - (m - 26))) ≤
      (∑ x ∈ R, t x * (c - d x)) + ∑ x ∈ B, d x * (6 - d x))
    (supp : (∑ x ∈ R, t x * (s x - 8)^2) ≤ ∑ x ∈ R, t x * (4 - s x)^2) :
    False := by
  have bcost : 65 * (∑ x ∈ B, d x) + 2 * (∑ x ∈ B, d x * (6 - d x)) ≤
      5 * (∑ x ∈ B, d x * d x) + 2520 := by
    have small : ∀ j : Fin 9, 65 * j.val + 2 * (j.val * (6 - j.val)) ≤
        5 * (j.val * j.val) + 210 := by decide
    have h : (∑ x ∈ B, (65 * d x + 2 * (d x * (6 - d x)))) ≤
        ∑ x ∈ B, (5 * (d x * d x) + 210) :=
      sum_le_sum fun x hx => small ⟨d x, Nat.lt_succ_of_le (bounded x hx)⟩
    simpa only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, nb] using h
  have line (r w a b c k h i l u v z : ℕ) (hw : m - 26 = w) (step : ∀ x ∈ R, r ≤ t x)
      (check : ∀ T : Fin 7, ∀ D : Fin 13,
        let j := T.val
        let n := D.val
        let p := n - j
        r ≤ j → j ≤ n → 2 * j ≤ n + 1 →
        a * j + b * n + i * (if j = 0 then 1 else 0) +
          u * (j * (9 - n)) + v * (j * (10 - n)) + z * (j * (4 - p)^2) ≤
        c + k * (j * n) + h * (2 * j - n) + l * (p * (2 * j + 2 - n)) +
          u * (6 * p + 9 * j - w) + v * (6 * p + 10 * j - w) + z * (j * (p - 8)^2)) :
      a * 54 + b * (m + 27) + i * (∑ x ∈ R, if t x = 0 then 1 else 0) +
        u * (∑ x ∈ R, t x * (9 - d x)) + v * (∑ x ∈ R, t x * (10 - d x)) +
        z * (∑ x ∈ R, t x * (4 - s x)^2) ≤
      13 * c + k * (∑ x ∈ R, t x * d x) + h * (∑ x ∈ R, (2 * t x - d x)) +
        l * (∑ x ∈ R, s x * (2 * t x + 2 - d x)) +
        u * (∑ x ∈ R, (6 * s x + 9 * t x - (m - 26))) +
        v * (∑ x ∈ R, (6 * s x + 10 * t x - (m - 26))) +
        z * (∑ x ∈ R, t x * (s x - 8)^2) := by
    have hsum : (∑ x ∈ R, (a * t x + b * d x + i * (if t x = 0 then 1 else 0) +
          u * (t x * (9 - d x)) + v * (t x * (10 - d x)) + z * (t x * (4 - s x)^2))) ≤
        ∑ x ∈ R, (c + k * (t x * d x) + h * (2 * t x - d x) +
          l * (s x * (2 * t x + 2 - d x)) + u * (6 * s x + 9 * t x - w) +
          v * (6 * s x + 10 * t x - w) + z * (t x * (s x - 8)^2)) := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨lt,up,twice,eq⟩ := types x hx
      rw [show s x = d x - t x by omega]
      exact check ⟨t x, by omega⟩ ⟨d x, by omega⟩ (step x hx) lt twice
    rw [hw]
    simpa only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, nr, total, degR] using hsum
  have nine := ref 9
  have ten := ref 10
  have zero : ∀ x ∈ R, 0 ≤ t x := fun _ _ => Nat.zero_le _
  by_cases iso : ∃ x ∈ R, t x = 0
  · obtain ⟨x,hx,h0⟩ := iso
    have count : 1 ≤ ∑ y ∈ R, if t y = 0 then 1 else 0 := by
      have h := single_le_sum (f := fun y => if t y = 0 then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) hx
      simpa only [h0, if_true] using h
    rcases (show m = 97 ∨ m = 98 ∨ m = 99 by omega) with e | e | e
    · have h := line 0 71 108 12 344 5 25 200 5 0 2 0 (by omega) zero (by decide)
      omega
    · have h := line 0 72 108 12 344 5 25 200 5 0 2 0 (by omega) zero (by decide)
      omega
    · have h := line 0 73 88 19 336 5 22 108 3 0 2 0 (by omega) zero (by decide)
      omega
  · have nz : ∀ x ∈ R, 1 ≤ t x := by
      intro x hx
      have ne : t x ≠ 0 := fun h => iso ⟨x,hx,h⟩
      omega
    rcases (show m = 97 ∨ m = 98 ∨ m = 99 by omega) with e | e | e
    · have h := line 1 71 917 448 4872 80 171 0 0 19 13 36 (by omega) nz (by decide)
      omega
    · have h := line 1 72 917 448 4904 80 171 0 0 19 13 36 (by omega) nz (by decide)
      omega
    · have h := line 1 73 917 448 4936 80 171 0 0 19 13 36 (by omega) nz (by decide)
      omega

end Outer27

open Outer27

theorem result : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro G _ B tf _sat lo hi _sparse nb bi independent eq small _large move
  by_contra fail
  let m := G.edgeFinset.card
  let t (x : Fin 25) := (G.neighborFinset x ∩ Bᶜ).card
  let s (x : Fin 25) := (G.neighborFinset x ∩ B).card
  change _ + 27 = m at eq
  have bad (S : Finset (Fin 25)) : (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ m :=
    Nat.le_of_not_gt fun h => fail ⟨S, by change m ≤ _; omega⟩
  have wt (v : Fin 25) : (∑ x ∈ G.neighborFinset v, G.degree x) ≤ m - 26 :=
    Nat.le_sub_of_add_le (independent _ (independent_neighbors G tf v)).2
  have order : Bᶜ.card = 13 := by rw [card_compl, Fintype.card_fin, nb]
  have split (x : Fin 25) : s x + t x = G.degree x := by
    have e : G.neighborFinset x ∩ Bᶜ = G.neighborFinset x \ B := by ext; simp
    unfold s t
    rw [add_comm, e, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
  have types (x : Fin 25) (hx : x ∈ Bᶜ) :
      t x ≤ G.degree x ∧ G.degree x ≤ 12 ∧ 2 * t x ≤ G.degree x + 1 ∧
        s x + t x = G.degree x := by
    have up := (independent _ (independent_neighbors G tf x)).1
    rw [card_neighborFinset_eq_degree] at up
    have one := move {x} (singleton_subset_iff.mpr hx) (by simp)
    rw [sum_singleton] at one
    change 2 * t x - G.degree x ≤ 1 at one
    have := split x
    exact ⟨by omega,up,by omega,this⟩
  have cross : (∑ x ∈ Bᶜ, s x) = ∑ b ∈ B, G.degree b := by
    unfold s
    rw [sum_flip G Bᶜ B]
    refine sum_congr rfl fun b hb => ?_
    rw [inter_eq_left.mpr (all_outside G B bi b hb), card_neighborFinset_eq_degree]
  have ds : (∑ x ∈ Bᶜ, G.degree x) = m + 27 := by
    have whole := sum_add_sum_compl B (fun v => G.degree v)
    rw [sum_degrees_eq_twice_card_edges] at whole
    change _ = 2 * m at whole
    omega
  have ts : (∑ x ∈ Bᶜ, t x) = 54 := by
    have h : (∑ x ∈ Bᶜ, s x) + (∑ x ∈ Bᶜ, t x) = ∑ x ∈ Bᶜ, G.degree x := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => split x
    omega
  have cost : (∑ x ∈ Bᶜ, t x * G.degree x) + (∑ b ∈ B, G.degree b * G.degree b) ≤
      13 * (m - 26) := by
    have h : (∑ x ∈ Bᶜ, ∑ y ∈ G.neighborFinset x ∩ univ, G.degree y) ≤
        ∑ _x ∈ Bᶜ, (m - 26) := by
      simp only [inter_univ]
      exact sum_le_sum fun x _ => wt x
    rw [weighted_flip, ← sum_add_sum_compl B, sum_const, smul_eq_mul, order] at h
    have left : (∑ b ∈ B, (G.neighborFinset b ∩ Bᶜ).card * G.degree b) =
        ∑ b ∈ B, G.degree b * G.degree b := by
      refine sum_congr rfl fun b hb => ?_
      rw [inter_eq_left.mpr (all_outside G B bi b hb), card_neighborFinset_eq_degree]
    rw [left, add_comm] at h
    exact h
  have swap : (∑ x ∈ Bᶜ, s x * (2 * t x + 2 - G.degree x)) ≤ m - 15 := by
    have h : (∑ b ∈ B, ∑ x ∈ G.neighborFinset b ∩ Bᶜ, (2 * t x + 2 - G.degree x)) ≤
        ∑ b ∈ B, (G.degree b + 1) := by
      refine sum_le_sum fun b hb => ?_
      rw [inter_eq_left.mpr (all_outside G B bi b hb)]
      exact one_flip G B tf bi bad eq b hb
    rw [weighted_flip, sum_add_distrib, sum_const, smul_eq_mul, nb] at h
    unfold s
    omega
  exact obstruction Bᶜ B t s (fun x => G.degree x) m lo hi order nb ts ds eq small types cost
    (few_gains G Bᶜ tf move) swap (fun c => reference G B bi _ c wt) (supports G B tf nb)

end Child1

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1.H2 :=
  OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H2_R1.main Child0.result Child1.result
