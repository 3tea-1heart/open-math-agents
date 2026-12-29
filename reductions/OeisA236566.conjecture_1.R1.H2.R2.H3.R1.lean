import OMAReductions.R_OeisA236566_conjecture_1_R1_H2_R2

-- Reduction OeisA236566.conjecture_1.R1.H2.R2.H3.R1 of step OeisA236566.conjecture_1.R1.H2.R2.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_OeisA236566_conjecture_1_R1_H2_R2_H3_R1

/-
The ordinary shifted-prime share of 47/80 may lose 1/240 on restricting
to prime indices, leaving 7/12. Delete full residue classes in increasing
prime order through the cube root of the upper endpoint. A further loss
of 1/75 leaves 57/100 on the fixed sift.

For the varying threshold, cover the extra survivors using the least prime
of the complement. A second cover bounds the loose sift by the fixed sift
plus full progressions. Together they give 55 times the actual count at
most 57 times the fixed count. All prime shifts counted on the fixed sift
survive the varying test. The parent pair count converts this into the
bound on the complementary count.

These four distribution estimates are hypotheses, including a lower
bound on the share of twins among ordinary rough shifts.
-/

open Finset
open scoped Classical

/-- Ordinary prime pairs. The index enters only through the endpoints. -/
def H1 : Prop := ∀ n : ℕ, 200000000 < n →
  let P (j : ℕ) := Nat.nth Nat.Prime (j+1)
  let A := (Icc (P ((n+1)/2)) (P (3*n/2))).filter Nat.Prime
  47*#(A.filter fun q => q+2 < (q+2).minFac^3) ≤
    80*#(A.filter fun q => (q+2).Prime)

/-- Bound the loss in the share of prime shifts when restricting to prime indices. -/
def H2 : Prop := ∀ n : ℕ, 200000000 < n →
  let R (i : ℕ) := Nat.nth Nat.Prime (i+1)+2
  let J := Icc ((n+1)/2) (3*n/2)
  let A := J.filter fun i => R i < (R i).minFac^3
  let T := J.filter fun i => (R i).Prime
  let X := A.filter Nat.Prime
  let Y := T.filter Nat.Prime
  240*T.card*X.card ≤ 240*Y.card*A.card + A.card*X.card

/-- At prime d = j+1, test the full residue class 2n modulo d against the
    current mean. Natural subtraction counts only excess hits. The normalization
    is the product of the row sizes before and after removing this class. -/
def H3 : Prop := ∀ n : ℕ, 200000000 < n →
  let I := (Icc ((n+1)/2) (3*n/2)).filter Nat.Prime
  let R (p : ℕ) := Nat.nth Nat.Prime (p+1)+2
  let W := I.filter fun p => R p < (R p).minFac^3
  let G := I.filter fun p => (R p).Prime
  let A (j : ℕ) := W.filter fun p => j < (2*n-p).minFac
  let D (j : ℕ) := (A j).filter fun p => p ≡ 2*n [MOD j+1]
  let f (j : ℕ) : ℚ :=
    let x := (A j).card
    let g := (A j ∩ G).card
    let y := (D j).card
    let h := (D j ∩ G).card
    (↑(x*h-y*g) : ℚ) / (↑x * ↑(x-y))
  let k := Nat.nthRoot 3 (3*n/2)
  75*(∑ j ∈ (range k).filter (fun j => (j+1).Prime), f j) ≤ 1

/-- Upper bound the incidences at the boundary primes in the loose sieve.
    The first term charges only the terminal part of each progression.
    Both sums may count a candidate more than once. -/
def H4 : Prop := ∀ n : ℕ, 200000000 < n →
  let L := (n+1)/2
  let U := 3*n/2
  let R (p : ℕ) := Nat.nth Nat.Prime (p+1)+2
  let I := (Icc L U).filter Nat.Prime
  let W := I.filter fun p => R p < (R p).minFac^3
  let V := W.filter fun p => L < (2*n-p).minFac^3
  let T := (Icc 1 (Nat.nthRoot 3 U)).filter fun d => d.Prime ∧ L < d^3
  let C (d : ℕ) := V.filter fun p => p ≡ 2*n [MOD d]
  55*(∑ d ∈ T, #((C d).filter fun p => 2*n < p+d^3)) +
    2*(∑ d ∈ T, (C d).card) ≤ 2*V.card

/-- Enumerate an ordinary prime interval by consecutive indices. -/
lemma window_count (a b : ℕ) (H : ℕ → Prop) [DecidablePred H] :
    let P (i : ℕ) := Nat.nth Nat.Prime (i+1);
    #((Icc a b).filter fun i => H (P i+2)) =
      #(((Icc (P a) (P b)).filter Nat.Prime).filter fun q => H (q+2)) := by
  intro P
  have strict : StrictMono P :=
    fun _ _ h => Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_lt_succ h)
  rw [← card_image_of_injective _ strict.injective]
  congr 1
  ext q
  simp only [mem_image,mem_filter,mem_Icc]
  constructor
  · rintro ⟨i,⟨⟨lo,hi⟩,ht⟩,rfl⟩
    exact ⟨⟨⟨strict.monotone lo,strict.monotone hi⟩,Nat.prime_nth_prime _⟩,ht⟩
  rintro ⟨⟨⟨lo,hi⟩,pq⟩,hq⟩
  let k := Nat.count Nat.Prime q
  have eq : Nat.nth Nat.Prime k = q := Nat.nth_count pq
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have le : a+1 ≤ k := mono.le_iff_le.mp (eq.symm ▸ lo)
  have ge : k ≤ b+1 := mono.le_iff_le.mp (eq.symm ▸ hi)
  have iq : P (k-1) = q := by
    unfold P
    rwa [show k-1+1 = k by omega]
  refine ⟨k-1,⟨⟨by omega,by omega⟩,?_⟩,iq⟩
  rwa [iq]

/-- Bring the full interval estimate back to prime indices. -/
lemma prime_indices (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 200000000 < n) :
    let I := (Icc ((n+1)/2) (3*n/2)).filter Nat.Prime
    let R (p : ℕ) := Nat.nth Nat.Prime (p+1)+2
    let W := I.filter fun p => R p < (R p).minFac^3
    let G := I.filter fun p => (R p).Prime
    7*W.card ≤ 12*G.card := by
  intro I R W G
  let J := Icc ((n+1)/2) (3*n/2)
  let A := J.filter fun i => R i < (R i).minFac^3
  let T := J.filter fun i => (R i).Prime
  have prime : 47*A.card ≤ 80*T.card := by
    unfold A T J R
    rw [window_count _ _ (fun x => x < x.minFac^3),window_count _ _ Nat.Prime]
    exact h₁ n hn
  have w : A.filter Nat.Prime = W := by
    ext p
    simp only [W,I,A,J,mem_filter]
    tauto
  have g : T.filter Nat.Prime = G := by
    ext p
    simp only [G,I,T,J,mem_filter]
    tauto
  have step : 240*T.card*(A.filter Nat.Prime).card ≤
      240*(T.filter Nat.Prime).card*A.card + A.card*(A.filter Nat.Prime).card := h₂ n hn
  rw [w,g] at step
  by_cases z : A.card = 0
  · have sub := card_le_card (filter_subset Nat.Prime A)
    rw [w] at sub
    omega
  apply le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero z)
  nlinarith [Nat.mul_le_mul_right W.card prime]

/-- Only excess hits in the deleted batch can decrease the share. -/
lemma deletion (X Y G : Finset ℕ) (sub : Y ⊆ X) (ne : Y.Nonempty) :
    let D := X \ Y
    let x := X.card
    let g := (X ∩ G).card
    let y := D.card
    let h := (D ∩ G).card
    (g:ℚ)/x - ((Y ∩ G).card:ℚ)/Y.card ≤ (↑(x*h-y*g) : ℚ) / (↑x * ↑(x-y)) := by
  intro D x g y h
  have split : D ∩ G = (X ∩ G) \ (Y ∩ G) := by
    ext p
    simp [D]
    tauto
  have incl : Y ∩ G ⊆ X ∩ G := inter_subset_inter_right sub
  have hx : Y.card + y = x := by
    unfold x y D
    rw [card_sdiff_of_subset sub,Nat.add_sub_of_le (card_le_card sub)]
  have hg : (Y ∩ G).card + h = g := by
    unfold g h
    rw [split,card_sdiff_of_subset incl,Nat.add_sub_of_le (card_le_card incl)]
  have sx : x - y = Y.card := by omega
  have err : (x:ℚ)*h ≤ (↑(x*h-y*g):ℚ) + (y:ℚ)*g := by
    exact_mod_cast (show x*h ≤ x*h-y*g + y*g by omega)
  have xx : (Y.card:ℚ) + y = x := by exact_mod_cast hx
  have gg : ((Y ∩ G).card:ℚ) + h = g := by exact_mod_cast hg
  have py : (0:ℚ) < Y.card := by exact_mod_cast card_pos.mpr ne
  have px : (0:ℚ) < x := by exact_mod_cast (show 0 < x from (card_pos.mpr ne).trans_le (card_le_card sub))
  rw [sx]
  field_simp
  nlinarith [congrArg (fun t : ℚ => t * g) xx,congrArg (fun t : ℚ => t * x) gg]

/-- The first prime eliminating p is the least prime of its complement. -/
lemma first_class (W : Finset ℕ) (n j : ℕ) (far : ∀ p ∈ W, 1 < 2*n-p) :
    let A (i : ℕ) := W.filter fun p => i < (2*n-p).minFac
    A j \ A (j+1) =
      if (j+1).Prime then (A j).filter fun p => p ≡ 2*n [MOD j+1] else ∅ := by
  intro A
  ext p
  rw [mem_sdiff]
  constructor
  · rintro ⟨hp,no⟩
    obtain ⟨m,lt⟩ := mem_filter.mp hp
    have eq : j+1 = (2*n-p).minFac := by
      have h : ¬j+1 < (2*n-p).minFac := fun t => no (mem_filter.mpr ⟨m,t⟩)
      omega
    have b := far p m
    have pr : (j+1).Prime := eq.symm ▸ Nat.minFac_prime (show 2*n-p ≠ 1 by omega)
    rw [if_pos pr,mem_filter]
    exact ⟨hp,(Nat.modEq_iff_dvd' (by omega)).mpr (eq.symm ▸ Nat.minFac_dvd _)⟩
  split
  · rename_i pr
    intro h
    obtain ⟨hp,r⟩ := mem_filter.mp h
    have b := far p (mem_filter.mp hp).1
    have u := Nat.minFac_le_of_dvd pr.two_le ((Nat.modEq_iff_dvd' (by omega)).mp r)
    exact ⟨hp,fun f => not_lt.mpr u (mem_filter.mp f).2⟩
  simp

/-- Sum the losses. The empty last row needs no division. -/
lemma sieve_transfer (W G : Finset ℕ) (n k : ℕ) (far : ∀ p ∈ W, 1 < 2*n-p)
    (start : 7*W.card ≤ 12*G.card) (sub : G ⊆ W) :
  let A (j : ℕ) := W.filter fun p => j < (2*n-p).minFac
  let D (j : ℕ) := (A j).filter fun p => p ≡ 2*n [MOD j+1]
  let f (j : ℕ) : ℚ :=
    let x := (A j).card
    let g := (A j ∩ G).card
    let y := (D j).card
    let h := (D j ∩ G).card
    (↑(x*h-y*g) : ℚ) / (↑x * ↑(x-y))
  75*(∑ j ∈ (range k).filter (fun j => (j+1).Prime), f j) ≤ 1 →
    57*(A k).card ≤ 100*(A k ∩ G).card := by
  intro A D f budget
  by_cases ne : (A k).Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp ne]
  have nest : Antitone A := by
    intro i j h p hp
    obtain ⟨m,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨m,h.trans_lt b⟩
  let r (j : ℕ) := ((A j ∩ G).card:ℚ)/(A j).card
  have bound : r 0 - r k ≤ ∑ j ∈ (range k).filter (fun j => (j+1).Prime), f j := by
    rw [sum_filter,← neg_sub,← sum_range_sub r,← sum_neg_distrib]
    apply sum_le_sum
    intro j hj
    have y := ne.mono (nest (mem_range.mp hj))
    have h := deletion (A j) (A (j+1)) G (nest (Nat.le_succ j)) y
    dsimp only at h
    have e : A j \ A (j+1) = if (j+1).Prime then D j else ∅ := first_class W n j far
    rw [e] at h
    rw [neg_sub]
    by_cases pr : (j+1).Prime
    · rw [if_pos pr] at h ⊢
      exact h
    rw [if_neg pr] at h ⊢
    simpa [r] using h
  have zero : A 0 = W := by
    ext p
    simp [A,Nat.minFac_pos]
  have pos : (0:ℚ) < (A k).card := by exact_mod_cast card_pos.mpr ne
  have pw : 0 < W.card := card_pos.mpr (ne.mono (filter_subset _ _))
  have init : (7:ℚ)/12 ≤ r 0 := by
    unfold r
    rw [zero,inter_eq_right.mpr sub,div_le_div_iff₀ (by norm_num) (by exact_mod_cast pw),
      mul_comm (G.card:ℚ)]
    exact_mod_cast start
  have last : (57:ℚ)/100 ≤ r k := by linarith
  unfold r at last
  rw [div_le_div_iff₀ (by norm_num) pos,mul_comm ((A k ∩ G).card:ℚ)] at last
  exact_mod_cast last

/-- Charge every exceptional element at least once. -/
lemma cover_count (A B T : Finset ℕ) (C : ℕ → Finset ℕ)
    (h : ∀ p ∈ A, p ∉ B → ∃ d ∈ T, p ∈ C d) :
    A.card ≤ B.card + ∑ d ∈ T, (C d).card := by
  have sub : A ⊆ B ∪ T.biUnion C := by
    intro p hp
    by_cases u : p ∈ B
    · exact mem_union_left _ u
    exact mem_union_right _ (mem_biUnion.mpr (h p hp u))
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

/-- Charge the two exceptional sets using the same least prime. -/
lemma endpoint_strip (W : Finset ℕ) (L U n : ℕ)
    (far : ∀ p ∈ W, 1 < 2*n-p) (lo : ∀ p ∈ W, L ≤ 2*n-p) :
  let V := W.filter fun p => L < (2*n-p).minFac^3
  let T := (Icc 1 (Nat.nthRoot 3 U)).filter fun d => d.Prime ∧ L < d^3
  let C (d : ℕ) := V.filter fun p => p ≡ 2*n [MOD d]
  55*(∑ d ∈ T, #((C d).filter fun p => 2*n < p+d^3)) +
    2*(∑ d ∈ T, (C d).card) ≤ 2*V.card →
    let Y := W.filter fun p => 2*n-p < (2*n-p).minFac^3
    let Z := W.filter fun p => Nat.nthRoot 3 U < (2*n-p).minFac
    55*Y.card ≤ 57*Z.card := by
  intro V T C budget Y Z
  have hit (p : ℕ) (m : p ∈ V) (bad : p ∉ Z) :
      (2*n-p).minFac ∈ T ∧ p ∈ C (2*n-p).minFac := by
    obtain ⟨w,f⟩ := mem_filter.mp m
    have b := far p w
    have pr := Nat.minFac_prime (show 2*n-p ≠ 1 by omega)
    have le : (2*n-p).minFac ≤ Nat.nthRoot 3 U :=
      le_of_not_gt fun h => bad (mem_filter.mpr ⟨w,h⟩)
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,le⟩,pr,f⟩,
      mem_filter.mpr ⟨m,(Nat.modEq_iff_dvd' (by omega)).mpr (Nat.minFac_dvd _)⟩⟩
  have u := cover_count V Z T C (fun p hp bad => ⟨_,hit p hp bad⟩)
  have v : Y.card ≤ Z.card + ∑ d ∈ T, #((C d).filter fun p => 2*n < p+d^3) := by
    apply cover_count Y Z T (fun d => (C d).filter fun p => 2*n < p+d^3)
    intro p hp bad
    obtain ⟨w,t⟩ := mem_filter.mp hp
    obtain ⟨ht,hc⟩ := hit p (mem_filter.mpr ⟨w,(lo p w).trans_lt t⟩) bad
    exact ⟨_,ht,mem_filter.mpr ⟨hc,by omega⟩⟩
  omega

-- The parent reduction by winsid96 supplies pair_count and prime_passes.
lemma count_bad (I : Finset ℕ) (Q R : ℕ → ℕ) (rpos : ∀ p, 1 < R p) :
    let S := I.filter fun p => Q p < (Q p).minFac^3 ∧ R p < (R p).minFac^3
    let B (x : ℕ) := #((range (x+1)).filter fun u => u.Prime ∧
      ∃ v : ℕ, v.Prime ∧ u ≤ v ∧ v < u^2 ∧ u*v = x)
    (S.filter fun p => (R p).Prime).card +
      (∑ p ∈ I, if Q p < (Q p).minFac^3 then B (R p) else 0) = S.card := by
  intro S B
  rw [← card_filter_add_card_filter_not (s := S) (fun p => (R p).Prime)]
  apply congrArg (fun t => (S.filter fun p => (R p).Prime).card + t)
  unfold S B
  rw [filter_filter,card_filter]
  apply sum_congr rfl
  intro p _
  rw [OMA.R_OeisA236566_conjecture_1_R1_H2_R2.pair_count _ (rpos p)]
  split <;> rename_i h <;> simp [h]

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA236566_conjecture_1_R1_H2_R2.H3 := by
  intro h₁ h₂ h₃ h₄ n hn I Q R S B
  let L := (n+1)/2
  let U := 3*n/2
  let k := Nat.nthRoot 3 U
  let W := I.filter fun p => R p < (R p).minFac^3
  let G := I.filter fun p => (R p).Prime
  let Z := W.filter fun p => k < (2*n-p).minFac
  have bounds (p : ℕ) (h : p ∈ W) : L ≤ 2*n-p ∧ 2*n-p ≤ U := by
    have b := mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1
    unfold L U
    omega
  have far (p : ℕ) (h : p ∈ W) : 1 < 2*n-p := by
    have b := (bounds p h).1
    unfold L at b
    omega
  have sub : G ⊆ W := by
    intro p hp
    obtain ⟨m,t⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨m,OMA.R_OeisA236566_conjecture_1_R1_H2_R2.prime_passes t⟩
  have z : 57*Z.card ≤ 100*(Z ∩ G).card :=
    sieve_transfer W G n k far (prime_indices h₁ h₂ n hn) sub (h₃ n hn)
  have s : 55*S.card ≤ 57*Z.card := by
    have eq : S = W.filter fun p => 2*n-p < (2*n-p).minFac^3 := by
      ext p
      simp only [mem_filter,S,W,Q]
      tauto
    rw [eq]
    exact endpoint_strip W L U n far (fun p hp => (bounds p hp).1) (h₄ n hn)
  have good : Z ∩ G ⊆ S.filter fun p => (R p).Prime := by
    intro p hp
    obtain ⟨a,b⟩ := mem_inter.mp hp
    obtain ⟨m,t⟩ := mem_filter.mp a
    have gt : U < (2*n-p).minFac^3 := (Nat.nthRoot_lt_iff (by decide : 3 ≠ 0)).mp t
    have pass := (bounds p m).2.trans_lt gt
    obtain ⟨i,r⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨i,pass,r⟩,(mem_filter.mp b).2⟩
  have le := card_le_card good
  have c : (S.filter fun p => (R p).Prime).card +
      (∑ p ∈ I, if Q p < (Q p).minFac^3 then B (R p) else 0) = S.card :=
    count_bad I Q R (fun p => by unfold R; omega)
  omega

end OMA.R_OeisA236566_conjecture_1_R1_H2_R2_H3_R1
