import OMAReductions.R_LatinSquare_oddOrderLatinSquareTransversal_R3

-- Reduction LatinSquare.oddOrderLatinSquareTransversal.R3.H1.R1 of step LatinSquare.oddOrderLatinSquareTransversal.R3.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R3_H1_R1

/-!
A diagonal already meets each row and column once. Its defects are the
symbols seen an even number of times, including missing symbols.
The number of defects is even. It suffices to get below four and,
in the extremal two-defect case, to locate a single rectangle.
The diagonal in the rectangle problem may differ from the first one.

The opposite corners carry the two defects and the remaining corners
carry the same symbol. Toggling all four cells corrects the parity.
An intersection of even one cell with the diagonal saves two cells.
-/

open Finset
open scoped symmDiff

/-- Find a permutation diagonal on which all but at most three
symbols have odd multiplicity. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → ∀ L : LatinSquare n, ∃ σ : Equiv.Perm (Fin n),
    (univ.filter fun x : Fin n =>
      Even (univ.filter fun r => L.mat r (σ r) = x).card).card ≤ 3

/-- When the minimum number of defects is two, find a minimizing
diagonal meeting a rectangle with the indicated four labels. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → ∀ L : LatinSquare n,
    let D := fun σ : Equiv.Perm (Fin n) =>
      univ.filter fun x : Fin n => Even (univ.filter fun r => L.mat r (σ r) = x).card
    (∀ σ, 2 ≤ (D σ).card) → (∃ σ, (D σ).card = 2) →
    ∃ (τ : Equiv.Perm (Fin n)) (r s c d : Fin n),
      r ≠ s ∧ c ≠ d ∧ L.mat r c ≠ L.mat s d ∧
      D τ = {L.mat r c, L.mat s d} ∧ L.mat r d = L.mat s c ∧
      (τ r = c ∨ τ r = d ∨ τ s = c ∨ τ s = d)

variable {n : ℕ}

lemma parity_count (f : Fin n → Fin n) :
    Even (univ.filter fun x => Even (univ.filter fun i => f i = x).card).card := by
  let m := fun x => (univ.filter fun i => f i = x).card
  have total : ∑ x, m x = n := by
    simpa [m] using (sum_card_fiberwise_eq_card_filter univ univ f)
  have eq (x : Fin n) : m x + (if Even (m x) then 1 else 0) = 2 * (m x / 2) + 1 := by
    simp only [Nat.even_iff]
    split <;> omega
  have E := sum_congr (s₁ := univ) rfl (fun x _ => eq x)
  rw [sum_add_distrib, total, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, ← card_filter] at E
  change Even (univ.filter fun x => Even (m x)).card
  rw [Nat.even_iff]
  omega

lemma graph_fiber (τ : Equiv.Perm (Fin n)) (f : Fin n × Fin n → Fin n) (x : Fin n) :
    ((univ.image fun i => (i,τ i)).filter fun p => f p = x).card =
      (univ.filter fun i => f (i,τ i) = x).card := by
  rw [filter_image]
  exact card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

lemma perm_fiber (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    (univ.filter fun i => τ i = x).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨τ.symm x, ?_⟩
  ext i
  simp [Equiv.eq_symm_apply]

lemma rectangle_fiber (r s c d : Fin n) (hr : r ≠ s) (hc : c ≠ d)
    (f : Fin n × Fin n → Fin n) (x : Fin n) :
    (({(r,c),(r,d),(s,c),(s,d)} : Finset _).filter fun p => f p = x).card =
      (if f (r,c) = x then 1 else 0) + (if f (r,d) = x then 1 else 0) +
      (if f (s,c) = x then 1 else 0) + (if f (s,d) = x then 1 else 0) := by
  rw [card_filter]
  simp [hr,hc,add_assoc,-sum_boole]

lemma odd_after_toggle (S C : Finset (Fin n × Fin n))
    (f : Fin n × Fin n → Fin n) (x : Fin n)
    (h : Even (S.filter fun p => f p = x).card ↔
           Odd (C.filter fun p => f p = x).card) :
    Odd ((S ∆ C).filter fun p => f p = x).card := by
  have eq := OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R3.toggle_filter S C (fun p => f p = x)
  rw [Nat.even_iff, Nat.odd_iff] at h
  rw [Nat.odd_iff]
  omega

lemma graph_size (τ : Equiv.Perm (Fin n)) :
    (univ.image fun i => (i,τ i)).card = n := by
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ,Fintype.card_fin]

theorem main : H1 → H2 → OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R3.H1 := by
  intro weak repair n hn L π
  let D := fun σ : Equiv.Perm (Fin n) =>
    univ.filter fun x : Fin n => Even (univ.filter fun r => L.mat r (σ r) = x).card
  have parity (σ : Equiv.Perm (Fin n)) : (D σ).card % 2 = 0 :=
    Nat.even_iff.mp (parity_count (fun i => L.mat i (σ i)))
  by_cases lower : ∀ σ, 2 ≤ (D σ).card
  · obtain ⟨σ,hσ⟩ := weak n hn L
    change (D σ).card ≤ 3 at hσ
    have pair : (D σ).card = 2 := by
      have := parity σ
      have := lower σ
      omega
    obtain ⟨τ,r,s,c,d,hr,hc,hab,hD,hcross,hit⟩ :=
      repair n hn L lower ⟨σ,pair⟩
    change D τ = _ at hD
    let S := univ.image fun i => (i,τ i)
    let C : Finset (Fin n × Fin n) := {(r,c),(r,d),(s,c),(s,d)}
    have size : C.card = 4 := by simp [C,hr,hc]
    have meets : 0 < (C ∩ S).card := by
      apply card_pos.mpr
      have mem (i : Fin n) : (i,τ i) ∈ S := mem_image.mpr ⟨i,mem_univ _,rfl⟩
      rcases hit with h|h|h|h
      · exact ⟨(r,τ r),mem_inter.mpr ⟨by simp [C,h],mem r⟩⟩
      · exact ⟨(r,τ r),mem_inter.mpr ⟨by simp [C,h],mem r⟩⟩
      · exact ⟨(s,τ s),mem_inter.mpr ⟨by simp [C,h],mem s⟩⟩
      · exact ⟨(s,τ s),mem_inter.mpr ⟨by simp [C,h],mem s⟩⟩
    refine ⟨S ∆ C, ?_, ?_⟩
    · have eq := OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R3.toggle_card S C
      have card : S.card = n := graph_size τ
      omega
    · intro i x
      apply odd_after_toggle
      unfold S C
      rw [graph_fiber,rectangle_fiber _ _ _ _ hr hc]
      fin_cases i
      · change Even (univ.filter fun j : Fin n => j = x).card ↔
          Odd (((if r = x then 1 else 0) + (if r = x then 1 else 0) +
            (if s = x then 1 else 0) + (if s = x then 1 else 0)) : ℕ)
        simp only [Nat.even_iff,Nat.odd_iff,filter_eq',mem_univ,if_true,card_singleton]
        split_ifs <;> decide
      · change Even (univ.filter fun j => τ j = x).card ↔
          Odd (((if c = x then 1 else 0) + (if d = x then 1 else 0) +
            (if c = x then 1 else 0) + (if d = x then 1 else 0)) : ℕ)
        rw [perm_fiber]
        split_ifs <;> decide
      · change Even (univ.filter fun j => L.mat j (τ j) = x).card ↔
          Odd (((if L.mat r c = x then 1 else 0) + (if L.mat r d = x then 1 else 0) +
            (if L.mat s c = x then 1 else 0) + (if L.mat s d = x then 1 else 0)) : ℕ)
        have defect : Even (univ.filter fun j => L.mat j (τ j) = x).card ↔
            L.mat r c = x ∨ L.mat s d = x := by
          have hmem : x ∈ D τ ↔ L.mat r c = x ∨ L.mat s d = x := by
            rw [hD]
            simp [eq_comm]
          simpa [D] using hmem
        rw [defect,hcross,Nat.odd_iff]
        split_ifs <;> grind
  · push Not at lower
    obtain ⟨τ,hτ⟩ := lower
    have empty : D τ = ∅ := card_eq_zero.mp (by have := parity τ; omega)
    refine ⟨univ.image fun i => (i,τ i), (graph_size τ).le.trans (by omega), ?_⟩
    intro i x
    rw [graph_fiber]
    fin_cases i
    · change Odd (univ.filter fun j : Fin n => j = x).card
      rw [filter_eq', if_pos (mem_univ x), card_singleton]
      decide
    · change Odd (univ.filter fun j => τ j = x).card
      rw [perm_fiber]
      decide
    · change Odd (univ.filter fun j => L.mat j (τ j) = x).card
      have h : x ∉ D τ := by simp [empty]
      exact Nat.not_even_iff_odd.mp (fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩))

end OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R3_H1_R1
