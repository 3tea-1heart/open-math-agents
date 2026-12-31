import OMAReductions.R_OeisA237348_conjecture_2_R1

-- Reduction OeisA237348.conjecture_2.R1.H1.R2 of step OeisA237348.conjecture_2.R1.H1
-- Credit: @dchaplinsky

namespace OMA.R_OeisA237348_conjecture_2_R1_H1_R2

/- Count pairs at cutoff 129+i. For each fixed parity charge the squared
positive deficit with respect to a half, doubled before squaring, to each
new pair. The initial deficit enters cubed. It suffices to control the two
weighted second moments at dyadic scales of the cubed pair count. This
allows concentration in one marginal when the other is well balanced and
never assumes that either prime stream has infinitely many hits. -/

open Finset
open scoped ENNReal

def H1 : Prop :=
  ∀ (d : Fin 10) (k : ℕ),
  let p := fun i : ℕ => Nat.nth Nat.Prime (i-1)
  let A (i : ℕ) := (Ico 1 (i+129)).filter fun j => (p j+2*(d.val+1)).Prime
  let B (i : ℕ) := (Ico 1 (i+129)).filter fun j => (p (p j)+2*(d.val+1)).Prime
  let P (i : ℕ) := A i ×ˢ B i
  let C (i : ℕ) := (P i).card
  let D (i : ℕ) := C i - 2 * ((P i).filter fun z => (z.1+z.2) % 2 = 0).card
  let cost := fun i => if i = 0 then D 0 ^ 3 else 3 * D i ^ 2 * (C i - C (i-1))
  250 * (∑' i : ℕ, if C i ^ 3 ≤ 2 ^ k then (cost i : ℝ≥0∞) else 0) ≤ (2 : ℝ≥0∞) ^ k

def H2 : Prop :=
  ∀ (d : Fin 10) (k : ℕ),
  let p := fun i : ℕ => Nat.nth Nat.Prime (i-1)
  let A (i : ℕ) := (Ico 1 (i+129)).filter fun j => (p j+2*(d.val+1)).Prime
  let B (i : ℕ) := (Ico 1 (i+129)).filter fun j => (p (p j)+2*(d.val+1)).Prime
  let P (i : ℕ) := A i ×ˢ B i
  let C (i : ℕ) := (P i).card
  let D (i : ℕ) := C i - 2 * ((P i).filter fun z => (z.1+z.2) % 2 = 1).card
  let cost := fun i => if i = 0 then D 0 ^ 3 else 3 * D i ^ 2 * (C i - C (i-1))
  250 * (∑' i : ℕ, if C i ^ 3 ≤ 2 ^ k then (cost i : ℝ≥0∞) else 0) ≤ (2 : ℝ≥0∞) ^ k

theorem cube193 {x y w : ℕ} (h : x ≤ y+w) :
    x^3 ≤ y^3 + 3*x^2*w := by
  by_cases he : x ≤ y
  · exact le_trans (Nat.pow_le_pow_left he 3) (Nat.le_add_right _ _)
  have hxy : y ≤ x := by omega
  have hm := Nat.mul_le_mul_left (3*x^2) h
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hxy
  nlinarith only [hm, Nat.zero_le (z^2*y), Nat.zero_le (z^3)]

theorem sum193 (C D : ℕ → ℕ)
    (step : ∀ i, D (i+1) ≤ D i + (C (i+1) - C i)) (n : ℕ) :
    let cost := fun i => if i = 0 then D 0 ^ 3 else 3 * D i ^ 2 * (C i - C (i-1))
    D n ^ 3 ≤ ∑ i ∈ range (n+1), cost i := by
  intro cost
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rw [sum_range_succ]
    refine le_trans (cube193 (step n)) (Nat.add_le_add ih ?_)
    simp [cost]

theorem dyadic193 (C D : ℕ → ℕ) (mon : Monotone C)
    (step : ∀ i, D (i+1) ≤ D i + (C (i+1) - C i))
    (lim : ∀ k : ℕ,
      let cost := fun i => if i = 0 then D 0 ^ 3 else 3 * D i ^ 2 * (C i - C (i-1))
      250 * (∑' i : ℕ, if C i ^ 3 ≤ 2 ^ k then (cost i : ℝ≥0∞) else 0) ≤ (2 : ℝ≥0∞) ^ k)
    (n : ℕ) (pos : 0 < C n) : 5 * D n ≤ C n := by
  let k := (Nat.log 2 (C n ^ 3)).succ
  have large : C n ^ 3 ≤ 2 ^ k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have small : 2 ^ k ≤ C n ^ 3 * 2 := by
    unfold k
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by positivity))
  let cost := fun i => if i = 0 then D 0 ^ 3 else 3 * D i ^ 2 * (C i - C (i-1))
  let g := fun i => if C i ^ 3 ≤ 2 ^ k then (cost i : ℝ≥0∞) else 0
  have tot : ((D n ^ 3 : ℕ) : ℝ≥0∞) ≤ ∑' i, g i := by
    refine le_trans ?_ (ENNReal.sum_le_tsum (range (n+1)))
    have eq : ∑ i ∈ range (n+1), g i = ∑ i ∈ range (n+1), (cost i : ℝ≥0∞) := by
      refine sum_congr rfl fun i hi => if_pos ?_
      exact (Nat.pow_le_pow_left (mon (Nat.le_of_lt_succ (mem_range.mp hi))) 3).trans large
    rw [eq, ← Nat.cast_sum]
    exact_mod_cast (show D n ^ 3 ≤ ∑ i ∈ range (n+1), cost i from sum193 C D step n)
  have reduced : 250 * (D n ^ 3 : ℕ) ≤ 2 ^ k := by
    have bd : 250 * ((D n ^ 3 : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ k :=
      le_trans (mul_le_mul_right tot 250) (lim k)
    exact_mod_cast bd
  by_contra! h
  have hi := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
  rw [mul_pow] at hi
  omega

theorem bound193 {α : Type} (P : ℕ → Finset α) (mono : Monotone P)
    (w : α → ℕ) (p : ℕ)
    (lim : ∀ k : ℕ,
      let C (i : ℕ) := (P i).card
      let D (i : ℕ) := C i - 2 * ((P i).filter fun z => w z % 2 = p).card
      let cost := fun i => if i = 0 then D 0 ^ 3 else 3 * D i ^ 2 * (C i - C (i-1))
      250 * (∑' i : ℕ, if C i ^ 3 ≤ 2 ^ k then (cost i : ℝ≥0∞) else 0) ≤ (2 : ℝ≥0∞) ^ k)
    (n : ℕ) : 2 * (P n).card ≤ 5 * ((P n).filter fun z => w z % 2 = p).card := by
  let C (i : ℕ) := (P i).card
  let S (i : ℕ) := ((P i).filter fun z => w z % 2 = p).card
  let D (i : ℕ) := C i - 2 * S i
  have cm : Monotone C := fun _ _ h => card_le_card (mono h)
  have sm : Monotone S := fun _ _ h => card_le_card (filter_subset_filter _ (mono h))
  have step (i : ℕ) : D (i+1) ≤ D i + (C (i+1) - C i) := by
    have : S i ≤ S (i+1) := sm (Nat.le_succ i)
    unfold D
    omega
  change 2 * C n ≤ 5 * S n
  by_cases pos : 0 < C n
  · have := dyadic193 C D cm step lim n pos
    unfold D at this
    omega
  · omega

theorem pairMono193 (a b : ℕ → Prop) [DecidablePred a] [DecidablePred b] :
    Monotone fun i : ℕ => ((Ico 1 (i+129)).filter a) ×ˢ ((Ico 1 (i+129)).filter b) := by
  intro i j h z hz
  simp only [mem_product, mem_filter, mem_Ico] at hz ⊢
  exact ⟨⟨⟨hz.1.1.1,by omega⟩,hz.1.2⟩, ⟨⟨hz.2.1.1,by omega⟩,hz.2.2⟩⟩

theorem main : H1 → H2 → OMA.R_OeisA237348_conjecture_2_R1.H1 := by
  intro h₀ h₁ d n hn
  let p := fun i : ℕ => Nat.nth Nat.Prime (i-1)
  let a := fun j : ℕ => (p j+2*(d.val+1)).Prime
  let b := fun j : ℕ => (p (p j)+2*(d.val+1)).Prime
  let P := fun i : ℕ => ((Ico 1 (i+129)).filter a) ×ˢ ((Ico 1 (i+129)).filter b)
  have hm : Monotone P := pairMono193 a b
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, n = i+129 := ⟨n-129,by omega⟩
  let w := fun z : ℕ × ℕ => z.1 + z.2
  have aux : 2 * (P i).card ≤ 5 * ((P i).filter fun z => w z % 2 = (i+129) % 2).card := by
    rcases (show (i+129) % 2 = 0 ∨ (i+129) % 2 = 1 by omega) with hz|hz
    · rw [hz]
      exact bound193 P hm w 0 (h₀ d) i
    · rw [hz]
      exact bound193 P hm w 1 (h₁ d) i
  simp only [P,card_product] at aux
  exact aux

end OMA.R_OeisA237348_conjecture_2_R1_H1_R2
