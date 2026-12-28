import OMAStatements.S_oeis_a228223
import Mathlib

open Finset Fintype
open OMA.S_oeis_a228223

def T (n l e b : ℕ) : Finset (Fin 8 → ℕ) := piFinset fun i => Ico (max l (i + e - b)) (n + 1 - (b - i))

def E (n b : ℕ) := T n 0 0 b \ (T n 1 0 b ∪ T n 0 1 b)

def B (n l : ℕ) : Finset (Fin 8 → ℕ) := piFinset fun _ => Ico l (n + 1)

def S (n : ℕ) := (B n 0 \ B n 1) \ (range 8).biUnion (E n)

theorem I {n w v} {t c : ℤ} (hw : w ∈ S n) (hv : v ∈ S n) (h : ∀ i, (w i + t * i : ℤ) = v i + c) : t ≤ 0 := by
  obtain ⟨j, -, u⟩ := exists_max_image univ (fun i => (i - v i : ℤ)) univ_nonempty
  simp [S, B, E, T] at *
  obtain ⟨⟨b, i, _⟩, f⟩ := hv
  have := u i
  have := b i
  by_contra
  have := f (j - v j) (by omega) (fun k => by
    have := u k
    have := h k
    have := h j
    have := hw.1.1 k
    have := b k
    by_contra
    have := mul_nonneg (show 0 ≤ t - 1 by omega) (show (0:ℤ) ≤ j - k by omega)
    ring_nf at *
    omega) i (by omega) j
  omega

theorem Q (n) : a n = #(S n) := by
  symm
  apply card_nbij fun w i => (w ⟨i, by lia⟩ - 2 * w ⟨i + 1, by lia⟩ + w ⟨i + 2, by lia⟩ : ℤ)
  · intro w h
    simp [S, B] at *
    exact ⟨fun i => ⟨w i, by grind⟩, rfl⟩
  · intro w p v q h
    obtain ⟨t, c, h⟩ : ∃ t c : ℤ, ∀ i, (w i + t * i : ℤ) = v i + c := by
      use v 1 - w 1 - (v 0 - w 0), w 0 - v 0
      have t k := congrFun h k
      simp [Fin.forall_fin_succ] at *
      grind
    have := I p q h
    have := I q p (t := -t) (c := -c) (by grind)
    obtain rfl : t = 0 := by lia
    simp [S, B] at p q
    grind
  · intro d h
    simp at h
    obtain ⟨x, rfl⟩ := h
    obtain ⟨y, h, m⟩ := exists_min_image {y : Word n | differences y = differences x} (fun y => (8 * y 1 - 7 * y 0 : ℤ)) ⟨x, by simp⟩
    have h := (mem_filter.1 h).2
    have H (t c : ℤ) (g : ∀ i, ∃ z : Fin (n + 1), (z : ℤ) = y i + t * i + c) : 0 ≤ 8 * t + c := by
      choose z e using g
      have := m z (by
        simp [← h]
        funext
        simp [differences, e]
        ring)
      simp [e] at this
      grind
    refine ⟨fun i => y i, ?_, h⟩
    simp [S, B, E, T]
    refine ⟨⟨by grind, ?_⟩, fun b _ g => ?_⟩
    · by_contra!
      have := H 0 (-1) fun i => ⟨⟨y i - 1, by grind⟩, by grind⟩
      lia
    have := H (-1) b fun i => ⟨⟨y i + b - i, by grind⟩, by grind⟩
    lia

theorem P (n b) : E n b ⊆ B n 0 \ B n 1 ∧ (#(E n b) : ℚ) = #(T n 0 0 b) - (#(T n 1 0 b) + #(T n 0 1 b) - #(T n 1 1 b)) := by
  rw [E, cast_card_sdiff, cast_card_union, show T n 1 0 b ∩ T n 0 1 b = T n 1 1 b by
    ext
    simp [T]
    grind]
  · simp
    intro w
    simp [B, T]
    grind
  intro w
  simp [T]
  grind

theorem K {n l e b} (h : b < 8) (hl : l < 2) (he : e < 2) : #(T n l e b) = (n - l).descFactorial b * ((n - e).descFactorial (7 - b) * (n + 1 - max l e)) := by
  trans ∏ i ∈ range (b + (7 - b + 1)), (n + 1 - (b - i) - max l (i + e - b))
  · simp [show b + (7 - b + 1) = 8 by omega, T, prod_range]
  rw [prod_range_add, prod_range_succ', ← prod_range_reflect]
  simp only [Nat.descFactorial_eq_prod_range]
  congr! 2 with i h
  · grind
  · exact prod_congr rfl (by grind)
  grind

theorem D {n x y w} (p : w ∈ E n x) (q : w ∈ E n y) : x ≤ y := by
  simp [E, T] at p q
  grind

theorem R (n) : (a n : ℚ) = 84 * n ^ 6 - 402 * n ^ 4 + 1656 * n ^ 3 - 1860 * n ^ 2 + 776 * n + 1 := by
  rw [Q, S, cast_card_sdiff (biUnion_subset.2 fun b _ => (P n b).1), cast_card_sdiff, card_biUnion fun x _ y _ h => disjoint_left.2 fun w p q => h ((D p q).antisymm (D q p))]
  · obtain _ | n := n <;> simp [P, K, B, sum_range_succ, -Nat.descFactorial_succ, ← descPochhammer_eval_eq_descFactorial ℚ, descPochhammer_succ_eval]
    ring
  intro w
  simp [B]
  grind

theorem OMA.solution : type_of% @OMA.S_oeis_a228223.main := by
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [ordinary, R, PowerSeries.coeff_X, ← map_ofNat PowerSeries.C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow] <;> ring
  intro n h
  simp (disch := omega) [R, Nat.cast_sub]
  ring
