import OMAStatements.S_mo_159968
import Mathlib

open OMA.S_mo_159968 Finset

def c : Fin 5 → ℚ := ![12/13, 8/17, -15/17, -40/41, -9/41]

def s : Fin 5 → ℚ := ![5/13, 15/17, 8/17, 9/41, 40/41]

def Q (i j : Fin 5) := |c i * s j - s i * c j|

noncomputable def P (i : Fin 5) : Point := (↑(c i * s i), ↑(c i ^ 2))

def d (A B : Cluster 5) := (A.product B).image fun x => Q x.1 x.2

def q (A B : Cluster 5) := (∑ i ∈ A, ∑ j ∈ B, Q i j) / (#A * #B)

def z (f : Fin 5 → ℚ) (A B : Cluster 5) := ((∑ i ∈ A, f i) / #A - (∑ i ∈ B, f i) / #B) ^ 2

def L (j : Fin 5) (A B : Cluster 5) : ℚ :=
  ![if h : (d A B).Nonempty then (d A B).min' h else 0, if h : (d A B).Nonempty then (d A B).max' h else 0, q A B, z (fun i => c i * s i) A B + z (fun i => c i ^ 2) A B, 2 * q A B - q A A - q B B] j

theorem e i j : euclid (P i) (P j) = Q i j := by
  simp only [euclid, P, Q, Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  norm_cast
  decide +revert +kernel

theorem K {j A B C D} (h : L j A B < L j C D) : link j P A B < link j P C D := by
  have m A B : meanDist P A B = q A B := by simp [meanDist, q, e]
  have t A B : distances P A B = (d A B).image (↑) := by simp [distances, d, image_image, Function.comp_def, e]
  fin_cases j <;>
    simp [link, L, t, m, min'_image Rat.cast_mono, max'_image Rat.cast_mono, z, euclid, center, P] at *
  all_goals
    first
    | exact_mod_cast h
    | split_ifs at * <;> exact_mod_cast h
    | exact Real.sqrt_lt_sqrt (by positivity) (mod_cast h)

theorem st {j a N} (A B) (r : Builds (link j P) (merge a A B) N) (h : A ∈ a ∧ B ∈ a ∧ A ≠ B ∧ ∀ C ∈ a, ∀ D ∈ a, C ≠ D → ¬(A = C ∧ B = D ∨ A = D ∧ B = C) → L j A B < L j C D) : Builds (link j P) a (insert (A ∪ B) N) :=
  .step ⟨h.1, h.2.1, h.2.2.1, fun C x D y n t => K (h.2.2.2 C x D y n t)⟩ r

def m : Matrix (Fin 5) (Fin 4) (Cluster 5) := !![{2, 3}, {0}, {1}, {0, 2, 3}; {0}, {1}, {2, 3}, {4}; {0}, {1}, {4}, {0, 1}; {0}, {1}, {2, 3}, {0, 1}; {2, 3}, {0}, {1}, {4}]

def G {n} : ℕ → Family n → Finset (Family n)
  | 0, _ => univ
  | k + 1, a => if #a ≤ 1 then {∅} else (a ×ˢ a).biUnion fun x => if x.1 = x.2 then ∅ else (G k (merge a x.1 x.2)).image (insert (x.1 ∪ x.2))

theorem g {n s a T} (h : Builds (n := n) s a T) : ∀ k, T ∈ G k a := by
  induction h with
  | stop h => rintro (_ | k) <;> simp [G, h]
  | step w r i =>
    rintro (_ | k)
    · simp [G]
    · have := one_lt_card.2 ⟨_, w.1, _, w.2.1, w.2.2.1⟩
      simp only [G, this.not_ge, if_false, mem_biUnion]
      exact ⟨(_, _), mk_mem_product w.1 w.2.1, by simp [w.2.2.1]; exact ⟨_, i k, rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_159968.main := by
  refine ⟨⟨P, fun i j h => ?_, 2, 3, by simp, fun i j h k => ?_, fun j => _, ?_, fun j => st (m j 0) (m j 1) (st (m j 2) (m j 3) (st (m j 2 ∪ m j 3) (m j 2 ∪ m j 3)ᶜ (.stop ?_) ?_) ?_) ?_⟩, ?_⟩
  · simp [P] at h
    norm_cast at h
    decide +revert +kernel
  · unfold SamePair at k
    rw [e, e]
    norm_cast
    decide +revert +kernel
  rotate_right
  · rintro n ⟨p, -, a, b, h, -, t, i, y⟩
    by_contra H
    have := card_le_card_of_injOn t (s := univ) (fun j _ => g (y j) 3) fun x _ y _ e => i congr(insert _ $e)
    have : ∀ a b : Fin n, a ≠ b → #(G 3 (merge (initial n) {a} {b})) < 5 := by
      simp at H
      clear * - H
      interval_cases n <;> decide +kernel
    grind [this a b h, Finset.card_fin 5]
  all_goals decide +revert +kernel
