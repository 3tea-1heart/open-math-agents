import OMAReductions.R_sync_cardoso_subset_bound_R3
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Field.Rat

-- Reduction sync-cardoso-subset-bound.R3.H1.R1 of step sync-cardoso-subset-bound.R3.H1
-- Credit: @winsid96

/-!
# Cardoso's large subsets by backward extension

Source: https://arxiv.org/abs/2608.24245 section 2.4, Conjecture 9.
Parent reduction in #385130. For the averaging method see also
the Eulerian arguments in #189071 and CernyConjecture.cerny_conjecture.R1.H1.R2.H2.R1.

Assign a budget of 1 + (t-2)(n-1) to synchronizing t states, starting
from one collision. A shortest word changing a preimage size has length
at most n-1 by the triangular argument below. If extension fails, this change
exhibits a strict imbalance. At t = n-1, we instead try to steer S away
from the last point. The two remaining steps concern the obstructions
to these operations. Positive letter weights balancing all incoming
degrees exclude both obstructions.
-/

namespace OMA.R_sync_cardoso_subset_bound_R3_H1_R1
open OMA.S_sync_cardoso_subset_bound Finset

/-- An intermediate set stops growing. At a preimage of the same
size, some letter shrinks the set and no letter grows it. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), (∃ w, Reset δ w) →
    (∀ p q, ∃ w, act δ w p = q) →
    ∀ S : Finset (Fin n), 3 ≤ S.card → S.card < n → n ≤ 2*S.card →
    (∀ u : List (Fin k), (S.image (act δ u)).card < S.card →
      (S.card - (S.image (act δ u)).card) * 2 < u.length) →
    (∃ T : Finset (Fin n), 2 ≤ T.card ∧ T.card + 1 < n ∧
      (∃ v : List (Fin k), v.length ≤ 1 + (T.card-2)*(n-1) ∧
        ∃ q, ∀ p ∈ T, act δ v p = q) ∧
      (∀ R : Finset (Fin n), T.card < R.card → R.card < n →
        ∀ v : List (Fin k), (∃ q, ∀ p ∈ R, act δ v p = q) →
          1 + (R.card-2)*(n-1) < v.length) ∧
      (∀ w : List (Fin k), w.length < n →
        (univ.filter fun p => act δ w p ∈ T).card ≤ T.card) ∧
      (∀ w : List (Fin k), w.length + (1 + (T.card-2)*(n-1)) + (2*(n-S.card)-1) ≤ (n-1)^2 →
        ∃ p ∈ S, act δ w p ∉ T) ∧
      ∃ u : List (Fin k), u.length + 1 < n ∧
        let U := univ.filter fun p => act δ u p ∈ T
        U.card = T.card ∧
        (∀ a, (univ.filter fun p => δ p a ∈ U).card ≤ U.card) ∧
        ∃ a, (univ.filter fun p => δ p a ∈ U).card < U.card) →
    ∃ w : List (Fin k), w.length + (2*(n-S.card)-1) ≤ (n-1)^2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q

/-- All states except y synchronize cheaply, but S still hits y after
every short prefix. A persistent subset Y contains y. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), (∃ w, Reset δ w) →
    (∀ p q, ∃ w, act δ w p = q) →
    ∀ S : Finset (Fin n), 3 ≤ S.card → S.card < n → n ≤ 2*S.card →
    (∀ u : List (Fin k), (S.image (act δ u)).card < S.card →
      (S.card - (S.image (act δ u)).card) * 2 < u.length) →
    (∃ y, (∃ v : List (Fin k), v.length ≤ 1 + (n-3)*(n-1) ∧
        ∃ q, ∀ p, p ≠ y → act δ v p = q) ∧
      (∀ w : List (Fin k), w.length ≤ 2*S.card-2 → ∃ p ∈ S, act δ w p = y) ∧
      ∃ Y : Finset (Fin n), y ∈ Y ∧ Y ⊆ S ∧
        (∀ w : List (Fin k), w.length + Y.card < 2*S.card → Y ⊆ S.image (act δ w)) ∧
        (∀ a x, x ∉ Y → δ x a ∈ Y → ∃ q, q ≠ x ∧ δ q a = δ x a) ∧
        ∃ z ∈ Y, (∀ a, ∃ p, δ p a = z) ∧ ∃ a p q, p ≠ q ∧ δ p a = z ∧ δ q a = z) →
    ∃ w : List (Fin k), w.length + (2*(n-S.card)-1) ≤ (n-1)^2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q

variable {n k : ℕ}

private lemma act_append (δ : Aut n k) (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p = act δ v (act δ u p) := List.foldl_append

/-- A shortest word changing the preimage size has linearly independent
suffix vectors. Testing against the matching prefixes gives a triangular
matrix, since a shorter concatenation must still have sum zero. -/
lemma short_change (δ : Aut n k) (hr : ∃ w, Reset δ w)
    (T : Finset (Fin n)) (ht : 0 < T.card) (hp : T.card < n) :
    ∃ w : List (Fin k), w.length < n ∧
      (univ.filter fun p => act δ w p ∈ T).card ≠ T.card ∧
      ∀ u : List (Fin k), u.length < w.length →
        (univ.filter fun p => act δ u p ∈ T).card = T.card := by
  classical
  let B (w : List (Fin k)) := univ.filter fun p => act δ w p ∈ T
  have ex : ∃ d, ∃ w : List (Fin k), w.length = d ∧ (B w).card ≠ T.card := by
    obtain ⟨r, q, hq⟩ := hr
    refine ⟨_, r, rfl, ?_⟩
    by_cases h : q ∈ T
    · simpa [B, hq, h] using hp.ne'
    · simpa [B, hq, h] using ht.ne
  obtain ⟨w, hw, hdiff⟩ := Nat.find_spec ex
  let v (u : List (Fin k)) (p : Fin n) : ℚ :=
    (if act δ u p ∈ T then (n : ℚ) else 0) - T.card
  have hsum (u : List (Fin k)) : (∑ p, v u p) = 0 ↔ (B u).card = T.card := by
    have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [v, B, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
      card_univ, Fintype.card_fin, sub_eq_zero]
    rw [mul_comm (n : ℚ), mul_left_inj' hn, Nat.cast_inj]
  let F (i : Fin (w.length + 1)) := v (w.drop i.val)
  let L (i : Fin (w.length + 1)) : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun f => ∑ p, f (act δ (w.take i.val) p)
      map_add' := by intros; simp [sum_add_distrib]
      map_smul' := by intros; simp [mul_sum] }
  have test (i j : Fin (w.length + 1)) :
      L i (F j) = ∑ p, v (w.take i.val ++ w.drop j.val) p := by
    simp [L, F, v, act_append]
  have hind : LinearIndependent ℚ F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra h
    let I := univ.filter fun i => c i ≠ 0
    have hI : I.Nonempty := by
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    let i := I.min' hI
    have hi : c i ≠ 0 := (mem_filter.mp (I.min'_mem hI)).2
    have hz := congrArg (L i) hc
    rw [map_zero, map_sum, sum_eq_single i] at hz
    · rw [map_smul, smul_eq_mul, test, List.take_append_drop] at hz
      exact hdiff ((hsum w).mp ((mul_eq_zero.mp hz).resolve_left hi))
    · intro j _ hji
      rw [map_smul, smul_eq_mul]
      by_cases hj : c j = 0
      · exact mul_eq_zero.mpr (.inl hj)
      have hij : i < j := lt_of_le_of_ne
        (I.min'_le j (mem_filter.mpr ⟨mem_univ _, hj⟩)) (Ne.symm hji)
      rw [test]
      apply mul_eq_zero.mpr
      right
      apply (hsum _).mpr
      by_contra hbad
      have hlen : (w.take i.val ++ w.drop j.val).length < Nat.find ex := by
        rw [List.length_append, List.length_take, List.length_drop]
        omega
      exact Nat.find_min ex hlen ⟨_, rfl, hbad⟩
    · simp
  have hdim := hind.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hdim
  refine ⟨w, hdim, hdiff, fun u hu => ?_⟩
  by_contra hne
  rw [hw] at hu
  exact Nat.find_min ex hu ⟨u, rfl, hne⟩

private lemma seed (δ : Aut n k) (hr : ∃ w, Reset δ w) (hn : 2 ≤ n) :
    ∃ T : Finset (Fin n), T.card = 2 ∧ ∃ a q, ∀ p ∈ T, δ p a = q := by
  by_contra h
  have inj (a : Fin k) : Function.Injective (fun p => δ p a) := by
    intro p q hpq
    by_contra hne
    apply h
    refine ⟨{p, q}, card_pair hne, a, δ q a, ?_⟩
    simpa using hpq
  have injw (w : List (Fin k)) : Function.Injective (act δ w) := by
    induction w with
    | nil => exact Function.injective_id
    | cons a w ih => exact ih.comp (inj a)
  obtain ⟨r, q, hq⟩ := hr
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have hxy : x = y := injw r ((hq x).trans (hq y).symm)
  exact absurd (congrArg Fin.val hxy) (by decide : (0 : ℕ) ≠ 1)

/-- Keep enough letters in reserve to add every remaining state, one
letter per addition. At a maximal set X of avoidable states, every short
image of S contains its complement Y. Every edge entering Y from X must
share its target with another edge of the same letter. -/
lemma unavoidable (δ : Aut n k) (hc : ∀ p q, ∃ w, act δ w p = q)
    (S : Finset (Fin n)) (hs : 3 ≤ S.card) (hp : S.card < n) (y : Fin n)
    (hit : ∀ w : List (Fin k), w.length ≤ 2*S.card-2 → ∃ p ∈ S, act δ w p = y) :
    ∃ Y : Finset (Fin n), y ∈ Y ∧ Y ⊆ S ∧
      (∀ w : List (Fin k), w.length + Y.card < 2*S.card → Y ⊆ S.image (act δ w)) ∧
      (∀ a x, x ∉ Y → δ x a ∈ Y → ∃ q, q ≠ x ∧ δ q a = δ x a) ∧
      ∃ z ∈ Y, (∀ a, ∃ p, δ p a = z) ∧ ∃ a p q, p ≠ q ∧ δ p a = z ∧ δ q a = z := by
  classical
  let good (X : Finset (Fin n)) := Sᶜ ⊆ X ∧
    ∀ x ∈ X, ∃ w : List (Fin k), w.length + n + 2 ≤ 2*S.card + X.card ∧
      ∀ p ∈ S, act δ w p ≠ x
  let A := univ.filter good
  have h0 : Sᶜ ∈ A := by
    have he : Sᶜ.card = n - S.card := by rw [card_compl, Fintype.card_fin]
    refine mem_filter.mpr ⟨mem_univ _, Subset.rfl, fun x hx => ⟨[], ?_, ?_⟩⟩
    · rw [List.length_nil]; omega
    · exact fun p hps hpx => mem_compl.mp hx ((show p = x from hpx) ▸ hps)
  obtain ⟨X, hX, hmax⟩ := exists_max_image A card ⟨_, h0⟩
  obtain ⟨hsub, havoid⟩ := (mem_filter.mp hX).2
  have hle : X.card ≤ n := by simpa using card_le_univ X
  have hy : y ∈ Xᶜ := by
    apply mem_compl.mpr
    intro hyx
    obtain ⟨w, hw, hwy⟩ := havoid y hyx
    obtain ⟨p, hp', he⟩ := hit w (by omega)
    exact hwy p hp' he
  have hxs : Xᶜ ⊆ S := by
    intro z hz
    by_contra hout
    exact mem_compl.mp hz (hsub (mem_compl.mpr hout))
  have cover (w : List (Fin k)) (hw : w.length + Xᶜ.card < 2*S.card) :
      Xᶜ ⊆ S.image (act δ w) := by
    intro z hz
    by_contra hout
    have he := card_insert_of_notMem (mem_compl.mp hz)
    rw [card_compl, Fintype.card_fin] at hw
    have hi : insert z X ∈ A := by
      refine mem_filter.mpr ⟨mem_univ _, hsub.trans (subset_insert _ _), fun t ht => ?_⟩
      rcases mem_insert.mp ht with rfl | hmem
      · exact ⟨w, by omega, fun p hps hpt => hout (mem_image.mpr ⟨p, hps, hpt⟩)⟩
      · obtain ⟨u, hu, hut⟩ := havoid t hmem
        exact ⟨u, by omega, hut⟩
    have := hmax _ hi
    omega
  have cross (a x) (hx : x ∉ Xᶜ) (hz : δ x a ∈ Xᶜ) :
      ∃ q, q ≠ x ∧ δ q a = δ x a := by
    obtain ⟨w, hw, hwx⟩ := havoid x (by simpa using hx)
    obtain ⟨p, hps, he⟩ := mem_image.mp (cover (w ++ [a]) (by
      rw [card_compl, Fintype.card_fin, List.length_append, List.length_singleton]
      omega) hz)
    rw [act_append] at he
    exact ⟨act δ w p, hwx p hps, he⟩
  refine ⟨Xᶜ, hy, hxs, cover, cross, ?_⟩
  have hedge : ∃ a x, x ∈ X ∧ δ x a ∉ X := by
    by_contra! closed
    have path (w : List (Fin k)) (x) (h : x ∈ X) : act δ w x ∈ X := by
      induction w generalizing x with
      | nil => exact h
      | cons a w ih => exact ih _ (closed a x h)
    have hlarge := card_le_card hsub
    rw [card_compl, Fintype.card_fin] at hlarge
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < X.card)
    obtain ⟨w, hw⟩ := hc x y
    exact mem_compl.mp hy (hw ▸ path w x hx)
  obtain ⟨a, x, hx, hout⟩ := hedge
  obtain ⟨q, hne, he⟩ := cross a x (by simpa using hx) (mem_compl.mpr hout)
  refine ⟨δ x a, mem_compl.mpr hout, fun b => ?_, a, q, x, hne, he, rfl⟩
  have hsmall := card_le_card hxs
  obtain ⟨p, _, hp'⟩ := mem_image.mp
    (cover [b] (by rw [List.length_singleton]; omega) (mem_compl.mpr hout))
  exact ⟨p, hp'⟩

/-- If T cannot grow in fewer than n letters, the first non-flat
preimage must shrink. Remove its first letter to expose a set U of the
original size with a shrinking letter and no growing letter. -/
private lemma defect (δ : Aut n k) (hr : ∃ w, Reset δ w)
    (T : Finset (Fin n)) (ht : 0 < T.card) (hp : T.card < n)
    (hstop : ∀ w : List (Fin k), w.length < n →
      (univ.filter fun p => act δ w p ∈ T).card ≤ T.card) :
    ∃ u : List (Fin k), u.length + 1 < n ∧
      let U := univ.filter fun p => act δ u p ∈ T
      U.card = T.card ∧
      (∀ a, (univ.filter fun p => δ p a ∈ U).card ≤ U.card) ∧
      ∃ a, (univ.filter fun p => δ p a ∈ U).card < U.card := by
  classical
  let B (w : List (Fin k)) := univ.filter fun p => act δ w p ∈ T
  obtain ⟨w, hn, hne, hmin⟩ := short_change δ hr T ht hp
  change (B w).card ≠ T.card at hne
  cases w with
  | nil =>
    have he : B [] = T := by
      ext p
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
    exact (hne (congrArg card he)).elim
  | cons a u =>
    rw [List.length_cons] at hn
    have he : (B u).card = T.card := hmin _ (by simp)
    have hpre (b : Fin k) : (univ.filter fun p => δ p b ∈ B u) = B (b :: u) := by
      ext p
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp h).2).2⟩,
        fun h => mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩⟩⟩
    refine ⟨u, by omega, he, ?_, a, ?_⟩
    · intro b
      rw [show (univ.filter fun p => act δ u p ∈ T) = B u from rfl, hpre, he]
      exact hstop _ (by rw [List.length_cons]; exact hn)
    · rw [show (univ.filter fun p => act δ u p ∈ T) = B u from rfl, hpre, he]
      exact lt_of_le_of_ne (hstop _ (by rw [List.length_cons]; exact hn)) hne

private lemma budget {n s : ℕ} (hs : 3 ≤ s) (hn : s < n) :
    (2*s - 2) + (1 + (n-3)*(n-1)) + (2*(n-s)-1) = (n-1)^2 := by
  have h1 : n-1+1 = n := by omega
  have h2 : n-3+3 = n := by omega
  have h3 : 2*s-2+2 = 2*s := by omega
  have h4 : 2*(n-s)-1+1+2*s = 2*n := by omega
  nlinarith [congrArg (fun m => m * (n-1)) (show n-3+2 = n-1 by omega)]

/-- Maximize the size t of a proper set synchronized for at most
1 + (t-2)(n-1) letters. Either another extension costs too much, or
avoiding the last point from S costs more than 2|S|-2. -/
private lemma obstructions (δ : Aut n k) (hr : ∃ w, Reset δ w)
    (hc : ∀ p q, ∃ w, act δ w p = q) (S : Finset (Fin n))
    (hs : 3 ≤ S.card) (hp : S.card < n)
    (hbad : ¬ ∃ w : List (Fin k), w.length + (2*(n-S.card)-1) ≤ (n-1)^2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q) :
    (∃ T : Finset (Fin n), 2 ≤ T.card ∧ T.card + 1 < n ∧
      (∃ v : List (Fin k), v.length ≤ 1 + (T.card-2)*(n-1) ∧
        ∃ q, ∀ p ∈ T, act δ v p = q) ∧
      (∀ R : Finset (Fin n), T.card < R.card → R.card < n →
        ∀ v : List (Fin k), (∃ q, ∀ p ∈ R, act δ v p = q) →
          1 + (R.card-2)*(n-1) < v.length) ∧
      (∀ w : List (Fin k), w.length < n →
        (univ.filter fun p => act δ w p ∈ T).card ≤ T.card) ∧
      (∀ w : List (Fin k), w.length + (1 + (T.card-2)*(n-1)) + (2*(n-S.card)-1) ≤ (n-1)^2 →
        ∃ p ∈ S, act δ w p ∉ T) ∧
      ∃ u : List (Fin k), u.length + 1 < n ∧
        let U := univ.filter fun p => act δ u p ∈ T
        U.card = T.card ∧
        (∀ a, (univ.filter fun p => δ p a ∈ U).card ≤ U.card) ∧
        ∃ a, (univ.filter fun p => δ p a ∈ U).card < U.card) ∨
    (∃ y, (∃ v : List (Fin k), v.length ≤ 1 + (n-3)*(n-1) ∧
        ∃ q, ∀ p, p ≠ y → act δ v p = q) ∧
      (∀ w : List (Fin k), w.length ≤ 2*S.card-2 → ∃ p ∈ S, act δ w p = y) ∧
      ∃ Y : Finset (Fin n), y ∈ Y ∧ Y ⊆ S ∧
        (∀ w : List (Fin k), w.length + Y.card < 2*S.card → Y ⊆ S.image (act δ w)) ∧
        (∀ a x, x ∉ Y → δ x a ∈ Y → ∃ q, q ≠ x ∧ δ q a = δ x a) ∧
        ∃ z ∈ Y, (∀ a, ∃ p, δ p a = z) ∧ ∃ a p q, p ≠ q ∧ δ p a = z ∧ δ q a = z) := by
  classical
  let good (T : Finset (Fin n)) := 2 ≤ T.card ∧ T.card < n ∧
    ∃ v : List (Fin k), v.length ≤ 1 + (T.card-2)*(n-1) ∧
      ∃ q, ∀ p ∈ T, act δ v p = q
  let A := univ.filter good
  have h0 : A.Nonempty := by
    obtain ⟨P, hP, a, q, ha⟩ := seed δ hr (by omega)
    exact ⟨P, mem_filter.mpr ⟨mem_univ _,
      by rw [hP], by omega, [a], by simp [hP], q, ha⟩⟩
  obtain ⟨T, hT, hmax⟩ := exists_max_image A card h0
  obtain ⟨ht, htn, v, hv, q, hq⟩ := (mem_filter.mp hT).2
  have miss (w : List (Fin k))
      (hw : w.length + (1 + (T.card-2)*(n-1)) + (2*(n-S.card)-1) ≤ (n-1)^2) :
      ∃ p ∈ S, act δ w p ∉ T := by
    by_contra hf
    apply hbad
    refine ⟨w ++ v, by rw [List.length_append]; omega, q, fun p hps => ?_⟩
    rw [act_append]
    exact hq _ (by by_contra hn; exact hf ⟨p, hps, hn⟩)
  by_cases hmid : T.card + 1 < n
  · have stop (w : List (Fin k)) (hw : w.length < n) :
        (univ.filter fun p => act δ w p ∈ T).card ≤ T.card := by
      by_contra! hg
      obtain ⟨U, hu, he⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hg)
      have hm : U ∈ A := by
        refine mem_filter.mpr ⟨mem_univ _, by omega, by omega, w ++ v, ?_, q, ?_⟩
        · rw [List.length_append, he, show T.card.succ - 2 = T.card - 2 + 1 by omega,
            Nat.add_mul, one_mul]
          omega
        · intro p hpu
          rw [act_append]
          exact hq _ (mem_filter.mp (hu hpu)).2
      have := hmax _ hm
      omega
    refine Or.inl ⟨T, ht, hmid, ⟨v, hv, q, hq⟩, ?_, stop, miss,
      defect δ hr T (by omega) htn stop⟩
    intro R htr hrn u hu
    by_contra! hlen
    have hR : R ∈ A := mem_filter.mpr ⟨mem_univ _, by omega, hrn, u, hlen, hu⟩
    exact htr.not_ge (hmax _ hR)
  · have hsize : T.card - 2 = n - 3 := by omega
    have hcomp : Tᶜ.card = 1 := by rw [card_compl, Fintype.card_fin]; omega
    obtain ⟨y, hy⟩ := card_eq_one.mp hcomp
    have inside (p) (hne : p ≠ y) : p ∈ T := by
      by_contra hout
      have : p ∈ Tᶜ := mem_compl.mpr hout
      rw [hy, mem_singleton] at this
      exact hne this
    have hit (w : List (Fin k)) (hw : w.length ≤ 2*S.card-2) :
        ∃ p ∈ S, act δ w p = y := by
      obtain ⟨p, hps, hnp⟩ := miss w (by rw [hsize, ← budget hs hp]; omega)
      exact ⟨p, hps, by by_contra h; exact hnp (inside _ h)⟩
    exact Or.inr ⟨y, ⟨v, hsize ▸ hv, q, fun p h => hq _ (inside p h)⟩, hit,
      unavoidable δ hc S hs hp y hit⟩

/-- In particular positive integral letter weights balancing the incoming
degree of each state exclude both obstructions. This includes the Eulerian
case with all weights one. No slow compression assumption is needed here. -/
theorem weighted (δ : Aut n k) (hr : ∃ w, Reset δ w)
    (hc : ∀ p q, ∃ w, act δ w p = q) (c : Fin k → ℕ) (pos : ∀ a, 0 < c a)
    (bal : ∀ y, (∑ a, c a * (univ.filter fun p => δ p a = y).card) = ∑ a, c a)
    (S : Finset (Fin n)) (hs : 3 ≤ S.card) (hp : S.card < n) :
    ∃ w : List (Fin k), w.length + (2*(n-S.card)-1) ≤ (n-1)^2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q := by
  by_contra hbad
  rcases obstructions δ hr hc S hs hp hbad with h | h
  · obtain ⟨T, _, _, _, _, _, _, u, _, hU⟩ := h
    let U := univ.filter fun p => act δ u p ∈ T
    obtain ⟨_, hle, b, hb⟩ := hU
    have he : (∑ a, c a * (univ.filter fun p => δ p a ∈ U).card) = ∑ a, c a * U.card := by
      simp_rw [← sum_card_fiberwise_eq_card_filter univ U, mul_sum]
      rw [sum_comm]
      simp_rw [bal]
      rw [sum_const, smul_eq_mul, ← sum_mul, mul_comm]
    apply ne_of_lt _ he
    exact sum_lt_sum (fun a _ => Nat.mul_le_mul_left _ (hle a))
      ⟨b, mem_univ _, Nat.mul_lt_mul_of_pos_left hb (pos b)⟩
  · obtain ⟨_, _, _, _, _, _, _, _, z, _, hall, b, p, q, hpq, h1, h2⟩ := h
    have hpos (a) : 0 < (univ.filter fun x => δ x a = z).card := by
      obtain ⟨x, hx⟩ := hall a
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    have hb : 1 < (univ.filter fun x => δ x b = z).card :=
      one_lt_card.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, h1⟩, q,
        mem_filter.mpr ⟨mem_univ _, h2⟩, hpq⟩
    apply ne_of_lt _ (bal z).symm
    refine sum_lt_sum (fun a _ => ?_) ⟨b, mem_univ _, ?_⟩
    · simpa using Nat.mul_le_mul_left (c a) (show 1 ≤ _ from hpos a)
    · simpa using Nat.mul_lt_mul_of_pos_left hb (pos b)

theorem main : H1 → H2 → OMA.R_sync_cardoso_subset_bound_R3.H1 := by
  intro h1 h2 n k δ hr hc S hs hp hhalf hslow
  by_contra hbad
  rcases obstructions δ hr hc S hs hp hbad with h | h
  · exact hbad (h1 n k δ hr hc S hs hp hhalf hslow h)
  · exact hbad (h2 n k δ hr hc S hs hp hhalf hslow h)

end OMA.R_sync_cardoso_subset_bound_R3_H1_R1
