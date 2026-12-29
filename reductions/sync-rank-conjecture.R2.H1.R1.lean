import OMAReductions.R_sync_rank_conjecture_R2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic

/-!
# Lifting the Černý bound through a stable partition

Credit: @remuonageru
Source: https://arxiv.org/abs/2511.09703, Introduction.
Compare https://arxiv.org/abs/2612.02285, Proposition 2.4(iv), for blocks of size one or two.

Let c be the number of blocks and W the number of unordered pairs in a common block.
Reset the quotient and route its image to any block of size at most b. Only blocks
larger than b can appear on a shortest path before its endpoint. Compressing the
resulting set from size t to a smaller size costs at most W + 1 − binomial(t,2).
For a pair merged by a shortest compressing word, the positive proper prefixes
give distinct pairs outside the original subset's pairs, or we could shorten the word.

Summing these costs proves a test for every block size b. In particular, a smallest
counterexample with a proper nontrivial stable partition must have at least thirteen
states, and each block must have at least four states. In both residual cases we
also rule out words of rank at most two within the first (n−1)(n−2)/2 letters.
-/

namespace OMA.R_sync_rank_conjecture_R2_H1_R1
open OMA.S_sync_rank_conjecture Finset

/-- No proper nontrivial stable partition. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 2 ≤ n → (∃ w q, ∀ p, act δ w p = q) →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ w : List (Fin k), 2*w.length ≤ (n-1)*(n-2) → 3 ≤ rank δ w) →
    (¬ ∃ (c : ℕ) (f : Fin n → Fin c), 2 ≤ c ∧ c < n ∧ Function.Surjective f ∧
      ∀ p q a, f p = f q → f (δ p a) = f (δ q a)) →
    ∃ w : List (Fin k), w.length ≤ (n-1)^2 ∧ ∃ q, ∀ p, act δ w p = q

/-- All proper nontrivial stable partitions have only large, expensive blocks. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 13 ≤ n → (∃ w q, ∀ p, act δ w p = q) →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ w : List (Fin k), 2*w.length ≤ (n-1)*(n-2) → 3 ≤ rank δ w) →
    (∃ (c : ℕ) (f : Fin n → Fin c), 2 ≤ c ∧ c < n ∧ Function.Surjective f ∧
      ∀ p q a, f p = f q → f (δ p a) = f (δ q a)) →
    (∀ (c : ℕ) (f : Fin n → Fin c), 2 ≤ c → c < n → Function.Surjective f →
      (∀ p q a, f p = f q → f (δ p a) = f (δ q a)) →
      let d := fun j => (univ.filter fun p => f p = j).card
      let W := ∑ i, (d i).choose 2
      ∀ j, 4 ≤ d j ∧ (n-1)^2 < (c-1)^2 + (univ.filter fun i => ¬ (d i ≤ d j)).card +
        (∑ t ∈ range (d j-1), (W+1-(t+2).choose 2))) →
    ∃ w : List (Fin k), w.length ≤ (n-1)^2 ∧ ∃ q, ∀ p, act δ w p = q

lemma weight_bound {n c b : ℕ} (f : Fin n → Fin c) (hc : 2 ≤ c)
    (hb : 1 ≤ b) (hl : ∀ j, b ≤ (univ.filter fun p => f p = j).card) :
    c*b ≤ n ∧
    2*(∑ j : Fin c, (univ.filter fun p => f p = j).card.choose 2) ≤
      n*(n - (c-1)*b - 1) := by
  let d : Fin c → ℕ := fun j => (univ.filter fun p => f p = j).card
  have hsum : ∑ j : Fin c, d j = n := by
    have h := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f)
      (fun x _ => mem_univ (f x))
    simpa only [card_univ, Fintype.card_fin, d] using h.symm
  -- Every fiber leaves at least b elements for each of the other c - 1 fibers.
  have hrest (j : Fin c) : (c - 1) * b + d j ≤ n := by
    have hother : (c - 1) * b ≤ ∑ i ∈ univ.erase j, d i := by
      simpa [card_erase_of_mem (mem_univ j)] using
        card_nsmul_le_sum (univ.erase j) d b (fun i _ => hl i)
    exact (Nat.add_le_add_right hother (d j)).trans_eq
      ((sum_erase_add univ d (mem_univ j)).trans hsum)
  constructor
  · let j : Fin c := ⟨0, by omega⟩
    have h := (Nat.add_le_add_left (hl j) ((c - 1) * b)).trans (hrest j)
    rwa [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ c by omega)] at h
  · rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j : Fin c, d j * (n - (c - 1) * b - 1) := by
        refine Finset.sum_le_sum ?_
        intro j _
        change 2 * (d j).choose 2 ≤ d j * (n - (c - 1) * b - 1)
        rw [Nat.choose_two_right]
        refine (Nat.mul_div_le (d j * (d j - 1)) 2).trans (Nat.mul_le_mul_left (d j) ?_)
        apply Nat.le_sub_of_add_le
        rw [Nat.sub_add_cancel (show 1 ≤ d j from hb.trans (hl j))]
        exact Nat.le_sub_of_add_le' (hrest j)
      _ = _ := by rw [← Finset.sum_mul, hsum]

private lemma ari_square {n : ℕ} (hn : 2 ≤ n) : n*(n-2) + 1 = (n-1)^2 := by
  calc
    _ = (n-2+2)*(n-2) + 1 := congrArg (fun x => x*(n-2) + 1) (Nat.sub_add_cancel hn).symm
    _ = (n-2+1)^2 := by ring
    _ = _ := by rw [show n-2+1 = n-1 by omega]

/-- For a singleton class there is no further compression cost. For classes
of size two or three, the quotient and compression costs sum to at most n(n-2). -/
lemma small_budget {n c b W : ℕ} (hc : 2 ≤ c) (hcn : c < n) (hb : 1 ≤ b)
    (hs : b ≤ 3) (ht : c*b ≤ n) (hw : 2*W ≤ n*(n - (c-1)*b - 1)) :
    (c-1)^2 + (c-1) + (b-1)*W ≤ (n-1)^2 := by
  have pred : c-1+1 = c := by omega
  have route : (c-1)^2 + (c-1) = (c-1)*c := by
    rw [pow_two, ← Nat.mul_add_one, pred]
  rw [route]
  by_cases one : b = 1
  · rw [one, Nat.sub_self, Nat.zero_mul, Nat.add_zero, pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have full : (c-1)*b + b ≤ n := by
    rw [← Nat.add_one_mul, pred]
    exact ht
  have large := Nat.mul_le_mul_left (c-1) (show 2 ≤ b by omega)
  have room : (c-1) + (n - (c-1)*b - 1) ≤ n-2 := by omega
  have travel : (c-1)*c ≤ n*(c-1) := by
    rw [Nat.mul_comm (c-1) c]
    exact Nat.mul_le_mul_right _ hcn.le
  have compress := Nat.mul_le_mul_right W (show b-1 ≤ 2 by omega)
  calc
    _ ≤ n*(c-1) + n*(n - (c-1)*b - 1) := Nat.add_le_add travel (compress.trans hw)
    _ = n*((c-1) + (n - (c-1)*b - 1)) := (Nat.mul_add _ _ _).symm
    _ ≤ n*(n-2) := Nat.mul_le_mul_left n room
    _ ≤ (n-1)^2 := (Nat.le_add_right _ 1).trans_eq (ari_square (by omega))

/-- The two triangular costs add up to the square budget. -/
lemma low_budget {n d W : ℕ} (hn : 2 ≤ n) (hd : 2*d ≤ (n-1)*(n-2))
    (hw : 2*W ≤ n*(n-1)) : d + W ≤ (n-1)^2 := by
  have total : (n-1)*(n-2) + n*(n-1) = 2*(n-1)^2 := by
    rw [Nat.mul_comm n (n-1), ← Nat.mul_add, show n-2+n = 2*(n-1) by omega]
    ring
  omega

lemma larger_blocks {n c : ℕ} (f : Fin n → Fin c) (i : Fin c)
    (hi : ∀ j, (univ.filter fun p => f p = i).card ≤ (univ.filter fun p => f p = j).card) :
    let d := fun j => (univ.filter fun p => f p = j).card
    let l := (univ.filter fun j => ¬ (d j ≤ d i)).card
    l ≤ c - 1 ∧ (c * d i = n → l = 0) := by
  intro d l
  constructor
  · have hsub : (univ.filter fun j => ¬ (d j ≤ d i)) ⊆ univ.erase i := by
      intro j hj
      refine mem_erase.mpr ⟨?_, mem_univ j⟩
      exact fun e => (mem_filter.mp hj).2 (le_of_eq (congrArg d e))
    exact (card_le_card hsub).trans_eq (by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin])
  · intro htotal
    have hsum : ∑ j : Fin c, d j = n := by
      have h := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f)
        (fun p _ => mem_univ (f p))
      simpa only [card_univ, Fintype.card_fin, d] using h.symm
    have hc : 1 ≤ c := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    have heq : (c - 1) * d i + d i = n := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hc, htotal]
    -- The other c - 1 blocks leave at most d i elements for block j.
    have hupper (j : Fin c) : d j ≤ d i := by
      have hother : (c - 1) * d i ≤ ∑ k ∈ univ.erase j, d k := by
        simpa [card_erase_of_mem (mem_univ j)] using
          card_nsmul_le_sum (univ.erase j) d (d i) (fun k _ => hi k)
      have hrest := (Nat.add_le_add_right hother (d j)).trans_eq
        ((sum_erase_add univ d (mem_univ j)).trans hsum)
      exact Nat.le_of_add_le_add_left (hrest.trans_eq heq.symm)
    change (univ.filter fun j => ¬ (d j ≤ d i)).card = 0
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun j hj =>
      (mem_filter.mp hj).2 (hupper j))

/-- Count pairs in one fiber separately, and bound all other
within-fiber pairs by the pairs in its complement. -/
lemma split_weight {n c : ℕ} (f : Fin n → Fin c) (i : Fin c) :
    let d := fun j => (univ.filter fun p => f p = j).card
    2*(∑ j, (d j).choose 2) ≤ d i*(d i-1) + (n-d i)*(n-d i-1) := by
  intro d
  have total : ∑ j, d j = n := by
    have h := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f)
      (fun x _ => mem_univ (f x))
    simpa only [card_univ, Fintype.card_fin, d] using h.symm
  have rest : ∑ j ∈ univ.erase i, d j = n - d i := by
    have h := (sum_erase_add univ d (mem_univ i)).trans total
    exact (Nat.add_sub_cancel _ _).symm.trans (congrArg (· - d i) h)
  have pairs (j : Fin c) : 2 * (d j).choose 2 ≤ d j * (d j - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_le _ _
  rw [← add_sum_erase univ (fun j => (d j).choose 2) (mem_univ i), Nat.mul_add]
  refine Nat.add_le_add (pairs i) ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ univ.erase i, d j * (n - d i - 1) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hj' : d j ≤ n - d i :=
        (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hj).trans_eq rest
      exact (pairs j).trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hj' 1))
    _ = _ := by rw [← Finset.sum_mul, rest]

-- The sum increases with the pair count even when natural subtraction truncates.
private lemma twelve_mono {n c b W l M L : ℕ} (hW : W ≤ M) (hl : l ≤ L)
    (cap : (c-1)^2 + L + (∑ t ∈ range (b-1), (M+1-(t+2).choose 2)) ≤ (n-1)^2) :
    (c-1)^2 + l + (∑ t ∈ range (b-1), (W+1-(t+2).choose 2)) ≤ (n-1)^2 := by
  refine (Nat.add_le_add (Nat.add_le_add_left hl _) ?_).trans cap
  exact sum_le_sum fun _ _ => Nat.sub_le_sub_right (Nat.add_le_add_right hW 1) _

/-- There are ten possible triples (n,c,b). For two classes of size six
the routing term vanishes, and the bound holds with equality at W = 30. -/
lemma twelve {n c b W l : ℕ} (hc : 2 ≤ c) (hcb : c*b ≤ n) (hb : 4 ≤ b)
    (hn : n ≤ 12) (hw : 2*W ≤ n*(n - (c-1)*b - 1))
    (hl : l ≤ c-1) (hz : c*b = n → l = 0)
    (hp : 2*W ≤ b*(b-1) + (n-b)*(n-b-1)) :
    (c-1)^2 + l + (∑ t ∈ range (b-1), (W+1-(t+2).choose 2)) ≤ (n-1)^2 := by
  have hc4 := Nat.mul_le_mul_left c hb
  have h2b := Nat.mul_le_mul_right b hc
  rcases (show c = 2 ∨ c = 3 by omega) with rfl | rfl
  · have bound : W ≤ (b*(b-1) + (n-b)*(n-b-1))/2 := by omega
    rcases (show b = 4 ∨ b = 5 ∨ b = 6 by omega) with rfl | rfl | rfl
    · refine twelve_mono bound hl ?_
      rcases (show n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> decide
    · refine twelve_mono bound hl ?_
      rcases (show n = 10 ∨ n = 11 ∨ n = 12 by omega) with rfl | rfl | rfl <;> decide
    · obtain rfl : n = 12 := by omega
      refine twelve_mono bound (hz rfl).le ?_
      decide
  · obtain rfl : b = 4 := by omega
    obtain rfl : n = 12 := by omega
    refine twelve_mono (M := 18) (by omega) hl ?_
    decide

-- Prefix counting adapted from our https://github.com/lefttosolve2/open-math-agents/pull/385130
private lemma pair_append {n k : ℕ} (δ : Aut n k) (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p = act δ v (act δ u p) := by
  simp only [act, List.foldl_append]

private lemma pair_class {n k c : ℕ} (δ : Aut n k) (f : Fin n → Fin c)
    (hf : ∀ p q a, f p = f q → f (δ p a) = f (δ q a))
    (w : List (Fin k)) (p q : Fin n) (he : f p = f q) :
    f (act δ w p) = f (act δ w q) := by
  induction w generalizing p q with
  | nil => exact he
  | cons a w ih => exact ih (δ p a) (δ q a) (hf p q a he)

lemma first_drop {n k c : ℕ} (δ : Aut n k) (hr : ∃ w q, ∀ p, act δ w p = q)
    (f : Fin n → Fin c) (hf : ∀ p q a, f p = f q → f (δ p a) = f (δ q a))
    (A : Finset (Fin n)) (ha : 2 ≤ A.card) (j : Fin c) (hj : ∀ x ∈ A, f x = j) :
    ∃ u : List (Fin k),
      u.length + A.card.choose 2 ≤ (∑ i : Fin c, (univ.filter fun p => f p = i).card.choose 2) + 1 ∧
      (A.image (act δ u)).card < A.card := by
  classical
  -- Minimize over all pairs in A so that any later return to A would
  -- already give a shorter witness via the remaining suffix.
  have ex : ∃ d : ℕ, ∃ w : List (Fin k), w.length = d ∧
      ∃ T ∈ powersetCard 2 A, ∃ q, ∀ p ∈ T, act δ w p = q := by
    obtain ⟨u, q, hu⟩ := hr
    obtain ⟨T, hT⟩ := powersetCard_nonempty.mpr ha
    exact ⟨u.length, u, rfl, T, hT, q, fun p _ => hu p⟩
  obtain ⟨w, hw, S, hS, q, hq⟩ := Nat.find_spec ex
  obtain ⟨sub, hs⟩ := mem_powersetCard.mp hS
  have least (v : List (Fin k)) (T : Finset (Fin n)) (hT : T ∈ powersetCard 2 A)
      (hv : ∃ r, ∀ p ∈ T, act δ v p = r) : w.length ≤ v.length := by
    rw [hw]
    exact Nat.find_min' ex ⟨v, rfl, T, hT, hv⟩
  let F := fun i : ℕ => S.image (act δ (w.take i))
  have two (i : ℕ) (hi : i < w.length) : (F i).card = 2 := by
    have hle : (F i).card ≤ 2 := card_image_le.trans hs.le
    by_contra hneq
    have hone : (F i).card ≤ 1 := by omega
    obtain ⟨r, hrS⟩ := card_pos.mp (show 0 < S.card by omega)
    have hshort := least (w.take i) S hS ⟨act δ (w.take i) r, fun p hp =>
      card_le_one_iff.mp hone (mem_image_of_mem _ hp) (mem_image_of_mem _ hrS)⟩
    rw [List.length_take] at hshort
    omega
  -- A repeated image would let us splice the earlier prefix to the later suffix.
  have distinct (i j : ℕ) (hij : i < j) (hj : j < w.length) (he : F i = F j) : False := by
    have merge (p : Fin n) (hp : p ∈ S) : act δ (w.take i ++ w.drop j) p = q := by
      have hmem : act δ (w.take i) p ∈ F j := by
        rw [← he]
        exact mem_image_of_mem _ hp
      obtain ⟨r, hrS, her⟩ := mem_image.mp hmem
      rw [pair_append, ← her, ← pair_append, List.take_append_drop]
      exact hq r hrS
    have hshort := least (w.take i ++ w.drop j) S hS ⟨q, merge⟩
    rw [List.length_append, List.length_take, List.length_drop] at hshort
    omega
  have outside (i : ℕ) (hi : i < w.length) (hpos : 0 < i) : F i ∉ powersetCard 2 A := by
    intro hret
    have merge (p : Fin n) (hp : p ∈ F i) : act δ (w.drop i) p = q := by
      obtain ⟨r, hrS, rfl⟩ := mem_image.mp hp
      rw [← pair_append, List.take_append_drop]
      exact hq r hrS
    have hshort := least (w.drop i) (F i) hret ⟨q, merge⟩
    rw [List.length_drop] at hshort
    omega
  let pairs := fun z : Fin c => powersetCard 2 (univ.filter fun p => f p = z)
  have orig : powersetCard 2 A ⊆ univ.biUnion pairs := by
    intro T hT
    obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hT
    refine mem_biUnion.mpr ⟨j, mem_univ _, mem_powersetCard.mpr ⟨?_, hsize⟩⟩
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _, hj p (hsub hp)⟩
  -- Inject the positive proper prefixes into same-class pairs outside A.
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have count : (range (w.length - 1)).card ≤
      (univ.biUnion pairs \ powersetCard 2 A).card := by
    apply card_le_card_of_injOn (fun i => F (i+1))
    · intro i hi
      have hlt : i + 1 < w.length := by
        have := mem_range.mp hi
        omega
      refine mem_sdiff.mpr ⟨?_, outside (i+1) hlt (Nat.succ_pos _)⟩
      refine mem_biUnion.mpr ⟨f (act δ (w.take (i+1)) x), mem_univ _, ?_⟩
      refine mem_powersetCard.mpr ⟨?_, two (i+1) hlt⟩
      intro p hp
      obtain ⟨r, hrS, rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_univ _, pair_class δ f hf (w.take (i+1)) r x
        ((hj r (sub hrS)).trans (hj x (sub hx)).symm)⟩
    · intro i hi l hl he
      have hi' := mem_range.mp hi
      have hl' := mem_range.mp hl
      rcases lt_trichotomy i l with lt | eq | gt
      · exact (distinct (i+1) (l+1) (by omega) (by omega) he).elim
      · exact eq
      · exact (distinct (l+1) (i+1) (by omega) (by omega) he.symm).elim
  rw [card_range] at count
  have split := card_sdiff_add_card_eq_card orig
  rw [card_powersetCard] at split
  have hsum : (univ.biUnion pairs).card ≤ ∑ z : Fin c, (pairs z).card := card_biUnion_le
  have total : (univ.biUnion pairs).card ≤
      ∑ z : Fin c, (univ.filter fun p => f p = z).card.choose 2 := by
    simpa only [pairs, card_powersetCard] using hsum
  refine ⟨w, by omega, ?_⟩
  apply lt_of_le_of_ne card_image_le
  intro he
  have hinj := injOn_of_card_image_eq he
  have hone : S.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro p r hp hrS
    exact hinj (sub hp) (sub hrS) ((hq p hp).trans (hq r hrS).symm)
  omega

-- A step can skip several cardinalities. The skipped terms in the sum
-- are nonnegative, and the image still lies in one congruence class.
lemma block_compress {n k c D : ℕ} (δ : Aut n k)
    (f : Fin n → Fin c) (hf : ∀ p q a, f p = f q → f (δ p a) = f (δ q a))
    (step : ∀ A : Finset (Fin n), 2 ≤ A.card → ∀ j : Fin c, (∀ x ∈ A, f x = j) →
      ∃ u : List (Fin k), u.length + A.card.choose 2 ≤ D + 1 ∧ (A.image (act δ u)).card < A.card)
    (S : Finset (Fin n)) (hs : S.Nonempty) (j : Fin c) (hj : ∀ p ∈ S, f p = j) :
    ∃ w : List (Fin k),
      w.length ≤ (∑ t ∈ range (S.card-1), (D+1-(t+2).choose 2)) ∧ ∃ q, ∀ p ∈ S, act δ w p = q := by
  have aux (s : ℕ) (A : Finset (Fin n)) (e : A.card = s) (ha : A.Nonempty)
      (i : Fin c) (hi : ∀ p ∈ A, f p = i) :
      ∃ w : List (Fin k),
        w.length ≤ (∑ t ∈ range (A.card-1), (D+1-(t+2).choose 2)) ∧ ∃ q, ∀ p ∈ A, act δ w p = q := by
    induction s using Nat.strongRecOn generalizing A i with
    | ind s ih =>
      by_cases h1 : A.card = 1
      · obtain ⟨x, hx⟩ := card_eq_one.mp h1
        refine ⟨[], Nat.zero_le _, x, ?_⟩
        intro p hp
        change p = x
        exact mem_singleton.mp (hx ▸ hp : p ∈ ({x} : Finset (Fin n)))
      have hpos := card_pos.mpr ha
      have h2 : 2 ≤ A.card := by omega
      obtain ⟨u, hu, drop⟩ := step A h2 i hi
      let B := A.image (act δ u)
      change B.card < A.card at drop
      have hB : B.Nonempty := ha.image _
      obtain ⟨x, hx⟩ := ha
      have block : ∀ p ∈ B, f p = f (act δ u x) := by
        intro p hp
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
        exact pair_class δ f hf u z x ((hi z hz).trans (hi x hx).symm)
      obtain ⟨v, hv, q, hq⟩ := ih _ (drop.trans_eq e) B rfl hB _ block
      refine ⟨u ++ v, ?_, q, ?_⟩
      · have subset : range (B.card-1) ⊆ range (A.card-2) := range_mono (by omega)
        rw [List.length_append, Nat.add_comm u.length, show A.card-1 = (A.card-2)+1 by omega,
          sum_range_succ, Nat.sub_add_cancel h2]
        refine Nat.add_le_add (hv.trans ?_) (by omega)
        exact sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)
      · intro p hp
        have h := hq _ (mem_image_of_mem (act δ u) hp)
        simpa only [act, List.foldl_append] using h
  exact aux _ S rfl hs j hj

lemma sum_cost_le (b W : ℕ) :
    (∑ t ∈ range (b-1), (W+1-(t+2).choose 2)) ≤ (b-1)*W := by
  calc
    _ ≤ ∑ _t ∈ range (b-1), W := by
      apply sum_le_sum
      intro t _
      have hp : 0 < (t+2).choose 2 := Nat.choose_pos (by omega)
      omega
    _ = (b-1)*W := by simp only [sum_const, card_range, Nat.nsmul_eq_mul]

/-- Each block acts through any representative. The quotient inherits
reset words and strong connectivity by projecting runs. -/
lemma quotient_aut {n k c : ℕ} (δ : Aut n k) (hr : ∃ w q, ∀ p, act δ w p = q)
    (hc : ∀ p q, ∃ w, act δ w p = q) (f : Fin n → Fin c) (sur : Function.Surjective f)
    (hf : ∀ p q a, f p = f q → f (δ p a) = f (δ q a)) :
    ∃ τ : Aut c k, (∃ w q, ∀ p, act τ w p = q) ∧ (∀ p q, ∃ w, act τ w p = q) ∧
      ∀ w p, f (act δ w p) = act τ w (f p) := by
  let r (q : Fin c) := Classical.choose (sur q)
  have rep (q : Fin c) : f (r q) = q := Classical.choose_spec (sur q)
  let τ : Aut c k := fun q a => f (δ (r q) a)
  have step (p : Fin n) (a : Fin k) : f (δ p a) = τ (f p) a :=
    hf p (r (f p)) a (rep (f p)).symm
  have run (w : List (Fin k)) (p : Fin n) : f (act δ w p) = act τ w (f p) := by
    induction w generalizing p with
    | nil => rfl
    | cons a w ih =>
      change f (act δ w (δ p a)) = act τ w (τ (f p) a)
      rw [ih, step]
  refine ⟨τ, ?_, ?_, run⟩
  · obtain ⟨w,q,hw⟩ := hr
    refine ⟨w,f q,?_⟩
    intro p
    obtain ⟨x,rfl⟩ := sur p
    rw [← run, hw]
  · intro p q
    obtain ⟨w,hw⟩ := hc (r p) (r q)
    exact ⟨w, by simpa only [run, rep] using congrArg f hw⟩

-- A shortest word reaching the target set visits a distinct state outside
-- the set at each proper prefix. A repeated visit would give a removable loop.
lemma reach_set {n k : ℕ} (δ : Aut n k) (hc : ∀ p q, ∃ w, act δ w p = q)
    (x : Fin n) (good : Fin n → Prop) [DecidablePred good] (h : ∃ y, good y) :
    ∃ w : List (Fin k), w.length ≤ (univ.filter fun p => ¬ good p).card ∧ good (act δ w x) := by
  classical
  have ex : ∃ d : ℕ, ∃ w : List (Fin k), w.length = d ∧ good (act δ w x) := by
    obtain ⟨y, hy⟩ := h
    obtain ⟨u, hu⟩ := hc x y
    exact ⟨u.length, u, rfl, hu.symm ▸ hy⟩
  obtain ⟨w, hw, hgood⟩ := Nat.find_spec ex
  have least (v : List (Fin k)) (hv : good (act δ v x)) : w.length ≤ v.length := by
    rw [hw]
    exact Nat.find_min' ex ⟨v, rfl, hv⟩
  let visit := fun i : ℕ => act δ (w.take i) x
  have distinct (i j : ℕ) (hij : i < j) (hj : j < w.length)
      (he : visit i = visit j) : False := by
    change act δ (w.take i) x = act δ (w.take j) x at he
    have splice : good (act δ (w.take i ++ w.drop j) x) := by
      rw [pair_append, he, ← pair_append, List.take_append_drop]
      exact hgood
    have hshort := least (w.take i ++ w.drop j) splice
    rw [List.length_append, List.length_take, List.length_drop] at hshort
    omega
  have count : (range w.length).card ≤ (univ.filter fun p => ¬ good p).card := by
    apply card_le_card_of_injOn visit
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro hg
      have hi' := mem_range.mp hi
      have hshort := least (w.take i) hg
      rw [List.length_take] at hshort
      omega
    · intro i hi j hj he
      rcases lt_trichotomy i j with lt | eq | gt
      · exact (distinct i j lt (mem_range.mp hj) he).elim
      · exact eq
      · exact (distinct j i gt (mem_range.mp hi) he.symm).elim
  rw [card_range] at count
  exact ⟨w, count, hgood⟩

/-- Lift a short reset of the quotient and squeeze a chosen block. -/
lemma quotient_lift {n k c : ℕ} (δ : Aut n k) (hr : ∃ w q, ∀ p, act δ w p = q)
    (hc : ∀ p q, ∃ w, act δ w p = q) (f : Fin n → Fin c) (sur : Function.Surjective f)
    (hf : ∀ p q a, f p = f q → f (δ p a) = f (δ q a)) (j : Fin c)
    (ih : ∀ τ : Aut c k, (∃ w q, ∀ p, act τ w p = q) →
      (∀ p q, ∃ w, act τ w p = q) →
      ∃ w : List (Fin k), w.length ≤ (c-1)^2 ∧ ∃ q, ∀ p, act τ w p = q) :
    let d := fun i => (univ.filter fun p => f p = i).card
    let W := ∑ i, (d i).choose 2
    ∃ w : List (Fin k), w.length ≤ (c-1)^2 + (univ.filter fun i => ¬ (d i ≤ d j)).card +
      (∑ t ∈ range (d j-1), (W+1-(t+2).choose 2)) ∧ ∃ q, ∀ p, act δ w p = q := by
  intro d W
  obtain ⟨τ,tr,tc,sim⟩ := quotient_aut δ hr hc f sur hf
  obtain ⟨u,lu,r,hu⟩ := ih τ tr tc
  obtain ⟨v,lv,hv⟩ := reach_set τ tc r (fun i => d i ≤ d j) ⟨j,le_rfl⟩
  let z := act τ v r
  let S := univ.filter fun p => f p = z
  obtain ⟨p,hp⟩ := sur z
  have hs : S.Nonempty := ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  obtain ⟨w,lw,q,hw⟩ := block_compress δ f hf (first_drop δ hr f hf) S hs z
    (fun _ h => (mem_filter.mp h).2)
  refine ⟨(u ++ v) ++ w, ?_, q, ?_⟩
  · rw [List.length_append, List.length_append]
    refine Nat.add_le_add (Nat.add_le_add lu lv) (lw.trans ?_)
    have hS : S.card ≤ d j := hv
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le_sub_right hS 1))
      (fun _ _ _ => Nat.zero_le _)
  · intro x
    rw [pair_append]
    apply hw
    exact mem_filter.mpr ⟨mem_univ _, by rw [sim, pair_append, hu]⟩

private lemma rank_one_iff {n k : ℕ} (δ : Aut n k) (hn : 2 ≤ n) (w : List (Fin k)) :
    rank δ w = 1 ↔ ∃ q, ∀ p, act δ w p = q := by
  unfold rank
  rw [card_eq_one]
  constructor
  · rintro ⟨q,h⟩
    refine ⟨q, fun p => mem_singleton.mp ?_⟩
    rw [← h]
    exact mem_image_of_mem _ (mem_univ p)
  · rintro ⟨q,h⟩
    refine ⟨q, Subset.antisymm ?_ ?_⟩
    · intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact mem_singleton.mpr (h x)
    · intro y hy
      exact mem_image.mpr ⟨⟨0,by omega⟩, mem_univ _, (h _).trans (mem_singleton.mp hy).symm⟩

/-- With a single block the cost W becomes the usual number of pairs. -/
lemma finish_low {n k : ℕ} (δ : Aut n k) (hn : 2 ≤ n)
    (hr : ∃ w q, ∀ p, act δ w p = q)
    (u : List (Fin k)) (hu : 2*u.length ≤ (n-1)*(n-2)) (hd : rank δ u ≤ 2) :
    ∃ w : List (Fin k), w.length ≤ (n-1)^2 ∧ ∃ q, ∀ p, act δ w p = q := by
  let f : Fin n → Fin 1 := fun _ => 0
  have hf : ∀ p q a, f p = f q → f (δ p a) = f (δ q a) := fun _ _ _ _ => rfl
  let S := univ.image (act δ u)
  have hs : S.Nonempty :=
    ⟨act δ u ⟨0,by omega⟩, mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨w,lw,q,hw⟩ := block_compress δ f hf (first_drop δ hr f hf) S hs 0 (fun _ _ => rfl)
  have total : (∑ i, (univ.filter fun p => f p = i).card.choose 2) = n.choose 2 := by
    rw [Fintype.sum_unique]
    have eq : univ.filter (fun p => f p = (default : Fin 1)) = univ :=
      filter_true_of_mem fun _ _ => Subsingleton.elim _ _
    rw [eq, card_fin]
  rw [total] at lw
  have simple := lw.trans (sum_cost_le (S.card) (n.choose 2))
  change S.card ≤ 2 at hd
  have cost : w.length ≤ n.choose 2 :=
    simple.trans ((Nat.mul_le_mul_right _ (show S.card - 1 ≤ 1 by omega)).trans_eq (one_mul _))
  refine ⟨u ++ w, ?_, q, fun p => (pair_append δ u w p).trans (hw _ (mem_image_of_mem _ (mem_univ p)))⟩
  rw [List.length_append]
  apply low_budget hn hu
  rw [Nat.choose_two_right] at cost
  omega

/-- Failure of the refined test forces large blocks and a large ambient automaton. -/
lemma expensive {n c : ℕ} (f : Fin n → Fin c) (hc : 2 ≤ c) (hcn : c < n)
    (sur : Function.Surjective f) :
    let d := fun j => (univ.filter fun p => f p = j).card
    let W := ∑ i, (d i).choose 2
    (∀ j, (n-1)^2 < (c-1)^2 + (univ.filter fun i => ¬ (d i ≤ d j)).card +
      (∑ t ∈ range (d j-1), (W+1-(t+2).choose 2))) →
    13 ≤ n ∧ ∀ j, 4 ≤ d j := by
  intro d W cost
  let j : Fin c := ⟨0,by omega⟩
  obtain ⟨i,_,hi⟩ := exists_min_image univ d ⟨j, mem_univ _⟩
  have bound (k : Fin c) : d i ≤ d k := hi k (mem_univ _)
  have hp : 1 ≤ d i := by
    obtain ⟨x,hx⟩ := sur i
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have ⟨ht,hw⟩ := weight_bound f hc hp bound
  have ⟨hl,hz⟩ := larger_blocks f i bound
  have h4 : 4 ≤ d i := by
    by_contra h
    apply (cost i).not_ge
    apply le_trans (Nat.add_le_add (Nat.add_le_add_left hl _) (sum_cost_le (d i) W))
    exact small_budget (b := d i) hc hcn hp (by omega) ht hw
  refine ⟨?_, fun k => h4.trans (bound k)⟩
  by_contra h
  exact (cost i).not_ge (twelve (b := d i) hc ht h4 (by omega) hw hl hz (split_weight f i))

private lemma sufficient (h1 : H1) (h2 : H2) (n k : ℕ) (δ : Aut n k) (hn : 2 ≤ n)
    (hr : ∃ w q, ∀ p, act δ w p = q) (hc : ∀ p q, ∃ w, act δ w p = q) :
    ∃ w : List (Fin k), w.length ≤ (n-1)^2 ∧ ∃ q, ∀ p, act δ w p = q := by
  classical
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_contra bad
    have late (w : List (Fin k)) (hw : 2*w.length ≤ (n-1)*(n-2)) : 3 ≤ rank δ w := by
      by_contra h
      exact bad (finish_low δ hn hr w hw (by omega))
    by_cases part : ∃ (c : ℕ) (f : Fin n → Fin c), 2 ≤ c ∧ c < n ∧ Function.Surjective f ∧
        ∀ p q a, f p = f q → f (δ p a) = f (δ q a)
    · have needed (c : ℕ) (f : Fin n → Fin c) (h2c : 2 ≤ c) (hcn : c < n)
          (sur : Function.Surjective f)
          (hf : ∀ p q a, f p = f q → f (δ p a) = f (δ q a)) :
          let d := fun j => (univ.filter fun p => f p = j).card
          let W := ∑ i, (d i).choose 2
          13 ≤ n ∧ ∀ j, 4 ≤ d j ∧ (n-1)^2 < (c-1)^2 + (univ.filter fun i => ¬ (d i ≤ d j)).card +
            (∑ t ∈ range (d j-1), (W+1-(t+2).choose 2)) := by
        intro d W
        have cost (j : Fin c) : (n-1)^2 < (c-1)^2 + (univ.filter fun i => ¬ (d i ≤ d j)).card +
            (∑ t ∈ range (d j-1), (W+1-(t+2).choose 2)) := by
          obtain ⟨w,hw,hq⟩ := quotient_lift δ hr hc f sur hf j (fun τ => ih c hcn τ h2c)
          exact Nat.lt_of_not_ge fun h => bad ⟨w, hw.trans h, hq⟩
        have ⟨big,hb⟩ := expensive f h2c hcn sur cost
        exact ⟨big,fun j => ⟨hb j,cost j⟩⟩
      have big : 13 ≤ n := by
        obtain ⟨c,f,hc',hcn,sur,hf⟩ := part
        exact (needed c f hc' hcn sur hf).1
      exact bad (h2 n k δ big hr hc late part
        (fun c f hc' hcn sur hf => (needed c f hc' hcn sur hf).2))
    · exact bad (h1 n k δ hn hr hc late part)

theorem main : H1 → H2 → OMA.R_sync_rank_conjecture_R2.H1 := by
  intro h1 h2 n k δ m _ hm hn hc _ _
  obtain ⟨w,hw,hq⟩ := sufficient h1 h2 n k δ hn ⟨m, (rank_one_iff δ hn m).mp hm⟩ hc
  exact ⟨w, ((rank_one_iff δ hn w).mpr hq).trans hm.symm, by rwa [hm]⟩

end OMA.R_sync_rank_conjecture_R2_H1_R1
