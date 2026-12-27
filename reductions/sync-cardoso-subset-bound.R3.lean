import OMAStatements.S_sync_cardoso_subset_bound
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cardoso's subset bound via the strongly connected reset targets

Credit: @remuonageru
Source: https://arxiv.org/abs/2608.24245 section 2.4, Conjecture 9.

Only proper sets of at least three states in strongly connected automata remain.
Let q = floor((n-1)/s). A drop of d states earns at least d*q*(q+1)
letters in the target bound. We can therefore exclude any subset for which
one word achieves such a drop within this cost. At q = 1 the two ceilings
disappear. The full set admits a separate initial drop of cost one.

For arbitrary automata we first enter the closed set of possible reset
targets, using a triangular number of letters. The change of the bound in
the ambient dimension pays for this prefix, even when the new subset has
only two states. Singleton images are handled separately.
-/

namespace OMA.R_sync_cardoso_subset_bound_R3
open OMA.S_sync_cardoso_subset_bound Finset

/-- The large proper subsets. Here q = 1 and the correction is 2*(n-s)-1. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), (∃ w, Reset δ w) →
    (∀ p q, ∃ w, act δ w p = q) →
    ∀ S : Finset (Fin n), 3 ≤ S.card → S.card < n → n ≤ 2*S.card →
    (∀ u : List (Fin k), (S.image (act δ u)).card < S.card →
      (S.card - (S.image (act δ u)).card) * 2 < u.length) →
    ∃ w : List (Fin k), w.length + (2*(n-S.card)-1) ≤ (n-1)^2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q

/-- The smaller proper subsets. Here q is at least two. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), (∃ w, Reset δ w) →
    (∀ p q, ∃ w, act δ w p = q) →
    ∀ S : Finset (Fin n), 3 ≤ S.card → 2*S.card < n →
    let s := S.card
    let r := ceilDiv (n-s) s
    (∀ u : List (Fin k), (S.image (act δ u)).card < s →
      (s - (S.image (act δ u)).card) * (r * (r+1)) < u.length) →
    ∃ w : List (Fin k), w.length + r * (2*n - s * ceilDiv n s - 1) ≤ (n-1)^2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q

lemma pen_ceils {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    ceilDiv (n - s) s = (n - 1) / s ∧ ceilDiv n s = (n - 1) / s + 1 := by
  unfold ceilDiv
  rw [Nat.sub_add_cancel hsn, show n + s - 1 = n - 1 + s by omega, Nat.add_div_right _ hs]
  exact ⟨rfl, rfl⟩

-- At a fixed quotient the change from s to t is exactly linear.
private lemma pen_shift {n s t q : ℕ} (hts : t ≤ s) (hb : s * (q + 1) + 1 ≤ 2 * n) :
    q * (2 * n - s * (q + 1) - 1) + (s - t) * (q * (q + 1)) =
      q * (2 * n - t * (q + 1) - 1) := by
  have hd := Nat.mul_le_mul_right (q + 1) hts
  have he : 2 * n - s * (q + 1) - 1 + (s - t) * (q + 1) =
      2 * n - t * (q + 1) - 1 := by
    rw [Nat.sub_mul]
    omega
  rw [← he, Nat.mul_add q _ ((s - t) * (q + 1)), Nat.mul_left_comm q (s - t)]

-- When q < p, the p - q extra copies pay for the smaller second factor.
private lemma pen_peak {n t q p : ℕ} (hn : 1 ≤ n) (htn : t ≤ n)
    (hqp : q ≤ p) (hp : t * p ≤ n - 1) :
    q * (2 * n - t * (q + 1) - 1) ≤ p * (2 * n - t * (p + 1) - 1) := by
  by_cases he : q = p
  · rw [he]
  have htq := Nat.mul_le_mul_left t (show q + 1 ≤ p by omega)
  rw [Nat.mul_succ] at htq
  have hd : 2 * n - t * (q + 1) - 1 =
      2 * n - t * (p + 1) - 1 + t * (p - q) := by
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_sub]
    omega
  have hpay : t * q ≤ 2 * n - t * (p + 1) - 1 := by
    rw [Nat.mul_succ]
    omega
  calc
    _ = q * (2 * n - t * (p + 1) - 1) + (p - q) * (t * q) := by
      rw [hd, Nat.mul_add, ← Nat.mul_assoc q t (p - q), Nat.mul_comm (q * t) (p - q),
        Nat.mul_comm q t]
    _ ≤ q * (2 * n - t * (p + 1) - 1) + (p - q) * (2 * n - t * (p + 1) - 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left (p - q) hpay) _
    _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le hqp]

lemma penalty_mono {n s t : ℕ} (ht : 1 ≤ t) (hts : t ≤ s) (hs : s ≤ n) :
    ceilDiv (n - s) s * (2 * n - s * ceilDiv n s - 1) +
      (s - t) * (ceilDiv (n - s) s * (ceilDiv (n - s) s + 1)) ≤
    ceilDiv (n - t) t * (2 * n - t * ceilDiv n t - 1) := by
  have htn := hts.trans hs
  obtain ⟨hq, hqs⟩ := pen_ceils (ht.trans hts) hs
  obtain ⟨hp, hpt⟩ := pen_ceils ht htn
  have hb : s * ((n - 1) / s + 1) + 1 ≤ 2 * n := by
    have h := Nat.mul_div_le (n - 1) s
    rw [Nat.mul_succ]
    omega
  rw [hq, hqs, hp, hpt, pen_shift hts hb]
  exact pen_peak (ht.trans htn) htn (Nat.div_le_div_left hts ht) (Nat.mul_div_le (n - 1) t)

/-- The first penalty factor is the quotient of n - 1 by t.
The final equality also checks that the second factor does not truncate. -/
private lemma ent_factors {n t : ℕ} (ht : 2 ≤ t) (htn : t ≤ n) :
    t * ceilDiv (n - t) t < n ∧ n ≤ t * (ceilDiv (n - t) t + 1) ∧
    (2*n - t * ceilDiv n t - 1) + t * (ceilDiv (n - t) t + 1) + 1 = 2*n := by
  have hp : 0 < t := by omega
  have first : ceilDiv (n - t) t = (n - 1) / t := by
    rw [ceilDiv, Nat.sub_add_cancel htn]
  have full : ceilDiv n t = (n - 1) / t + 1 := by
    rw [ceilDiv, show n + t - 1 = n - 1 + t by omega, Nat.add_div_right _ hp]
  rw [first, full, Nat.mul_add, Nat.mul_one]
  have := Nat.div_add_mod (n - 1) t
  have := Nat.mod_lt (n - 1) hp
  omega

/-- With penalty factors (q,u) at n and (r,v) at n+1, the increase is
2q inside a quotient interval and 2q+1 at its right endpoint. -/
private lemma ent_growth {n t q r u v : ℕ} (ht : 2 ≤ t)
    (hq : t*q < n) (hq' : n ≤ t*(q+1)) (hu : u + t*(q+1) + 1 = 2*n)
    (hr : t*r < n+1) (hr' : n+1 ≤ t*(r+1)) (hv : v + t*(r+1) + 1 = 2*(n+1)) :
    r*v + 1 ≤ q*u + n := by
  by_cases jump : q < r
  · have step := Nat.mul_le_mul_left t (show q + 1 ≤ r from jump)
    have boundary : t * (q+1) = n := by omega
    have eq : r = q+1 := by
      have le : t*r ≤ t*(q+1) := by omega
      exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left le (by omega)) jump
    subst r
    rw [Nat.mul_add t (q+1) 1, Nat.mul_one] at hv
    have balance : v + t = u + 2 := by omega
    have prod : (q+1)*v + n = q*u + u + 2*(q+1) := by
      calc
        _ = (q+1)*(v+t) := by rw [Nat.mul_add, Nat.mul_comm (q+1) t, boundary]
        _ = _ := by rw [balance]; ring
    have cost := Nat.mul_le_mul_right (q+1) ht
    omega
  · have eq : r = q := by
      by_contra hne
      have step := Nat.mul_le_mul_left t (show r+1 ≤ q by omega)
      omega
    subst r
    have balance : v = u+2 := by omega
    have prod : q*v = q*u + 2*q := by rw [balance]; ring
    have cost := Nat.mul_le_mul_right q ht
    omega

/-- Each step n → n+1 adds at least n to the allowed length. This pays
the increasing triangular cost of entering a closed set of size m. -/
lemma penalty_entry {n m t : ℕ} (ht : 2 ≤ t) (htm : t ≤ m) (hm : m ≤ n) :
    2*(ceilDiv (n-t) t * (2*n - t * ceilDiv n t - 1)) + 2*(m-1)^2 + (n-m)*(n-m+1) ≤
      2*(n-1)^2 + 2*(ceilDiv (m-t) t * (2*m - t * ceilDiv m t - 1)) := by
  induction n, hm using Nat.le_induction with
  | base => simp [Nat.add_comm]
  | succ n hn ih =>
    obtain ⟨hq, hq', hu⟩ := ent_factors ht (htm.trans hn)
    obtain ⟨hr, hr', hv⟩ := ent_factors ht (show t ≤ n+1 by omega)
    have step := ent_growth ht hq hq' hu hr hr' hv
    have square : (n+1-1)^2 = (n-1)^2 + 2*(n-1) + 1 := by
      rw [show n+1-1 = n-1+1 by omega]
      ring
    have triangle : (n+1-m)*(n+1-m+1) = (n-m)*(n-m+1) + 2*(n-m+1) := by
      rw [show n+1-m = n-m+1 by omega]
      ring
    omega

-- Prefix image argument, also noted in the desk note of 25 Dec 2026, 12:35 UTC.
-- Source: https://lefttosolve.com/cs/p/sync-cardoso-subset-bound
private lemma pair_append {n k : ℕ} (δ : Aut n k) (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p = act δ v (act δ u p) := by
  simp only [act, List.foldl_append]

-- The proper prefixes of a shortest merging word have distinct two-element images.
lemma pair_bound {n k : ℕ} (δ : Aut n k) (hr : ∃ w, Reset δ w)
    (S : Finset (Fin n)) (hs : S.card = 2) :
    ∃ w : List (Fin k), 2*w.length ≤ n*(n-1) ∧ ∃ q, ∀ p ∈ S, act δ w p = q := by
  classical
  have ex : ∃ d : ℕ, ∃ w : List (Fin k), w.length = d ∧ ∃ q, ∀ p ∈ S, act δ w p = q := by
    obtain ⟨u, q, hu⟩ := hr
    exact ⟨u.length, u, rfl, q, fun p _ => hu p⟩
  obtain ⟨w, hw, q, hq⟩ := Nat.find_spec ex
  have least (v : List (Fin k)) (hv : ∃ r, ∀ p ∈ S, act δ v p = r) : w.length ≤ v.length := by
    rw [hw]
    exact Nat.find_min' ex ⟨v, rfl, hv⟩
  let F := fun i : ℕ => S.image (act δ (w.take i))
  have two (i : ℕ) (hi : i < w.length) : (F i).card = 2 := by
    have hle : (F i).card ≤ 2 := card_image_le.trans hs.le
    by_contra hne
    have hone : (F i).card ≤ 1 := by omega
    obtain ⟨r, hrS⟩ := card_pos.mp (show 0 < S.card by omega)
    have hshort := least (w.take i) ⟨act δ (w.take i) r, fun p hp =>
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
    have hshort := least (w.take i ++ w.drop j) ⟨q, merge⟩
    rw [List.length_append, List.length_take, List.length_drop] at hshort
    omega
  have count : (range w.length).card ≤ (powersetCard 2 (univ : Finset (Fin n))).card := by
    apply card_le_card_of_injOn F
    · intro i hi
      exact mem_powersetCard_univ.mpr (two i (mem_range.mp hi))
    · intro i hi j hj he
      rcases lt_trichotomy i j with lt | eq | gt
      · exact (distinct i j lt (mem_range.mp hj) he).elim
      · exact eq
      · exact (distinct j i gt (mem_range.mp hi) he.symm).elim
  rw [card_range, card_powersetCard, card_fin, Nat.choose_two_right] at count
  exact ⟨w, by omega, q, hq⟩

/-- If every letter preserved the full state set, then every word would
preserve it, including a reset word. -/
private lemma shrink {n k : ℕ} (δ : Aut n k) (hr : ∃ w, Reset δ w)
    (S : Finset (Fin n)) (hs : S.card = n) (hn : 2 ≤ n) :
    ∃ a : Fin k, (S.image (act δ [a])).card < n := by
  apply Classical.byContradiction
  intro h
  have full := S.eq_univ_of_card (hs.trans (Fintype.card_fin n).symm)
  have letter (a : Fin k) : S.image (act δ [a]) = S := by
    have ha : n ≤ (S.image (act δ [a])).card := le_of_not_gt fun ht => h ⟨a,ht⟩
    have he : (S.image (act δ [a])).card = n := le_antisymm (card_image_le.trans hs.le) ha
    exact ((S.image (act δ [a])).eq_univ_of_card
      (he.trans (Fintype.card_fin n).symm)).trans full.symm
  have word (w : List (Fin k)) : S.image (act δ w) = S := by
    induction w with
    | nil => exact image_id
    | cons a w ih =>
      calc
        _ = (S.image (act δ [a])).image (act δ w) := by rw [image_image]; rfl
        _ = S := by rw [letter a, ih]
  obtain ⟨w,q,hw⟩ := hr
  have small : S ⊆ {q} := by
    intro p hp
    rw [← word w] at hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact mem_singleton.mpr (hw x)
  have bound := card_le_card small
  rw [hs, card_singleton] at bound
  exact (Nat.not_succ_le_self 1) (hn.trans bound)

/-- The possible reset targets form a closed subsystem. Every state of
this subsystem is itself the target of a word resetting the subsystem. -/
lemma core {n k : ℕ} (δ : Aut n k) (hr : ∃ w, Reset δ w) :
    ∃ (C : Finset (Fin n)) (e : Fin C.card ≃ ↥C) (τ : Aut C.card k),
      (∀ p ∈ C, ∀ a, δ p a ∈ C) ∧ (∃ w, ∀ x, act δ w x ∈ C) ∧
      (∃ v, Reset τ v) ∧ (∀ p q, ∃ w, act τ w p = q) ∧
      ∀ w p, (e (act τ w p)).val = act δ w (e p).val := by
  classical
  let C := univ.filter (fun q : Fin n => ∃ w, ∀ p, act δ w p = q)
  have mem (q : Fin n) : q ∈ C ↔ ∃ w, ∀ p, act δ w p = q := by
    simp [C]
  have closed : ∀ p ∈ C, ∀ a, δ p a ∈ C := by
    intro p hp a
    obtain ⟨w,hw⟩ := (mem p).mp hp
    refine (mem _).mpr ⟨w ++ [a], ?_⟩
    intro x
    unfold act
    rw [List.foldl_append]
    exact congrArg (fun q => δ q a) (hw x)
  let e : Fin C.card ≃ ↥C := C.equivFin.symm
  let τ : Aut C.card k := fun p a => e.symm ⟨δ (e p).val a, closed _ (e p).property a⟩
  have sim (w : List (Fin k)) (p : Fin C.card) :
      (e (act τ w p)).val = act δ w (e p).val := by
    induction w generalizing p with
    | nil => rfl
    | cons a w ih =>
      change (e (act τ w (τ p a))).val = act δ w (δ (e p).val a)
      rw [ih]
      simp only [τ, Equiv.apply_symm_apply]
  have target (q : Fin C.card) : ∃ w, ∀ p, act τ w p = q := by
    obtain ⟨w,hw⟩ := (mem _).mp (e q).property
    refine ⟨w, fun p => e.injective (Subtype.ext ?_)⟩
    exact (sim w p).trans (hw (e p).val)
  obtain ⟨w,q,hw⟩ := hr
  have hq : q ∈ C := (mem _).mpr ⟨w,hw⟩
  obtain ⟨v,hv⟩ := target (e.symm ⟨q,hq⟩)
  refine ⟨C,e,τ,closed,⟨w,?_⟩,⟨v,_,hv⟩,?_,sim⟩
  · intro x
    rwa [hw]
  · intro p r
    obtain ⟨u,hu⟩ := target r
    exact ⟨u,hu p⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/643ee048f43bf92f56fb06e7c8c2950445c20655/reductions/sync-rank-conjecture.R2.lean (via LTS Wiki)
-- Entry into a closed subsystem, adapted from sync-rank-conjecture.R2.
private lemma enter_images {n k : ℕ} (δ : Aut n k) (S : Finset (Fin n)) (u v : List (Fin k)) :
    S.image (act δ (u ++ v)) = (S.image (act δ u)).image (act δ v) := by
  rw [image_image]
  exact congrArg (fun f => S.image f) (funext (pair_append δ u v))

private lemma enter_stays {n k : ℕ} {δ : Aut n k} {S : Finset (Fin n)}
    (h : ∀ p ∈ S, ∀ a, δ p a ∈ S) (w : List (Fin k)) :
    S.image (act δ w) ⊆ S := by
  apply image_subset_iff.mpr
  intro x hx
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih _ (h x hx a)

-- Grow the forward ball from all current outside states until it hits S.
private lemma enter_hit {n k : ℕ} {δ : Aut n k} {S : Finset (Fin n)} {m : List (Fin k)}
    (hm : ∀ x, act δ m x ∈ S) (A : Finset (Fin n))
    (ha : A.Nonempty) (ha' : A ⊆ univ \ S) :
    ∃ x ∈ A, ∃ w, act δ w x ∈ S ∧ w.length + A.card ≤ (univ \ S).card + 1 := by
  classical
  let B := fun i : ℕ => univ.filter fun y =>
    ∃ x ∈ A, ∃ w, act δ w x = y ∧ w.length ≤ i
  have start : A ⊆ B 0 := fun x hx =>
    mem_filter.mpr ⟨mem_univ _, x, hx, [], rfl, le_rfl⟩
  let t := (univ \ S).card
  by_contra bad
  have outside (i : ℕ) (hi : i + A.card ≤ t + 1) : B i ⊆ univ \ S := by
    intro y hy
    obtain ⟨_, x, hx, w, rfl, hw⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => bad ⟨x, hx, w, h, by omega⟩⟩
  have grow (i : ℕ) (hi : i + A.card ≤ t + 1) : i + A.card ≤ (B i).card := by
    induction i with
    | zero => simpa using card_le_card start
    | succ i reci =>
      have sub : B i ⊆ B (i+1) := by
        intro y hy
        obtain ⟨_, x, hx, w, eq, hw⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_univ _, x, hx, w, eq, by omega⟩
      have strict : (B i).card < (B (i+1)).card := by
        apply card_lt_card
        refine ⟨sub, fun back => ?_⟩
        have cl : ∀ p ∈ B i, ∀ a, δ p a ∈ B i := by
          intro y hy a
          obtain ⟨_, x, hx, w, rfl, hw⟩ := mem_filter.mp hy
          apply back
          exact mem_filter.mpr ⟨mem_univ _, x, hx, w ++ [a], pair_append δ w [a] x, by simp [hw]⟩
        obtain ⟨x, hx⟩ := ha
        have bx : x ∈ B i := mem_filter.mpr ⟨mem_univ _, x, hx, [], rfl, Nat.zero_le _⟩
        exact (mem_sdiff.mp (outside i (by omega)
          (enter_stays cl m (mem_image_of_mem _ bx)))).2 (hm x)
      have := reci (by omega)
      omega
  have ha0 : A.card ≤ t := card_le_card ha'
  have hi : t + 1 - A.card + A.card ≤ t + 1 := by omega
  have hle : t + 1 - A.card + A.card ≤ t :=
    (grow _ hi).trans (card_le_card (outside _ hi))
  omega

private lemma enter_cost (s b t l : ℕ) (hs : s ≤ t) (hb : b < s) (hl : l + s ≤ t + 1) :
    2*l + (2*t+1)*b + s*s ≤ (2*t+1)*s + b*b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show b + 1 ≤ s from hb)
  nlinarith only [hl, Nat.zero_le (c*d), Nat.zero_le (c*c), Nat.zero_le c]

-- With t states outside C and s of them in the current image, the remaining
-- cost is at most s * (2*t + 1 - s) / 2. Keep all arithmetic in ℕ.
lemma enter {n k : ℕ} (δ : Aut n k) (C : Finset (Fin n))
    (cl : ∀ p ∈ C, ∀ a, δ p a ∈ C) (hm : ∃ w, ∀ x, act δ w x ∈ C) :
    ∃ w, univ.image (act δ w) ⊆ C ∧ 2*w.length ≤ (n-C.card)*(n-C.card+1) := by
  obtain ⟨m, hm⟩ := hm
  let t := (univ \ C).card
  have aux (s : ℕ) (P : Finset (Fin n)) (eq : (P \ C).card = s) :
      ∃ w, P.image (act δ w) ⊆ C ∧ 2*w.length + s*s ≤ (2*t+1)*s := by
    induction s using Nat.strongRecOn generalizing P with
    | ind s ih =>
      by_cases z : s = 0
      · refine ⟨[], ?_, by simp [z]⟩
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        change x ∈ C
        by_contra hn
        have := card_pos.mpr (show (P \ C).Nonempty from ⟨x, mem_sdiff.mpr ⟨hx, hn⟩⟩)
        omega
      have sub : P \ C ⊆ univ \ C := fun x hx =>
        mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
      have st : s ≤ t := by rw [← eq]; exact card_le_card sub
      obtain ⟨x, hx, u, hu, len⟩ := enter_hit hm _ (card_pos.mp (by omega : 0 < (P \ C).card)) sub
      let B := P.image (act δ u)
      have small : (B \ C).card < s := by
        have incl : B \ C ⊆ ((P \ C).erase x).image (act δ u) := by
          intro y hy
          obtain ⟨hB, hn⟩ := mem_sdiff.mp hy
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hB
          have ne : p ≠ x := by rintro rfl; exact hn hu
          exact mem_image.mpr ⟨p, mem_erase.mpr ⟨ne, mem_sdiff.mpr
            ⟨hp, fun h => hn (enter_stays cl u (mem_image_of_mem _ h))⟩⟩, rfl⟩
        rw [← eq]
        exact ((card_le_card incl).trans card_image_le).trans_lt (card_erase_lt_of_mem hx)
      obtain ⟨v, hv, lv⟩ := ih _ small B rfl
      refine ⟨u ++ v, by rw [enter_images]; exact hv, ?_⟩
      rw [List.length_append, Nat.mul_add]
      have := enter_cost s _ t u.length st small (by rw [← eq]; exact len)
      omega
  have ht : t = n - C.card := by
    unfold t
    rw [card_sdiff_of_subset (subset_univ C), card_fin]
  obtain ⟨w, hw, lw⟩ := aux t univ rfl
  refine ⟨w, hw, ?_⟩
  rw [← ht]
  nlinarith only [lw]

private lemma pair_arith {n : ℕ} (hn : 2 ≤ n) :
    n*(n-1) + 2*(ceilDiv (n-2) 2 * (2*n - 2 * ceilDiv n 2 - 1)) = 2*(n-1)^2 := by
  let d := (n-2)/2
  have split : n = 2*d+2 ∨ n = 2*d+3 := by unfold d; omega
  rcases split with h | h
  · have a : ceilDiv (n-2) 2 = d := by unfold ceilDiv; omega
    have b : 2*n - 2 * ceilDiv n 2 - 1 = 2*d+1 := by unfold ceilDiv; omega
    rw [a, b, show n-1 = 2*d+1 by omega, h]
    ring
  · have a : ceilDiv (n-2) 2 = d+1 := by unfold ceilDiv; omega
    have b : 2*n - 2 * ceilDiv n 2 - 1 = 2*d+1 := by unfold ceilDiv; omega
    rw [a, b, show n-1 = 2*d+2 by omega, h]
    ring

private lemma singleton_bound {n k : ℕ} (δ : Aut n k) (S : Finset (Fin n))
    (hs : S.card = 1) :
    ∃ w : List (Fin k), w.length + ceilDiv (n-S.card) S.card *
       (2*n - S.card * ceilDiv n S.card - 1) ≤ (n-1)^2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q := by
  rw [hs]
  obtain ⟨q,hq⟩ := card_eq_one.mp hs
  refine ⟨[], ?_, q, fun p hp => mem_singleton.mp (hq ▸ hp : p ∈ ({q} : Finset (Fin n)))⟩
  rw [List.length_nil, zero_add, show ceilDiv (n-1) 1 = n-1 by unfold ceilDiv; omega,
    show ceilDiv n 1 = n by unfold ceilDiv; omega, one_mul, show 2*n-n-1 = n-1 by omega, sq]

private lemma proper_pos {n t : ℕ} (ht : 1 ≤ t) (hlt : t < n) :
    1 ≤ ceilDiv (n-t) t * (2*n - t * ceilDiv n t - 1) := by
  obtain ⟨h,h'⟩ := pen_ceils ht hlt.le
  rw [h, h', Nat.mul_succ]
  have hl : 1 ≤ (n-1)/t := (Nat.le_div_iff_mul_le ht).mpr (by omega)
  have hu := Nat.mul_div_le (n-1) t
  exact Nat.mul_pos hl (by omega)

private lemma large_ceils {n s : ℕ} (hs : 1 ≤ s) (hlt : s < n) (hl : n ≤ 2*s) :
    ceilDiv (n-s) s = 1 ∧ ceilDiv n s = 2 := by
  obtain ⟨h,h'⟩ := pen_ceils hs hlt.le
  have low : 1 ≤ (n-1)/s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have high : (n-1)/s < 2 := (Nat.div_lt_iff_lt_mul hs).mpr (by omega)
  omega

private lemma connected (h1 : H1) (h2 : H2) {n k : ℕ} (δ : Aut n k)
    (hr : ∃ w, Reset δ w) (hc : ∀ p q, ∃ w, act δ w p = q)
    (S : Finset (Fin n)) (hne : S.Nonempty) :
    ∃ w : List (Fin k), w.length + ceilDiv (n-S.card) S.card *
       (2*n - S.card * ceilDiv n S.card - 1) ≤ (n-1)^2 ∧
      ∃ q, ∀ p ∈ S, act δ w p = q := by
  classical
  have aux (s : ℕ) (S : Finset (Fin n)) (he : S.card = s) (hne : S.Nonempty) :
      ∃ w : List (Fin k), w.length + ceilDiv (n-S.card) S.card *
         (2*n - S.card * ceilDiv n S.card - 1) ≤ (n-1)^2 ∧
        ∃ q, ∀ p ∈ S, act δ w p = q := by
    induction s using Nat.strongRecOn generalizing S with
    | _ s ih =>
      have hs := card_pos.mpr hne
      have hn : S.card ≤ n := by simpa using S.card_le_univ
      by_cases ho : S.card = 1
      · exact singleton_bound δ S ho
      by_cases hp : S.card = 2
      · obtain ⟨w,hw,hw'⟩ := pair_bound δ hr S hp
        refine ⟨w, ?_, hw'⟩
        rw [hp]
        have := pair_arith (n := n) (by omega)
        omega
      have h3 : 3 ≤ S.card := by omega
      let r := ceilDiv (n-S.card) S.card
      have step (u : List (Fin k)) (hl : (S.image (act δ u)).card < S.card)
          (hu : u.length + r * (2*n - S.card * ceilDiv n S.card - 1) ≤
            ceilDiv (n-(S.image (act δ u)).card) (S.image (act δ u)).card *
            (2*n - (S.image (act δ u)).card * ceilDiv n (S.image (act δ u)).card - 1)) :
          ∃ w : List (Fin k), w.length + ceilDiv (n-S.card) S.card *
            (2*n - S.card * ceilDiv n S.card - 1) ≤ (n-1)^2 ∧
            ∃ q, ∀ p ∈ S, act δ w p = q := by
        obtain ⟨v,hv,q,hq⟩ := ih _ (hl.trans_eq he) _ rfl (hne.image _)
        refine ⟨u ++ v, ?_, q, fun p h => (pair_append δ u v p).trans (hq _ (mem_image_of_mem _ h))⟩
        rw [List.length_append]
        unfold r at hu
        omega
      by_cases hall : S.card = n
      · obtain ⟨a,ha⟩ := shrink δ hr S hall (by omega)
        have h := proper_pos (card_pos.mpr (hne.image _)) ha
        apply step [a] (by omega)
        unfold r
        rw [hall, show ceilDiv (n-n) n = 0 by
          rw [(pen_ceils (show 1 ≤ n by omega) le_rfl).1, Nat.div_eq_of_lt (by omega)]]
        simpa only [zero_mul, Nat.add_zero, List.length_singleton] using h
      by_cases early : ∃ u : List (Fin k), (S.image (act δ u)).card < S.card ∧
          u.length ≤ (S.card - (S.image (act δ u)).card) * (r * (r+1))
      · obtain ⟨u,hl,hu⟩ := early
        apply step u hl
        have pay := penalty_mono (card_pos.mpr (hne.image _)) hl.le hn
        unfold r at hu ⊢
        omega
      have late (u : List (Fin k)) (hl : (S.image (act δ u)).card < S.card) :
          (S.card - (S.image (act δ u)).card) * (r * (r+1)) < u.length :=
        Nat.lt_of_not_ge fun h => early ⟨u, hl, h⟩
      by_cases hbig : n ≤ 2*S.card
      · obtain ⟨hq,hq'⟩ := large_ceils hs (by omega : S.card < n) hbig
        rw [hq, hq', one_mul, show 2*n - S.card*2 - 1 = 2*(n-S.card)-1 by omega]
        apply h1 n k δ hr hc S h3 (by omega) hbig
        intro u hu
        have := late u hu
        unfold r at this
        rw [hq] at this
        exact this
      · exact h2 n k δ hr hc S h3 (by omega) late
  exact aux _ S rfl hne

/-- Transfer the budget from a core of size m after an entry word of length a.
The image size t may be smaller than the original size s. -/
private lemma transfer {n m s t a b : ℕ}
    (hs : 2 ≤ s) (hsn : s ≤ n) (ht : 1 ≤ t) (hts : t ≤ s)
    (htm : t ≤ m) (hm : m ≤ n) (ha : 2*a ≤ (n-m)*(n-m+1))
    (hb : b + ceilDiv (m-t) t * (2*m - t * ceilDiv m t - 1) ≤ (m-1)^2) :
    a + b + ceilDiv (n-s) s * (2*n - s * ceilDiv n s - 1) ≤ (n-1)^2 := by
  by_cases ho : t = 1
  · rw [ho, show ceilDiv (m-1) 1 = m-1 by unfold ceilDiv; omega,
      show ceilDiv m 1 = m by unfold ceilDiv; omega, one_mul,
      show 2*m-m-1 = m-1 by omega, ← sq] at hb
    have hp := penalty_mono (show 1 ≤ 2 by omega) hs hsn
    have hpair := pair_arith (hs.trans hsn)
    have hprod : (n-m)*(n-m+1) ≤ n*(n-1) := by
      rw [Nat.mul_comm (n-m)]
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  · have pay := penalty_entry (show 2 ≤ t by omega) htm hm
    have hp := penalty_mono ht hts hsn
    omega

theorem main : H1 → H2 → type_of% @OMA.S_sync_cardoso_subset_bound.main := by
  classical
  intro h1 h2 n k δ hr S hS
  have hs := card_pos.mpr hS
  by_cases ho : S.card = 1
  · exact singleton_bound δ S ho
  obtain ⟨C,e,τ,cl,reach,reset,hc,sim⟩ := core δ hr
  obtain ⟨w,hw,lw⟩ := enter δ C cl reach
  have inside (p : Fin n) : act δ w p ∈ C := hw (mem_image_of_mem _ (mem_univ p))
  let f : Fin n → Fin C.card := fun p => e.symm ⟨act δ w p, inside p⟩
  let T := S.image f
  have hT : T.Nonempty := hS.image f
  obtain ⟨v,hv,q,hq⟩ := connected h1 h2 τ reset hc T hT
  refine ⟨w ++ v, ?_, (e q).val, ?_⟩
  · rw [List.length_append]
    exact transfer (by omega : 2 ≤ S.card) (by simpa using S.card_le_univ)
      (card_pos.mpr hT) card_image_le (by simpa using T.card_le_univ)
      (by simpa using C.card_le_univ) lw hv
  · intro p hp
    have h := sim v (f p)
    rw [hq _ (mem_image_of_mem _ hp)] at h
    rw [pair_append]
    simpa only [f, Equiv.apply_symm_apply] using h.symm

end OMA.R_sync_cardoso_subset_bound_R3
