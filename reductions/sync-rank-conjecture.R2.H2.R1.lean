import OMAReductions.R_sync_rank_conjecture_R2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Minimum rank when n = 2r or n = 2r + 1

Credit: @remuonageru
Source: https://arxiv.org/abs/2511.09703, Introduction.
Source: https://github.com/lefttosolve2/open-math-agents/blob/643ee048f43bf92f56fb06e7c8c2950445c20655/reductions/sync-rank-conjecture.R2.lean (via LTS Wiki)

Write r for the minimum rank and d for the current defect. At least n − 2d
image points have a single preimage. In a strongly connected automaton a
shortest route from these points to a set of size b costs at most 2d+1−b
letters when the sets are disjoint. If b more letters force a drop, the
total fits the difference (d+1)²−d². We also give a version with fibers of
size less than h, which reaches the minimum rank if n < h(r+1).

Under avoidability, every minimum fiber has at least two states. At n = 2r
all fibers have size two, so a single singular letter gives a suitable target.
At n = 2r+1 there is one triple. If every fixed suffix of length at most two
fails, a common triple emerges from the first two rank drops. A target of at
least three states then allows the final merge to depend on the pair reached.
-/

namespace OMA.R_sync_rank_conjecture_R2_H2_R1
open OMA.S_sync_rank_conjecture Finset

/-- Remaining range where a uniform three-preimage guarantee would suffice. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (m : List (Fin k)),
    (∀ v, rank δ m ≤ rank δ v) → 2 ≤ rank δ m →
    2 * (rank δ m + 1) ≤ n → n < 3 * (rank δ m + 1) →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∈ univ.image (act δ v)) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∉ univ.image (act δ v)) →
    (∀ (v : List (Fin k)) (q : Fin n),
      v.length ≤ (univ.filter fun p => act δ v p = q).card →
      ∃ u, (univ.filter fun p => act δ (u ++ v) p = q).card < 3) →
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2

/-- Remaining lower minimum ranks, excluding all sufficient fixed suffixes. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (m : List (Fin k)),
    (∀ v, rank δ m ≤ rank δ v) → 2 ≤ rank δ m →
    3 * (rank δ m + 1) ≤ n →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∈ univ.image (act δ v)) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∉ univ.image (act δ v)) →
    (∀ h : ℕ, 4 ≤ h → n < h * (rank δ m + 1) →
      ∀ (v : List (Fin k)) (q : Fin n),
      v.length ≤ (univ.filter fun p => act δ v p = q).card →
      ∃ u, (univ.filter fun p => act δ (u ++ v) p = q).card < h) →
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2

-- Compare https://github.com/lefttosolve2/open-math-agents/pull/385130
lemma has_drop {n k : ℕ} (δ : Aut n k) (m : List (Fin k))
    (hm : rank δ m < n) : ∃ a : Fin k, rank δ [a] < n := by
  apply Classical.byContradiction
  intro h
  have letter (a : Fin k) : univ.image (act δ [a]) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_fin]
    exact le_of_not_gt (fun ht => h ⟨a, ht⟩)
  have word (w : List (Fin k)) : univ.image (act δ w) = univ := by
    induction w with
    | nil => exact image_id
    | cons a w ih =>
      calc
        _ = (univ.image (act δ [a])).image (act δ w) := by rw [image_image]; rfl
        _ = univ := by rw [letter a, ih]
  unfold rank at hm
  rw [word, card_fin] at hm
  exact lt_irrefl _ hm

lemma low_count {n k h : ℕ} (δ : Aut n k) (u : List (Fin k))
    (hh : 2 ≤ h) (ht : n < h * rank δ u) :
    let L := (univ.image (act δ u)).filter fun p =>
      (univ.filter fun x => act δ u x = p).card < h
    L.Nonempty ∧ 2 * rank δ u ≤ n + L.card := by
  intro L
  let S := univ.image (act δ u)
  let d : Fin n → ℕ := fun p => (univ.filter fun x => act δ u x = p).card
  have hsum : ∑ p ∈ S, d p = n := by
    simpa only [card_univ, Fintype.card_fin, S, d] using
      (card_eq_sum_card_image (act δ u) univ).symm
  constructor
  · by_contra hnone
    have hall (p : Fin n) (hp : p ∈ S) : h ≤ d p := by
      exact Nat.le_of_not_gt fun hlow => hnone ⟨p, mem_filter.mpr ⟨hp, hlow⟩⟩
    have htotal : S.card * h ≤ n := by
      simpa [hsum] using card_nsmul_le_sum S d h hall
    apply ht.not_ge
    rw [Nat.mul_comm]
    exact htotal
  · -- Counting one extra unit for each low fiber brings every contribution to at least two.
    have htwo (p : Fin n) (hp : p ∈ S) : 2 ≤ d p + (if d p < h then 1 else 0) := by
      obtain ⟨x, hx, hxp⟩ := mem_image.mp hp
      have hpos : 0 < d p := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxp⟩⟩
      split <;> omega
    change 2 * S.card ≤ n + (S.filter fun p => d p < h).card
    simpa [sum_add_distrib, hsum, Nat.mul_comm] using
      card_nsmul_le_sum S (fun p => d p + (if d p < h then 1 else 0)) 2 htwo

private lemma br_append {n k : ℕ} (δ : Aut n k) (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p = act δ v (act δ u p) := by
  simp only [act, List.foldl_append]

-- Minimize across all starting points in L. Each interior visit lies
-- outside both endpoint sets, and a repeated visit gives a removable loop.
lemma bridge {n k : ℕ} (δ : Aut n k) (hc : ∀ x y, ∃ w, act δ w x = y)
    (L B : Finset (Fin n)) (hl : L.Nonempty) (hb : B.Nonempty) :
    ∃ x ∈ L, ∃ w : List (Fin k), act δ w x ∈ B ∧
      (w.length = 0 ∨ w.length + L.card + B.card ≤ n + 1) := by
  classical
  have ex : ∃ d : ℕ, ∃ x ∈ L, ∃ w : List (Fin k), w.length = d ∧ act δ w x ∈ B := by
    obtain ⟨x, hx⟩ := hl
    obtain ⟨y, hy⟩ := hb
    obtain ⟨u, hu⟩ := hc x y
    exact ⟨u.length, x, hx, u, rfl, hu.symm ▸ hy⟩
  obtain ⟨x, hx, w, hw, hit⟩ := Nat.find_spec ex
  have least (p) (hp : p ∈ L) (v : List (Fin k)) (hv : act δ v p ∈ B) :
      w.length ≤ v.length := by
    rw [hw]
    exact Nat.find_min' ex ⟨p, hp, v, rfl, hv⟩
  refine ⟨x, hx, w, hit, ?_⟩
  by_cases z : w.length = 0
  · exact Or.inl z
  right
  have dis : Disjoint L B := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact z (Nat.eq_zero_of_le_zero (least p hp [] hp'))
  let visit := fun i : ℕ => act δ (w.take (i + 1)) x
  have distinct (i j : ℕ) (hij : i < j) (hj : j < w.length - 1)
      (he : visit i = visit j) : False := by
    change act δ (w.take (i + 1)) x = act δ (w.take (j + 1)) x at he
    have splice : act δ (w.take (i + 1) ++ w.drop (j + 1)) x ∈ B := by
      rw [br_append, he, ← br_append, List.take_append_drop]
      exact hit
    have short := least x hx _ splice
    rw [List.length_append, List.length_take, List.length_drop] at short
    omega
  have count : (range (w.length - 1)).card ≤ (univ \ (L ∪ B)).card := by
    apply card_le_card_of_injOn visit
    · intro i hi
      have hi' := mem_range.mp hi
      refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
      rcases mem_union.mp h with left | right
      · have tailHit : act δ (w.drop (i + 1)) (visit i) ∈ B := by
          unfold visit
          rw [← br_append, List.take_append_drop]
          exact hit
        have short := least (visit i) left _ tailHit
        rw [List.length_drop] at short
        omega
      · have short := least x hx (w.take (i + 1)) right
        rw [List.length_take] at short
        omega
    · intro i hi j hj he
      rcases lt_trichotomy i j with lt | eq | gt
      · exact (distinct i j lt (mem_range.mp hj) he).elim
      · exact eq
      · exact (distinct j i gt (mem_range.mp hi) he.symm).elim
  rw [card_range] at count
  have total := card_sdiff_add_card_eq_card (subset_univ (L ∪ B))
  rw [card_union_of_disjoint dis, card_fin] at total
  omega

/-- A continuation growing the fiber of a reached state must merge
two states in the current image. -/
lemma force_drop {n k h : ℕ} (δ : Aut n k) (u w v : List (Fin k))
    (x q : Fin n) (hx : x ∈ univ.image (act δ u))
    (hl : (univ.filter fun y => act δ u y = x).card < h)
    (hw : act δ v (act δ w x) = q)
    (hh : h ≤ (univ.filter fun p => act δ ((u ++ w) ++ v) p = q).card) :
    rank δ ((u ++ w) ++ v) < rank δ u := by
  let g := act δ v ∘ act δ w
  have run : act δ ((u ++ w) ++ v) = g ∘ act δ u := by
    funext p
    simp only [g, Function.comp_apply, act, List.foldl_append]
  unfold rank
  rw [run, ← image_image]
  refine lt_of_le_of_ne card_image_le ?_
  intro eq
  have inj := injOn_of_card_image_eq eq
  apply hl.not_ge
  refine hh.trans (card_le_card ?_)
  intro p hp
  obtain ⟨hu,he⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hu, inj (mem_image_of_mem (act δ u) hu) hx ?_⟩
  exact ((congrFun run p).symm.trans he).trans hw.symm

-- The fiber contributes at most one point to the image.
private lemma seed_fiber_le {n k : ℕ} (δ : Aut n k) (v : List (Fin k)) (q : Fin n) :
    (univ.filter fun p => act δ v p = q).card ≤ n - rank δ v + 1 := by
  let S := univ.filter fun p => act δ v p = q
  have hsub : univ.image (act δ v) ⊆ insert q ((univ \ S).image (act δ v)) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    by_cases h : act δ v p = q
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (mem_image.mpr
        ⟨p, mem_sdiff.mpr ⟨hp, fun hs => h (mem_filter.mp hs).2⟩, rfl⟩))
  have hr : rank δ v ≤ (univ \ S).card + 1 :=
    (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))
  have hs := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ, Fintype.card_fin] at hs
  change S.card ≤ n - rank δ v + 1
  omega

lemma start_word {n k : ℕ} (δ : Aut n k) (small : ∃ a : Fin k, rank δ [a] < n)
    (v : List (Fin k)) (q : Fin n)
    (hv : v.length ≤ (univ.filter fun p => act δ v p = q).card) :
    ∃ u : List (Fin k), u.length ≤ (n - rank δ u)^2 ∧ v.length ≤ 2*(n - rank δ u)+1 := by
  by_cases short : v.length ≤ 3
  · obtain ⟨a, ha⟩ := small
    have hd : 1 ≤ n - rank δ [a] := by omega
    exact ⟨[a], Nat.pow_le_pow_left hd 2, by omega⟩
  · have h := hv.trans (seed_fiber_le δ v q)
    have hd : 2 ≤ n - rank δ v := by omega
    refine ⟨v, ?_, by omega⟩
    rw [Nat.pow_two]
    have := Nat.mul_le_mul_left (n - rank δ v) hd
    omega

lemma pay_step {n s t d e : ℕ} (hs : s ≤ n) (ht : t < s)
    (hd : d ≤ (n-s)^2) (he : e ≤ 2*(n-s)+1) :
    d + e ≤ (n-t)^2 := by
  calc
    d + e ≤ (n-s)^2 + (2*(n-s)+1) := Nat.add_le_add hd he
    _ = (n-s+1)^2 := by
      simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    _ ≤ (n-t)^2 := Nat.pow_le_pow_left (by omega) 2

/-- Reach rank at most floor(n/h). A set of at least b destinations is
enough when a point with fewer than h preimages forces a drop within b
letters of arriving there. The last letters may depend on the path. -/
lemma reach_threshold {n k h b : ℕ} (δ : Aut n k)
    (hc : ∀ x y, ∃ w, act δ w x = y) (hh : 2 ≤ h)
    (B : Finset (Fin n)) (hb : B.Nonempty) (bl : b ≤ B.card)
    (seed : ∃ u : List (Fin k), u.length ≤ (n - rank δ u)^2 ∧ b ≤ 2*(n-rank δ u)+1)
    (finish : ∀ u w x, x ∈ univ.image (act δ u) →
      (univ.filter fun p => act δ u p = x).card < h → act δ w x ∈ B →
      ∃ r : List (Fin k), r.length ≤ b ∧ rank δ ((u ++ w) ++ r) < rank δ u) :
    ∃ u : List (Fin k), h * rank δ u ≤ n ∧ u.length ≤ (n - rank δ u)^2 := by
  have aux (s : ℕ) (u : List (Fin k)) (e : rank δ u = s)
      (lu : u.length ≤ (n - rank δ u)^2) (budget : b ≤ 2*(n-rank δ u)+1) :
      ∃ t : List (Fin k), h * rank δ t ≤ n ∧ t.length ≤ (n - rank δ t)^2 := by
    induction s using Nat.strongRecOn generalizing u with
    | _ s ih =>
      by_cases endNow : h * rank δ u ≤ n
      · exact ⟨u, endNow, lu⟩
      let L := (univ.image (act δ u)).filter fun p =>
        (univ.filter fun x => act δ u x = p).card < h
      obtain ⟨hl, bound⟩ : L.Nonempty ∧ 2 * rank δ u ≤ n + L.card :=
        low_count δ u hh (Nat.lt_of_not_le endNow)
      obtain ⟨x, hx, w, hw, lw⟩ := bridge δ hc L B hl hb
      obtain ⟨im, few⟩ := mem_filter.mp hx
      obtain ⟨r, lr, drop⟩ := finish u w x im few hw
      have cost : w.length + r.length ≤ 2*(n-rank δ u)+1 := by omega
      have cap : rank δ u ≤ n := card_image_le.trans_eq (card_fin n)
      refine ih _ (drop.trans_eq e) ((u ++ w) ++ r) rfl ?_ (by omega)
      rw [List.length_append, List.length_append, Nat.add_assoc]
      exact pay_step cap drop lu cost
  obtain ⟨u, lu, bu⟩ := seed
  exact aux _ u rfl lu bu

lemma minimum_of_threshold {n k h : ℕ} (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (large : n < h * (rank δ m + 1))
    (reached : ∃ u : List (Fin k), h * rank δ u ≤ n ∧ u.length ≤ (n-rank δ u)^2) :
    ∃ w : List (Fin k), rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  obtain ⟨w, hw, lw⟩ := reached
  have he : rank δ w = rank δ m := by
    refine le_antisymm (le_of_not_gt ?_) (hm w)
    intro lt
    exact large.not_ge ((Nat.mul_le_mul_left h lt).trans hw)
  exact ⟨w, he, he ▸ lw⟩

/-- A single fixed suffix suffices when one of its fibers stays
large after *every* prefix. -/
lemma fixed_suffix {n k h : ℕ} (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (hc : ∀ x y, ∃ w, act δ w x = y)
    (small : ∃ a : Fin k, rank δ [a] < n)
    (hh : 2 ≤ h) (large : n < h * (rank δ m + 1))
    (v : List (Fin k)) (q : Fin n)
    (hv : v.length ≤ (univ.filter fun p => act δ v p = q).card)
    (always : ∀ u, h ≤ (univ.filter fun p => act δ (u ++ v) p = q).card) :
    ∃ w : List (Fin k), rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  apply minimum_of_threshold δ m hm large
  have hi := always []
  rw [List.nil_append] at hi
  apply reach_threshold δ hc hh _ (card_pos.mp (lt_of_lt_of_le (by omega : 0 < h) hi))
    hv (start_word δ small v q hv)
  intro u w x hx hl hw
  exact ⟨v, le_rfl, force_drop δ u w v x q hx hl (mem_filter.mp hw).2 (always (u ++ w))⟩

-- Prefixing a minimum word cannot remove any of its image points.
-- Avoiding one preimage therefore supplies a distinct second one.
lemma half_fiber {n k : ℕ} (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w) (hn : n = 2*rank δ m)
    (miss : ∀ x, ∃ w, rank δ w = rank δ m ∧ x ∉ univ.image (act δ w))
    (u : List (Fin k)) (hu : rank δ u = rank δ m)
    (y : Fin n) (hy : y ∈ univ.image (act δ u)) :
    (univ.filter fun p => act δ u p = y).card = 2 := by
  let R := univ.image (act δ u)
  let d := fun z => (univ.filter fun p => act δ u p = z).card
  have onto (w : List (Fin k)) : (univ.image (act δ w)).image (act δ u) = R := by
    apply eq_of_subset_of_card_le (image_subset_image (subset_univ _))
    have runs : act δ u ∘ act δ w = act δ (w ++ u) := by
      funext p
      simp only [Function.comp_apply, act, List.foldl_append]
    rw [image_image, runs]
    exact hu.le.trans (hm (w ++ u))
  have lower (z : Fin n) (hz : z ∈ R) : 2 ≤ d z := by
    obtain ⟨x, hx, hxe⟩ := mem_image.mp hz
    obtain ⟨w, _, hw⟩ := miss x
    have hzw : z ∈ (univ.image (act δ w)).image (act δ u) := by rwa [onto]
    obtain ⟨p, hp, hpe⟩ := mem_image.mp hzw
    exact one_lt_card.mpr ⟨x, mem_filter.mpr ⟨hx, hxe⟩, p,
      mem_filter.mpr ⟨mem_univ _, hpe⟩, fun h => hw (h.symm ▸ hp)⟩
  have total : ∑ z ∈ R, d z = n :=
    (card_eq_sum_card_image (act δ u) univ).symm.trans (card_fin n)
  have others : (R.card - 1) * 2 ≤ ∑ z ∈ R.erase y, d z := by
    have sub := card_nsmul_le_sum (R.erase y) d 2
      (fun z hz => lower z (mem_erase.mp hz).2)
    rwa [card_erase_of_mem (show y ∈ R from hy), Nat.nsmul_eq_mul] at sub
  have bound := (Nat.add_le_add_right others (d y)).trans_eq
    ((sum_erase_add R d hy).trans total)
  have two := lower y hy
  change R.card = rank δ m at hu
  change d y = 2
  omega

private lemma dbl_append {n k : ℕ} (δ : Aut n k) (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p = act δ v (act δ u p) := by
  simp only [act, List.foldl_append]

lemma pair_suffix {n k : ℕ} (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (hf : ∀ u, rank δ u = rank δ m → ∀ y ∈ univ.image (act δ u),
      (univ.filter fun p => act δ u p = y).card = 2)
    (a : Fin k) (ha : rank δ [a] < n) :
    ∃ q, ∀ u, 2 ≤ (univ.filter fun p => act δ (u ++ [a]) p = q).card := by
  have singular : ¬Function.Injective (act δ [a]) := by
    intro hinj
    unfold rank at ha
    rw [card_image_of_injective _ hinj, card_fin] at ha
    exact (Nat.lt_irrefl n) ha
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp singular
  let q := act δ [a] x
  let z := act δ m q
  -- Every word ending in m has the same image as m by minimality of its rank.
  have size (v : List (Fin k)) :
      (univ.filter fun p => act δ (v ++ m) p = z).card = 2 := by
    have same : univ.image (act δ (v ++ m)) = univ.image (act δ m) := by
      refine eq_of_subset_of_card_le ?_ (hm (v ++ m))
      intro r hr
      obtain ⟨p, _, rfl⟩ := mem_image.mp hr
      rw [dbl_append]
      exact mem_image_of_mem _ (mem_univ _)
    apply hf (v ++ m) (congrArg Finset.card same) z
    rw [same]
    exact mem_image_of_mem (act δ m) (mem_univ q)
  -- The original collision fills the entire fiber over z.
  have fiber : ({x, y} : Finset (Fin n)) = univ.filter fun p => act δ ([a] ++ m) p = z := by
    refine eq_of_subset_of_card_le ?_ (by rw [size, card_pair hne])
    intro p hp
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [dbl_append]
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with hp | hp
    · exact congrArg (fun r => act δ m (act δ [a] r)) hp
    · exact congrArg (act δ m) ((congrArg (act δ [a]) hp).trans hxy.symm)
  refine ⟨q, fun u => ?_⟩
  -- A prefix must send the two preimages of z into this same pair.
  refine (size (u ++ [a])).symm.le.trans (card_le_card ?_)
  intro p hp
  have hz := (mem_filter.mp hp).2
  rw [List.append_assoc, dbl_append δ u] at hz
  have hpair : act δ u p ∈ ({x, y} : Finset (Fin n)) := by
    rw [fiber]
    exact mem_filter.mpr ⟨mem_univ _, hz⟩
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [dbl_append]
  simp only [mem_insert, mem_singleton] at hpair
  rcases hpair with h | h
  · exact congrArg (act δ [a]) h
  · exact (congrArg (act δ [a]) h).trans hxy.symm

lemma exact_half {n k : ℕ} (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (hn : n = 2 * rank δ m) (hr : 2 ≤ rank δ m)
    (hc : ∀ x y, ∃ w, act δ w x = y)
    (miss : ∀ x, ∃ w, rank δ w = rank δ m ∧ x ∉ univ.image (act δ w)) :
    ∃ w : List (Fin k), rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  have small := has_drop δ m (by omega)
  obtain ⟨a, ha⟩ := small
  obtain ⟨q, always⟩ := pair_suffix δ m hm (half_fiber δ m hm hn miss) a ha
  exact fixed_suffix δ m hm hc ⟨a, ha⟩ (le_refl 2) (by omega) [a] q
    (le_trans (by simp : [a].length ≤ 2) (always [])) always

-- After reserving two points in each fiber, the one remaining point
-- singles out the unique fiber of size three.
lemma min_triples {n k : ℕ} (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (hn : n = 2 * rank δ m + 1) (miss : ∀ x, ∃ w, rank δ w = rank δ m ∧ x ∉ univ.image (act δ w)) :
    ∀ w, rank δ w = rank δ m → ∃ T : Finset (Fin n), T.card = 3 ∧
      ∀ x, (univ.filter fun p => act δ w p = act δ w x).card ∈ ({2, 3} : Finset ℕ) ∧
        (x ∈ T ↔ (univ.filter fun p => act δ w p = act δ w x).card = 3) := by
  intro u hu
  let R := univ.image (act δ u)
  let d := fun z => (univ.filter fun p => act δ u p = z).card
  have onto (w : List (Fin k)) : (univ.image (act δ w)).image (act δ u) = R := by
    apply eq_of_subset_of_card_le (image_subset_image (subset_univ _))
    have runs : act δ u ∘ act δ w = act δ (w ++ u) := by
      funext p
      simp only [Function.comp_apply, act, List.foldl_append]
    rw [image_image, runs]
    exact hu.le.trans (hm (w ++ u))
  have lower (z : Fin n) (hz : z ∈ R) : 2 ≤ d z := by
    obtain ⟨x, hx, hxe⟩ := mem_image.mp hz
    obtain ⟨w, _, hw⟩ := miss x
    have hzw : z ∈ (univ.image (act δ w)).image (act δ u) := by rwa [onto]
    obtain ⟨p, hp, hpe⟩ := mem_image.mp hzw
    exact one_lt_card.mpr ⟨x, mem_filter.mpr ⟨hx, hxe⟩, p,
      mem_filter.mpr ⟨mem_univ _, hpe⟩, fun h => hw (h.symm ▸ hp)⟩
  have total : ∑ z ∈ R, d z = n :=
    (card_eq_sum_card_image (act δ u) univ).symm.trans (card_fin n)
  change R.card = rank δ m at hu
  let e := fun z => d z - 2
  have split (z : Fin n) (hz : z ∈ R) : e z + 2 = d z :=
    Nat.sub_add_cancel (lower z hz)
  have one : ∑ z ∈ R, e z = 1 := by
    have balance : (∑ z ∈ R, (e z + 2)) = n := (sum_congr rfl split).trans total
    rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at balance
    omega
  obtain ⟨y, hy, extra⟩ := sum_pos_iff.mp (show 0 < ∑ z ∈ R, e z by omega)
  have budget := (sum_erase_add R e hy).trans one
  have hy3 : d y = 3 := by have := split y hy; omega
  have rest : ∑ z ∈ R.erase y, e z = 0 := by omega
  have other := (sum_eq_zero_iff_of_nonneg (fun z _ => Nat.zero_le (e z))).mp rest
  refine ⟨univ.filter (fun p => act δ u p = y), hy3, ?_⟩
  intro x
  simp only [mem_filter, mem_univ, true_and]
  change d (act δ u x) ∈ ({2, 3} : Finset ℕ) ∧ (act δ u x = y ↔ d (act δ u x) = 3)
  by_cases h : act δ u x = y
  · simp [h, hy3]
  · have hx : act δ u x ∈ R := mem_image_of_mem _ (mem_univ x)
    have hx2 : d (act δ u x) = 2 := by
      rw [← split _ hx, other _ (mem_erase.mpr ⟨h, hx⟩)]
    simp [h, hx2]

private lemma few_append {n k : ℕ} (δ : Aut n k) (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p = act δ v (act δ u p) := by
  simp only [act, List.foldl_append]

-- If all collisions are two-element fibers inside a fixed triple,
-- removing one endpoint of any collision leaves an injective restriction.
private lemma few_erase {n : ℕ} (f : Fin n → Fin n) (T : Finset (Fin n)) (hT : T.card = 3)
    (pair : ∀ x y, f x = f y → x ≠ y →
      x ∈ T ∧ ({x, y} : Finset (Fin n)) = univ.filter fun p => f p = f x) :
    n ≤ (univ.image f).card + 1 := by
  by_cases hinj : Function.Injective f
  · rw [card_image_of_injective _ hinj, card_fin]
    exact Nat.le_succ _
  obtain ⟨x, y, he, hne⟩ := Function.not_injective_iff.mp hinj
  have hx := (pair x y he hne).1
  have hy := (pair y x he.symm hne.symm).1
  have inj : Set.InjOn f ↑(univ.erase x) := by
    intro a ha b hb hab
    by_contra hne'
    obtain ⟨haT, hfib⟩ := pair a b hab hne'
    have hbT := (pair b a hab.symm (Ne.symm hne')).1
    have hpair : ({a, b} : Finset (Fin n)) = T.erase x := by
      refine eq_of_subset_of_card_le ?_ ?_
      · exact insert_subset_iff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp ha).1, haT⟩,
          singleton_subset_iff.mpr (mem_erase.mpr ⟨(mem_erase.mp hb).1, hbT⟩)⟩
      · rw [card_erase_of_mem hx, hT, card_pair hne']
    have hym : y ∈ T.erase x := mem_erase.mpr ⟨hne.symm, hy⟩
    rw [← hpair, hfib] at hym
    apply notMem_erase x T
    rw [← hpair, hfib]
    exact mem_filter.mpr ⟨mem_univ _, he.trans (mem_filter.mp hym).2⟩
  have hcard := card_le_card (image_subset_image (f := f) (subset_univ (univ.erase x)))
  rw [card_image_of_injOn inj, card_erase_of_mem (mem_univ x), card_fin] at hcard
  omega

lemma short_rank {n k : ℕ} (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (miss : ∀ x, ∃ w, rank δ w = rank δ m ∧ x ∉ univ.image (act δ w))
    (tri : ∀ w, rank δ w = rank δ m → ∃ T : Finset (Fin n), T.card = 3 ∧
      ∀ x, (univ.filter fun p => act δ w p = act δ w x).card ∈ ({2, 3} : Finset ℕ) ∧
        (x ∈ T ↔ (univ.filter fun p => act δ w p = act δ w x).card = 3))
    (bad : ∀ v : List (Fin k), v.length ≤ 2 → ∀ q, ∃ w,
      (univ.filter fun p => act δ (w ++ v) p = q).card < 2) :
    ∀ v : List (Fin k), v.length ≤ 2 → n ≤ rank δ v + 1 := by
  intro v hv
  have same (u : List (Fin k)) : univ.image (act δ (u ++ m)) = univ.image (act δ m) := by
    refine eq_of_subset_of_card_le ?_ (hm (u ++ m))
    intro z hz
    obtain ⟨p, _, rfl⟩ := mem_image.mp hz
    rw [few_append]
    exact mem_image_of_mem _ (mem_univ _)
  -- Each point in the minimum image has two preimages even after prefixing.
  -- For a second one, prepend a word avoiding the first preimage.
  have lower (u : List (Fin k)) (z : Fin n) (hz : z ∈ univ.image (act δ m)) :
      2 ≤ (univ.filter fun p => act δ (u ++ m) p = z).card := by
    have reach (s : List (Fin k)) : ∃ p, act δ (s ++ m) p = z := by
      have hmem : z ∈ univ.image (act δ (s ++ m)) := by rwa [same]
      obtain ⟨p, _, hp⟩ := mem_image.mp hmem
      exact ⟨p, hp⟩
    obtain ⟨p, hp⟩ := reach u
    obtain ⟨r, _, hr⟩ := miss p
    obtain ⟨q, hq⟩ := reach (r ++ u)
    rw [List.append_assoc, few_append δ r] at hq
    refine one_lt_card.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩, act δ r q,
      mem_filter.mpr ⟨mem_univ _, hq⟩, ?_⟩
    intro he
    apply hr
    rw [he]
    exact mem_image_of_mem _ (mem_univ _)
  -- Equality of the two fibers would propagate the lower bound to every prefix of v.
  have strict (x : Fin n) :
      (univ.filter fun p => act δ v p = act δ v x).card <
      (univ.filter fun p => act δ (v ++ m) p = act δ (v ++ m) x).card := by
    apply card_lt_card
    constructor
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _, by simp only [few_append, (mem_filter.mp hp).2]⟩
    · intro back
      obtain ⟨w, hw⟩ := bad v hv (act δ v x)
      have hz : act δ (v ++ m) x ∈ univ.image (act δ m) := by
        rw [few_append]
        exact mem_image_of_mem _ (mem_univ _)
      refine (Nat.not_le_of_lt hw) ((lower (w ++ v) _ hz).trans (card_le_card ?_))
      intro p hp
      have he := (mem_filter.mp hp).2
      rw [List.append_assoc, few_append δ w] at he
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [few_append]
      exact (mem_filter.mp (back (mem_filter.mpr ⟨mem_univ _, he⟩))).2
  obtain ⟨T, hT, fibers⟩ := tri (v ++ m) (congrArg Finset.card (same v))
  apply few_erase (act δ v) T hT
  intro x y he hne
  have hsub : ({x, y} : Finset (Fin n)) ⊆ univ.filter fun p => act δ v p = act δ v x :=
    insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, he.symm⟩)⟩
  have hcard := card_le_card hsub
  rw [card_pair hne] at hcard
  have hlt := strict x
  obtain ⟨hs, hx⟩ := fibers x
  simp only [mem_insert, mem_singleton] at hs
  refine ⟨hx.mpr (by omega), eq_of_subset_of_card_le hsub ?_⟩
  rw [card_pair hne]
  omega

-- Two powers agree on the finite state space. Surjectivity off x lets us
-- cancel their common initial letters there, leaving a positive period.
private lemma prj_period {n k : ℕ} (δ : Aut n k) (a : Fin k) (x : Fin n)
    (onto : ∀ p, p ≠ x → ∃ s, s ≠ x ∧ δ s a = p) :
    ∃ d : ℕ, ∀ p, p ≠ x → act δ (List.replicate (d+1) a) p = p := by
  let r := fun i : ℕ => act δ (List.replicate i a)
  obtain ⟨i, j, lt, eq⟩ : ∃ i j, i < j ∧ r i = r j := by
    obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite r
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨i, j, h, eq⟩
    · exact ⟨j, i, h, eq.symm⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt lt
  have cancel (l : ℕ) (he : ∀ p, p ≠ x → r (d+1+l) p = r l p) :
      ∀ p, p ≠ x → r (d+1) p = p := by
    induction l with
    | zero => exact he
    | succ l ih =>
      apply ih
      intro p hp
      obtain ⟨s, hs, rfl⟩ := onto p hp
      exact he s hs
  refine ⟨d, cancel i ?_⟩
  rw [show d+1+i = j by omega, eq]
  exact fun _ _ => rfl

lemma collapse_power {n k : ℕ} (δ : Aut n k)
    (few : ∀ v : List (Fin k), v.length ≤ 2 → n ≤ rank δ v + 1) :
    ∀ (a : Fin k) (x y : Fin n), x ∉ univ.image (act δ [a]) →
      y ≠ x → δ x a = δ y a → ∃ u, act δ u x = y ∧ ∀ p, p ≠ x → act δ u p = p := by
  intro a x y miss hy hxy
  have avoid (p : Fin n) : δ p a ≠ x :=
    fun eq => miss (mem_image.mpr ⟨p, mem_univ _, eq⟩)
  -- The rank bound forces the second image to contain every state except x.
  have full : univ.image (act δ [a,a]) = univ.erase x := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨s, _, rfl⟩ := mem_image.mp hp
      exact mem_erase.mpr ⟨avoid (δ s a), mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ _), card_fin]
      exact Nat.sub_le_iff_le_add.mpr (few [a,a] le_rfl)
  have onto (p : Fin n) (hp : p ≠ x) : ∃ s, s ≠ x ∧ δ s a = p := by
    have h : p ∈ univ.image (act δ [a,a]) := by
      rw [full]
      exact mem_erase.mpr ⟨hp, mem_univ _⟩
    obtain ⟨s, _, eq⟩ := mem_image.mp h
    exact ⟨δ s a, avoid s, eq⟩
  obtain ⟨d, fix⟩ := prj_period δ a x onto
  refine ⟨List.replicate (d+1) a, ?_, fix⟩
  change act δ (List.replicate d a) (δ x a) = y
  rw [hxy]
  exact fix y hy

-- A prefix can only shrink the image, so a minimum-rank suffix keeps its entire image.
private lemma fxd_image {n k : ℕ} {δ : Aut n k} {m : List (Fin k)}
    (hm : ∀ w, rank δ m ≤ rank δ w) (u w : List (Fin k)) (hw : rank δ w = rank δ m) :
    univ.image (act δ (u ++ w)) = univ.image (act δ w) := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨act δ u x, mem_univ _, by simp only [act, List.foldl_append]⟩
  · exact hw.le.trans (hm _)

lemma fixed_exception {n k : ℕ} (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (tri : ∀ w, rank δ w = rank δ m → ∃ T : Finset (Fin n), T.card = 3 ∧
      ∀ x, (univ.filter fun p => act δ w p = act δ w x).card ∈ ({2, 3} : Finset ℕ) ∧
        (x ∈ T ↔ (univ.filter fun p => act δ w p = act δ w x).card = 3))
    (U : Finset (Fin n)) (hU : ∀ x, x ∈ U ↔ ∀ w, rank δ w = rank δ m →
      (univ.filter fun p => act δ w p = act δ w x).card = 3) :
    U.card ≤ 3 ∧
    (∀ a : Fin k, Function.Injective (fun x => δ x a) → ∀ x ∈ U, δ x a ∈ U) ∧
    (U.card = 3 → ∀ w, 2 ≤ (univ.filter fun p => act δ w p ∈ U).card) := by
  obtain ⟨T, hT, htri⟩ := tri m rfl
  have sub : U ⊆ T := fun x hx => (htri x).2.mpr ((hU x).mp hx m rfl)
  refine ⟨(card_le_card sub).trans hT.le, ?_, ?_⟩
  · intro a ha x hx
    apply (hU _).mpr
    intro w hw
    have hw' : rank δ ([a] ++ w) = rank δ m :=
      (congrArg card (fxd_image hm [a] w hw)).trans hw
    -- The three distinct points of the prefixed fiber remain distinct after a.
    have hsub : (univ.filter fun p => act δ ([a] ++ w) p = act δ ([a] ++ w) x).image
        (fun z => δ z a) ⊆ univ.filter fun p => act δ w p = act δ w (δ x a) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
    have hle := card_le_card hsub
    rw [card_image_of_injective _ ha, (hU x).mp hx _ hw'] at hle
    obtain ⟨_, _, ht⟩ := tri w hw
    have hsize := (ht (δ x a)).1
    simp only [mem_insert, mem_singleton] at hsize
    omega
  · intro hcard w
    have hUT : U = T := eq_of_subset_of_card_le sub (by omega)
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < U.card by omega)
    -- The image of m at x is still attained after w, by a whole fiber of w ++ m.
    have him := fxd_image hm w m rfl
    have hmem : act δ m x ∈ univ.image (act δ (w ++ m)) := by
      rw [him]
      exact mem_image_of_mem _ (mem_univ x)
    obtain ⟨y, _, hy⟩ := mem_image.mp hmem
    obtain ⟨_, _, ht⟩ := tri (w ++ m) (congrArg card him)
    have hsize := (ht y).1
    simp only [mem_insert, mem_singleton] at hsize
    refine le_trans (show 2 ≤ (univ.filter fun p =>
      act δ (w ++ m) p = act δ (w ++ m) y).card by omega) (card_le_card ?_)
    intro p hp
    have heq : act δ m (act δ w p) = act δ m x := by
      simpa only [act, List.foldl_append] using (mem_filter.mp hp).2.trans hy
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hUT, (htri _).2, heq]
    exact (hU x).mp hx m rfl

lemma wide_target {n k : ℕ} (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (tri : ∀ w, rank δ w = rank δ m → ∃ T : Finset (Fin n), T.card = 3 ∧
      ∀ x, (univ.filter fun p => act δ w p = act δ w x).card ∈ ({2, 3} : Finset ℕ) ∧
        (x ∈ T ↔ (univ.filter fun p => act δ w p = act δ w x).card = 3))
    (U : Finset (Fin n)) (hU : ∀ x, x ∈ U ↔ ∀ w, rank δ w = rank δ m →
      (univ.filter fun p => act δ w p = act δ w x).card = 3) (hu : U.card = 3) (y : Fin n) (hy : y ∈ U) :
    ∀ w, (univ.filter fun p => act δ w p ∈ U).card = 2 → act δ w y ∉ U := by
  intro w hw hyw
  obtain ⟨T, hT, htri⟩ := tri m rfl
  have sub : U ⊆ T := fun x hx => (htri x).2.mpr ((hU x).mp hx m rfl)
  have hUT : U = T := eq_of_subset_of_card_le sub (by omega)
  -- If w sends y back into U, it sends the entire (w ++ m)-fiber of y into U.
  have hsub : (univ.filter fun p => act δ (w ++ m) p = act δ (w ++ m) y) ⊆
      univ.filter fun p => act δ w p ∈ U := by
    intro p hp
    have heq : act δ m (act δ w p) = act δ m (act δ w y) := by
      simpa only [act, List.foldl_append] using (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hUT, (htri _).2, heq]
    exact (hU _).mp hyw m rfl
  have hmin : rank δ (w ++ m) = rank δ m := congrArg card (fxd_image hm w m rfl)
  have hle := card_le_card hsub
  rw [(hU y).mp hy _ hmin, hw] at hle
  omega

private lemma ex_append {n k : ℕ} (δ : Aut n k) (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p = act δ v (act δ u p) := by
  simp only [act, List.foldl_append]

-- A missing state forces the image of the letter to be unchanged on squaring.
private lemma ex_mate {n k : ℕ} (δ : Aut n k) (a : Fin k) (x : Fin n)
    (hx : x ∉ univ.image (act δ [a])) (h : n ≤ rank δ [a,a] + 1) :
    ∃ y, y ≠ x ∧ δ x a = δ y a := by
  have lt : (univ.image (act δ [a])).card < n := by
    simpa only [Fintype.card_fin] using card_lt_univ_of_notMem hx
  have eq : (univ.image (act δ [a])).image (act δ [a]) = univ.image (act δ [a]) := by
    apply eq_of_subset_of_card_le (image_subset_image (subset_univ _))
    rw [image_image, show act δ [a] ∘ act δ [a] = act δ [a,a] from rfl]
    unfold rank at h
    omega
  have mem : act δ [a] x ∈ (univ.image (act δ [a])).image (act δ [a]) := by
    rw [eq]
    exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨y, hy, he⟩ := mem_image.mp mem
  exact ⟨y, fun e => hx (e ▸ hy), he.symm⟩

-- Prefixing a minimum word cannot remove any point from its image.
private lemma ex_preimage {n k : ℕ} (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w) (w : List (Fin k)) (hw : rank δ w = rank δ m)
    (v : List (Fin k)) (x : Fin n) : ∃ p, act δ w (act δ v p) = act δ w x := by
  have eq : univ.image (act δ (v ++ w)) = univ.image (act δ w) := by
    refine eq_of_subset_of_card_le ?_ (hw.le.trans (hm _))
    intro q hq
    obtain ⟨p, _, rfl⟩ := mem_image.mp hq
    rw [ex_append]
    exact mem_image_of_mem _ (mem_univ _)
  have mem : act δ w x ∈ univ.image (act δ (v ++ w)) := by
    rw [eq]
    exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨p, _, hp⟩ := mem_image.mp mem
  exact ⟨p, (ex_append δ v w p).symm.trans hp⟩

lemma exceptional_ends {n k : ℕ} (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (hit : ∀ x, ∃ w, rank δ w = rank δ m ∧ x ∈ univ.image (act δ w))
    (miss : ∀ x, ∃ w, rank δ w = rank δ m ∧ x ∉ univ.image (act δ w))
    (tri : ∀ w, rank δ w = rank δ m → ∃ T : Finset (Fin n), T.card = 3 ∧
      ∀ x, (univ.filter fun p => act δ w p = act δ w x).card ∈ ({2, 3} : Finset ℕ) ∧
        (x ∈ T ↔ (univ.filter fun p => act δ w p = act δ w x).card = 3))
    (bad : ∀ v : List (Fin k), v.length ≤ 2 → ∀ q, ∃ w,
      (univ.filter fun p => act δ (w ++ v) p = q).card < 2)
    (few : ∀ v : List (Fin k), v.length ≤ 2 → n ≤ rank δ v + 1)
    (proj : ∀ (a : Fin k) (x y : Fin n), x ∉ univ.image (act δ [a]) →
      y ≠ x → δ x a = δ y a → ∃ u, act δ u x = y ∧ ∀ p, p ≠ x → act δ u p = p)
    (U : Finset (Fin n)) (hU : ∀ x, x ∈ U ↔ ∀ w, rank δ w = rank δ m →
      (univ.filter fun p => act δ w p = act δ w x).card = 3) :
    ∀ (a : Fin k) (x : Fin n), x ∉ univ.image (act δ [a]) →
      x ∈ U ∧ ∀ y, δ x a = δ y a → y ∈ U := by
  intro a x hx
  obtain ⟨r, hr, hxr⟩ := hit x
  -- On the minimum image of r every minimum word w is injective.
  -- Projecting x to y must still cover w(x), so w(y) = w(x).
  have same (y : Fin n) (hne : y ≠ x) (hy : δ x a = δ y a)
      (w : List (Fin k)) (hw : rank δ w = rank δ m) : act δ w y = act δ w x := by
    obtain ⟨u, hu, fixed⟩ := proj a x y hx hne hy
    have inj : Set.InjOn (act δ w) (↑(univ.image (act δ r)) : Set (Fin n)) := by
      apply injOn_of_card_image_eq
      refine le_antisymm card_image_le ?_
      have runs : act δ w ∘ act δ r = act δ (r ++ w) := by
        funext p
        exact (ex_append δ r w p).symm
      rw [image_image, runs]
      exact hr.le.trans (hm _)
    obtain ⟨p, hp⟩ := ex_preimage δ m hm w hw (r ++ u) x
    rw [ex_append] at hp
    by_cases e : act δ r p = x
    · rwa [e, hu] at hp
    · rw [fixed _ e] at hp
      exact (e (inj (mem_image_of_mem _ (mem_univ p)) hxr hp)).elim
  have good : x ∈ U := by
    apply (hU x).mpr
    intro w hw
    obtain ⟨_, _, sizes⟩ := tri w hw
    have options := (sizes x).1
    simp only [mem_insert, mem_singleton] at options
    apply options.resolve_left
    intro two
    obtain ⟨y, hne, hy⟩ := ex_mate δ a x hx (few [a,a] (by simp))
    -- If the fiber has size two then the letter collapses the entire fiber.
    have fiber : ({x,y} : Finset (Fin n)) =
        univ.filter fun p => act δ w p = act δ w x := by
      refine eq_of_subset_of_card_le ?_ (by rw [two, card_pair (Ne.symm hne)])
      intro p hp
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · rfl
      · exact same _ hne hy w hw
    obtain ⟨v, hv⟩ := bad [a] (by simp) (act δ [a] x)
    have sends (p : Fin n) (hp : act δ w (act δ v p) = act δ w x) :
        act δ (v ++ [a]) p = act δ [a] x := by
      have mem : act δ v p ∈ ({x,y} : Finset (Fin n)) := by
        rw [fiber]
        exact mem_filter.mpr ⟨mem_univ _, hp⟩
      rw [ex_append]
      simp only [mem_insert, mem_singleton] at mem
      rcases mem with e | e
      · rw [e]
      · rw [e]
        exact hy.symm
    -- Avoiding a first preimage produces a distinct second preimage.
    obtain ⟨p, hp⟩ := ex_preimage δ m hm w hw v x
    obtain ⟨s, _, hs⟩ := miss p
    obtain ⟨q, hq⟩ := ex_preimage δ m hm w hw (s ++ v) x
    rw [ex_append] at hq
    apply hv.not_ge
    exact one_lt_card.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, sends p hp⟩, act δ s q,
      mem_filter.mpr ⟨mem_univ _, sends _ hq⟩, fun e => hs (mem_image.mpr ⟨q, mem_univ _, e.symm⟩)⟩
  refine ⟨good, fun y hy => ?_⟩
  by_cases e : y = x
  · exact e.symm ▸ good
  apply (hU y).mpr
  intro w hw
  rw [same y e hy w hw]
  exact (hU x).mp good w hw

private lemma esc_step {n k : ℕ} (δ : Aut n k) (w : List (Fin k)) (a : Fin k) (p : Fin n) :
    act δ (w ++ [a]) p = δ (act δ w p) a := by
  unfold act
  rw [List.foldl_append]
  rfl

private lemma esc_image {n k : ℕ} (δ : Aut n k) (w : List (Fin k)) (a : Fin k) :
    univ.image (act δ (w ++ [a])) = (univ.image (act δ w)).image (act δ [a]) := by
  rw [image_image]
  exact congrArg (fun g => univ.image g) (funext (esc_step δ w a))

private lemma esc_erase {n k : ℕ} (δ : Aut n k)
    (few : ∀ v : List (Fin k), v.length ≤ 2 → n ≤ rank δ v + 1)
    (a : Fin k) (x : Fin n) (hx : x ∉ univ.image (act δ [a])) :
    univ.image (act δ [a]) = univ.erase x := by
  apply eq_of_subset_of_card_le
  · intro p hp
    exact mem_erase.mpr ⟨fun e => hx (e ▸ hp), mem_univ _⟩
  · rw [card_erase_of_mem (mem_univ x), card_fin]
    exact Nat.sub_le_iff_le_add.mpr (few [a] (by simp))

-- A letter must be injective on the image of any singular letter.
-- Thus every omitted point belongs to every colliding pair.
private lemma esc_pair {n k : ℕ} (δ : Aut n k)
    (few : ∀ v : List (Fin k), v.length ≤ 2 → n ≤ rank δ v + 1)
    (a b : Fin k) (x p q : Fin n) (hx : x ∉ univ.image (act δ [a]))
    (hne : p ≠ q) (he : δ p b = δ q b) : x = p ∨ x = q := by
  have size := few ([a] ++ [b]) (by simp)
  unfold rank at size
  rw [esc_image, esc_erase δ few a x hx] at size
  have heq : ((univ.erase x).image (act δ [b])).card = (univ.erase x).card := by
    refine le_antisymm card_image_le ?_
    rw [card_erase_of_mem (mem_univ x), card_fin]
    exact Nat.sub_le_iff_le_add.mpr size
  by_cases hp : x = p
  · exact Or.inl hp
  by_cases hq : x = q
  · exact Or.inr hq
  exact (hne (injOn_of_card_image_eq heq
    (mem_erase.mpr ⟨Ne.symm hp,mem_univ _⟩) (mem_erase.mpr ⟨Ne.symm hq,mem_univ _⟩) he)).elim

-- Before leaving the pair, the only possible new state is y. Keep
-- a single permutation letter witnessing its first visit.
private lemma esc_exit {n k : ℕ} (δ : Aut n k) (x y : Fin n) (r : List (Fin k))
    (hr : ∀ c ∈ r, Function.Injective (fun p => δ p c))
    (hout : ¬(act δ r x = x ∨ act δ r x = y)) :
    (∃ c : Fin k, Function.Injective (fun p => δ p c) ∧ δ x c ≠ x ∧ δ x c ≠ y) ∨
    (∃ c d : Fin k, Function.Injective (fun p => δ p c) ∧
      Function.Injective (fun p => δ p d) ∧ δ x c = y ∧ δ y d ≠ x ∧ δ y d ≠ y) := by
  by_contra no
  have stay (w : List (Fin k)) (hw : ∀ c ∈ w, Function.Injective (fun p => δ p c)) :
      act δ w x = x ∨ (act δ w x = y ∧ ∃ c, Function.Injective (fun p => δ p c) ∧ δ x c = y) := by
    induction w using List.reverseRecOn with
    | nil => exact Or.inl rfl
    | append_singleton w d ih =>
      have hd := hw d (by simp)
      rw [esc_step]
      rcases ih (fun c hc => hw c (by simp [hc])) with hx | ⟨hy,c,hc,hxy⟩
      · rw [hx]
        by_cases h : δ x d = x
        · exact Or.inl h
        by_cases e : δ x d = y
        · exact Or.inr ⟨e,d,hd,e⟩
        exact (no (.inl ⟨d,hd,h,e⟩)).elim
      · rw [hy]
        by_cases h : δ y d = x
        · exact Or.inl h
        by_cases e : δ y d = y
        · exact Or.inr ⟨e,c,hc,hxy⟩
        exact (no (.inr ⟨c,d,hc,hd,hxy,h,e⟩)).elim
  exact hout ((stay r hr).imp_right And.left)

-- Removing one of two equal-image states leaves the image unchanged.
private lemma esc_restore {n : ℕ} (f : Fin n → Fin n) (S : Finset (Fin n))
    (x y z : Fin n) (hne : x ≠ y) (he : f x = f y)
    (hz : z = x ∨ z = y) (hs : univ.erase z ⊆ S) :
    univ.image f ⊆ S.image f := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  by_cases hq : q = z
  · subst q
    rcases hz with rfl | rfl
    · exact mem_image.mpr ⟨y,hs (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),he.symm⟩
    · exact mem_image.mpr ⟨x,hs (mem_erase.mpr ⟨hne,mem_univ _⟩),he⟩
  · exact mem_image_of_mem _ (hs (mem_erase.mpr ⟨hq,mem_univ _⟩))

lemma escape_letter {n k : ℕ} (δ : Aut n k) (m : List (Fin k))
    (hr : rank δ m + 1 < n)
    (few : ∀ v : List (Fin k), v.length ≤ 2 → n ≤ rank δ v + 1) :
    ∃ (a b : Fin k) (x y : Fin n), x ∉ univ.image (act δ [a]) ∧
      x ≠ y ∧ δ x b = δ y b ∧
      (x ∉ univ.image (act δ [b]) ∨ y ∉ univ.image (act δ [b])) ∧
      ((∃ c : Fin k, Function.Injective (fun p => δ p c) ∧ δ x c ≠ x ∧ δ x c ≠ y) ∨
       (∃ c d : Fin k, Function.Injective (fun p => δ p c) ∧
         Function.Injective (fun p => δ p d) ∧ δ x c = y ∧ δ y d ≠ x ∧ δ y d ≠ y)) := by
  by_contra no
  -- Under denial, each image is full or misses at most a point
  -- transported from a singular letter's omission by permutations.
  have invariant (u : List (Fin k)) :
      univ.image (act δ u) = univ ∨
      ∃ (a : Fin k) (x : Fin n) (r : List (Fin k)), x ∉ univ.image (act δ [a]) ∧
        (∀ c ∈ r, Function.Injective (fun p => δ p c)) ∧
        univ.erase (act δ r x) ⊆ univ.image (act δ u) := by
    induction u using List.reverseRecOn with
    | nil => exact Or.inl image_id
    | append_singleton u b ih =>
      rw [esc_image]
      by_cases hi : Function.Injective (act δ [b])
      · have onto := Finite.surjective_of_injective hi
        rcases ih with hu | ⟨a,x,r,hx,hperm,hu⟩
        · left
          rw [hu]
          exact eq_of_subset_of_card_le (subset_univ _) (card_image_of_injective _ hi).ge
        · right
          refine ⟨a,x,r ++ [b],hx,?_,?_⟩
          · intro c hc
            rcases List.mem_append.mp hc with h | h
            · exact hperm c h
            · rw [List.mem_singleton.mp h]
              exact hi
          · intro p hp
            obtain ⟨q,rfl⟩ := onto p
            have hq : q ≠ act δ r x := by
              intro e
              exact (mem_erase.mp hp).1 ((congrArg (act δ [b]) e).trans (esc_step δ r b x).symm)
            exact mem_image_of_mem _ (hu (mem_erase.mpr ⟨hq,mem_univ _⟩))
      · obtain ⟨z,hz⟩ : ∃ z, z ∉ univ.image (act δ [b]) := by
          by_contra! full
          apply hi
          apply Finite.injective_iff_surjective.mpr
          intro p
          obtain ⟨q,_,hq⟩ := mem_image.mp (full p)
          exact ⟨q,hq⟩
        right
        refine ⟨b,z,[],hz,by simp,?_⟩
        change univ.erase z ⊆ _
        rw [← esc_erase δ few b z hz]
        rcases ih with hu | ⟨a,x,r,hx,hperm,hu⟩
        · rw [hu]
        obtain ⟨p,q,he,hne⟩ := Function.not_injective_iff.mp hi
        obtain ⟨y,hxy,eq⟩ : ∃ y, x ≠ y ∧ δ x b = δ y b := by
          rcases esc_pair δ few a b x p q hx hne he with hp | hq
          · subst p
            exact ⟨q,hne,he⟩
          · subst q
            exact ⟨p,hne.symm,he.symm⟩
        have miss : x ∉ univ.image (act δ [b]) ∨ y ∉ univ.image (act δ [b]) := by
          rcases esc_pair δ few b b z x y hz hxy eq with h | h
          · exact Or.inl (h ▸ hz)
          · exact Or.inr (h ▸ hz)
        have locked : act δ r x = x ∨ act δ r x = y := by
          by_contra hout
          exact no ⟨a,b,x,y,hx,hxy,eq,miss,esc_exit δ x y r hperm hout⟩
        exact esc_restore (act δ [b]) _ x y _ hxy eq locked hu
  unfold rank at hr
  rcases invariant m with hm | ⟨a,x,r,_,_,hm⟩
  · rw [hm, card_fin] at hr
    omega
  · have bound := card_le_card hm
    rw [card_erase_of_mem (mem_univ _),card_fin] at bound
    omega

lemma align_one {n k : ℕ} (δ : Aut n k) (U : Finset (Fin n)) (size : U.card ≤ 3)
    (x y : Fin n) (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y)
    (b : Fin k) (hb : δ x b = δ y b)
    (perm : ∀ a : Fin k, Function.Injective (fun x => δ x a) → ∀ x ∈ U, δ x a ∈ U)
    (a : Fin k) (ha : x ∉ univ.image (act δ [a]))
    (c : Fin k) (hc : Function.Injective (fun p => δ p c))
    (cx : δ x c ≠ x) (cy : δ x c ≠ y)
    (big : U.card = 3 → ∀ w, 2 ≤ (univ.filter fun p => act δ w p ∈ U).card)
    (wide : U.card = 3 → ∀ w, (univ.filter fun p => act δ w p ∈ U).card = 2 → act δ w y ∉ U) :
    U.card = 3 ∧ ∃ B : Finset (Fin n), 3 ≤ B.card ∧ ∀ p ∈ B, ∃ u : List (Fin k),
      u.length ≤ 1 ∧ act δ u p ∈ U ∧ ∀ t ∈ U, t ∈ univ.image (act δ u) → act δ u p ≠ t →
        ∃ v : List (Fin k), u.length + v.length ≤ 3 ∧ act δ v (act δ u p) = act δ v t := by
  have third : δ x c ∉ ({x,y} : Finset (Fin n)) := by simp [cx, cy]
  have count : ({δ x c, x, y} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem third, card_pair hne]
  have cover : U = ({δ x c, x, y} : Finset (Fin n)) := by
    symm
    refine eq_of_subset_of_card_le ?_ (size.trans count.ge)
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact perm c hc x hx
    · exact hx
    · exact hy
  have full : U.card = 3 := by rw [cover, count]
  -- The permutation c sends U without x into the pair merged by b.
  have merge (p : Fin n) (hp : p ∈ U) (hnep : p ≠ x) : act δ [c,b] p = δ x b := by
    have mem := perm c hc p hp
    rw [cover] at mem
    simp only [mem_insert, mem_singleton] at mem
    change δ (δ p c) b = δ x b
    rcases mem with e | e | e
    · exact (hnep (hc e)).elim
    · rw [e]
    · rw [e, hb]
  let W := univ.filter fun p => act δ [a] p ∈ U
  -- When W has only two states, y supplies a third starting point.
  have bound : 3 ≤ (insert y W).card := by
    by_cases two : W.card = 2
    · have ny : y ∉ W := fun h => wide full [a] two (mem_filter.mp h).2
      rw [card_insert_of_notMem ny, two]
    · have lower : 2 ≤ W.card := big full [a]
      exact le_trans (by omega : 3 ≤ W.card) (card_le_card (subset_insert y W))
  refine ⟨full, insert y W, bound, ?_⟩
  intro p hp
  rcases mem_insert.mp hp with eq | hw
  · subst p
    refine ⟨[], by simp, hy, ?_⟩
    intro t ht _ _
    by_cases e : t = x
    · subst t
      exact ⟨[b], by simp, hb.symm⟩
    exact ⟨[c,b], by simp, (merge y hy hne.symm).trans (merge t ht e).symm⟩
  · have hp' : act δ [a] p ∈ U := (mem_filter.mp hw).2
    have ne (s : Fin n) (hs : s ∈ univ.image (act δ [a])) : s ≠ x :=
      fun e => ha (e ▸ hs)
    refine ⟨[a], by simp, hp', ?_⟩
    intro t ht him _
    have h := merge _ hp' (ne _ (mem_image_of_mem _ (mem_univ p)))
    exact ⟨[c,b], by simp, h.trans (merge t ht (ne t him)).symm⟩

lemma align_two {n k : ℕ} (δ : Aut n k) (U : Finset (Fin n)) (size : U.card ≤ 3)
    (x y : Fin n) (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y)
    (b : Fin k) (hb : δ x b = δ y b)
    (perm : ∀ a : Fin k, Function.Injective (fun x => δ x a) → ∀ x ∈ U, δ x a ∈ U)
    (c d : Fin k) (hc : Function.Injective (fun p => δ p c))
    (hd : Function.Injective (fun p => δ p d)) (xc : δ x c = y)
    (dx : δ y d ≠ x) (dy : δ y d ≠ y) :
    U.card = 3 ∧ ∃ B : Finset (Fin n), 3 ≤ B.card ∧ ∀ p ∈ B, ∃ u : List (Fin k),
      u.length ≤ 1 ∧ act δ u p ∈ U ∧ ∀ t ∈ U, t ∈ univ.image (act δ u) → act δ u p ≠ t →
        ∃ v : List (Fin k), u.length + v.length ≤ 3 ∧ act δ v (act δ u p) = act δ v t := by
  let z := δ y d
  have hz : z ∈ U := perm d hd y hy
  have three : ({z, x, y} : Finset (Fin n)).card = 3 :=
    card_triple_eq_three_iff.mpr ⟨dx, dy, hne⟩
  have points : U = {z, x, y} := by
    symm
    refine eq_of_subset_of_card_le ?_ (size.trans three.ge)
    exact insert_subset hz (insert_subset hx (singleton_subset_iff.mpr hy))
  have hu : U.card = 3 := (congrArg Finset.card points).trans three
  -- The letter b collapses the complement of z in U. Pull this pair back
  -- through d and then c to collapse the complements of y and x.
  have omitZ (p : Fin n) (hp : p ∈ U) (h : p ≠ z) : δ p b = δ y b := by
    rw [points] at hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with e | e | e
    · exact (h e).elim
    · rw [e, hb]
    · rw [e]
  have omitY (p : Fin n) (hp : p ∈ U) (h : p ≠ y) : δ (δ p d) b = δ y b :=
    omitZ _ (perm d hd p hp) (fun eq => h (hd eq))
  have omitX (p : Fin n) (hp : p ∈ U) (h : p ≠ x) : δ (δ (δ p c) d) b = δ y b :=
    omitY _ (perm c hc p hp) (fun eq => h (hc (eq.trans xc.symm)))
  refine ⟨hu, U, hu.ge, fun p hp => ⟨[], by simp, hp, ?_⟩⟩
  intro t ht _ hpt
  change p ≠ t at hpt
  have small : ({p, t} : Finset (Fin n)).card < U.card := by
    rw [card_pair hpt, hu]
    decide
  obtain ⟨r, hr, miss⟩ := exists_mem_notMem_of_card_lt_card small
  have pr : p ≠ r := fun e => miss (e ▸ mem_insert_self p {t})
  have tr : t ≠ r := fun e => miss (e ▸ mem_insert_of_mem (mem_singleton_self t))
  rw [points] at hr
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with e | e | e
  · rw [e] at pr tr
    exact ⟨[b], by simp, (omitZ p hp pr).trans (omitZ t ht tr).symm⟩
  · rw [e] at pr tr
    exact ⟨[c, d, b], by simp, (omitX p hp pr).trans (omitX t ht tr).symm⟩
  · rw [e] at pr tr
    exact ⟨[d, b], by simp, (omitY p hp pr).trans (omitY t ht tr).symm⟩

-- At least two starting states land in U. At most one came through x,
-- so choose a second state of the u-image before considering a merge.
lemma finish_triple {n k : ℕ} (δ : Aut n k) (U : Finset (Fin n))
    (big : ∀ w, 2 ≤ (univ.filter fun p => act δ w p ∈ U).card)
    (u w : List (Fin k)) (x : Fin n) (hx : x ∈ univ.image (act δ u))
    (one : (univ.filter fun i => act δ u i = x).card < 2)
    (hr : ∃ s : List (Fin k), s.length ≤ 1 ∧ act δ s (act δ w x) ∈ U ∧
      ∀ t ∈ U, t ∈ univ.image (act δ s) → act δ s (act δ w x) ≠ t →
        ∃ v : List (Fin k), s.length + v.length ≤ 3 ∧
          act δ v (act δ s (act δ w x)) = act δ v t) :
    ∃ r : List (Fin k), r.length ≤ 3 ∧ rank δ ((u ++ w) ++ r) < rank δ u := by
  obtain ⟨s, hs, _, merge⟩ := hr
  obtain ⟨p, hp, out⟩ := exists_mem_notMem_of_card_lt_card
    (one.trans_le (big ((u ++ w) ++ s)))
  let y := act δ u p
  have hy : y ∈ univ.image (act δ u) := mem_image_of_mem _ (mem_univ p)
  have ne : x ≠ y := fun h => out (mem_filter.mpr ⟨mem_univ p, h.symm⟩)
  have target : act δ s (act δ w y) ∈ U := by
    simpa only [y, act, List.foldl_append] using (mem_filter.mp hp).2
  have join : ∃ v : List (Fin k), s.length + v.length ≤ 3 ∧
      act δ v (act δ s (act δ w x)) = act δ v (act δ s (act δ w y)) := by
    by_cases eq : act δ s (act δ w x) = act δ s (act δ w y)
    · exact ⟨[], by simp only [List.length_nil]; omega, eq⟩
    · exact merge _ target (mem_image_of_mem _ (mem_univ _)) eq
  obtain ⟨v, len, eq⟩ := join
  refine ⟨s ++ v, by rwa [List.length_append], ?_⟩
  let F := fun z => act δ v (act δ s (act δ w z))
  have runs : F ∘ act δ u = act δ ((u ++ w) ++ (s ++ v)) := by
    funext i
    simp only [Function.comp_apply, F, act, List.foldl_append]
  unfold rank
  rw [← runs, ← image_image]
  refine lt_of_le_of_ne card_image_le ?_
  intro same
  exact ne (injOn_of_card_image_eq same hx hy eq)

/-- At n = 2r+1, either a fixed suffix works or we obtain a target from
the intersection of the exceptional triples of all minimum partitions. -/
lemma one_extra {n k : ℕ} (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (hn : n = 2 * rank δ m + 1) (hr : 2 ≤ rank δ m)
    (hc : ∀ x y, ∃ w, act δ w x = y)
    (hit : ∀ x, ∃ w, rank δ w = rank δ m ∧ x ∈ univ.image (act δ w))
    (miss : ∀ x, ∃ w, rank δ w = rank δ m ∧ x ∉ univ.image (act δ w)) :
    ∃ w : List (Fin k), rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  classical
  have small := has_drop δ m (by omega)
  by_cases win : ∃ v : List (Fin k), v.length ≤ 2 ∧ ∃ q, ∀ u,
      2 ≤ (univ.filter fun p => act δ (u ++ v) p = q).card
  · obtain ⟨v, lv, q, hq⟩ := win
    have h := hq []
    rw [List.nil_append] at h
    exact fixed_suffix δ m hm hc small (le_refl 2) (by omega) v q (lv.trans h) hq
  have bad : ∀ v : List (Fin k), v.length ≤ 2 → ∀ q, ∃ w,
      (univ.filter fun p => act δ (w ++ v) p = q).card < 2 := by
    intro v lv q
    by_contra denied
    exact win ⟨v, lv, q, fun u => le_of_not_gt (fun lt => denied ⟨u, lt⟩)⟩
  have tri := min_triples δ m hm hn miss
  have few := short_rank δ m hm miss tri bad
  let U := univ.filter fun x => ∀ w, rank δ w = rank δ m →
    (univ.filter fun p => act δ w p = act δ w x).card = 3
  have hU (x) : x ∈ U ↔ ∀ w, rank δ w = rank δ m →
      (univ.filter fun p => act δ w p = act δ w x).card = 3 := by
    simp only [U, mem_filter, mem_univ, true_and]
  obtain ⟨size, perm, big⟩ := fixed_exception δ m hm tri U hU
  have ends := exceptional_ends δ m hm hit miss tri bad few (collapse_power δ few) U hU
  obtain ⟨a, b, x, y, ha, hne, hb, omitted, move⟩ := escape_letter δ m (by omega) few
  have hx := (ends a x ha).1
  have hy : y ∈ U := by
    rcases omitted with h | h
    · exact (ends b x h).2 y hb
    · exact (ends b y h).1
  have setup : U.card = 3 ∧ ∃ B : Finset (Fin n), 3 ≤ B.card ∧ ∀ p ∈ B, ∃ u : List (Fin k),
      u.length ≤ 1 ∧ act δ u p ∈ U ∧ ∀ t ∈ U, t ∈ univ.image (act δ u) → act δ u p ≠ t →
        ∃ v : List (Fin k), u.length + v.length ≤ 3 ∧ act δ v (act δ u p) = act δ v t := by
    rcases move with ⟨c, hc', cx, cy⟩ | ⟨c, d, hc', hd, xc, dx, dy⟩
    · exact align_one δ U size x y hx hy hne b hb perm a ha c hc' cx cy big
        (fun eq => wide_target δ m hm tri U hU eq y hy)
    · exact align_two δ U size x y hx hy hne b hb perm c d hc' hd xc dx dy
  obtain ⟨three, B, bl, recipe⟩ := setup
  apply minimum_of_threshold (h := 2) δ m hm (by omega)
  apply reach_threshold δ hc (le_refl 2) B (card_pos.mp (by omega)) bl
  · obtain ⟨i, hi⟩ := small
    have hd : 1 ≤ n - rank δ [i] := by omega
    exact ⟨[i], Nat.pow_le_pow_left hd 2, by omega⟩
  · intro u w p hp hl hw
    exact finish_triple δ U (big three) u w p hp hl (recipe _ hw)

theorem main : H1 → H2 → OMA.R_sync_rank_conjecture_R2.H2 := by
  intro high low n k δ m hm hr hn hc hit miss
  by_cases even : n = 2 * rank δ m
  · exact exact_half δ m hm even hr hc miss
  by_cases odd : n = 2 * rank δ m + 1
  · exact one_extra δ m hm odd hr hc hit miss
  by_contra absent
  have small := has_drop δ m (by omega)
  have fail (h : ℕ) (hh : 2 ≤ h) (large : n < h * (rank δ m + 1))
      (v : List (Fin k)) (q : Fin n)
      (hv : v.length ≤ (univ.filter fun p => act δ v p = q).card) :
      ∃ u, (univ.filter fun p => act δ (u ++ v) p = q).card < h := by
    by_contra no
    exact absent (fixed_suffix δ m hm hc small hh large v q hv
      (fun u => le_of_not_gt (fun lt => no ⟨u, lt⟩)))
  by_cases mid : n < 3 * (rank δ m + 1)
  · exact absent (high n k δ m hm hr (by omega) mid hc hit miss (fail 3 (by omega) mid))
  · exact absent (low n k δ m hm hr (by omega) hc hit miss (fun h h4 => fail h (by omega)))

end OMA.R_sync_rank_conjecture_R2_H2_R1
