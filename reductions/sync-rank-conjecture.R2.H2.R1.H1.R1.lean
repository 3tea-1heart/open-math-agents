import OMAReductions.R_sync_rank_conjecture_R2_H2_R1

-- Reduction sync-rank-conjecture.R2.H2.R1.H1.R1 of step sync-rank-conjecture.R2.H2.R1.H1
-- Credit: @winsid96

/-!
# Minimum rank via the costs of merging pairs

Source: https://arxiv.org/abs/2511.09703, Introduction.
Parent reduction in #385517.

Write r for minimum rank and D = n-r. Three tests apply even without the
connectivity and rank interval assumptions of the parent step.

* Give each state a budget. If every (r+1)-set has a pair that can be
  merged within one endpoint's budget, the first singular letter leaves
  at most D-1 distinct states to charge. Constant budgets D+1 suffice.
* Count unordered pairs with finite merging cost greater than l. At
  rank r+b a shortest drop taking more than l letters reserves at least
  b of those pairs inside the image. The other pairs bound its length.
* In the automaton on minimum images, merge just enough members of a
  closed family to cover all original states. Each step costs at most
  the number of unordered pairs in the family.

Only after all three tests fail do we split according to whether some
minimum word already identifies every mergeable pair.
-/

namespace OMA.R_sync_rank_conjecture_R2_H2_R1_H1_R1
open OMA.S_sync_rank_conjecture OMA.R_sync_rank_conjecture_R2_H2_R1 Finset

/-- One minimum kernel contains all mergeable pairs. It must have
a fiber of size at least four. -/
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
    let D := n - rank δ m
    (∀ c : Fin n → ℕ, (∀ B : Finset (Fin n), B.card < D → (∑ p ∈ B, c p) < D^2) →
      ∃ S : Finset (Fin n), S.card = rank δ m + 1 ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ w : List (Fin k), w.length ≤ c x →
          act δ w x ≠ act δ w y) →
    (∀ l : ℕ, 2*l ≤ D+4 → ∀ E : Finset (Finset (Fin n)),
      (∀ x y, x ≠ y → (∃ v, act δ v x = act δ v y) →
        (∀ v : List (Fin k), v.length ≤ l → act δ v x ≠ act δ v y) → {x,y} ∈ E) →
      3*D < 2*(l + E.card)) →
    (∀ F C : Finset (Finset (Fin n)), C ⊆ F →
      (∀ A ∈ F, ∃ v, rank δ v = rank δ m ∧ A = univ.image (act δ v)) →
      (∀ A ∈ F, ∀ w, A.image (act δ w) ∈ F) →
      (∀ p, ∃ A ∈ C, p ∈ A) → D^2 < (C.card - 1) * F.card.choose 2) →
    (∀ x y, (∃ v, act δ v x = act δ v y) → act δ m x = act δ m y) →
    (∃ q, 4 ≤ (univ.filter fun p => act δ m p = q).card) →
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ D^2

/-- Every minimum kernel loses a separation after prepending a
single letter. The merge costs and the minimum images must pass
all three lower bounds. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (m : List (Fin k)),
    (∀ v, rank δ m ≤ rank δ v) → 2 ≤ rank δ m →
    2 * (rank δ m + 1) ≤ n → n < 3 * (rank δ m + 1) →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∈ univ.image (act δ v)) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∉ univ.image (act δ v)) →
    (∀ (v : List (Fin k)) (q : Fin n),
      v.length ≤ (univ.filter fun p => act δ v p = q).card →
      ∃ u, (univ.filter fun p => act δ (u ++ v) p = q).card < 3) →
    let D := n - rank δ m
    (∀ c : Fin n → ℕ, (∀ B : Finset (Fin n), B.card < D → (∑ p ∈ B, c p) < D^2) →
      ∃ S : Finset (Fin n), S.card = rank δ m + 1 ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ w : List (Fin k), w.length ≤ c x →
          act δ w x ≠ act δ w y) →
    (∀ l : ℕ, 2*l ≤ D+4 → ∀ E : Finset (Finset (Fin n)),
      (∀ x y, x ≠ y → (∃ v, act δ v x = act δ v y) →
        (∀ v : List (Fin k), v.length ≤ l → act δ v x ≠ act δ v y) → {x,y} ∈ E) →
      3*D < 2*(l + E.card)) →
    (∀ F C : Finset (Finset (Fin n)), C ⊆ F →
      (∀ A ∈ F, ∃ v, rank δ v = rank δ m ∧ A = univ.image (act δ v)) →
      (∀ A ∈ F, ∀ w, A.image (act δ w) ∈ F) →
      (∀ p, ∃ A ∈ C, p ∈ A) → D^2 < (C.card - 1) * F.card.choose 2) →
    (∀ v, rank δ v = rank δ m →
      ∃ a x y, act δ v x ≠ act δ v y ∧ act δ v (δ x a) = act δ v (δ y a)) →
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ D^2

variable {n k : ℕ}

private lemma image_append (δ : Aut n k) (u v : List (Fin k)) :
    univ.image (act δ (u ++ v)) = (univ.image (act δ u)).image (act δ v) := by
  rw [image_image]
  exact congrArg (fun f : Fin n → Fin n => univ.image f)
    (show act δ (u ++ v) = act δ v ∘ act δ u from funext fun _ => List.foldl_append)

private lemma collision (δ : Aut n k) (u v : List (Fin k))
    {x y : Fin n} (hx : x ∈ univ.image (act δ u)) (hy : y ∈ univ.image (act δ u))
    (hne : x ≠ y) (he : act δ v x = act δ v y) :
    rank δ (u ++ v) < rank δ u := by
  unfold rank
  rw [image_append]
  exact lt_of_le_of_ne card_image_le (fun h => hne (card_image_iff.mp h hx hy he))

private lemma short_drop (δ : Aut n k) (m u : List (Fin k)) (hu : rank δ m < rank δ u) :
    ∃ v, rank δ (u ++ v) < rank δ u ∧
      ∀ w, rank δ (u ++ w) < rank δ u → v.length ≤ w.length := by
  classical
  have ex : ∃ d, ∃ w : List (Fin k), w.length = d ∧ rank δ (u ++ w) < rank δ u := by
    refine ⟨_, m, rfl, lt_of_le_of_lt ?_ hu⟩
    unfold rank
    rw [image_append]
    exact card_le_card (image_mono (act δ m) (subset_univ _))
  obtain ⟨v, hv, hd⟩ := Nat.find_spec ex
  exact ⟨v, hd, fun w hw => hv.le.trans (Nat.find_min' ex ⟨w, rfl, hw⟩)⟩

/-- Charge each shortest drop to a different state. After charging the
tail recursively, the current image still contains r+1 uncharged points.
Any affordable collision among these pays for the chosen shortest drop,
even if it merges a different pair. -/
lemma charge_states (δ : Aut n k) (m : List (Fin k)) (hm : ∀ w, rank δ m ≤ rank δ w)
    (c : Fin n → ℕ) (hc : ∀ S : Finset (Fin n), S.card = rank δ m + 1 →
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ w : List (Fin k),
        w.length ≤ c x ∧ act δ w x = act δ w y) (u : List (Fin k)) :
    ∃ w, rank δ w = rank δ m ∧ ∃ B : Finset (Fin n), B.card ≤ rank δ u - rank δ m ∧
      w.length ≤ u.length + ∑ p ∈ B, c p := by
  classical
  suffices aux : ∀ t, ∀ u, rank δ u = t →
      ∃ w, rank δ w = rank δ m ∧ ∃ B : Finset (Fin n), B.card ≤ t - rank δ m ∧
        w.length ≤ u.length + ∑ p ∈ B, c p from aux _ u rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro v hv
    by_cases ht : rank δ m < rank δ v
    · obtain ⟨w, hd, hbest⟩ := short_drop δ m v ht
      obtain ⟨z, hz, B, hb, hl⟩ := ih _ (hd.trans_eq hv) _ rfl
      have hs : rank δ m + 1 ≤ ((univ.image (act δ v)) \ B).card := by
        have ha : rank δ v ≤ ((univ.image (act δ v)) \ B).card + B.card :=
          card_le_card_sdiff_add_card
        omega
      obtain ⟨S, hS, he⟩ := exists_subset_card_eq hs
      obtain ⟨x, hx, y, hy, hne, a, ha, hxy⟩ := hc S he
      obtain ⟨hxi, hxb⟩ := mem_sdiff.mp (hS hx)
      have hcost := hbest a (collision δ v a hxi (mem_sdiff.mp (hS hy)).1 hne hxy)
      refine ⟨z, hz, insert x B, ?_, ?_⟩
      · rw [card_insert_of_notMem hxb]
        omega
      · rw [sum_insert hxb]
        rw [List.length_append] at hl
        omega
    · exact ⟨v, le_antisymm (le_of_not_gt ht) (hm v), ∅, by simp, by simp⟩

/-- A counterexample defeats every assignment whose largest D-1
charges sum to less than D². -/
lemma price_obstruction (δ : Aut n k) (m : List (Fin k)) (hm : ∀ w, rank δ m ≤ rank δ w)
    (hn : rank δ m < n)
    (bad : ¬ ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2)
    (c : Fin n → ℕ)
    (hc : ∀ B : Finset (Fin n), B.card < n - rank δ m → (∑ p ∈ B, c p) < (n - rank δ m)^2) :
    ∃ S : Finset (Fin n), S.card = rank δ m + 1 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ w : List (Fin k), w.length ≤ c x → act δ w x ≠ act δ w y := by
  by_contra! h
  obtain ⟨a, ha⟩ := has_drop δ m hn
  obtain ⟨w, hw, B, hb, hl⟩ := charge_states δ m hm c h [a]
  have := hc B (by omega)
  rw [List.length_singleton] at hl
  exact bad ⟨w, hw, by omega⟩

/-- After one singular letter, at most n-r-1 charges remain. -/
lemma hard_set (δ : Aut n k) (m : List (Fin k)) (hm : ∀ w, rank δ m ≤ rank δ w)
    (hn : rank δ m < n)
    (bad : ¬ ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2) :
    ∃ S : Finset (Fin n), S.card = rank δ m + 1 ∧
      ∀ w : List (Fin k), w.length ≤ n - rank δ m + 1 → Set.InjOn (act δ w) S := by
  let D := n - rank δ m
  have afford (B : Finset (Fin n)) (hb : B.card < D) :
      (∑ _p ∈ B, (D + 1)) < D^2 := by
    rw [sum_const, Nat.nsmul_eq_mul]
    nlinarith [Nat.mul_le_mul_right (D+1) (show B.card + 1 ≤ D from hb)]
  obtain ⟨S, hs, h⟩ := price_obstruction δ m hm hn bad (fun _ => D+1) afford
  refine ⟨S, hs, fun w hw x hx y hy he => ?_⟩
  by_contra hne
  exact h x hx y hy hne w hw he

/-- Of the pairs needing more than l letters, at least t-r lie inside
an image of size t if it cannot shrink within l. Each intermediate
distance strictly between l and the first drop needs a different pair
outside that image. -/
private lemma count_pairs (δ : Aut n k) (m u : List (Fin k))
    (hu : rank δ m < rank δ u) (l : ℕ) (E : Finset (Finset (Fin n)))
    (cover : ∀ x y, x ≠ y → (∃ v, act δ v x = act δ v y) →
      (∀ v : List (Fin k), v.length ≤ l → act δ v x ≠ act δ v y) → {x,y} ∈ E) :
    ∃ v, rank δ (u ++ v) < rank δ u ∧
      (v.length ≤ l ∨ v.length + (rank δ u - rank δ m) ≤ l + E.card + 1) := by
  classical
  obtain ⟨v, hd, hv⟩ := short_drop δ m u hu
  refine ⟨v, hd, ?_⟩
  by_cases h : v.length ≤ l
  · exact .inl h
  right
  let X := univ.image (act δ u)
  let B := E.filter (fun e => e ⊆ X)
  have hsub : B ⊆ E := filter_subset _ _
  have hX : X.card = rank δ u := rfl
  have hpair : (X.image (act δ v)).card < X.card := by
    unfold rank at hd
    rw [image_append] at hd
    exact hd
  obtain ⟨x, hx, y, hy, hne, he⟩ := exists_ne_map_eq_of_card_image_lt hpair
  have hinside : rank δ u ≤ rank δ m + B.card := by
    let pick (e : Finset (Fin n)) := if hn : e.Nonempty then hn.choose else x
    have hinj : Set.InjOn (act δ m) (↑(X \ B.image pick) : Set (Fin n)) := by
      intro p hp q hq hpq
      by_contra hn
      obtain ⟨hpX, hpB⟩ := mem_sdiff.mp hp
      obtain ⟨hqX, hqB⟩ := mem_sdiff.mp hq
      have hm : ({p,q} : Finset (Fin n)) ∈ B := by
        refine mem_filter.mpr ⟨cover p q hn ⟨m, hpq⟩ ?_, ?_⟩
        · intro a ha heq
          have := hv a (collision δ u a hpX hqX hn heq)
          omega
        · intro z hz
          rcases mem_insert.mp hz with hz | hz
          · exact hz.symm ▸ hpX
          · exact (mem_singleton.mp hz).symm ▸ hqX
      have hin : pick {p,q} ∈ ({p,q} : Finset (Fin n)) := by
        have hnon : ({p,q} : Finset (Fin n)).Nonempty := ⟨p, by simp⟩
        unfold pick
        rw [dif_pos hnon]
        exact hnon.choose_spec
      rcases mem_insert.mp hin with h1 | h2
      · exact hpB (mem_image.mpr ⟨_, hm, h1⟩)
      · exact hqB (mem_image.mpr ⟨_, hm, mem_singleton.mp h2⟩)
    have hrem : (X \ B.image pick).card ≤ rank δ m := by
      rw [← card_image_of_injOn hinj]
      exact card_le_card (image_mono (act δ m) (subset_univ _))
    have hcount : X.card ≤ (X \ B.image pick).card + (B.image pick).card :=
      card_le_card_sdiff_add_card
    have hpick : (B.image pick).card ≤ B.card := card_image_le
    omega
  let N := v.length - (l + 1)
  let pre (i : Fin N) := v.take (i.val+1)
  let a (i : Fin N) := act δ (pre i) x
  let b (i : Fin N) := act δ (pre i) y
  let edge (i : Fin N) : Finset (Fin n) := {a i, b i}
  have plen (i) : (pre i).length = i.val + 1 := by
    have hi : i.val < v.length - (l + 1) := i.isLt
    exact List.length_take_of_le (by omega)
  have follows (i) : act δ (v.drop (i.val+1)) (a i) = act δ (v.drop (i.val+1)) (b i) := by
    have run (z) : act δ (v.drop (i.val+1)) (act δ (pre i) z) = act δ v z := by
      have hsplit : pre i ++ v.drop (i.val+1) = v := List.take_append_drop _ _
      calc
        _ = act δ (pre i ++ v.drop (i.val+1)) z := List.foldl_append.symm
        _ = act δ v z := by rw [hsplit]
    exact (run x).trans (he.trans (run y).symm)
  have bound (i) (w : List (Fin k)) (hw : act δ w (a i) = act δ w (b i)) :
      v.length ≤ i.val + 1 + w.length := by
    have hact (z) : act δ (pre i ++ w) z = act δ w (act δ (pre i) z) := List.foldl_append
    have hh := hv (pre i ++ w) (collision δ u _ hx hy hne
      ((hact x).trans (hw.trans (hact y).symm)))
    rwa [List.length_append, plen] at hh
  have maps : Set.MapsTo edge Set.univ (↑(E \ B) : Set (Finset (Fin n))) := by
    intro i _
    have hi : i.val < v.length - (l + 1) := i.isLt
    have hslow (w : List (Fin k)) (hw : w.length ≤ l) : act δ w (a i) ≠ act δ w (b i) := by
      intro hmerge
      have := bound i w hmerge
      omega
    have hab : a i ≠ b i := hslow [] (by simp)
    refine mem_sdiff.mpr ⟨cover _ _ hab ⟨_, follows i⟩ hslow, fun hb => ?_⟩
    have heX := (mem_filter.mp hb).2
    have ax := heX (show a i ∈ edge i by simp [edge])
    have bx := heX (show b i ∈ edge i by simp [edge])
    have hh := hv _ (collision δ u _ ax bx hab (follows i))
    rw [List.length_drop] at hh
    omega
  have mono (i j) (hij : edge i = edge j) : j.val ≤ i.val := by
    let w := v.drop (j.val+1)
    have hsame (p) (hp : p ∈ edge i) : act δ w p = act δ w (b j) := by
      rw [hij] at hp
      rcases mem_insert.mp hp with h1 | h2
      · rw [h1]; exact follows j
      · rw [mem_singleton.mp h2]
    have hh := bound i w ((hsame _ (by simp [edge])).trans (hsame _ (by simp [edge])).symm)
    have hi : i.val < v.length - (l + 1) := i.isLt
    unfold w at hh
    rw [List.length_drop] at hh
    omega
  have hcard : (univ : Finset (Fin N)).card ≤ (E \ B).card :=
    card_le_card_of_injOn edge (by simpa only [coe_univ] using maps)
      (fun i _ j _ h => Fin.ext (le_antisymm (mono j i h.symm) (mono i j h)))
  rw [card_univ, Fintype.card_fin, card_sdiff_of_subset hsub] at hcard
  have := card_le_card hsub
  unfold N at hcard
  omega

private lemma budget_step {D b c p q : ℕ} (_hb : b ≤ D) (hc : c < b)
    (hp : 2*p + 2*b ≤ 3*D+2) (hq : 2*q + c^2 ≤ c*(3*D+1)) :
    2*(p+q) + b^2 ≤ b*(3*D+1) := by
  let t := b - (c+1)
  have he : b = c+1+t := by unfold t; omega
  have hle : b+c ≤ 3*D+2 := by omega
  have h := Nat.mul_le_mul_left t hle
  rw [he] at hp h ⊢
  nlinarith

/-- Let D = n-r. Ignore pairs that cannot merge, and discard every pair
that can merge within l letters. If the remaining count plus l is at
most 3D/2, the first singular letter and all subsequent drops fit in
D² letters, provided 2l ≤ D+4. -/
lemma sparse_pairs (δ : Aut n k) (m : List (Fin k)) (hm : ∀ w, rank δ m ≤ rank δ w)
    (hn : rank δ m < n) (l : ℕ) (E : Finset (Finset (Fin n)))
    (cover : ∀ x y, x ≠ y → (∃ v, act δ v x = act δ v y) →
      (∀ v : List (Fin k), v.length ≤ l → act δ v x ≠ act δ v y) → {x,y} ∈ E)
    (hl : 2*l ≤ n - rank δ m + 4)
    (hs : 2*(l + E.card) ≤ 3*(n - rank δ m)) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  let D := n - rank δ m
  have aux (b : ℕ) (hb : b < D) (u : List (Fin k)) (hu : rank δ u = rank δ m + b) :
      ∃ w, rank δ (u ++ w) = rank δ m ∧ 2*w.length + b^2 ≤ b*(3*D+1) := by
    induction b using Nat.strong_induction_on generalizing u with
    | h b ih =>
      by_cases hz : b = 0
      · subst b
        exact ⟨[], by simpa using hu, by simp⟩
      obtain ⟨v, hd, hcost⟩ := count_pairs δ m u (by omega) l E cover
      let c := rank δ (u ++ v) - rank δ m
      have hc : c < b := by unfold c; omega
      have he : rank δ (u ++ v) = rank δ m + c := by
        unfold c
        have := hm (u ++ v)
        omega
      obtain ⟨z, hr, hlen⟩ := ih c hc (by omega) (u ++ v) he
      refine ⟨v ++ z, by rwa [← List.append_assoc], ?_⟩
      rw [List.length_append]
      exact budget_step hb.le hc (by unfold D at *; omega) hlen
  obtain ⟨a, ha⟩ := has_drop δ m hn
  let b := rank δ [a] - rank δ m
  have hb : b < D := by unfold b D; omega
  have he : rank δ [a] = rank δ m + b := by unfold b; have := hm [a]; omega
  obtain ⟨z, hz, hlz⟩ := aux b hb [a] he
  refine ⟨[a] ++ z, hz, ?_⟩
  rw [List.length_append, List.length_singleton]
  change 1 + z.length ≤ D^2
  let t := D - (b+1)
  have hD : D = b+1+t := by unfold t; omega
  rw [hD] at hlz ⊢
  nlinarith

/-- If the fibers of m contain at most three points each, the number of
pairs within them is at most 3(n-r)/2. In particular the sparse criterion
settles this case whenever m identifies every mergeable pair. -/
lemma small_fibers (δ : Aut n k) (m : List (Fin k)) (hm : ∀ w, rank δ m ≤ rank δ w)
    (hn : rank δ m < n)
    (fixed : ∀ x y, (∃ v, act δ v x = act δ v y) → act δ m x = act δ m y)
    (small : ∀ q, (univ.filter fun p => act δ m p = q).card ≤ 3) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2 := by
  let I := univ.image (act δ m)
  let F (q) := univ.filter fun p => act δ m p = q
  let P (q) := (F q).powersetCard 2
  let E := I.biUnion P
  have hsum : ∑ q ∈ I, (F q).card = n := by
    simpa only [card_univ, Fintype.card_fin, I, F] using
      (card_eq_sum_card_image (act δ m) univ).symm
  have hs (q) (hq : q ∈ I) : 2*(P q).card + 3 ≤ 3*(F q).card := by
    have hu : (F q).card ≤ 3 := small q
    obtain ⟨p, _, h⟩ := mem_image.mp hq
    have hl : 0 < (F q).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    unfold P
    rw [card_powersetCard]
    have : (F q).card = 1 ∨ (F q).card = 2 ∨ (F q).card = 3 := by omega
    rcases this with h1 | h2 | h3
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
  have hsize := sum_le_sum hs
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum, sum_const, Nat.nsmul_eq_mul] at hsize
  have he : E.card ≤ ∑ q ∈ I, (P q).card := card_biUnion_le
  have hi : I.card = rank δ m := rfl
  refine sparse_pairs δ m hm hn 0 E ?_ (by omega) (by omega)
  intro x y hxy hmerge _
  refine mem_biUnion.mpr ⟨act δ m x, mem_image.mpr ⟨x, mem_univ _, rfl⟩,
    mem_powersetCard.mpr ⟨?_, card_pair hxy⟩⟩
  intro p hp
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases mem_insert.mp hp with heq | heq
  · rw [heq]
  · rw [mem_singleton.mp heq, fixed x y hmerge]

private lemma action_append (δ : Aut n k) (u v : List (Fin k)) (A : Finset (Fin n)) :
    A.image (act δ (u ++ v)) = (A.image (act δ u)).image (act δ v) := by
  rw [image_image]
  exact congrArg (fun f : Fin n → Fin n => A.image f)
    (show act δ (u ++ v) = act δ v ∘ act δ u from funext fun _ => List.foldl_append)

/-- The action on the family of minimum images synchronizes. Before
two members first agree the unordered pair cannot repeat. -/
private lemma join_images (δ : Aut n k) (F : Finset (Finset (Fin n)))
    (closed : ∀ A ∈ F, ∀ w, A.image (act δ w) ∈ F)
    (A B : Finset (Fin n)) (ha : A ∈ F) (hb : B ∈ F)
    (together : ∃ w, A.image (act δ w) = B.image (act δ w)) :
    ∃ w : List (Fin k), w.length ≤ F.card.choose 2 ∧
      A.image (act δ w) = B.image (act δ w) := by
  classical
  have ex : ∃ d, ∃ w : List (Fin k), w.length = d ∧
      A.image (act δ w) = B.image (act δ w) := by
    obtain ⟨w, hw⟩ := together
    exact ⟨_, w, rfl, hw⟩
  obtain ⟨w, hw, he⟩ := Nat.find_spec ex
  have best (v : List (Fin k)) (h : A.image (act δ v) = B.image (act δ v)) :
      w.length ≤ v.length := hw.le.trans (Nat.find_min' ex ⟨v, rfl, h⟩)
  let P (i : Fin w.length) (X : Finset (Fin n)) := X.image (act δ (w.take i.val))
  let edge (i : Fin w.length) : Finset (Finset (Fin n)) := {P i A, P i B}
  have inside (i : Fin w.length) : edge i ∈ F.powersetCard 2 := by
    refine mem_powersetCard.mpr ⟨?_, card_pair ?_⟩
    · intro X hX
      rcases mem_insert.mp hX with h | h
      · rw [h]; exact closed _ ha _
      · rw [mem_singleton.mp h]; exact closed _ hb _
    · intro h
      have ht := best _ h
      rw [List.length_take_of_le i.isLt.le] at ht
      exact i.isLt.not_ge ht
  have mono (i j) (hij : edge i = edge j) : j.val ≤ i.val := by
    have same (X) (hx : X ∈ edge i) : X.image (act δ (w.drop j.val)) = B.image (act δ w) := by
      rw [hij] at hx
      rcases mem_insert.mp hx with h | h
      · rw [h]; unfold P
        rw [← action_append, List.take_append_drop, he]
      · rw [mem_singleton.mp h]; unfold P
        rw [← action_append, List.take_append_drop]
    have ht := best (w.take i.val ++ w.drop j.val) (by
      rw [action_append, action_append]
      exact (same (P i A) (by simp [edge])).trans (same (P i B) (by simp [edge])).symm)
    rw [List.length_append, List.length_take_of_le i.isLt.le, List.length_drop] at ht
    omega
  have hcard : (univ : Finset (Fin w.length)).card ≤ (F.powersetCard 2).card :=
    card_le_card_of_injOn edge (fun i _ => inside i)
      (fun i _ j _ h => Fin.ext (le_antisymm (mono j i h.symm) (mono i j h)))
  rw [card_univ, Fintype.card_fin, card_powersetCard] at hcard
  exact ⟨w, hcard, he⟩

/-- A cover by c minimum images inside a closed family of size M
suffices for a word of length at most (c-1) times M choose 2. -/
lemma cover_bound (δ : Aut n k) (m : List (Fin k)) (hm : ∀ w, rank δ m ≤ rank δ w)
    (F C : Finset (Finset (Fin n))) (sub : C ⊆ F)
    (mem : ∀ A ∈ F, ∃ v, rank δ v = rank δ m ∧ A = univ.image (act δ v))
    (closed : ∀ A ∈ F, ∀ w, A.image (act δ w) ∈ F)
    (cover : ∀ p, ∃ A ∈ C, p ∈ A) (hn : 0 < n) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (C.card - 1) * F.card.choose 2 := by
  classical
  have collapse (A) (ha : A ∈ F) : A.image (act δ m) = univ.image (act δ m) := by
    refine eq_of_subset_of_card_le (image_mono _ (subset_univ _)) ?_
    obtain ⟨v, _, rfl⟩ := mem _ ha
    rw [← image_append]
    exact hm _
  have aux (T : Finset (Finset (Fin n))) (hs : T ⊆ F) (ht : T.Nonempty) :
      ∃ u : List (Fin k), u.length ≤ (T.card - 1) * F.card.choose 2 ∧
        ∃ B ∈ F, ∀ A ∈ T, A.image (act δ u) = B := by
    induction T using Finset.induction_on with
    | empty => exact (not_nonempty_empty ht).elim
    | @insert A T ha ih =>
      have hA := hs (mem_insert_self A T)
      by_cases hne : T.Nonempty
      · obtain ⟨u, hu, B, hb, hB⟩ := ih ((subset_insert _ _).trans hs) hne
        have hU := closed A hA u
        obtain ⟨v, hv, he⟩ := join_images δ F closed _ B hU hb
          ⟨m, (collapse _ hU).trans (collapse B hb).symm⟩
        refine ⟨u ++ v, ?_, _, closed B hb v, ?_⟩
        · rw [List.length_append, card_insert_of_notMem ha, Nat.add_sub_cancel]
          have heq : T.card = T.card - 1 + 1 := by have := card_pos.mpr hne; omega
          calc
            _ ≤ (T.card-1)*F.card.choose 2 + F.card.choose 2 := Nat.add_le_add hu hv
            _ = T.card * F.card.choose 2 := by
              rw [← Nat.succ_mul, Nat.succ_eq_add_one, ← heq]
        · intro X hx
          rw [action_append]
          rcases mem_insert.mp hx with rfl | ht'
          · exact he
          · rw [hB X ht']
      · refine ⟨[], by simp, A, hA, ?_⟩
        intro X hx
        rcases mem_insert.mp hx with rfl | ht'
        · exact image_id
        · exact (hne ⟨_, ht'⟩).elim
  obtain ⟨A, hA, _⟩ := cover ⟨0, hn⟩
  obtain ⟨u, hu, B, hb, hB⟩ := aux C sub ⟨A, hA⟩
  refine ⟨u, le_antisymm ?_ (hm u), hu⟩
  have hcard : B.card = rank δ m := by
    obtain ⟨v, hv, rfl⟩ := mem _ hb
    exact hv
  rw [← hcard]
  apply card_le_card
  intro q hq
  obtain ⟨p, _, rfl⟩ := mem_image.mp hq
  obtain ⟨X, hx, hpx⟩ := cover p
  rw [← hB X hx]
  exact mem_image.mpr ⟨p, hpx, rfl⟩

/-- If prepending each single letter preserves all separations made by
v, then so does prepending an arbitrary word. -/
private lemma preserved (δ : Aut n k) (v : List (Fin k))
    (step : ∀ (a : Fin k) (x y : Fin n),
      act δ v x ≠ act δ v y → act δ v (δ x a) ≠ act δ v (δ y a)) :
    ∀ x y, (∃ w, act δ w x = act δ w y) → act δ v x = act δ v y := by
  rintro x y ⟨w, hw⟩
  induction w generalizing x y with
  | nil => exact congrArg (act δ v) (show x = y from hw)
  | cons a w ih =>
    by_contra h
    exact step a x y h (ih (δ x a) (δ y a) hw)

theorem main : H1 → H2 → OMA.R_sync_rank_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 n k δ m hm hr hn hn' hc hit miss hlow
  by_contra hbad
  have hlt : rank δ m < n := by omega
  have many (l : ℕ) (hl : 2*l ≤ n - rank δ m + 4)
      (E : Finset (Finset (Fin n)))
      (cover : ∀ x y, x ≠ y → (∃ v, act δ v x = act δ v y) →
        (∀ v : List (Fin k), v.length ≤ l → act δ v x ≠ act δ v y) → {x,y} ∈ E) :
      3*(n - rank δ m) < 2*(l + E.card) := by
    by_contra! h
    exact hbad (sparse_pairs δ m hm hlt l E cover hl h)
  have large (F C : Finset (Finset (Fin n))) (sub : C ⊆ F)
      (mem : ∀ A ∈ F, ∃ v, rank δ v = rank δ m ∧ A = univ.image (act δ v))
      (closed : ∀ A ∈ F, ∀ w, A.image (act δ w) ∈ F)
      (cover : ∀ p, ∃ A ∈ C, p ∈ A) :
      (n - rank δ m)^2 < (C.card - 1) * F.card.choose 2 := by
    obtain ⟨w, hw, hl⟩ := cover_bound δ m hm F C sub mem closed cover (by omega)
    exact lt_of_not_ge (fun h => hbad ⟨w, hw, hl.trans h⟩)
  by_cases hs : ∀ v, rank δ v = rank δ m →
      ∃ a x y, act δ v x ≠ act δ v y ∧ act δ v (δ x a) = act δ v (δ y a)
  · exact hbad (h2 n k δ m hm hr hn hn' hc hit miss hlow
      (price_obstruction δ m hm hlt hbad) many large hs)
  push Not at hs
  obtain ⟨v, hv, hstep⟩ := hs
  have hvmin : ∀ u, rank δ v ≤ rank δ u := fun u => hv.symm ▸ hm u
  have fixed := preserved δ v hstep
  have big : ∃ q, 4 ≤ (univ.filter fun p => act δ v p = q).card := by
    by_contra! hsmall
    have hw := small_fibers δ v hvmin (by omega) fixed (fun q => by
      have := hsmall q
      omega)
    rw [hv] at hw
    exact hbad hw
  apply hbad
  have result := h1 n k δ v hvmin
  rw [hv] at result
  exact result hr hn hn' hc hit miss hlow (price_obstruction δ m hm hlt hbad) many large fixed big

end OMA.R_sync_rank_conjecture_R2_H2_R1_H1_R1
