import OMAReductions.R_sync_aperiodic_strong_n_1_R2

-- Reduction sync-aperiodic-strong-n-1.R2.H1.R1 of step sync-aperiodic-strong-n-1.R2.H1
-- Credit: @winsid96

/-!
# Routing three outputs through two fibers

Let u have length s. Two routes on its three outputs that lead to a
common root can be turned into a reset at the cost of their total
length plus three copies of u. The routes can be chosen with total
length at most the number of states outside the root fiber.

Thus each fiber has at most 3s states in a counterexample, so n ≤ 9s.
If u moves an output, one route is empty and n ≤ 6s.
-/

namespace OMA.R_sync_aperiodic_strong_n_1_R2_H1_R1

open OMA.S_sync_aperiodic_strong_n_1 OMA.R_sync_aperiodic_strong_n_1_R2 Finset

/-- A shortest word reaching three outputs fixes all three. Any bridge
from x to y has to pay for the part of n - 3s outside the z fiber. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    (∀ v : List (Fin k), 4 * v.length < n → ∀ x y, ∃ z, act δ v z ≠ x ∧ act δ v z ≠ y) →
    ∀ (u : List (Fin k)) (p q r : Fin n),
    4 * u.length < n → n ≤ 9 * u.length →
    (∀ v : List (Fin k), v.length < u.length → ∀ a b c, ∃ z,
      act δ v z ≠ a ∧ act δ v z ≠ b ∧ act δ v z ≠ c) →
    (∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r) →
    act δ u p = p → act δ u q = q → act δ u r = r →
    (∀ y, (univ.filter fun x => act δ u x = y).card ≤ 3 * u.length) →
    (∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      act δ u x = x → act δ u y = y → act δ u z = z →
      ∀ v, act δ (v ++ u) x = y →
        n ≤ 3 * u.length + v.length + (univ.filter fun t => act δ u t = z).card) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

/-- Otherwise the word maps p to q and fixes q and r. Short continuations
from q and r cannot cross the boundary of the r fiber. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    (∀ v : List (Fin k), 4 * v.length < n → ∀ x y, ∃ z, act δ v z ≠ x ∧ act δ v z ≠ y) →
    ∀ (u : List (Fin k)) (p q r : Fin n),
    4 * u.length < n → n ≤ 6 * u.length →
    (∀ v : List (Fin k), v.length < u.length → ∀ a b c, ∃ z,
      act δ v z ≠ a ∧ act δ v z ≠ b ∧ act δ v z ≠ c) →
    (∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r) →
    act δ u p = q → act δ u q = q → act δ u r = r →
    (∀ y, (univ.filter fun x => act δ u x = y).card ≤ 3 * u.length) →
    n ≤ 3 * u.length + (univ.filter fun x => act δ u x = r).card →
    (∀ v : List (Fin k), 3 * u.length + v.length < n →
      act δ (v ++ u) r = r ∧ act δ (v ++ u) q ≠ r) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

variable {n k N : ℕ} {δ : Aut n k}

/-- After each route append u to return to the three outputs. If the
shorter resulting word does not reset the triple in two iterations,
it folds one point onto another and fixes the remaining two. -/
lemma shorter_first (ha : Aperiodic δ) (bad : ∀ w, Reset δ w → N ≤ w.length)
    (u f g : List (Fin k)) (p q r : Fin n)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : ∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r)
    (hf : ∀ x, act δ f x = p ∨ act δ f x = q ∨ act δ f x = r)
    (hg : ∀ x, act δ g x = p ∨ act δ g x = q ∨ act δ g x = r)
    (hm : act δ f p ≠ p) (hn : act δ g q ≠ q)
    (root : act δ f p = r ∨ act δ g q = r) (le : f.length ≤ g.length) :
    N ≤ u.length + f.length + g.length := by
  have finish (v : List (Fin k)) (hlen : v.length ≤ f.length + g.length)
      (eq : act δ v p = act δ v q) (er : act δ v p = act δ v r) :
      N ≤ u.length + f.length + g.length := by
    have hb := bad _ (reset_triple u v p q r h eq er)
    rw [List.length_append] at hb
    omega
  rcases (hf p).resolve_left hm with fp | fp
  · rcases first_exit ha f p q r hpq hqr fp hf with ⟨fq, fr⟩ | ⟨eq, er⟩
    · have gq := root.resolve_left (fun e => hqr (fp.symm.trans e))
      -- The two routes form a chain. Sending r back to p or q would
      -- make the composite exchange q and r.
      have gr : act δ g r = r := by
        have ns := no_swap ha (g ++ f) q r (by rw [act_append, gq, fr])
        rw [act_append] at ns
        rcases hg r with e | e | e
        · exact (hqr (ns (by rw [e, fp]))).elim
        · exact (hqr (ns (by rw [e, fq]))).elim
        · exact e
      apply finish (f ++ g) (by simp)
      · simp only [act_append, fp, fq]
      · simp only [act_append, fp, fr, gq, gr]
    · exact finish (f ++ f) (by simp only [List.length_append]; omega)
        (by simpa only [act_append] using eq) (by simpa only [act_append] using er)
  · have hf' (x) := (hf x).imp_right Or.symm
    rcases first_exit ha f p r q hpr hqr.symm fp hf' with ⟨fr, fq⟩ | ⟨er, eq⟩
    · have hg' (x) := (hg x).imp_right Or.symm
      rcases second_exit ha f g p r q hpq hqr.symm fp fr fq hn hg' with e | ⟨e₁, e₂, e₃⟩
      · apply finish (f ++ g) (by simp)
        · simp only [act_append, fp, fq, e]
        · simp only [act_append, fp, fr]
      · exact finish (g ++ f) (by simp only [List.length_append]; omega)
          (by simp only [act_append, e₁, e₃]) (by simp only [act_append, e₁, e₂])
    · exact finish (f ++ f) (by simp only [List.length_append]; omega)
        (by simpa only [act_append] using eq) (by simpa only [act_append] using er)

/-- The first two outputs move, and at least one goes to the third.
The routes may have different lengths and need not be shortest. -/
lemma route_bound (ha : Aperiodic δ) (bad : ∀ w, Reset δ w → N ≤ w.length)
    (u : List (Fin k)) (p q r : Fin n)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : ∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r)
    (v w : List (Fin k))
    (hv : act δ (v ++ u) p ≠ p) (hw : act δ (w ++ u) q ≠ q)
    (root : act δ (v ++ u) p = r ∨ act δ (w ++ u) q = r) :
    N ≤ 3 * u.length + v.length + w.length := by
  let f := v ++ u
  let g := w ++ u
  have cover (t : List (Fin k)) (x : Fin n) :
      act δ (t ++ u) x = p ∨ act δ (t ++ u) x = q ∨ act δ (t ++ u) x = r := by
    simp only [act_append]
    exact h _
  rcases le_total f.length g.length with le | le
  · have b := shorter_first ha bad u f g p q r hpq hpr hqr h (cover v) (cover w) hv hw root le
    simp only [f, g, List.length_append] at b
    omega
  · have b := shorter_first ha bad u g f q p r hpq.symm hqr hpr
      (fun x => (or_left_comm.mp (h x))) (fun x => or_left_comm.mp (cover w x))
      (fun x => or_left_comm.mp (cover v x)) hw hv root.symm le
    simp only [f, g, List.length_append] at b
    omega

/-- Head from p to the root fiber C. Stop the second path from q as
soon as it reaches C or the first path. The two sets of proper prefix
states are disjoint and avoid C, so their sizes add. -/
lemma two_paths (hs : Strong δ) (C : Finset (Fin n)) (hC : C.Nonempty) (p q : Fin n) :
    ∃ v w : List (Fin k),
      v.length + w.length + C.card ≤ n ∧ act δ v p ∈ C ∧
      (act δ w q ∈ C ∨ ∃ i < v.length, act δ w q = act δ (v.take i) p) := by
  obtain ⟨v, hv, _, hout, hinj⟩ := shortest_path_to_set hs p C hC
  let pre (i : ℕ) := act δ (v.take i) p
  let P := (range v.length).image pre
  have hc : P.card = v.length := by
    have hi : Set.InjOn pre ↑(range v.length) := by
      intro i ei j ej e
      exact hinj i j (mem_range.mp ei) (mem_range.mp ej) e
    exact (card_image_of_injOn hi).trans (card_range _)
  have hd : Disjoint C P := by
    rw [disjoint_left]
    intro y hy hP
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hP
    exact hout i (mem_range.mp hi) hy
  obtain ⟨w, hw, endw⟩ := shortest_path_len_le hs q (C ∪ P) (hC.mono subset_union_left)
  have size := card_le_univ (C ∪ P)
  rw [card_union_of_disjoint hd, hc, Fintype.card_fin] at size
  rw [card_union_of_disjoint hd, hc] at hw
  refine ⟨v, w, by omega, hv, ?_⟩
  rcases mem_union.mp endw with e | e
  · exact Or.inl e
  · obtain ⟨i, hi, he⟩ := mem_image.mp e
    exact Or.inr ⟨i, mem_range.mp hi, he.symm⟩

/-- For a two-point cover, the fiber of the other output is disjoint
from the designated fiber. This also handles a redundant output. -/
lemma pair_via (hs : Strong δ) (ha : Aperiodic δ)
    (u : List (Fin k)) (p r : Fin n) (h : ∀ x, act δ u x = p ∨ act δ u x = r) :
    ∃ w, w.length + (univ.filter fun x => act δ u x = r).card ≤ n + 3 * u.length ∧
      Reset δ w := by
  by_cases e : p = r
  · subst p
    have hc := card_le_univ (univ.filter fun x => act δ u x = r)
    rw [Fintype.card_fin] at hc
    exact ⟨u, by omega, r, fun x => (h x).elim id id⟩
  obtain ⟨w, hw, hr⟩ := pair_cost hs ha u p r h
  have le := card_le_univ (univ.filter fun x => act δ u x = p ∨ act δ u x = r)
  rw [← add_fibers (act δ u) e, Fintype.card_fin] at le
  exact ⟨w, by omega, hr⟩

/-- For any designated output r the cost is at most three copies of
u and one letter for each state outside its fiber. At a meeting in
the q fiber, charge the prefix of v to p and its suffix to q. -/
theorem reset_via_fiber (hs : Strong δ) (ha : Aperiodic δ)
    (u : List (Fin k)) (p q r : Fin n)
    (h : ∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r) :
    ∃ w, w.length + (univ.filter fun x => act δ u x = r).card ≤ n + 3 * u.length ∧
      Reset δ w := by
  by_cases hpq : p = q
  · subst p
    exact pair_via hs ha u q r (by intro x; have := h x; tauto)
  by_cases hpr : p = r
  · subst p
    exact pair_via hs ha u q r (by intro x; have := h x; tauto)
  by_cases hqr : q = r
  · subst q
    exact pair_via hs ha u p r (by intro x; have := h x; tauto)
  let C := univ.filter fun x => act δ u x = r
  have cap := card_le_univ C
  rw [Fintype.card_fin] at cap
  change ∃ w, w.length + C.card ≤ _ ∧ Reset δ w
  by_cases hc : C.Nonempty
  · by_contra no
    have bad (w) (hw : Reset δ w) : n + 3 * u.length - C.card + 1 ≤ w.length := by
      by_contra! lt
      exact no ⟨w, by omega, hw⟩
    obtain ⟨v, w, size, hv, hw⟩ := two_paths hs C hc p q
    have vt : act δ (v ++ u) p = r := by
      rw [act_append]
      exact (mem_filter.mp hv).2
    by_cases back : act δ (w ++ u) q = q
    · obtain ⟨i, hi, meet⟩ := hw.resolve_left (by
        intro e
        rw [act_append] at back
        exact hqr (back.symm.trans (mem_filter.mp e).2))
      have pq : act δ (v.take i ++ u) p = q := by
        rw [act_append, ← meet, ← act_append, back]
      have qr : act δ ((w ++ v.drop i) ++ u) q = r := by
        rw [act_append, act_append, meet, ← act_append δ (v.take i) (v.drop i),
          List.take_append_drop, ← act_append, vt]
      have bound := route_bound ha bad u p q r hpq hpr hqr h (v.take i) (w ++ v.drop i)
        (by rw [pq]; exact Ne.symm hpq) (by rw [qr]; exact Ne.symm hqr) (Or.inr qr)
      simp only [List.length_take, List.length_append, List.length_drop] at bound
      omega
    · have bound := route_bound ha bad u p q r hpq hpr hqr h v w
        (fun e => hpr (e.symm.trans vt)) back (Or.inl vt)
      omega
  · have cov (x) : act δ u x = p ∨ act δ u x = q := by
      rcases h x with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact (hc ⟨x, mem_filter.mpr ⟨mem_univ _, e⟩⟩).elim
    obtain ⟨w, hw, hr⟩ := pair_cost hs ha u p q cov
    have le := card_le_univ (univ.filter fun x => act δ u x = p)
    rw [Fintype.card_fin] at le
    rw [not_nonempty_iff_eq_empty.mp hc, card_empty]
    exact ⟨w, by omega, hr⟩

/-- An exit from the third fiber completes any first move x to y. -/
lemma move_bound (hs : Strong δ) (ha : Aperiodic δ)
    (bad : ∀ w, Reset δ w → n ≤ w.length)
    (u : List (Fin k)) (x y z : Fin n)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ∀ t, act δ u t = x ∨ act δ u t = y ∨ act δ u t = z)
    (v : List (Fin k)) (e : act δ (v ++ u) x = y) :
    n ≤ 3 * u.length + v.length + (univ.filter fun t => act δ u t = z).card := by
  have ne : ∃ t, act δ u t ≠ z := ⟨act δ v x, by
    rw [act_append] at e
    exact fun he => hyz (e.symm.trans he)⟩
  obtain ⟨w, hw, ew⟩ := exit_fiber hs u z ne
  have b := route_bound ha bad u x z y hxz hxy hyz.symm
    (fun t => (h t).imp_right Or.symm) v w (by rw [e]; exact hxy.symm) ew (Or.inl e)
  omega

lemma all_fibers (hs : Strong δ) (ha : Aperiodic δ)
    (bad : ∀ w, Reset δ w → N ≤ w.length)
    (u : List (Fin k)) (p q r : Fin n)
    (h : ∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r) :
    3 * N ≤ 2 * n + 9 * u.length ∧
      ∀ y, N + (univ.filter fun x => act δ u x = y).card ≤ n + 3 * u.length := by
  obtain ⟨a, ca, ra⟩ := reset_via_fiber hs ha u q r p (by intro t; have := h t; tauto)
  obtain ⟨b, cb, rb⟩ := reset_via_fiber hs ha u p r q (fun t => (h t).imp_right Or.symm)
  obtain ⟨c, cc, rc⟩ := reset_via_fiber hs ha u p q r h
  have ba := bad a ra
  have bb := bad b rb
  have bc := bad c rc
  constructor
  · let A := univ.filter fun x => act δ u x = p
    let B := univ.filter fun x => act δ u x = q
    let C := univ.filter fun x => act δ u x = r
    have he : A ∪ (B ∪ C) = univ := by
      ext t
      simp [A, B, C, h t]
    have bound := card_union_le A (B ∪ C)
    rw [he, card_univ, Fintype.card_fin] at bound
    have sub := card_union_le B C
    change a.length + A.card ≤ _ at ca
    change b.length + B.card ≤ _ at cb
    change c.length + C.card ≤ _ at cc
    omega
  · intro y
    by_cases hit : ∃ t, act δ u t = y
    · obtain ⟨t, rfl⟩ := hit
      rcases h t with e | e | e <;> rw [e] <;> omega
    · have e : (univ.filter fun x => act δ u x = y) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact hit ⟨t, (mem_filter.mp ht).2⟩
      rw [e, card_empty]
      omega

/-- A word with at most three outputs gives a reset of length at most
three times its length plus the integer part of two thirds of n. -/
theorem triple_cost (hs : Strong δ) (ha : Aperiodic δ)
    (u : List (Fin k)) (p q r : Fin n)
    (h : ∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r) :
    ∃ w, w.length ≤ 3 * u.length + 2 * n / 3 ∧ Reset δ w := by
  by_contra no
  have bad (w) (hw : Reset δ w) : 3 * u.length + 2 * n / 3 + 1 ≤ w.length := by
    by_contra! lt
    exact no ⟨w, by omega, hw⟩
  have bound := (all_fibers hs ha bad u p q r h).1
  omega

/-- If u moves p to q, the empty route already connects them. Any
crossing of the r fiber by q or r then completes a pair of routes. -/
lemma moved (step : H2) (hn : 1 ≤ n) (hs : Strong δ) (ha : Aperiodic δ)
    (bad : ∀ w, Reset δ w → n ≤ w.length)
    (two : ∀ v : List (Fin k), 4 * v.length < n → ∀ x y, ∃ z, act δ v z ≠ x ∧ act δ v z ≠ y)
    (u : List (Fin k)) (hu : 4 * u.length < n)
    (short : ∀ v : List (Fin k), v.length < u.length → ∀ a b c, ∃ z,
      act δ v z ≠ a ∧ act δ v z ≠ b ∧ act δ v z ≠ c)
    (bounds : ∀ y, (univ.filter fun x => act δ u x = y).card ≤ 3 * u.length)
    (p q r : Fin n) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : ∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r)
    (e : act δ u p = q) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w := by
  rcases first_exit ha u p q r hpq hqr e h with ⟨eq, er⟩ | ⟨eq, er⟩
  · have lower := move_bound hs ha bad u p q r hpq hpr hqr h [] e
    simp only [List.length_nil, Nat.add_zero] at lower
    have upper := bounds r
    refine step n k δ hn hs ha two u p q r hu (by omega) short h e eq er bounds lower ?_
    intro v hv
    have moved_p : act δ ([] ++ u) p ≠ p := by
      change act δ u p ≠ p
      rw [e]
      exact hpq.symm
    constructor
    · by_contra ex
      have b := route_bound ha bad u p r q hpr hpq hqr.symm
        (fun t => (h t).imp_right Or.symm) [] v moved_p ex (Or.inl e)
      simp only [List.length_nil] at b
      omega
    · intro ex
      have b := route_bound ha bad u p q r hpq hpr hqr h [] v moved_p
        (by rw [ex]; exact hqr.symm) (Or.inr ex)
      simp only [List.length_nil] at b
      omega
  · have b := bad _ (reset_triple u (u ++ u) p q r h
      (by simpa only [act_append] using eq) (by simpa only [act_append] using er))
    simp only [List.length_append] at b
    omega

/-- A shortest three-output word suffices. No restrictions on the
original fiber sizes or on the original upper bound for n are needed. -/
theorem main : H1 → H2 → OMA.R_sync_aperiodic_strong_n_1_R2.H1 := by
  classical
  intro fixed contract n k δ hn hs ha two u₀ p₀ q₀ r₀ hu₀ _ cover₀ _
  by_contra no
  have bad (w) (hw : Reset δ w) : n ≤ w.length := by
    by_contra! lt
    exact no ⟨w, by omega, hw⟩
  let P (m : ℕ) := ∃ (v : List (Fin k)) (a b c : Fin n),
    v.length = m ∧ ∀ t, act δ v t = a ∨ act δ v t = b ∨ act δ v t = c
  have init : P u₀.length := ⟨u₀, p₀, q₀, r₀, rfl, cover₀⟩
  have ex : ∃ m, P m := ⟨_, init⟩
  obtain ⟨u, p, q, r, he, h⟩ := Nat.find_spec ex
  have hu : 4 * u.length < n := by
    have le := Nat.find_min' ex init
    omega
  have short (v : List (Fin k)) (hv : v.length < u.length) (a b c : Fin n) :
      ∃ z, act δ v z ≠ a ∧ act δ v z ≠ b ∧ act δ v z ≠ c := by
    by_contra! contra
    apply Nat.find_min ex (show v.length < Nat.find ex by omega)
    refine ⟨v, a, b, c, rfl, fun t => ?_⟩
    have := contra t
    tauto
  have hpq : p ≠ q := by
    obtain ⟨t, hx, hy⟩ := two u hu q r
    have := h t
    grind
  have hpr : p ≠ r := by
    obtain ⟨t, hx, hy⟩ := two u hu q r
    have := h t
    grind
  have hqr : q ≠ r := by
    obtain ⟨t, hx, hy⟩ := two u hu p r
    have := h t
    grind
  obtain ⟨total_bound, local_bound⟩ := all_fibers hs ha bad u p q r h
  have size : n ≤ 9 * u.length := by omega
  have bounds (y) : (univ.filter fun x => act δ u x = y).card ≤ 3 * u.length := by
    have := local_bound y
    omega
  have stable (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (cov : ∀ t, act δ u t = x ∨ act δ u t = y ∨ act δ u t = z) : act δ u x = x := by
    rcases cov x with e | e | e
    · exact e
    · exact (no (moved contract hn hs ha bad two u hu short bounds x y z hxy hxz hyz cov e)).elim
    · exact (no (moved contract hn hs ha bad two u hu short bounds x z y hxz hxy hyz.symm
        (fun t => (cov t).imp_right Or.symm) e)).elim
  have ep := stable p q r hpq hpr hqr h
  have eq := stable q p r hpq.symm hqr hpr (fun t => or_left_comm.mp (h t))
  have er := stable r p q hpr.symm hqr.symm hpq (by intro t; have := h t; tauto)
  apply no
  refine fixed n k δ hn hs ha two u p q r hu size short h ep eq er bounds ?_
  intro x y z hxy hxz hyz ex₁ ey₁ ez₁ v hv
  have cov (t) : act δ u t = x ∨ act δ u t = y ∨ act δ u t = z := by
    have tx := h x
    have ty := h y
    have tz := h z
    have tt := h t
    rw [ex₁] at tx
    rw [ey₁] at ty
    rw [ez₁] at tz
    grind
  exact move_bound hs ha bad u x y z hxy hxz hyz cov v hv

end OMA.R_sync_aperiodic_strong_n_1_R2_H1_R1
