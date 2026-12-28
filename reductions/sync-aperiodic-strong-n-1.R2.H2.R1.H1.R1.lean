import OMAReductions.R_sync_aperiodic_strong_n_1_R2_H2_R1

-- Reduction sync-aperiodic-strong-n-1.R2.H2.R1.H1.R1
-- Credit: @winsid96

/-!
# Growing a reset fiber with one initial letter in reserve

For a chosen idempotent a and a growing set S, only two kinds of states
inside S need to stay synchronized. Keep the fixed points of a and
every state reachable in one step from outside S. The second condition
allows the next incoming edge to extend the set. Once S is full, prepend
a to send every state to a fixed point.

Two disjoint paths give a separate obstruction. If only one letter
can move multiple states, any blocking cut would yield a word that
swaps two states. This proves the n - 1 bound in that case.

If the supports of letters moving at least two states form a chain, a
largest one works in reserve. This gives a reset of length at most n,
or n - 1 if any word of length s sends s + 2 states to one point.
-/

namespace OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1_H1_R1

open OMA.S_sync_aperiodic_strong_n_1 Finset
open OMA.R_sync_aperiodic_strong_n_1_R2 (act_append)
open OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1 (crossing)

/-- A reserve works. Every word of length s has fibers of size at most
s + 1, and a reset of length exactly n is already available. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    (∀ (u : List (Fin k)), 4 * u.length < n → ∀ p q r, ∃ x,
      act δ u x ≠ p ∧ act δ u x ≠ q ∧ act δ u x ≠ r) →
    k ≤ 2 * (n - 1) →
    (∀ a, ∃ p q, ∀ w, act δ w p = q → a ∈ w) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ (∃ x, x ∉ S) ∧
      ∀ a x, x ∉ S → δ x a ∈ S → ∃ y ∈ S, δ y a ∉ S) →
    (∀ a x, δ (δ x a) a = δ x a) →
    (∀ a : Fin k, ∃ b, b ≠ a ∧ ∃ x y, x ≠ y ∧ δ x b ≠ x ∧ δ y b ≠ y) →
    (∃ a, ∀ S : Finset (Fin n), S.Nonempty → (∃ x, x ∉ S) →
      ∃ (x : Fin n) (b : Fin k), x ∉ S ∧ δ x b ∈ S ∧
        ∀ y ∈ S, (δ y a = y ∨ ∃ z ∉ S, ∃ c, δ z c = y) → δ y b = y) →
    (∀ (u : List (Fin k)) (r : Fin n),
      (univ.filter fun x => act δ u x = r).card ≤ u.length + 1) →
    (∃ w : List (Fin k), w.length = n ∧ Reset δ w) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

/-- No reserve works. Two letters moving multiple states have incomparable
supports, every reserve has a blocking cut, and some synchronizable set
cannot gain even the length of a nonempty prefix by taking its preimage. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    (∀ (u : List (Fin k)), 4 * u.length < n → ∀ p q r, ∃ x,
      act δ u x ≠ p ∧ act δ u x ≠ q ∧ act δ u x ≠ r) →
    k ≤ 2 * (n - 1) →
    (∀ a, ∃ p q, ∀ w, act δ w p = q → a ∈ w) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ (∃ x, x ∉ S) ∧
      ∀ a x, x ∉ S → δ x a ∈ S → ∃ y ∈ S, δ y a ∉ S) →
    (∀ a x, δ (δ x a) a = δ x a) →
    (∃ b c, (∃ x y, x ≠ y ∧ δ x b ≠ x ∧ δ y b ≠ y) ∧
      (∃ x y, x ≠ y ∧ δ x c ≠ x ∧ δ y c ≠ y) ∧
      (∃ x, δ x b ≠ x ∧ δ x c = x) ∧ ∃ y, δ y c ≠ y ∧ δ y b = y) →
    (∀ a, ∃ S : Finset (Fin n), S.Nonempty ∧ (∃ x, x ∉ S) ∧
      ∀ x b, x ∉ S → δ x b ∈ S → ∃ y ∈ S,
        (δ y a = y ∨ ∃ z ∉ S, ∃ c, δ z c = y) ∧ δ y b ≠ y) →
    (∃ (S : Finset (Fin n)) (w : List (Fin k)) (r : Fin n),
      S.Nonempty ∧ S ≠ univ ∧ w.length < S.card ∧
      (∀ x ∈ S, act δ w x = r) ∧
      ∀ v : List (Fin k), 0 < v.length →
        (univ.filter fun x => act δ v x ∈ S).card < S.card + v.length) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

variable {n k : ℕ} {δ : Aut n k}

/-- Extend a word synchronizing T to r. One extra letter suffices
after at most n - |T| extensions, even if earlier states are lost. -/
theorem grow_fiber (a : Fin k) (idem : ∀ x, δ (δ x a) a = δ x a)
    (step : ∀ S : Finset (Fin n), S.Nonempty → (∃ x, x ∉ S) →
      ∃ (x : Fin n) (b : Fin k), x ∉ S ∧ δ x b ∈ S ∧
        ∀ y ∈ S, (δ y a = y ∨ ∃ z ∉ S, ∃ c, δ z c = y) → δ y b = y)
    (T : Finset (Fin n)) (ne : T.Nonempty) (u : List (Fin k)) (r : Fin n)
    (seed : ∀ x ∈ T, act δ u x = r) :
    ∃ w, w.length + T.card ≤ n + u.length + 1 ∧ ∀ x, act δ w x = r := by
  classical
  let live (S : Finset (Fin n)) (x : Fin n) :=
    δ x a = x ∨ ∃ z ∉ S, ∃ c, δ z c = x
  let family := univ.filter fun S : Finset (Fin n) =>
    ∃ v : List (Fin k), v.length + T.card ≤ S.card + u.length ∧
      ∀ x ∈ S, live S x → act δ v x = r
  have init : T ∈ family := mem_filter.mpr
    ⟨mem_univ _, u, by omega, fun x hx _ => seed x hx⟩
  obtain ⟨S, hS, maximal⟩ := exists_max_image family card ⟨T, init⟩
  obtain ⟨v, cost, ok⟩ := (mem_filter.mp hS).2
  have nonempty := card_pos.mp (lt_of_lt_of_le (card_pos.mpr ne) (maximal T init))
  have full (x : Fin n) : x ∈ S := by
    by_contra outside
    obtain ⟨y, b, hy, into, fix⟩ := step S nonempty ⟨x, outside⟩
    have more : insert y S ∈ family := by
      refine mem_filter.mpr ⟨mem_univ _, b :: v, ?_, ?_⟩
      · rw [List.length_cons, card_insert_of_notMem hy]
        omega
      · intro z hz active
        change act δ v (δ z b) = r
        rcases mem_insert.mp hz with e | old
        · subst z
          exact ok _ into (Or.inr ⟨y, hy, b, rfl⟩)
        · have was : live S z := by
            rcases active with e | ⟨t, ht, c, e⟩
            · exact Or.inl e
            · exact Or.inr ⟨t, fun h => ht (mem_insert_of_mem h), c, e⟩
          rw [fix z old was]
          exact ok z old was
    have cap := maximal _ more
    rw [card_insert_of_notMem hy] at cap
    omega
  have upper := card_le_univ S
  rw [Fintype.card_fin] at upper
  exact ⟨a :: v, by rw [List.length_cons]; omega,
    fun x => ok (δ x a) (full _) (Or.inl (idem x))⟩

/-- Choose the largest support among letters moving at least two
states. At each cut use an entering letter of smallest support.
If it moves a protected state y, either the largest support omitted y
or another entering letter fixes y by idempotence. -/
lemma nested_reserve (hs : Strong δ) (idem : ∀ a x, δ (δ x a) a = δ x a)
    (has : ∃ a x y, x ≠ y ∧ δ x a ≠ x ∧ δ y a ≠ y)
    (chain : ∀ b c, (∃ x y, x ≠ y ∧ δ x b ≠ x ∧ δ y b ≠ y) →
      (∃ x y, x ≠ y ∧ δ x c ≠ x ∧ δ y c ≠ y) →
      (∀ z, δ z b ≠ z → δ z c ≠ z) ∨ (∀ z, δ z c ≠ z → δ z b ≠ z)) :
    ∃ a, ∀ S : Finset (Fin n), S.Nonempty → (∃ x, x ∉ S) →
      ∃ (x : Fin n) (b : Fin k), x ∉ S ∧ δ x b ∈ S ∧
        ∀ y ∈ S, (δ y a = y ∨ ∃ z ∉ S, ∃ c, δ z c = y) → δ y b = y := by
  classical
  let D (b : Fin k) := univ.filter fun x => δ x b ≠ x
  let many (b : Fin k) := ∃ x y, x ≠ y ∧ δ x b ≠ x ∧ δ y b ≠ y
  have sub {b c} (hb : many b) (hc : many c) (le : (D b).card ≤ (D c).card) :
      ∀ x, δ x b ≠ x → δ x c ≠ x := by
    rcases chain b c hb hc with h | h
    · exact h
    · have incl : D c ⊆ D b := by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩
      have e := eq_of_subset_of_card_le incl le
      intro x hx
      have mem : x ∈ D c := e.symm ▸ (show x ∈ D b from mem_filter.mpr ⟨mem_univ _, hx⟩)
      exact (mem_filter.mp mem).2
  obtain ⟨b₀, hb₀⟩ := has
  obtain ⟨a, ha, maxa⟩ := exists_max_image (univ.filter many) (fun b => (D b).card)
    ⟨b₀, mem_filter.mpr ⟨mem_univ _, hb₀⟩⟩
  refine ⟨a, ?_⟩
  intro S ne out
  have nc : Sᶜ.Nonempty := by
    obtain ⟨z, hz⟩ := out
    exact ⟨z, mem_compl.mpr hz⟩
  obtain ⟨t, ht⟩ := ne
  obtain ⟨x₀, hx₀, b, h₀⟩ := crossing hs Sᶜ nc ⟨t, by simpa using ht⟩
  let enters (c : Fin k) := ∃ x ∉ S, δ x c ∈ S
  obtain ⟨d, hd, mind⟩ := exists_min_image (univ.filter enters) (fun c => (D c).card)
    ⟨b, mem_filter.mpr ⟨mem_univ _, x₀, mem_compl.mp hx₀, by simpa using h₀⟩⟩
  obtain ⟨x, hx, hxd⟩ := (mem_filter.mp hd).2
  have moves {c : Fin k} {z} (hz : z ∉ S) (hc : δ z c ∈ S) : δ z c ≠ z :=
    fun e => hz (e ▸ hc)
  refine ⟨x, d, hx, hxd, ?_⟩
  intro y hy live
  by_contra moved
  have md : many d := ⟨x, y, fun e => hx (e.symm ▸ hy), moves hx hxd, moved⟩
  rcases live with fixed | ⟨z, hz, c, he⟩
  · exact sub md (mem_filter.mp ha).2 (maxa d (mem_filter.mpr ⟨mem_univ _, md⟩)) y moved fixed
  · have cen : δ z c ∈ S := he.symm ▸ hy
    have cy : δ y c = y := by rw [← he, idem]
    -- A single-state move from outside already satisfies the cut condition.
    by_cases mc : many c
    · exact sub md mc (mind c (mem_filter.mpr ⟨mem_univ _, z, hz, cen⟩)) y moved cy
    · have small : D c ⊆ {z} := by
        intro u hu
        apply mem_singleton.mpr
        by_contra e
        exact mc ⟨u, z, e, (mem_filter.mp hu).2, moves hz cen⟩
      have high : ({x, y} : Finset (Fin n)) ⊆ D d := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨mem_filter.mpr ⟨mem_univ _, moves hx hxd⟩, mem_filter.mpr ⟨mem_univ _, moved⟩⟩
      have lt := (card_le_card high).trans ((mind c
        (mem_filter.mpr ⟨mem_univ _, z, hz, cen⟩)).trans (card_le_card small))
      have xy : x ≠ y := fun e => hx (e.symm ▸ hy)
      simp [xy] at lt

/-- Choose a largest subset synchronizable in fewer letters than its
cardinality. It blocks expansion by arbitrary words, not just letters. -/
lemma maximal_set (hn : 1 ≤ n) (bad : ∀ w, Reset δ w → n ≤ w.length) :
    ∃ (S : Finset (Fin n)) (w : List (Fin k)) (r : Fin n),
      S.Nonempty ∧ S ≠ univ ∧ w.length < S.card ∧
      (∀ x ∈ S, act δ w x = r) ∧
      ∀ v : List (Fin k), 0 < v.length →
        (univ.filter fun x => act δ v x ∈ S).card < S.card + v.length := by
  classical
  let family := univ.filter fun S : Finset (Fin n) =>
    ∃ (w : List (Fin k)) (r : Fin n), w.length < S.card ∧ ∀ x ∈ S, act δ w x = r
  let p : Fin n := ⟨0, hn⟩
  have init : {p} ∈ family := by
    refine mem_filter.mpr ⟨mem_univ _, [], p, by simp, ?_⟩
    intro x hx
    exact mem_singleton.mp hx
  obtain ⟨S, hS, largest⟩ := exists_max_image family card ⟨_, init⟩
  obtain ⟨w, r, hw, ok⟩ := (mem_filter.mp hS).2
  refine ⟨S, w, r, card_pos.mp (by omega), ?_, hw, ok, ?_⟩
  · intro e
    have b := bad w ⟨r, fun x => ok x (by rw [e]; exact mem_univ _)⟩
    rw [e, card_univ, Fintype.card_fin] at hw
    omega
  · intro v hv
    let T := univ.filter fun x => act δ v x ∈ S
    change T.card < _
    by_contra! big
    have mem : T ∈ family := by
      refine mem_filter.mpr ⟨mem_univ _, v ++ w, r, ?_, ?_⟩
      · rw [List.length_append]
        omega
      · intro x hx
        rw [act_append]
        exact ok _ (mem_filter.mp hx).2
    have := largest T mem
    omega

/-- A single letter moving several states is allowed. More generally,
the supports of such letters may be nested. The estimate holds for
every seed word and any nonempty fiber of that word. -/
theorem nested_cost (hs : Strong δ) (idem : ∀ a x, δ (δ x a) a = δ x a)
    (has : ∃ a x y, x ≠ y ∧ δ x a ≠ x ∧ δ y a ≠ y)
    (chain : ∀ b c, (∃ x y, x ≠ y ∧ δ x b ≠ x ∧ δ y b ≠ y) →
      (∃ x y, x ≠ y ∧ δ x c ≠ x ∧ δ y c ≠ y) →
      (∀ z, δ z b ≠ z → δ z c ≠ z) ∨ (∀ z, δ z c ≠ z → δ z b ≠ z))
    (u : List (Fin k)) (r : Fin n) (hit : ∃ x, act δ u x = r) :
    ∃ w, w.length + (univ.filter fun x => act δ u x = r).card ≤ n + u.length + 1 ∧
      ∀ x, act δ w x = r := by
  obtain ⟨a, step⟩ := nested_reserve hs idem has chain
  obtain ⟨x, hx⟩ := hit
  exact grow_fiber a (idem a) step _ ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩ u r
    (fun _ h => (mem_filter.mp h).2)

open OMA.R_sync_aperiodic_strong_n_1_R2 (no_swap shortest_path_to_set)

/-- Two disjoint simple paths starting at fixed points of a can be
followed simultaneously if every other letter moves at most one state.
Read the paths backwards. An ordinary last edge can be taken alone.
Two a edges can be taken together, padding an empty path at its start. -/
lemma follow_two (a : Fin k)
    (single : ∀ b, b ≠ a → ∀ x y, δ x b ≠ x → δ y b ≠ y → x = y)
    (P Q : ℕ → Fin n) (m l : ℕ)
    (sep : ∀ i j, i ≤ m → j ≤ l → P i ≠ Q j)
    (fp : δ (P 0) a = P 0) (fq : δ (Q 0) a = Q 0)
    (ep : ∀ i < m, P i ≠ P (i+1) ∧ ∃ b, δ (P i) b = P (i+1))
    (eq : ∀ j < l, Q j ≠ Q (j+1) ∧ ∃ b, δ (Q j) b = Q (j+1)) :
    ∃ w, act δ w (P 0) = P m ∧ act δ w (Q 0) = Q l := by
  have last (R : ℕ → Fin n) (s : ℕ) (fix : δ (R 0) a = R 0)
      (edge : ∀ i < s, R i ≠ R (i+1) ∧ ∃ b, δ (R i) b = R (i+1))
      (i : ℕ) (hi : i ≤ s) :
      ∃ t b, t ≤ i ∧ (i = 0 ∨ t < i) ∧ δ (R t) b = R i ∧
        (b ≠ a → t < i ∧ δ (R t) b ≠ R t) := by
    cases i with
    | zero => exact ⟨0, a, le_rfl, Or.inl rfl, fix, fun e => (e rfl).elim⟩
    | succ i =>
      obtain ⟨ne, b, hb⟩ := edge i hi
      exact ⟨i, b, by omega, Or.inr (by omega), hb,
        fun _ => ⟨by omega, fun e => ne (e.symm.trans hb)⟩⟩
  have reach (d : ℕ) : ∀ i j, i ≤ m → j ≤ l → i+j ≤ d →
      ∃ w, act δ w (P 0) = P i ∧ act δ w (Q 0) = Q j := by
    induction d with
    | zero =>
      intro i j _ _ le
      have : i = 0 := by omega
      have : j = 0 := by omega
      subst i
      subst j
      exact ⟨[], rfl, rfl⟩
    | succ d ih =>
      intro i j hi hj le
      by_cases old : i+j ≤ d
      · exact ih i j hi hj old
      obtain ⟨t, b, ht, it, eb, mb⟩ := last P m fp ep i hi
      obtain ⟨u, c, hu, ju, ec, mc⟩ := last Q l fq eq j hj
      by_cases nb : b = a
      · by_cases nc : c = a
        · subst b
          subst c
          obtain ⟨w, h, g⟩ := ih t u (by omega) (by omega) (by omega)
          exact ⟨w ++ [a], by rw [act_append, h]; exact eb, by rw [act_append, g]; exact ec⟩
        · obtain ⟨lt, mov⟩ := mc nc
          obtain ⟨w, h, g⟩ := ih i u hi (by omega) (by omega)
          have fix : δ (P i) c = P i := by
            by_contra e
            exact sep i u hi (by omega) (single c nc _ _ e mov)
          exact ⟨w ++ [c], by rw [act_append, h]; exact fix, by rw [act_append, g]; exact ec⟩
      · obtain ⟨lt, mov⟩ := mb nb
        obtain ⟨w, h, g⟩ := ih t j (by omega) hj (by omega)
        have fix : δ (Q j) b = Q j := by
          by_contra e
          exact sep t j (by omega) hj (single b nb _ _ mov e)
        exact ⟨w ++ [b], by rw [act_append, h]; exact eb, by rw [act_append, g]; exact fix⟩
  exact reach (m+l) m l le_rfl le_rfl le_rfl

/-- With at most one exceptional letter, a blocking cut is impossible.
From an exit y → z take a shortest path back to y. A crossing x → t
on this path must use the same letter. Its two sides can be followed
simultaneously from z and t to x and y, producing a forbidden swap. -/
theorem no_single_exception (hs : Strong δ) (ha : Aperiodic δ)
    (S : Finset (Fin n)) (ne : S.Nonempty) (out : ∃ x, x ∉ S)
    (cut : ∀ a x, x ∉ S → δ x a ∈ S → ∃ y ∈ S, δ y a ∉ S)
    (a : Fin k) (idem : ∀ x, δ (δ x a) a = δ x a)
    (single : ∀ b, b ≠ a → ∀ x y, δ x b ≠ x → δ y b ≠ y → x = y) : False := by
  have force (b : Fin k) (x) (hx : x ∉ S) (ent : δ x b ∈ S) : b = a := by
    by_contra diff
    obtain ⟨y, hy, exit⟩ := cut b x hx ent
    have e := single b diff x y (fun h => hx (h ▸ ent)) (fun h => exit (h.symm ▸ hy))
    exact hx (e.symm ▸ hy)
  obtain ⟨t, ht⟩ := ne
  have hc : Sᶜ.Nonempty := by
    obtain ⟨z, hz⟩ := out
    exact ⟨z, mem_compl.mpr hz⟩
  obtain ⟨x, hx, b, hbx⟩ := crossing hs Sᶜ hc ⟨t, by simpa using ht⟩
  have ent : δ x b ∈ S := by simpa using hbx
  have ex := mem_compl.mp hx
  have e := force b x ex ent
  subst b
  obtain ⟨y, hy, outside⟩ := cut a x ex ent
  obtain ⟨v, hv, _, avoid, distinct⟩ := shortest_path_to_set hs (δ y a) {y} (singleton_nonempty _)
  let P (i : ℕ) := act δ (v.take i) (δ y a)
  have start : P 0 = δ y a := rfl
  have last : P v.length = y := by
    simpa [P] using hv
  have dis (i j : ℕ) (lt : i < j) (le : j ≤ v.length) : P i ≠ P j := by
    intro same
    rcases lt_or_eq_of_le le with ll | eq
    · exact lt.ne (distinct i j (by omega) ll same)
    · subst j
      exact avoid i lt (mem_singleton.mpr (same.trans last))
  have edge (i : ℕ) (hi : i < v.length) : ∃ c, δ (P i) c = P (i+1) := by
    refine ⟨v[i], ?_⟩
    unfold P
    rw [List.take_succ_eq_append_getElem hi, act_append]
    rfl
  have first : ∃ i < v.length, P i ∉ S ∧ P (i+1) ∈ S := by
    by_contra! absent
    have away (i : ℕ) (le : i ≤ v.length) : P i ∉ S := by
      induction i with
      | zero => exact outside
      | succ i ih => exact absent i le (ih (by omega))
    exact away v.length le_rfl (last.symm ▸ hy)
  obtain ⟨i, hi, before, after⟩ := first
  obtain ⟨c, ec⟩ := edge i hi
  have ce := force c (P i) before (by rw [ec]; exact after)
  subst c
  let Q (j : ℕ) := P (i+1+j)
  let l := v.length - (i+1)
  have endq : Q l = y := by
    unfold Q
    rw [show i+1+l = v.length by unfold l; omega, last]
  have fixed : δ (Q 0) a = Q 0 := by
    change δ (P (i+1)) a = P (i+1)
    rw [← ec, idem]
  have sep (j k : ℕ) (hj : j ≤ i) (hk : k ≤ l) : P j ≠ Q k := by
    unfold l at hk
    exact dis j (i+1+k) (by omega) (by omega)
  have ep (j) (hj : j < i) := And.intro (dis j (j+1) (by omega) (by omega))
    (edge j (by omega))
  have eq (j) (hj : j < l) : Q j ≠ Q (j+1) ∧ ∃ d, δ (Q j) d = Q (j+1) := by
    unfold l at hj
    exact ⟨dis _ _ (by omega) (by omega), edge (i+1+j) (by omega)⟩
  obtain ⟨w, wp, wq⟩ := follow_two a single P Q i l sep (idem y) fixed ep eq
  apply sep 0 0 (by omega) (by omega)
  exact no_swap ha (w ++ [a]) (P 0) (Q 0)
    (by rw [act_append, wp]; exact ec) (by rw [act_append, wq, endq]; exact start.symm)

/-- A strongly connected aperiodic automaton with at most one
exceptional letter has a reset of length at most n - 1, provided the
exceptional letter is idempotent. No alphabet minimality is required. -/
theorem one_exception_reset (hn : 1 ≤ n) (hs : Strong δ) (ha : Aperiodic δ)
    (a : Fin k) (idem : ∀ x, δ (δ x a) a = δ x a)
    (single : ∀ b, b ≠ a → ∀ x y, δ x b ≠ x → δ y b ≠ y → x = y) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w := by
  by_contra no
  have bad (w) (hw : Reset δ w) : n ≤ w.length := by
    by_contra! lt
    exact no ⟨w, by omega, hw⟩
  obtain ⟨S, _, _, ne, proper, _, _, bound⟩ := maximal_set hn bad
  have out : ∃ x, x ∉ S := by
    by_contra! all
    exact proper (eq_univ_of_forall all)
  refine no_single_exception hs ha S ne out ?_ a idem single
  intro b x hx ent
  by_contra! keep
  have sub : insert x S ⊆ univ.filter fun t => act δ [b] t ∈ S := by
    intro t ht
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change δ t b ∈ S
    rcases mem_insert.mp ht with e | e
    · rwa [e]
    · exact keep t e
  have le := card_le_card sub
  rw [card_insert_of_notMem hx] at le
  exact (not_lt_of_ge le) (bound [b] (by simp))

theorem main : H1 → H2 → OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1.H1 := by
  classical
  intro tight blocked n k δ hn hs hap rank small essential cut idem
  by_contra no
  have bad (w) (hw : Reset δ w) : n ≤ w.length := by
    by_contra! lt
    exact no ⟨w, by omega, hw⟩
  by_cases reserve : ∃ a, ∀ S : Finset (Fin n), S.Nonempty → (∃ x, x ∉ S) →
      ∃ (x : Fin n) (b : Fin k), x ∉ S ∧ δ x b ∈ S ∧
        ∀ y ∈ S, (δ y a = y ∨ ∃ z ∉ S, ∃ c, δ z c = y) → δ y b = y
  · obtain ⟨a, step⟩ := reserve
    apply no
    refine tight n k δ hn hs hap rank small essential cut idem ?_ ⟨a, step⟩ ?_ ?_
    · intro c
      by_contra! only
      apply no
      apply one_exception_reset hn hs hap c (idem c)
      intro b diff x y mx my
      by_contra ne
      exact my (only b diff x y ne mx)
    · intro u r
      let T := univ.filter fun x => act δ u x = r
      change T.card ≤ _
      by_contra! large
      obtain ⟨w, hw, resets⟩ := grow_fiber a (idem a) step T (card_pos.mp (by omega)) u r
        (fun _ h => (mem_filter.mp h).2)
      have := bad w ⟨r, resets⟩
      omega
    · let r : Fin n := ⟨0, hn⟩
      obtain ⟨w, hw, resets⟩ := grow_fiber a (idem a) step {r} (singleton_nonempty _) [] r
        (fun _ h => mem_singleton.mp h)
      rw [card_singleton, List.length_nil] at hw
      have := bad w ⟨r, resets⟩
      exact ⟨w, by omega, r, resets⟩
  · have barriers : ∀ a, ∃ S : Finset (Fin n), S.Nonempty ∧ (∃ x, x ∉ S) ∧
      ∀ x b, x ∉ S → δ x b ∈ S → ∃ y ∈ S,
        (δ y a = y ∨ ∃ z ∉ S, ∃ c, δ z c = y) ∧ δ y b ≠ y := by
      push Not at reserve
      exact reserve
    have many : ∃ a x y, x ≠ y ∧ δ x a ≠ x ∧ δ y a ≠ y := by
      obtain ⟨S, ne, out, hard⟩ := cut
      obtain ⟨t, ht⟩ := ne
      have hc : Sᶜ.Nonempty := by
        obtain ⟨z, hz⟩ := out
        exact ⟨z, mem_compl.mpr hz⟩
      obtain ⟨x, hx, b, ent⟩ := crossing hs Sᶜ hc ⟨t, by simpa using ht⟩
      have bx : δ x b ∈ S := by simpa using ent
      have nx := mem_compl.mp hx
      obtain ⟨y, hy, byout⟩ := hard b x nx bx
      exact ⟨b, x, y, fun e => nx (e.symm ▸ hy), fun e => nx (e ▸ bx),
        fun e => byout (e.symm ▸ hy)⟩
    apply no
    refine blocked n k δ hn hs hap rank small essential cut idem ?_ barriers (maximal_set hn bad)
    by_contra! comparable
    apply reserve
    apply nested_reserve hs idem many
    intro b c mb mc
    by_cases sub : ∀ z, δ z b ≠ z → δ z c ≠ z
    · exact Or.inl sub
    · push Not at sub
      obtain ⟨x, hx, hxc⟩ := sub
      right
      intro y hy e
      exact comparable b c mb mc ⟨x, hx, hxc⟩ y hy e

end OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1_H1_R1
