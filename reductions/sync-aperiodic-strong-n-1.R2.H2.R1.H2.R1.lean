import OMAReductions.R_sync_aperiodic_strong_n_1_R2_H2_R1

-- Reduction sync-aperiodic-strong-n-1.R2.H2.R1.H2.R1
-- Credit: @winsid96

/-!
# Returning along a path after a simultaneous move

For Volkov's B2 (https://arxiv.org/abs/2508.15655), we prove the n - 1
bound if some letter can perform every move that cannot be made alone.
This includes an arbitrary letter together with letters moving at most
one state. A return path across a blocking cut would allow a rotation
of two or more states, even when the exceptional letter has long chains.

A second bound uses a word with two outputs as a test. It need not
occur in the reset. For a power of a letter with two fixed points
this means only the height of the landing basin need be paid at the
end. We separate two fixed points from three or more.
-/

namespace OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1_H2_R1

open OMA.S_sync_aperiodic_strong_n_1 Finset
open OMA.R_sync_aperiodic_strong_n_1_R2
  (act_append shortest_path_to_set exit_fiber iterate_fixed no_swap)
open OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1 (crossing)

variable {n k : ℕ} {δ : Aut n k}

/-- Some letter has exactly two fixed points. Even allowing an
independent choice of test, prefix and suffix, both cost bounds are high. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    (∀ (u : List (Fin k)), 4 * u.length < n → ∀ p q r, ∃ x,
      act δ u x ≠ p ∧ act δ u x ≠ q ∧ act δ u x ≠ r) →
    k ≤ 2 * (n - 1) →
    (∀ a, ∃ p q, ∀ w, act δ w p = q → a ∈ w) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ (∃ x, x ∉ S) ∧
      ∀ a x, x ∉ S → δ x a ∈ S → ∃ y ∈ S, δ y a ∉ S) →
    (∃ a x, δ (δ x a) a ≠ δ x a) →
    (∀ a, ∃ x b, δ x b ≠ x ∧ δ x b ≠ δ x a ∧
      ∀ c, δ x c = δ x b → ∃ y, y ≠ x ∧ δ y c ≠ y) →
    (∀ a, ∃ p q, p ≠ q ∧ δ p a = p ∧ δ q a = q) →
    (∃ a p q, p ≠ q ∧ δ p a = p ∧ δ q a = q ∧
      ∀ x, δ x a = x → x = p ∨ x = q) →
    (∀ (u z s : List (Fin k)) (p q r : Fin n), p ≠ q →
      (∀ x, act δ u x = p ∨ act δ u x = q) →
      (∀ x, act δ z x = p ∨ act δ z x = q) → (∃ x, act δ z x = q) →
      (∀ x, act δ z x = q → act δ s x = r) →
      n ≤ u.length + (univ.filter fun x => act δ z x = p).card + s.length ∧
      ∀ v, act δ z (act δ v p) = q → n ≤ u.length + v.length + s.length) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

/-- Every letter fixes at least three points, and for every letter
some move it misses cannot be made alone. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    (∀ (u : List (Fin k)), 4 * u.length < n → ∀ p q r, ∃ x,
      act δ u x ≠ p ∧ act δ u x ≠ q ∧ act δ u x ≠ r) →
    k ≤ 2 * (n - 1) →
    (∀ a, ∃ p q, ∀ w, act δ w p = q → a ∈ w) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ (∃ x, x ∉ S) ∧
      ∀ a x, x ∉ S → δ x a ∈ S → ∃ y ∈ S, δ y a ∉ S) →
    (∃ a x, δ (δ x a) a ≠ δ x a) →
    (∀ a, ∃ x b, δ x b ≠ x ∧ δ x b ≠ δ x a ∧
      ∀ c, δ x c = δ x b → ∃ y, y ≠ x ∧ δ y c ≠ y) →
    (∀ a, ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ δ p a = p ∧ δ q a = q ∧ δ r a = r) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

/-- Sweep along a path, taking just the edges which are not supplied
by a. The sweep sends each vertex forward to an a-edge or the end.
It also preserves the outside of S, since each step moves only one state. -/
lemma sweep (a : Fin k) (P : ℕ → Fin n) (L : ℕ)
    (distinct : ∀ i j, i ≤ L → j ≤ L → P i = P j → i = j)
    (S : Finset (Fin n))
    (cut : ∀ b x, x ∉ S → δ x b ∈ S → ∃ y ∈ S, δ y b ∉ S)
    (edge : ∀ i < L, δ (P i) a = P (i+1) ∨
      ∃ b, δ (P i) b = P (i+1) ∧ ∀ y, y ≠ P i → δ y b = y) :
    ∃ v : List (Fin k), (∀ x, x ∉ S → act δ v x ∉ S) ∧
      ∀ j ≤ L, ∃ t, j ≤ t ∧ t ≤ L ∧ act δ v (P j) = P t ∧
        (t < L → δ (P t) a = P (t+1)) := by
  have aux (i : ℕ) (hi : i ≤ L) :
      ∃ v : List (Fin k), (∀ x, x ∉ S → act δ v x ∉ S) ∧
        ∀ j ≤ L, ∃ t, j ≤ t ∧ t ≤ L ∧ act δ v (P j) = P t ∧
          (t < i → δ (P t) a = P (t+1)) := by
    induction i with
    | zero =>
      exact ⟨[], fun _ h => h, fun j hj => ⟨j, le_rfl, hj, rfl, by omega⟩⟩
    | succ i ih =>
      obtain ⟨v, keep, ok⟩ := ih (by omega)
      rcases edge i hi with hit | ⟨b, step, fix⟩
      · refine ⟨v, keep, ?_⟩
        intro j hj
        obtain ⟨t, lo, up, eq, done⟩ := ok j hj
        refine ⟨t, lo, up, eq, fun ht => ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt | rfl
        · exact done lt
        · exact hit
      · refine ⟨v ++ [b], ?_, ?_⟩
        · intro x hx
          rw [act_append]
          change δ (act δ v x) b ∉ S
          have out := keep x hx
          intro enters
          obtain ⟨y, hy, leaves⟩ := cut b _ out enters
          have eq : act δ v x = P i := by
            by_contra ne
            rw [fix _ ne] at enters
            exact out enters
          rw [eq] at out
          exact leaves (by rw [fix y (fun e => out (e ▸ hy))]; exact hy)
        · intro j hj
          obtain ⟨t, lo, up, eq, done⟩ := ok j hj
          by_cases e : t = i
          · subst t
            exact ⟨i+1, by omega, hi, by rw [act_append, eq]; exact step, by omega⟩
          · have ne : P t ≠ P i := fun h => e (distinct _ _ up (by omega) h)
            exact ⟨t, lo, up, by rw [act_append, eq]; exact fix _ ne, fun h => done (by omega)⟩
  exact aux L le_rfl

/-- An exit followed by a shortest return would induce a word preserving
the path with no fixed vertex. The exit is taken even when a acts on
several consecutive vertices of the path. -/
theorem uncovered_move (hs : Strong δ) (ha : Aperiodic δ)
    (S : Finset (Fin n)) (ne : S.Nonempty) (out : ∃ x, x ∉ S)
    (cut : ∀ b x, x ∉ S → δ x b ∈ S → ∃ y ∈ S, δ y b ∉ S)
    (a : Fin k) :
    ∃ x b, δ x b ≠ x ∧ δ x b ≠ δ x a ∧
      ∀ c, δ x c = δ x b → ∃ y, y ≠ x ∧ δ y c ≠ y := by
  classical
  by_contra! covered
  have edge (x : Fin n) (b : Fin k) (mv : δ x b ≠ x) :
      δ x a = δ x b ∨ ∃ c, δ x c = δ x b ∧ ∀ y, y ≠ x → δ y c = y := by
    by_cases eq : δ x b = δ x a
    · exact Or.inl eq.symm
    exact Or.inr (covered x b mv eq)
  obtain ⟨p, hp⟩ := ne
  obtain ⟨x, hx⟩ := out
  obtain ⟨t, ht, b, hb⟩ := crossing hs Sᶜ ⟨x, mem_compl.mpr hx⟩ ⟨p, by simpa using hp⟩
  have ext := mem_compl.mp ht
  have ent : δ t b ∈ S := by simpa using hb
  have into : δ t a ∈ S := by
    rcases edge t b (fun e => ext (e ▸ ent)) with e | ⟨c, ec, fix⟩
    · rwa [e]
    obtain ⟨y, hy, h⟩ := cut c t ext (by rwa [ec])
    exact (h (by rw [fix y (fun e => ext (e ▸ hy))]; exact hy)).elim
  obtain ⟨y, hy, exit⟩ := cut a t ext into
  obtain ⟨u, last, _, avoid, inj⟩ := shortest_path_to_set hs (δ y a) {y} (singleton_nonempty _)
  let P (i : ℕ) := act δ (u.take i) (δ y a)
  have finish : P u.length = y := by simpa [P] using last
  have diff (i j : ℕ) (lt : i < j) (le : j ≤ u.length) : P i ≠ P j := by
    intro same
    rcases lt_or_eq_of_le le with ll | eq
    · exact lt.ne (inj _ _ (by omega) ll same)
    · subst j
      exact avoid i lt (mem_singleton.mpr (same.trans finish))
  have distinct (i j : ℕ) (hi : i ≤ u.length) (hj : j ≤ u.length) (e : P i = P j) :
      i = j := by
    rcases lt_trichotomy i j with l | eq | g
    · exact (diff _ _ l hj e).elim
    · exact eq
    · exact (diff _ _ g hi e.symm).elim
  have step (i : ℕ) (hi : i < u.length) :
      δ (P i) a = P (i+1) ∨ ∃ b, δ (P i) b = P (i+1) ∧ ∀ z, z ≠ P i → δ z b = z := by
    have e : δ (P i) u[i] = P (i+1) := by
      unfold P
      rw [List.take_succ_eq_append_getElem hi, act_append]
      rfl
    rw [← e]
    exact edge _ _ (fun f => diff i (i+1) (by omega) hi (f.symm.trans e))
  obtain ⟨v, keep, walk⟩ := sweep a P u.length distinct S cut step
  let f := act δ (v ++ [a])
  have advance (j : ℕ) (hj : j ≤ u.length) :
      ∃ i ≤ u.length, f (P j) = P i ∧ j ≠ i := by
    obtain ⟨t, lo, up, eq, hit⟩ := walk j hj
    unfold f
    rw [act_append, eq]
    rcases lt_or_eq_of_le up with lt | same
    · exact ⟨t+1, lt, hit lt, by omega⟩
    · rw [same, finish] at eq ⊢
      refine ⟨0, Nat.zero_le _, rfl, ?_⟩
      intro h
      subst j
      exact keep (P 0) exit (eq.symm ▸ hy)
  have stays (i : ℕ) : ∃ j ≤ u.length, f^[i] (P 0) = P j := by
    induction i with
    | zero => exact ⟨0, Nat.zero_le _, rfl⟩
    | succ i ih =>
      obtain ⟨j, hj, eq⟩ := ih
      obtain ⟨l, hl, e, _⟩ := advance j hj
      rw [Function.iterate_succ_apply', eq]
      exact ⟨l, hl, e⟩
  obtain ⟨m, hm⟩ := ha (v ++ [a])
  obtain ⟨j, hj, e⟩ := stays m
  obtain ⟨i, hi, ei, ji⟩ := advance j hj
  have fix : f (f^[m] (P 0)) = f^[m] (P 0) := iterate_fixed hm _
  rw [e, ei] at fix
  exact ji (distinct _ _ hj hi fix.symm)

/-- A single letter need only realize those transitions which have no
one-state alternative. Every state can then be the target of a short reset. -/
theorem covered_reset (hs : Strong δ) (ha : Aperiodic δ) (a : Fin k)
    (cover : ∀ x b, δ x b ≠ x → δ x b ≠ δ x a →
      ∃ c, δ x c = δ x b ∧ ∀ y, y ≠ x → δ y c = y) (r : Fin n) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ ∀ x, act δ w x = r := by
  classical
  let family := univ.filter fun S : Finset (Fin n) =>
    ∃ w : List (Fin k), w.length < S.card ∧ ∀ x ∈ S, act δ w x = r
  have init : {r} ∈ family := by
    refine mem_filter.mpr ⟨mem_univ _, [], by simp, ?_⟩
    intro x hx
    exact mem_singleton.mp hx
  obtain ⟨S, hS, maxS⟩ := exists_max_image family card ⟨_, init⟩
  obtain ⟨w, cost, ok⟩ := (mem_filter.mp hS).2
  have upper := card_le_univ S
  rw [Fintype.card_fin] at upper
  refine ⟨w, by omega, fun z => ok z ?_⟩
  by_contra outside
  have block (b : Fin k) (x) (hx : x ∉ S) (ent : δ x b ∈ S) :
      ∃ y ∈ S, δ y b ∉ S := by
    by_contra! keep
    have more : insert x S ∈ family := by
      refine mem_filter.mpr ⟨mem_univ _, b :: w, ?_, ?_⟩
      · rw [List.length_cons, card_insert_of_notMem hx]
        omega
      · intro t ht
        change act δ w (δ t b) = r
        apply ok
        rcases mem_insert.mp ht with e | e
        · rwa [e]
        · exact keep t e
    have := maxS _ more
    rw [card_insert_of_notMem hx] at this
    omega
  obtain ⟨x, b, mv, miss, fail⟩ :=
    uncovered_move hs ha S (card_pos.mp (by omega)) ⟨z, outside⟩ block a
  obtain ⟨c, eq, fix⟩ := cover x b mv miss
  obtain ⟨y, ne, h⟩ := fail c eq
  exact h (fix _ ne)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/reductions/sync-aperiodic-strong-n-1.R1.lean#L97-L106 (via LTS Wiki)
theorem act_replicate {n k : ℕ} (δ : OMA.S_sync_aperiodic_strong_n_1.Aut n k)
    (m : ℕ) (a : Fin k) (q : Fin n) :
    OMA.S_sync_aperiodic_strong_n_1.act δ (List.replicate m a) q =
      (fun x => δ x a)^[m] q := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, OMA.S_sync_aperiodic_strong_n_1.act, List.foldl_cons,
      Function.iterate_succ_apply]
    exact ih (δ q a)

/-- By time n - 1 each orbit has reached a fixed point. -/
lemma power_fixes (ha : Aperiodic δ) (a : Fin k) (x : Fin n) :
    δ (act δ (List.replicate (n-1) a) x) a = act δ (List.replicate (n-1) a) x := by
  let f := fun y => δ y a
  obtain ⟨m, hm⟩ := ha [a]
  change f^[m] = f^[m+1] at hm
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n+1) => f^[i.val] x) (by simp)
  have aux (i j : Fin (n+1)) (lt : i < j) (same : f^[i.val] x = f^[j.val] x) :
      f (f^[n-1] x) = f^[n-1] x := by
    have at_i := OMA.R_sync_aperiodic_strong_n_1_R2.aperiodic_no_cycle hm
      (show i.val < j.val from lt) same
    have fix : f (f^[i.val] x) = f^[i.val] x := by
      rw [at_i]
      exact iterate_fixed hm x
    rw [show n - 1 = (n - 1 - i.val) + i.val by omega, Function.iterate_add_apply,
      Function.iterate_fixed fix]
    exact fix
  rw [act_replicate]
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact aux i j lt eq
  · exact aux j i gt eq.symm

/-- The word z is only a test. If v carries p to the q-fiber of z,
it carries q there too, since otherwise v followed by z swaps p and q.
Thus u can be any word with outputs in the pair, and s need only
synchronize that one fiber. The cost is independent of the length of z. -/
theorem basin_merge (ha : Aperiodic δ) (u z s : List (Fin k)) (p q r : Fin n)
    (ne : p ≠ q) (start : ∀ x, act δ u x = p ∨ act δ u x = q)
    (test : ∀ x, act δ z x = p ∨ act δ z x = q)
    (land : ∀ x, act δ z x = q → act δ s x = r)
    (v : List (Fin k)) (cross : act δ z (act δ v p) = q) :
    ∃ w : List (Fin k), w.length = u.length + v.length + s.length ∧
      ∀ x, act δ w x = r := by
  have other : act δ z (act δ v q) = q := by
    rcases test (act δ v q) with back | ok
    · exact (ne (no_swap ha (v ++ z) p q
        (by rw [act_append]; exact cross) (by rw [act_append]; exact back))).elim
    · exact ok
  refine ⟨u ++ v ++ s, by simp [Nat.add_assoc], ?_⟩
  intro x
  rw [act_append, act_append]
  rcases start x with h | h
  · rw [h]
    exact land _ cross
  · rw [h]
    exact land _ other

/-- Route out of the opposite fiber. In particular, if the d-th power
of a letter stabilizes on p and q, and its q-basin has height e, this
gives a reset in d + size of the p-basin + e steps. -/
theorem basin_cost (hs : Strong δ) (ha : Aperiodic δ) (u z s : List (Fin k))
    (p q r : Fin n) (ne : p ≠ q) (start : ∀ x, act δ u x = p ∨ act δ u x = q)
    (test : ∀ x, act δ z x = p ∨ act δ z x = q) (hit : ∃ x, act δ z x = q)
    (land : ∀ x, act δ z x = q → act δ s x = r) :
    ∃ w : List (Fin k),
      w.length ≤ u.length + (univ.filter fun x => act δ z x = p).card + s.length ∧
      ∀ x, act δ w x = r := by
  obtain ⟨x, hx⟩ := hit
  obtain ⟨v, le, out⟩ := exit_fiber hs z p ⟨x, fun h => ne (h.symm.trans hx)⟩
  rw [act_append] at out
  obtain ⟨w, e, ok⟩ := basin_merge ha u z s p q r ne start test land v
    ((test _).resolve_left out)
  exact ⟨w, by omega, ok⟩

theorem main : H1 → H2 → OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1.H2 := by
  classical
  intro pair many n k δ hn hs ha ranks bound minimal cut chain
  have keepCut := cut
  obtain ⟨S, neS, out, block⟩ := keepCut
  have miss := uncovered_move hs ha S neS out block
  by_contra no
  have bad (w) (h : Reset δ w) : n ≤ w.length := by
    by_contra! lt
    exact no ⟨w, by omega, h⟩
  have two (a : Fin k) : ∃ p q, p ≠ q ∧ δ p a = p ∧ δ q a = q := by
    let u := List.replicate (n-1) a
    let p := act δ u ⟨0, hn⟩
    have hp : δ p a = p := power_fixes ha a _
    by_contra! few
    apply no
    refine ⟨u, by simp [u], p, fun x => ?_⟩
    by_contra ne
    exact few p _ (Ne.symm ne) hp (power_fixes ha a x)
  by_cases h : ∃ a p q, p ≠ q ∧ δ p a = p ∧ δ q a = q ∧
      ∀ x, δ x a = x → x = p ∨ x = q
  · apply no
    apply pair n k δ hn hs ha ranks bound minimal cut chain miss two h
    intro u z s p q r ne start test hit land
    obtain ⟨w, hw, reset⟩ := basin_cost hs ha u z s p q r ne start test hit land
    refine ⟨le_trans (bad w ⟨r, reset⟩) hw, ?_⟩
    intro v cross
    obtain ⟨t, ht, ok⟩ := basin_merge ha u z s p q r ne start test land v cross
    exact le_trans (bad t ⟨r, ok⟩) ht.le
  · apply no
    apply many n k δ hn hs ha ranks bound minimal cut chain miss
    intro a
    obtain ⟨p, q, ne, hp, hq⟩ := two a
    have extra : ¬ ∀ x, δ x a = x → x = p ∨ x = q :=
      fun closed => h ⟨a, p, q, ne, hp, hq, closed⟩
    push Not at extra
    obtain ⟨r, hr, rp, rq⟩ := extra
    exact ⟨p, q, r, ne, rp.symm, rq.symm, hp, hq, hr⟩

end OMA.R_sync_aperiodic_strong_n_1_R2_H2_R1_H2_R1
