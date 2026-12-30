import OMAReductions.R_sync_aperiodic_strong_n_1_R1

-- Reduction sync-aperiodic-strong-n-1.R1.H3.R1
-- Credit: @winsid96

/-!
# Counting distinct sets of minimal predecessors

In the disconnected case of Volkov B2 (https://arxiv.org/abs/2508.15655),
charge a vertex x the minimum length of a word that sends its lower
set above a common point. This cost depends only on the minimal states
below x. It can drop by at most one along a transition.

Suppose a prefix of length t puts every state above some member of
the lower set of x. If no short reset exists, x must cost at least
M - t, where M is the number of maximal elements. Every intermediate
positive cost needs a different set of minimal predecessors.

For two components a single letter can target either component. The
count then only charges sets of minimal predecessors that contain at
least two points but miss some minimum of their component.
-/

namespace OMA.R_sync_aperiodic_strong_n_1_R1_H3_R1

open OMA.S_sync_aperiodic_strong_n_1 Finset
open OMA.R_sync_aperiodic_strong_n_1_R1
  (act_mono act_append exists_minimal_le exists_maximal_ge singleton_projection_reset
   comp_symm comp_stab iterate_fixed)

variable {n k : ℕ} {δ : Aut n k} {r : Fin n → Fin n → Prop}

/-- Two components. In either orientation, if some vertex lies above
all minima of its component, at least M - 2 distinct proper sets of
two or more minimal predecessors must occur. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (r : Fin n → Fin n → Prop),
    1 ≤ n → Strong δ → Aperiodic δ →
    (∀ x, r x x) → (∀ x y, r x y → r y x → x = y) →
    (∀ x y z, r x y → r y z → r x z) → (∀ x y a, r x y → r (δ x a) (δ y a)) →
    (∃ x y, ¬ Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y) →
    (∀ x, ∃ y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y ∧ ¬ r x y) →
    (∀ x, ∃ y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y ∧ ¬ r y x) →
    (∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Relation.ReflTransGen (fun u v => r u v ∨ r v u) a b ∧
      Relation.ReflTransGen (fun u v => r u v ∨ r v u) a c ∧
      (∀ z, r z a → z = a) ∧ (∀ z, r z b → z = b) ∧ (∀ z, r z c → z = c)) →
    (∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Relation.ReflTransGen (fun u v => r u v ∨ r v u) a b ∧
      Relation.ReflTransGen (fun u v => r u v ∨ r v u) a c ∧
      (∀ z, r a z → z = a) ∧ (∀ z, r b z → z = b) ∧ (∀ z, r c z → z = c)) →
    let C := Relation.ReflTransGen (fun u v => r u v ∨ r v u)
    (∀ x y z, C x y ∨ C x z ∨ C y z) →
    (∀ s : Fin n → Fin n → Prop, s = r ∨ s = (fun x y => r y x) →
      ∀ M : Finset (Fin n), (∀ x, x ∈ M ↔ ∀ y, s x y → y = x) →
      let covers := fun x => ∀ y, C x y → ∃ z, s z x ∧ s z y
      (∃ x, covers x) →
      ∃ f : Fin (M.card - 2) → Fin n,
        (∀ i, ¬ covers (f i)) ∧
        (∀ i, ∃ a b, a ≠ b ∧ s a (f i) ∧ s b (f i) ∧
          (∀ z, s z a → z = a) ∧ (∀ z, s z b → z = b)) ∧
        ∀ i j, i < j → ∃ m, (∀ z, s z m → z = m) ∧ s m (f j) ∧ ¬ s m (f i)) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

/-- Three or more components. The analogous obstruction holds with
allowance t + c, for c component labels and any t-step reset on the
labels. A letter with its fixed points in one class allows t = c - 1. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (r : Fin n → Fin n → Prop),
    1 ≤ n → Strong δ → Aperiodic δ →
    (∀ x, r x x) → (∀ x y, r x y → r y x → x = y) →
    (∀ x y z, r x y → r y z → r x z) → (∀ x y a, r x y → r (δ x a) (δ y a)) →
    (∃ x y, ¬ Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y) →
    (∀ x, ∃ y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y ∧ ¬ r x y) →
    (∀ x, ∃ y, Relation.ReflTransGen (fun u v => r u v ∨ r v u) x y ∧ ¬ r y x) →
    (∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Relation.ReflTransGen (fun u v => r u v ∨ r v u) a b ∧
      Relation.ReflTransGen (fun u v => r u v ∨ r v u) a c ∧
      (∀ z, r z a → z = a) ∧ (∀ z, r z b → z = b) ∧ (∀ z, r z c → z = c)) →
    (∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Relation.ReflTransGen (fun u v => r u v ∨ r v u) a b ∧
      Relation.ReflTransGen (fun u v => r u v ∨ r v u) a c ∧
      (∀ z, r a z → z = a) ∧ (∀ z, r b z → z = b) ∧ (∀ z, r c z → z = c)) →
    let C := Relation.ReflTransGen (fun u v => r u v ∨ r v u)
    (∃ x y z, ¬ C x y ∧ ¬ C x z ∧ ¬ C y z) →
    (∀ (c : ℕ) (π : Fin n → Fin c), (∀ x y, π x = π y ↔ C x y) →
      ∀ t : ℕ, ((∃ (w : List (Fin k)) (p : Fin n), w.length ≤ t ∧
        ∀ x, π (act δ w x) = π p) ∨
        (c ≤ t + 1 ∧ ∃ a p, ∀ x, δ x a = x → π x = π p)) →
      ∀ s : Fin n → Fin n → Prop, s = r ∨ s = (fun x y => r y x) →
      ∀ M : Finset (Fin n), (∀ x, x ∈ M ↔ ∀ y, s x y → y = x) →
      let covers := fun x => ∀ y, C x y → ∃ z, s z x ∧ s z y
      (∃ x, covers x) →
      ∃ f : Fin (M.card - (t + c)) → Fin n,
        (∀ i, ¬ covers (f i)) ∧
        (∀ i, ∃ a b, a ≠ b ∧ s a (f i) ∧ s b (f i) ∧
          (∀ z, s z a → z = a) ∧ (∀ z, s z b → z = b)) ∧
        ∀ i j, i < j → ∃ m, (∀ z, s z m → z = m) ∧ s m (f j) ∧ ¬ s m (f i)) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

/-- Every intermediate value occurs on a path from a high value to zero. -/
lemma intermediate (hs : Strong δ) (d : Fin n → ℕ)
    (step : ∀ x a, d x ≤ d (δ x a) + 1) (p q : Fin n) (i : ℕ)
    (hi : i ≤ d p) (lo : d q ≤ i) : ∃ x, d x = i := by
  by_contra! miss
  obtain ⟨w, hw⟩ := hs p q
  have high (v : List (Fin k)) (x : Fin n) (h : i ≤ d x) : i < d (act δ v x) := by
    induction v generalizing x with
    | nil => exact lt_of_le_of_ne h (Ne.symm (miss x))
    | cons a v ih =>
      have := step x a
      have := miss x
      exact ih (δ x a) (by omega)
  have h := high w p hi
  rw [hw] at h
  omega

/-- Distance to a common lower bound for the image of a principal ideal.
Inclusion of sets of minimal predecessors is enough to compare costs. -/
lemma ideal_cost (hs : Strong δ) (refl : ∀ x, r x x)
    (anti : ∀ x y, r x y → r y x → x = y)
    (trans : ∀ x y z, r x y → r y z → r x z)
    (stable : ∀ x y a, r x y → r (δ x a) (δ y a)) :
    ∃ d : Fin n → ℕ,
      (∀ x, ∃ w : List (Fin k), w.length = d x ∧
        ∃ y, ∀ z, r z x → r y (act δ w z)) ∧
      (∀ x a, d x ≤ d (δ x a) + 1) ∧
      (∀ x, (∀ y, r y x → y = x) → d x = 0) ∧
      (∀ x y, (∀ m, (∀ z, r z m → z = m) → r m x → r m y) → d x ≤ d y) := by
  classical
  let ok (x : Fin n) (l : ℕ) := ∃ w : List (Fin k), w.length = l ∧
    ∃ y, ∀ z, r z x → r y (act δ w z)
  have finite (x : Fin n) : ∃ l, ok x l := by
    obtain ⟨m, _, low⟩ := exists_minimal_le refl anti trans x
    obtain ⟨w, h⟩ := hs x m
    refine ⟨w.length, w, rfl, m, ?_⟩
    intro z hz
    have le := act_mono stable w hz
    rw [h] at le
    rw [low _ le]
    exact refl _
  let d (x : Fin n) := Nat.find (finite x)
  have reach (x : Fin n) : ok x (d x) := Nat.find_spec (finite x)
  have best (x : Fin n) (l : ℕ) (h : ok x l) : d x ≤ l := Nat.find_min' (finite x) h
  refine ⟨d, reach, ?_, ?_, ?_⟩
  · intro x a
    obtain ⟨w, len, y, hw⟩ := reach (δ x a)
    exact best _ _ ⟨a :: w, by rw [List.length_cons, len], y,
      fun z hz => hw _ (stable _ _ a hz)⟩
  · intro x low
    apply Nat.eq_zero_of_le_zero
    refine best _ _ ⟨[], rfl, x, fun z hz => ?_⟩
    rw [low z hz]
    exact refl _
  · intro x y sub
    obtain ⟨w, len, u, hw⟩ := reach y
    refine best _ _ ⟨w, len, u, fun z hz => ?_⟩
    obtain ⟨m, le, low⟩ := exists_minimal_le refl anti trans z
    exact trans _ _ _ (hw _ (sub m low (trans _ _ _ le hz))) (act_mono stable w le)

/-- Whenever membership in P lets us enter a lower set in t steps
(up to moving its elements upwards), all smaller positive costs give
different, nonsingleton sets of minimal predecessors outside P. -/
theorem profile_bound (hn : 1 ≤ n) (hs : Strong δ) (refl : ∀ x, r x x)
    (anti : ∀ x y, r x y → r y x → x = y)
    (trans : ∀ x y z, r x y → r y z → r x z)
    (stable : ∀ x y a, r x y → r (δ x a) (δ y a))
    (bad : ¬ ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w)
    (M : Finset (Fin n)) (maximal : ∀ x, x ∈ M ↔ ∀ y, r x y → y = x)
    (t : ℕ) (P : Fin n → Prop) (nonempty : ∃ x, P x)
    (enter : ∀ x, P x → ∃ u : List (Fin k), u.length ≤ t ∧
      ∀ q, ∃ z, r z x ∧ r z (act δ u q)) :
    ∃ f : Fin (M.card - (t + 1)) → Fin n,
      (∀ i, ¬ P (f i)) ∧
      (∀ i, ∃ a b, a ≠ b ∧ r a (f i) ∧ r b (f i) ∧
        (∀ z, r z a → z = a) ∧ (∀ z, r z b → z = b)) ∧
      ∀ i j, i < j → ∃ m, (∀ z, r z m → z = m) ∧ r m (f j) ∧ ¬ r m (f i) := by
  classical
  obtain ⟨d, reach, step, zero, mono⟩ := ideal_cost hs refl anti trans stable
  have expensive (x) (hx : P x) : M.card ≤ t + d x := by
    obtain ⟨u, hu, start⟩ := enter x hx
    obtain ⟨w, len, y, finish⟩ := reach x
    by_contra! cheap
    apply bad
    apply singleton_projection_reset hn hs refl anti trans stable M maximal (u ++ w) y
    · rw [List.length_append]
      omega
    · intro q
      obtain ⟨z, hz, le⟩ := start q
      rw [act_append]
      exact trans _ _ _ (finish _ hz) (act_mono stable w le)
  obtain ⟨x, hx⟩ := nonempty
  obtain ⟨p, _, hp⟩ := exists_minimal_le refl anti trans x
  have each (i : Fin (M.card - (t + 1))) : ∃ z, d z = i.val + 1 :=
    intermediate hs d step x p (i.val + 1) (by have := expensive x hx; omega)
      (by rw [zero _ hp]; omega)
  choose f hf using each
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i hi
    have := expensive _ hi
    rw [hf] at this
    omega
  · intro i
    obtain ⟨a, ha, ma⟩ := exists_minimal_le refl anti trans (f i)
    have another : ∃ b, a ≠ b ∧ r b (f i) ∧ (∀ z, r z b → z = b) := by
      by_contra! none
      have sub (m) (low : ∀ z, r z m → z = m) (le : r m (f i)) : r m a := by
        by_cases e : a = m
        · rw [e]
          exact refl _
        obtain ⟨z, hz, ne⟩ := none m e le
        exact (ne (low z hz)).elim
      have := mono _ _ sub
      rw [zero a ma, hf] at this
      omega
    obtain ⟨b, ne, hb, mb⟩ := another
    exact ⟨a, b, ne, ha, hb, ma, mb⟩
  · intro i j lt
    by_contra! sub
    have := mono (f j) (f i) sub
    rw [hf, hf] at this
    omega

/-- One representative per distinct nonsingleton set of minimal
predecessors outside P suffices. If the prefix, one step and these
representatives cost less than the number of maxima, the reset is short. -/
theorem few_profiles_reset (hn : 1 ≤ n) (hs : Strong δ) (refl : ∀ x, r x x)
    (anti : ∀ x y, r x y → r y x → x = y)
    (trans : ∀ x y z, r x y → r y z → r x z)
    (stable : ∀ x y a, r x y → r (δ x a) (δ y a))
    (M : Finset (Fin n)) (maximal : ∀ x, x ∈ M ↔ ∀ y, r x y → y = x)
    (t : ℕ) (P : Fin n → Prop) (nonempty : ∃ x, P x)
    (enter : ∀ x, P x → ∃ u : List (Fin k), u.length ≤ t ∧
      ∀ q, ∃ z, r z x ∧ r z (act δ u q))
    (B : Finset (Fin n))
    (rep : ∀ x, ¬ P x → (∃ a b, a ≠ b ∧ r a x ∧ r b x ∧
        (∀ z, r z a → z = a) ∧ (∀ z, r z b → z = b)) →
      ∃ y ∈ B, ∀ m, (∀ z, r z m → z = m) → (r m x ↔ r m y))
    (small : t + 1 + B.card < M.card) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w := by
  classical
  by_contra bad
  obtain ⟨f, out, large, sep⟩ :=
    profile_bound hn hs refl anti trans stable bad M maximal t P nonempty enter
  choose g mem same using fun i => rep (f i) (out i) (large i)
  have diff (i j) (lt : i < j) (eq : g i = g j) : False := by
    obtain ⟨m, low, yes, no⟩ := sep i j lt
    apply no
    rw [same i m low, eq]
    exact (same j m low).mp yes
  let h : Fin (M.card - (t + 1)) → {x // x ∈ B} := fun i => ⟨g i, mem i⟩
  have inj : Function.Injective h := by
    intro i j eq
    have e : g i = g j := congrArg Subtype.val eq
    rcases lt_trichotomy i j with l | l | l
    · exact (diff _ _ l e).elim
    · exact l
    · exact (diff _ _ l e.symm).elim
  have := Fintype.card_le_of_injective h inj
  rw [Fintype.card_fin, Fintype.card_coe] at this
  omega

/-- With two classes, take the first edge entering the desired class.
The same letter cannot exchange the classes, since its powers stabilize. -/
theorem two_components (hs : Strong δ) (ha : Aperiodic δ)
    (C : Fin n → Fin n → Prop) (eqv : Equivalence C)
    (stable : ∀ x y a, C x y → C (δ x a) (δ y a))
    (apart : ∃ x y, ¬ C x y)
    (two : ∀ x y z, C x y ∨ C x z ∨ C y z) (p : Fin n) :
    ∃ a, ∀ x, C p (δ x a) := by
  classical
  obtain ⟨u, v, diff⟩ := apart
  have other : ∃ x, ¬ C p x := by
    by_contra! all
    exact diff (eqv.trans (eqv.symm (all u)) (all v))
  obtain ⟨x, hx⟩ := other
  have cross : ∃ y a, ¬ C p y ∧ C p (δ y a) := by
    by_contra! closed
    obtain ⟨w, hw⟩ := hs x p
    have avoid (t : List (Fin k)) (z : Fin n) (hz : ¬ C p z) : ¬ C p (act δ t z) := by
      induction t generalizing z with
      | nil => exact hz
      | cons a t ih => exact ih _ (closed z a hz)
    exact avoid w x hx (hw.symm ▸ eqv.refl p)
  obtain ⟨y, a, out, into⟩ := cross
  have enter (z) (h : ¬ C p z) : C p (δ z a) :=
    eqv.trans into (stable y z a (((two p y z).resolve_left out).resolve_left h))
  obtain ⟨m, hm⟩ := ha [a]
  let q := (act δ [a])^[m] p
  have fix : δ q a = q := iterate_fixed hm p
  have inside : C p q := by
    by_contra h
    have := enter q h
    rw [fix] at this
    exact h this
  refine ⟨a, fun z => ?_⟩
  by_cases hz : C p z
  · have edge := stable q z a (eqv.trans (eqv.symm inside) hz)
    rw [fix] at edge
    exact eqv.trans inside edge
  · exact enter _ hz

lemma compatible_word {c : ℕ} (π : Fin n → Fin c)
    (hom : ∀ x y a, π x = π y → π (δ x a) = π (δ y a))
    (w : List (Fin k)) (y z : Fin n) (e : π y = π z) :
    π (act δ w y) = π (act δ w z) := by
  induction w generalizing y z with
  | nil => exact e
  | cons a w ih => exact ih _ _ (hom _ _ a e)

/-- Shorten a route in a stable quotient without introducing new letters. -/
lemma short_route {c : ℕ} (π : Fin n → Fin c)
    (hom : ∀ x y a, π x = π y → π (δ x a) = π (δ y a))
    (x p : Fin n) (allowed : Fin k → Prop)
    (route : ∃ w, (∀ a ∈ w, allowed a) ∧ π (act δ w x) = π p) :
    ∃ w, w.length < c ∧ (∀ a ∈ w, allowed a) ∧ π (act δ w x) = π p := by
  classical
  let ok (l : ℕ) := ∃ w : List (Fin k), w.length = l ∧
    (∀ a ∈ w, allowed a) ∧ π (act δ w x) = π p
  have someLen : ∃ l, ok l := by
    obtain ⟨w, good, e⟩ := route
    exact ⟨_, w, rfl, good, e⟩
  obtain ⟨w, len, good, hit⟩ := Nat.find_spec someLen
  let f (i : Fin (w.length + 1)) := π (act δ (w.take i.val) x)
  have diff (i j : Fin (w.length + 1)) (lt : i < j) (e : f i = f j) : False := by
    let v := w.take i.val ++ w.drop j.val
    have sub (a) (ha : a ∈ v) : allowed a := by
      rcases List.mem_append.mp ha with h | h
      · exact good a (List.mem_of_mem_take h)
      · exact good a (List.mem_of_mem_drop h)
    have dest : π (act δ v x) = π p := by
      unfold v
      rw [act_append, compatible_word π hom _ _ _ (show π (act δ (w.take i.val) x) =
        π (act δ (w.take j.val) x) from e), ← act_append, List.take_append_drop]
      exact hit
    have bound := Nat.find_min' someLen (show ok v.length from ⟨v, rfl, sub, dest⟩)
    unfold v at bound
    rw [List.length_append, List.length_take, List.length_drop] at bound
    omega
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact (diff _ _ h e).elim
    · exact h
    · exact (diff _ _ h e.symm).elim
  have size := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin, Fintype.card_fin] at size
  exact ⟨w, size, good, hit⟩

/-- If all fixed states of a letter lie in one class, c - 1 copies
suffice to send the entire automaton into that class. -/
theorem fixed_class {c : ℕ} (ha : Aperiodic δ) (π : Fin n → Fin c)
    (hom : ∀ x y a, π x = π y → π (δ x a) = π (δ y a)) (a : Fin k) (p : Fin n)
    (only : ∀ x, δ x a = x → π x = π p) :
    ∀ x, π (act δ (List.replicate (c-1) a) x) = π p := by
  obtain ⟨m, hm⟩ := ha [a]
  let b := (act δ [a])^[m] p
  have fix : δ b a = b := iterate_fixed hm p
  have stay (y) (e : π y = π p) : π (δ y a) = π p := by
    have h := hom y b a (e.trans (only b fix).symm)
    rw [h, fix, only b fix]
  intro x
  have route : ∃ w, (∀ d ∈ w, d = a) ∧ π (act δ w x) = π p := by
    refine ⟨List.replicate m a, fun _ h => (List.mem_replicate.mp h).2, ?_⟩
    rw [OMA.R_sync_aperiodic_strong_n_1_R1.act_replicate]
    exact only _ (iterate_fixed hm x)
  obtain ⟨w, len, good, hit⟩ := short_route π hom x p (fun d => d = a) route
  let f := fun y => δ y a
  have landed : π (f^[w.length] x) = π p := by
    rw [List.eq_replicate_of_mem good,
      OMA.R_sync_aperiodic_strong_n_1_R1.act_replicate] at hit
    exact hit
  have more (j : ℕ) : π (f^[w.length+j] x) = π p := by
    induction j with
    | zero => exact landed
    | succ j ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact stay _ ih
  rw [OMA.R_sync_aperiodic_strong_n_1_R1.act_replicate,
    show c - 1 = w.length + (c - 1 - w.length) by omega]
  exact more _

/-- A quotient reset followed by a short route can target any class. -/
lemma target_class {c t : ℕ} (hs : Strong δ) (ha : Aperiodic δ)
    (π : Fin n → Fin c) (hom : ∀ x y a, π x = π y → π (δ x a) = π (δ y a))
    (start : (∃ (w : List (Fin k)) (p : Fin n), w.length ≤ t ∧
      ∀ x, π (act δ w x) = π p) ∨
      (c ≤ t + 1 ∧ ∃ a p, ∀ x, δ x a = x → π x = π p)) (x : Fin n) :
    ∃ u : List (Fin k), u.length ≤ t + (c-1) ∧ ∀ q, π (act δ u q) = π x := by
  have first : ∃ (w : List (Fin k)) (p : Fin n), w.length ≤ t ∧
      ∀ y, π (act δ w y) = π p := by
    rcases start with h | ⟨le, a, p, only⟩
    · exact h
    · exact ⟨List.replicate (c-1) a, p, by rw [List.length_replicate]; omega,
        fixed_class ha π hom a p only⟩
  obtain ⟨w, p, len, done⟩ := first
  obtain ⟨v, eq⟩ := hs p x
  obtain ⟨s, small, _, hit⟩ := short_route π hom p x (fun _ => True)
    ⟨v, fun _ _ => trivial, congrArg π eq⟩
  refine ⟨w ++ s, by rw [List.length_append]; omega, ?_⟩
  intro q
  rw [act_append, compatible_word π hom _ _ _ (done q), hit]

theorem main : H1 → H2 → OMA.R_sync_aperiodic_strong_n_1_R1.H3 := by
  classical
  intro few many n k δ r hn hs ha refl anti trans stable apart low high mins maxs
  let C := Relation.ReflTransGen (fun u v => r u v ∨ r v u)
  have eqv : Equivalence C :=
    ⟨fun _ => .refl, fun h => comp_symm h, fun h g => Relation.ReflTransGen.trans h g⟩
  have compatible (x y a) (h : C x y) : C (δ x a) (δ y a) := comp_stab stable a h
  by_contra bad
  have orient (s : Fin n → Fin n → Prop) (side : s = r ∨ s = (fun x y => r y x)) :
      (∀ x, s x x) ∧ (∀ x y, s x y → s y x → x = y) ∧
      (∀ x y z, s x y → s y z → s x z) ∧
      (∀ x y a, s x y → s (δ x a) (δ y a)) := by
    rcases side with h | h
    · rw [h]
      exact ⟨refl, anti, trans, stable⟩
    · rw [h]
      exact ⟨refl, fun x y h g => anti x y g h,
        fun x y z h g => trans z y x g h, fun x y a => stable y x a⟩
  apply bad
  by_cases two : ∀ x y z, C x y ∨ C x z ∨ C y z
  · refine few n k δ r hn hs ha refl anti trans stable apart low high mins maxs two ?_
    intro s side M maximal covers nonempty
    obtain ⟨sr, sa, st, ss⟩ := orient s side
    apply profile_bound hn hs sr sa st ss bad M maximal 1 covers nonempty
    intro x hx
    obtain ⟨a, land⟩ := two_components hs ha C eqv compatible apart two x
    exact ⟨[a], le_rfl, fun q => hx _ (land q)⟩
  · push Not at two
    refine many n k δ r hn hs ha refl anti trans stable apart low high mins maxs two ?_
    intro c π label t start s side M maximal covers nonempty
    have hom (x y a) (e : π x = π y) : π (δ x a) = π (δ y a) :=
      (label _ _).mpr (compatible x y a ((label _ _).mp e))
    obtain ⟨sr, sa, st, ss⟩ := orient s side
    have pos : 0 < c := Fin.pos (π ⟨0, hn⟩)
    rw [show t + c = t + (c-1) + 1 by omega]
    apply profile_bound hn hs sr sa st ss bad M maximal (t + (c-1)) covers nonempty
    intro x hx
    obtain ⟨u, len, land⟩ := target_class hs ha π hom start x
    exact ⟨u, len, fun q => hx _ ((label _ _).mp (land q).symm)⟩

end OMA.R_sync_aperiodic_strong_n_1_R1_H3_R1
