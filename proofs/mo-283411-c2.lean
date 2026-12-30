import OMAStatements.S_mo_283411_c2
import Mathlib

namespace OMA.P_mo_283411_c2
open OMA.S_mo_283411_c2

/-- The constants of a constraint are at most `M`. -/
def Bdd {X : Type*} (M : ℕ) : Constraint X → Prop
  | .top => True
  | .le _ c => c ≤ M
  | .ge _ c => c ≤ M
  | .not g => Bdd M g
  | .and g h => Bdd M g ∧ Bdd M h

lemma Bdd.mono {X : Type*} {M N : ℕ} (h : M ≤ N) : ∀ g : Constraint X, Bdd M g → Bdd N g
  | .top, _ => trivial
  | .le _ _, hg => le_trans (show _ ≤ M from hg) h
  | .ge _ _, hg => le_trans (show _ ≤ M from hg) h
  | .not g, hg => Bdd.mono h g hg
  | .and g k, hg => ⟨Bdd.mono h g hg.1, Bdd.mono h k hg.2⟩

lemma exists_bdd {X : Type*} : ∀ g : Constraint X, ∃ M, Bdd M g
  | .top => ⟨0, trivial⟩
  | .le _ c => ⟨c, le_refl c⟩
  | .ge _ c => ⟨c, le_refl c⟩
  | .not g => exists_bdd g
  | .and g h => by
    obtain ⟨M, hM⟩ := exists_bdd g
    obtain ⟨N, hN⟩ := exists_bdd h
    exact ⟨max M N, Bdd.mono (le_max_left _ _) g hM, Bdd.mono (le_max_right _ _) h hN⟩

lemma exists_bdd_family {X ι : Type*} [Finite ι] (g : ι → Constraint X) : ∃ M, ∀ i, Bdd M (g i) := by
  choose m hm using fun i => exists_bdd (g i)
  obtain ⟨M, hM⟩ := (Set.finite_range m).bddAbove
  exact ⟨M, fun i => Bdd.mono (hM ⟨i, rfl⟩) _ (hm i)⟩

/-- Region equivalence for constants up to `M`. -/
structure Rel {X : Type*} (M : ℕ) (v w : X → NNReal) : Prop where
  ge : ∀ x (c : ℕ), c ≤ M → ((c : ℝ) ≤ v x ↔ (c : ℝ) ≤ w x)
  le : ∀ x (c : ℕ), c ≤ M → ((v x : ℝ) ≤ c ↔ (w x : ℝ) ≤ c)
  diff : ∀ x y, (v x : ℝ) ≤ M → (v y : ℝ) ≤ M → ∀ c : ℤ, ((v x : ℝ) - v y ≤ c ↔ (w x : ℝ) - w y ≤ c)

lemma Rel.symm {X : Type*} {M : ℕ} {v w : X → NNReal} (h : Rel M v w) : Rel M w v where
  ge x c hc := (h.ge x c hc).symm
  le x c hc := (h.le x c hc).symm
  diff x y hx hy c := (h.diff x y ((h.le x M le_rfl).2 hx) ((h.le y M le_rfl).2 hy) c).symm

lemma Rel.sat {X : Type*} {M : ℕ} {v w : X → NNReal} (h : Rel M v w) :
    ∀ g : Constraint X, Bdd M g → (g.Sat v ↔ g.Sat w)
  | .top, _ => Iff.rfl
  | .le x c, hg => by
    have := h.le x c hg
    simp only [Constraint.Sat]
    exact_mod_cast this
  | .ge x c, hg => by
    have := h.ge x c hg
    simp only [Constraint.Sat]
    exact_mod_cast this
  | .not g, hg => not_congr (h.sat g hg)
  | .and g k, hg => and_congr (h.sat g hg.1) (h.sat k hg.2)

/-- Resetting clocks preserves the equivalence. -/
lemma Rel.reset {X : Type*} {M : ℕ} {v w : X → NNReal} (h : Rel M v w) (r : Set X) :
    Rel M (resetClocks r v) (resetClocks r w) := by
  classical
  have e0 : ∀ (u : X → NNReal) x, x ∈ r → ((resetClocks r u x : NNReal) : ℝ) = 0 := by
    intro u x hx; simp [resetClocks, hx]
  have e1 : ∀ (u : X → NNReal) x, x ∉ r → ((resetClocks r u x : NNReal) : ℝ) = u x := by
    intro u x hx; simp [resetClocks, hx]
  refine ⟨?_, ?_, ?_⟩
  · intro x c hc
    by_cases hx : x ∈ r
    · rw [e0 v x hx, e0 w x hx]
    · rw [e1 v x hx, e1 w x hx]; exact h.ge x c hc
  · intro x c hc
    by_cases hx : x ∈ r
    · rw [e0 v x hx, e0 w x hx]
    · rw [e1 v x hx, e1 w x hx]; exact h.le x c hc
  · intro x y hx' hy' c
    by_cases hx : x ∈ r <;> by_cases hy : y ∈ r
    · rw [e0 v x hx, e0 w x hx, e0 v y hy, e0 w y hy]
    · rw [e1 v y hy] at hy'
      rw [e0 v x hx, e0 w x hx, e1 v y hy, e1 w y hy]
      have hw' := (h.le y M le_rfl).1 hy'
      rcases le_or_gt 0 c with hc | hc
      · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
        have h1 := (v y).coe_nonneg
        have h2 := (w y).coe_nonneg
        constructor <;> intro _ <;> linarith
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = -(n : ℤ) := ⟨c.natAbs, by omega⟩
        push_cast
        rcases le_or_gt n M with hn | hn
        · have := h.ge y n hn
          constructor <;> intro h3
          · have := this.1 (by linarith); linarith
          · have := this.2 (by linarith); linarith
        · have hn' : (M : ℝ) < n := by exact_mod_cast hn
          constructor <;> intro h3 <;> linarith
    · rw [e1 v x hx] at hx'
      rw [e1 v x hx, e1 w x hx, e0 v y hy, e0 w y hy, sub_zero, sub_zero]
      have hw' := (h.le x M le_rfl).1 hx'
      rcases le_or_gt 0 c with hc | hc
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = (n : ℤ) := ⟨c.natAbs, by omega⟩
        push_cast
        rcases le_or_gt n M with hn | hn
        · exact h.le x n hn
        · have hn' : (M : ℝ) < n := by exact_mod_cast hn
          constructor <;> intro _ <;> linarith
      · have hc' : (c : ℝ) < 0 := by exact_mod_cast hc
        have h1 := (v x).coe_nonneg
        have h2 := (w x).coe_nonneg
        constructor <;> intro _ <;> linarith
    · rw [e1 v x hx] at hx'
      rw [e1 v y hy] at hy'
      rw [e1 v x hx, e1 w x hx, e1 v y hy, e1 w y hy]
      exact h.diff x y hx' hy' c

/-- A point can be placed among finitely many reals in the same position as `t` among others that are
ordered in the same way. -/
lemma place {P : Type*} [Finite P] (a b : P → ℝ) (hab : ∀ p q, a p ≤ a q ↔ b p ≤ b q) (t : ℝ) :
    ∃ t', ∀ p, (a p ≤ t ↔ b p ≤ t') ∧ (t ≤ a p ↔ t' ≤ b p) := by
  classical
  have := Fintype.ofFinite P
  by_cases ht : ∃ p, a p = t
  · obtain ⟨p, rfl⟩ := ht
    exact ⟨b p, fun q => ⟨hab q p, hab p q⟩⟩
  · push Not at ht
    obtain ⟨m, h1, h2⟩ := Order.exists_between_finsets
      ((Finset.univ.filter fun p => a p < t).image b) ((Finset.univ.filter fun p => t < a p).image b)
      (by
        intro x hx y hy
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        obtain ⟨p, hp, rfl⟩ := hx
        obtain ⟨q, hq, rfl⟩ := hy
        by_contra hcon
        have := (hab q p).2 (not_lt.1 hcon)
        linarith)
    have h1' : ∀ p, a p < t → b p < m := fun p hp =>
      h1 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩))
    have h2' : ∀ p, t < a p → m < b p := fun p hp =>
      h2 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩))
    refine ⟨m, fun p => ?_⟩
    rcases lt_or_gt_of_ne (ht p) with hp | hp
    · have := h1' p hp
      exact ⟨⟨fun _ => this.le, fun _ => hp.le⟩,
        ⟨fun h => absurd h (not_le.2 hp), fun h => absurd h (not_le.2 this)⟩⟩
    · have := h2' p hp
      exact ⟨⟨fun h => absurd h (not_le.2 hp), fun h => absurd h (not_le.2 this)⟩,
        ⟨fun _ => this.le, fun _ => hp.le⟩⟩

/-- The equivalence after delays, in terms of the clocks that are at most `M`. -/
lemma rel_delay {X : Type*} {M : ℕ} {v w : X → NNReal} (h : Rel M v w) (t t' : NNReal)
    (ht : ∀ x, (v x : ℝ) ≤ M → ∀ c : ℕ, c ≤ M →
      ((c : ℝ) - v x ≤ t ↔ (c : ℝ) - w x ≤ t') ∧ ((t : ℝ) ≤ c - v x ↔ (t' : ℝ) ≤ c - w x)) :
    Rel M (fun x => v x + t) (fun x => w x + t') := by
  have h0 := t.coe_nonneg
  have h0' := t'.coe_nonneg
  refine ⟨?_, ?_, ?_⟩
  · intro x c hc
    push_cast
    have hc' : (c : ℝ) ≤ M := by exact_mod_cast hc
    by_cases hx : (v x : ℝ) ≤ M
    · have := (ht x hx c hc).1
      constructor <;> intro h1
      · have := this.1 (by linarith); linarith
      · have := this.2 (by linarith); linarith
    · have hx' : ¬ (w x : ℝ) ≤ M := fun h1 => hx ((h.le x M le_rfl).2 h1)
      push Not at hx hx'
      constructor <;> intro _ <;> linarith
  · intro x c hc
    push_cast
    have hc' : (c : ℝ) ≤ M := by exact_mod_cast hc
    by_cases hx : (v x : ℝ) ≤ M
    · have := (ht x hx c hc).2
      constructor <;> intro h1
      · have := this.1 (by linarith); linarith
      · have := this.2 (by linarith); linarith
    · have hx' : ¬ (w x : ℝ) ≤ M := fun h1 => hx ((h.le x M le_rfl).2 h1)
      push Not at hx hx'
      constructor <;> intro _ <;> linarith
  · intro x y hx hy c
    push_cast at hx hy ⊢
    have := h.diff x y (by linarith) (by linarith) c
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    exact this

/-- Every delay from `v` is matched by a delay from an equivalent `w`, with matching times in between. -/
lemma Rel.delay {X : Type*} [Finite X] {M : ℕ} {v w : X → NNReal} (h : Rel M v w) (t : NNReal) :
    ∃ t' : NNReal, Rel M (fun x => v x + t) (fun x => w x + t') ∧
      ∀ u' ≤ t', ∃ u ≤ t, Rel M (fun x => v x + u) (fun x => w x + u') := by
  let P := Option ({x : X // (v x : ℝ) ≤ M} × Fin (M + 1))
  let a : P → ℝ := fun p => p.elim 0 fun z => (z.2 : ℕ) - v z.1
  let b : P → ℝ := fun p => p.elim 0 fun z => (z.2 : ℕ) - w z.1
  have hab : ∀ p q, a p ≤ a q ↔ b p ≤ b q := by
    rintro (_ | ⟨⟨x, hx⟩, c⟩) (_ | ⟨⟨y, hy⟩, d⟩)
    · exact Iff.rfl
    · have := h.le y d (by omega)
      simp only [a, b, Option.elim]
      constructor <;> intro h1
      · have := this.1 (by linarith); linarith
      · have := this.2 (by linarith); linarith
    · have := h.ge x c (by omega)
      simp only [a, b, Option.elim]
      constructor <;> intro h1
      · have := this.1 (by linarith); linarith
      · have := this.2 (by linarith); linarith
    · have := h.diff y x hy hx ((d : ℕ) - (c : ℕ) : ℤ)
      push_cast at this
      simp only [a, b, Option.elim]
      constructor <;> intro h1
      · have := this.1 (by linarith); linarith
      · have := this.2 (by linarith); linarith
  -- matching for one time, in both directions
  have one : ∀ s : NNReal, ∃ s' : NNReal, ∀ p, (a p ≤ s ↔ b p ≤ s') ∧ ((s : ℝ) ≤ a p ↔ (s' : ℝ) ≤ b p) := by
    intro s
    obtain ⟨s', hs'⟩ := place a b hab s
    have h0 : 0 ≤ s' := (hs' none).1.1 s.coe_nonneg
    exact ⟨⟨s', h0⟩, hs'⟩
  have back : ∀ s' : NNReal, ∃ s : NNReal, ∀ p, (a p ≤ s ↔ b p ≤ s') ∧ ((s : ℝ) ≤ a p ↔ (s' : ℝ) ≤ b p) := by
    intro s'
    obtain ⟨s, hs⟩ := place b a (fun p q => (hab p q).symm) s'
    have h0 : 0 ≤ s := (hs none).1.1 s'.coe_nonneg
    exact ⟨⟨s, h0⟩, fun p => ⟨(hs p).1.symm, (hs p).2.symm⟩⟩
  have use : ∀ s s' : NNReal, (∀ p, (a p ≤ s ↔ b p ≤ s') ∧ ((s : ℝ) ≤ a p ↔ (s' : ℝ) ≤ b p)) →
      Rel M (fun x => v x + s) (fun x => w x + s') := by
    intro s s' hs
    refine rel_delay h s s' fun x hx c hc => ?_
    exact hs (some (⟨x, hx⟩, ⟨c, by omega⟩))
  obtain ⟨t', ht'⟩ := one t
  refine ⟨t', use t t' ht', fun u' hu' => ?_⟩
  obtain ⟨u, hu⟩ := back u'
  rcases le_total u t with hut | hut
  · exact ⟨u, hut, use u u' hu⟩
  · refine ⟨t, le_rfl, use t u' fun p => ?_⟩
    have e1 : (u' : ℝ) ≤ t' := by exact_mod_cast hu'
    have e2 : (t : ℝ) ≤ u := by exact_mod_cast hut
    exact ⟨⟨fun h1 => (hu p).1.1 (h1.trans e2), fun h1 => (ht' p).1.2 (h1.trans e1)⟩,
      ⟨fun h1 => e1.trans ((ht' p).2.1 h1), fun h1 => e2.trans ((hu p).2.2 h1)⟩⟩

/-- Steps are matched between configurations in the same location with equivalent valuations. -/
lemma step_sim {Q X : Type*} [Finite X] (A : TimedAutomaton Q X) {M : ℕ}
    (hinv : ∀ q, Bdd M (A.inv q)) (hg : ∀ e ∈ A.edges, Bdd M e.guard)
    {a b a' : Q × (X → NNReal)} (hq : a.1 = a'.1) (hR : Rel M a.2 a'.2) (hs : Step A a b) :
    ∃ b', Step A a' b' ∧ b.1 = b'.1 ∧ Rel M b.2 b'.2 := by
  obtain ⟨e, he, h1, h2, t, h3, h4, h5, h6⟩ := hs
  obtain ⟨t', ht', hu⟩ := hR.delay t
  have hb : Rel M b.2 (resetClocks e.reset fun x => a'.2 x + t') := by
    rw [h5]; exact ht'.reset _
  refine ⟨(b.1, resetClocks e.reset fun x => a'.2 x + t'),
    ⟨e, he, h1.trans hq, h2, t', ?_, ?_, rfl, ?_⟩, rfl, hb⟩
  · intro u' hu'
    obtain ⟨u, hut, hR'⟩ := hu u' hu'
    rw [← hq]
    exact (hR'.sat _ (hinv _)).1 (h3 u hut)
  · exact (ht'.sat _ (hg e he)).1 h4
  · exact (hb.sat _ (hinv _)).1 h6

/-- The finite data that determine the class of a valuation. -/
def key {X : Type*} (M : ℕ) (v : X → NNReal) :
    (X → Fin (M + 1) → Prop × Prop) × (X → X → Fin (2 * M + 1) → Prop) :=
  (fun x c => (((c : ℕ) : ℝ) ≤ v x, (v x : ℝ) ≤ (c : ℕ)),
    fun x y c => (v x : ℝ) ≤ M ∧ (v y : ℝ) ≤ M ∧ (v x : ℝ) - v y ≤ (c : ℕ) - M)

lemma rel_of_key {X : Type*} {M : ℕ} {v w : X → NNReal} (h : key M v = key M w) : Rel M v w := by
  have h1 : ∀ x (c : ℕ), c ≤ M → ((c : ℝ) ≤ v x ↔ (c : ℝ) ≤ w x) := by
    intro x c hc
    have := congrArg (fun k => (k.1 x ⟨c, by omega⟩).1) h
    exact iff_of_eq this
  have h2 : ∀ x (c : ℕ), c ≤ M → ((v x : ℝ) ≤ c ↔ (w x : ℝ) ≤ c) := by
    intro x c hc
    have := congrArg (fun k => (k.1 x ⟨c, by omega⟩).2) h
    exact iff_of_eq this
  refine ⟨h1, h2, ?_⟩
  intro x y hx hy c
  have hx' := (h2 x M le_rfl).1 hx
  have hy' := (h2 y M le_rfl).1 hy
  have p1 := (v x).coe_nonneg
  have p2 := (v y).coe_nonneg
  have p3 := (w x).coe_nonneg
  have p4 := (w y).coe_nonneg
  rcases lt_or_ge c (-(M : ℤ)) with hc | hc
  · have hc' : (c : ℝ) < -(M : ℝ) := by exact_mod_cast hc
    constructor <;> intro _ <;> linarith
  rcases lt_or_ge (M : ℤ) c with hc2 | hc2
  · have hc' : (M : ℝ) < c := by exact_mod_cast hc2
    constructor <;> intro _ <;> linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, c = (n : ℤ) - M := ⟨(c + M).toNat, by omega⟩
  have hn' : (c : ℝ) = (n : ℝ) - M := by rw [hn]; push_cast; ring
  have := iff_of_eq (congrArg (fun k => k.2 x y ⟨n, by omega⟩) h)
  rw [hn']
  constructor <;> intro h3
  · exact (this.1 ⟨hx, hy, h3⟩).2.2
  · exact (this.2 ⟨hx', hy', h3⟩).2.2

/-- A run that is matched step by step on finitely many classes: if there are arbitrarily long runs then
there is an infinite one. -/
theorem infinite_run {C K : Type*} [Finite K] (step : C → C → Prop) (κ : C → K)
    (sim : ∀ a b a', κ a = κ a' → step a b → ∃ b', step a' b' ∧ κ b = κ b') (a : C)
    (long : ∀ n, ∃ r : ℕ → C, r 0 = a ∧ ∀ i < n, step (r i) (r (i + 1))) :
    ∃ r : ℕ → C, r 0 = a ∧ ∀ i, step (r i) (r (i + 1)) := by
  let Run : C → ℕ → Prop := fun c n => ∃ r : ℕ → C, r 0 = c ∧ ∀ i < n, step (r i) (r (i + 1))
  have mono : ∀ c m n, m ≤ n → Run c n → Run c m := by
    rintro c m n hmn ⟨r, h0, hr⟩
    exact ⟨r, h0, fun i hi => hr i (by omega)⟩
  -- the length of runs depends only on the class
  have trans : ∀ n c c', κ c = κ c' → Run c n → Run c' n := by
    intro n
    induction n with
    | zero => intro c c' _ _; exact ⟨fun _ => c', rfl, by omega⟩
    | succ n ih =>
      rintro c c' hc ⟨r, h0, hr⟩
      obtain ⟨d, hd, hκ⟩ := sim (r 0) (r 1) c' (by rw [h0, hc]) (hr 0 (by omega))
      obtain ⟨r', h0', hr'⟩ := ih (r 1) d hκ ⟨fun i => r (i + 1), rfl, fun i hi => hr (i + 1) (by omega)⟩
      refine ⟨fun i => Nat.casesOn i c' r', rfl, ?_⟩
      intro i hi
      cases i with
      | zero => show step c' (r' 0); rw [h0']; exact hd
      | succ i => exact hr' i (by omega)
  have next : ∀ c : {c : C // ∀ n, Run c n}, ∃ d : {c : C // ∀ n, Run c n}, step c.1 d.1 := by
    rintro ⟨c, hc⟩
    by_contra hcon
    push Not at hcon
    have hb : ∀ k : K, ∃ B, ∀ d, κ d = k → step c d → ¬ Run d B := by
      intro k
      by_cases hk : ∃ d, κ d = k ∧ step c d
      · obtain ⟨d, hd, hs⟩ := hk
        have h1 : ¬ ∀ n, Run d n := fun h => hcon ⟨d, h⟩ hs
        push Not at h1
        obtain ⟨B, hB⟩ := h1
        exact ⟨B, fun d' hd' _ hr => hB (trans B d' d (hd'.trans hd.symm) hr)⟩
      · push Not at hk
        exact ⟨0, fun d hd hs => absurd hs (hk d hd)⟩
    choose B hB using hb
    obtain ⟨N, hN⟩ := (Set.finite_range B).bddAbove
    obtain ⟨r, h0, hr⟩ := hc (N + 1)
    refine hB (κ (r 1)) (r 1) rfl (by rw [← h0]; exact hr 0 (by omega)) ?_
    exact mono _ _ N (hN ⟨_, rfl⟩) ⟨fun i => r (i + 1), rfl, fun i hi => hr (i + 1) (by omega)⟩
  choose F hF using next
  refine ⟨fun n => (F^[n] ⟨a, long⟩).1, rfl, fun i => ?_⟩
  show step (F^[i] ⟨a, long⟩).1 (F^[i + 1] ⟨a, long⟩).1
  rw [Function.iterate_succ_apply']
  exact hF _

theorem bounded (Q X : Type*) [Finite Q] [Finite X] (A : TimedAutomaton Q X) (a : Q × (X → NNReal))
    (hfin : ¬ ∃ r : ℕ → Q × (X → NNReal), r 0 = a ∧ ∀ i, Step A (r i) (r (i + 1))) :
    ∃ N, HasRun A a N ∧ ∀ n, HasRun A a n → n ≤ N := by
  classical
  obtain ⟨M1, hM1⟩ := exists_bdd_family A.inv
  have := A.finite_edges.to_subtype
  obtain ⟨M2, hM2⟩ := exists_bdd_family fun e : A.edges => e.1.guard
  have hinv : ∀ q, Bdd (max M1 M2) (A.inv q) := fun q => Bdd.mono (le_max_left _ _) _ (hM1 q)
  have hg : ∀ e ∈ A.edges, Bdd (max M1 M2) e.guard := fun e he =>
    Bdd.mono (le_max_right _ _) _ (hM2 ⟨e, he⟩)
  have hnot : ¬ ∀ n, HasRun A a n := by
    intro hlong
    apply hfin
    have key_of_rel : ∀ v w : X → NNReal, Rel (max M1 M2) v w → key (max M1 M2) v = key (max M1 M2) w := by
      intro v w h
      refine Prod.ext ?_ ?_
      · funext x c
        exact Prod.ext (propext (h.ge x c (by omega))) (propext (h.le x c (by omega)))
      · funext x y c
        apply propext
        have h1 := h.le x _ le_rfl
        have h2 := h.le y _ le_rfl
        constructor
        · rintro ⟨hx, hy, hd⟩
          have h3 := h.diff x y hx hy ((c : ℕ) - (max M1 M2 : ℕ) : ℤ)
          push_cast at h3 hd
          refine ⟨h1.1 hx, h2.1 hy, ?_⟩
          push_cast
          exact h3.1 hd
        · rintro ⟨hx, hy, hd⟩
          have h3 := h.diff x y (h1.2 hx) (h2.2 hy) ((c : ℕ) - (max M1 M2 : ℕ) : ℤ)
          push_cast at h3 hd
          refine ⟨h1.2 hx, h2.2 hy, ?_⟩
          push_cast
          exact h3.2 hd
    refine infinite_run (Step A) (fun c => (c.1, key (max M1 M2) c.2)) ?_ a hlong
    intro c d c' hcc' hs
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hcc'
    obtain ⟨d', hd', h3, h4⟩ := step_sim A hinv hg h1 (rel_of_key h2) hs
    exact ⟨d', hd', Prod.ext h3 (key_of_rel _ _ h4)⟩
  push Not at hnot
  obtain ⟨B, hB⟩ := hnot
  have hmono : ∀ n, HasRun A a n → n ≤ B := by
    rintro n ⟨r, h0, hr⟩
    by_contra hcon
    exact hB ⟨r, h0, fun i hi => hr i (by omega)⟩
  have hne : ∃ n, HasRun A a n := ⟨0, fun _ => a, rfl, by omega⟩
  refine ⟨Nat.findGreatest (HasRun A a) B, ?_, fun n hn => Nat.le_findGreatest (hmono n hn) hn⟩
  obtain ⟨n, hn⟩ := hne
  exact Nat.findGreatest_spec (hmono n hn) hn

end OMA.P_mo_283411_c2

open OMA.P_mo_283411_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_283411_c2.main := by
  intro Q X _ _ A a h
  exact bounded Q X A a h
