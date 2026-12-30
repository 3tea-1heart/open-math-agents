import OMAReductions.R_positional_nash_reachability_games_R3_H1_R1

-- Credit: @sashaMSU
-- Source: https://arxiv.org/abs/2607.07151
-- Credit: @nlhoahiep for the statement of the question of Alluwaym, Main and Schewe.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/positional-nash-reachability-games.R3.H1.R1.lean
-- Credit: @PythonProgrammer77 for the fork hypothesis and the star reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/positional-nash-reachability-games.R3.lean
-- Credit: @luong-anh for the minimal game and partner-graph setting.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/positional-nash-reachability-games.R1.H1.lean
-- Credit: @mk1over137-source for the first-visit argument.

/-!
# Ruling out the four-player star

Order the three leaves cyclically. For each adjacent pair (a,b), build
a reachability attractor on vertices outside all leaf targets. Player a
can force a move that pays some leaf other than b. A joint win for b
and the center must meet this attractor, by the off-path fork condition.

These three attractors are disjoint. In each, retain just the moves that
decrease rank or pay the enforcing player. Every vertex still has a move.
Even if the center ignores these restrictions, it cannot win together
with any leaf. This gives a proper subgame, hence a Nash equilibrium.

For a leaf, reaching a deleted choice already guarantees a win under the
retained moves. For the center, using a deleted move pays a leaf, which
precludes a center win. Thus the equilibrium lifts to the original game.
-/

open OMA.S_positional_nash_reachability_games Function

namespace StarExit

variable {m : ℕ} (G : Game m 4) (c : Fin 4)
abbrev Profile := {f : Fin m → Fin m // ∀ v, G.E v (f v)}
def blank (v : Fin m) : Prop := ∀ j, j ≠ c → v ∉ G.target j
def safe (b : Fin 4) (v : Fin m) : Prop := ∀ j, j ≠ c → j ≠ b → v ∉ G.target j
def layer (a b : Fin 4) : ℕ → Fin m → Prop
  | 0, _ => False
  | n+1, v => blank G c v ∧
      ((G.owner v = a ∧ ∃ w, G.E v w ∧ layer a b n w) ∨
       ∀ w, G.E v w → safe G c b w → layer a b n w)
def zone (a b : Fin 4) (v : Fin m) : Prop := ∃ n, layer G c a b n v
def apart : Prop := ∀ i j, i ≠ c → j ≠ c → i ≠ j → ∀ p : Profile G,
    Wins G i (play G p.val) → ¬ Wins G j (play G p.val)
def entry : Prop := ∀ i, i ≠ c → ∀ v w, v ∉ G.target i → G.E v w → w ∈ G.target i →
    G.owner v = c ∧ (∃ z, G.E v z ∧ z ≠ w) ∧ ∀ j, v ∉ G.target j
def escape : Prop := ∀ i v, v ∉ G.target i → ∃ w, G.E v w ∧ w ∉ G.target i
def fork : Prop := ∀ p : Profile G, Wins G c (play G p.val) →
    let U := fun v => ∀ i, ¬ Wins G i (play G p.val) → v ∉ G.target i
    (∀ v, U v → (∃ w, G.E v w ∧ U w) → U (p.val v)) →
    ∃ v, U v ∧ G.owner v = c ∧ (∀ t, play G p.val t ≠ v) ∧
      ∀ w, G.E v w → ∃ i, ¬ Wins G i (play G p.val) ∧ w ∈ G.target i ∧
        ∃ f : Profile G, (∀ x, G.owner x ≠ i → f.val x = p.val x) ∧ ∃ t, play G f.val t = v

theorem stepPlay (p : Fin m → Fin m) (t : ℕ) :
    play G p (t+1) = p (play G p t) := iterate_succ_apply' p t G.start

variable {G c} {a b d : Fin 4} {v w : Fin m}

def faces (G : Game m 4) : Prop :=
  ∀ R, ∀ h : (∀ v, ∃ w, R v w) ∧ (∀ v w, R v w → G.E v w) ∧
    (∃ v w, G.E v w ∧ ¬ R v w), ∀ T, ∃ σ,
    IsPositionalNash {G with E := R, hasSucc := h.1, target := T} σ
def maximal (G : Game m 4) : Prop :=
  ∀ i v, v ∉ G.target i → ∃ σ, IsPositionalNash
    {G with target := fun j => {x | x ∈ G.target j ∨ (j = i ∧ x = v)}} σ
def incompatible (G : Game m 4) (c : Fin 4) (R : Fin m → Fin m → Prop) : Prop :=
  ∀ p : Profile G, (∀ v, G.owner v ≠ c → R v (p.val v)) →
    Wins G c (play G p.val) → ∀ i, i ≠ c → ¬ Wins G i (play G p.val)


private theorem layer_step {n : ℕ} (h : layer G c a b n v) :
    layer G c a b (n+1) v := by
  induction n generalizing v with
  | zero => exact False.elim h
  | succ n ih =>
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨o,w,e,t⟩ | all
    · exact Or.inl ⟨o,w,e,ih t⟩
    · exact Or.inr fun w e s => ih (all w e s)

private theorem layer_le {i j : ℕ} (h : layer G c a b i v) (le : i ≤ j) :
    layer G c a b j v := by
  induction le with
  | refl => exact h
  | step _ ih => exact layer_step ih

private theorem layer_blank {n : ℕ} (h : layer G c a b n v) : blank G c v := by
  cases n with
  | zero => exact False.elim h
  | succ _ => exact h.1

-- The graph is finite, so the ranks of successors admit a uniform bound.
private theorem bound_fin {r : ℕ} (u : Fin r → ℕ) : ∃ l, ∀ i, u i ≤ l := by
  induction r with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨l,hl⟩ := ih (fun i => u i.succ)
    exact ⟨u 0 + l, Fin.cases (Nat.le_add_right _ _)
      (fun i => Nat.le_trans (hl i) (Nat.le_add_left _ _))⟩

theorem zone_all (h : blank G c v) (f : ∀ w, G.E v w → safe G c b w → zone G c a b w) :
    zone G c a b v := by
  classical
  have pick (w) : ∃ n, G.E v w → safe G c b w → layer G c a b n w := by
    by_cases hw : G.E v w ∧ safe G c b w
    · obtain ⟨n,hn⟩ := f w hw.1 hw.2
      exact ⟨n,fun _ _ => hn⟩
    exact ⟨0,fun e s => (hw ⟨e,s⟩).elim⟩
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice pick
  obtain ⟨l,hl⟩ := bound_fin u
  exact ⟨l+1,h,Or.inr fun w e s => layer_le (hu w e s) (hl w)⟩

theorem zone_some (h : blank G c v) (o : G.owner v = a) (edge : G.E v w)
    (z : zone G c a b w) : zone G c a b v := by
  obtain ⟨n,hn⟩ := z
  exact ⟨n+1,h,Or.inl ⟨o,w,edge,hn⟩⟩

private theorem next_blank (e : entry G c) (h : blank G c v) (edge : G.E v w)
    (other : G.owner v ≠ c) : blank G c w :=
  fun i ne hit => other (e i ne v w (h i ne) edge hit).1

private theorem blank_safe (h : blank G c v) : safe G c b v := fun i ne _ => h i ne

-- If a vertex omits even one target, target maximality forces a
-- positional play through it.
private theorem visit (bad : ¬ ∃ σ, IsPositionalNash G σ) (mx : maximal G)
    {i : Fin 4} (miss : v ∉ G.target i) : ∃ p : Profile G, ∃ t, play G p.val t = v := by
  obtain ⟨p,leg,ne⟩ := mx i v miss
  refine ⟨⟨p,leg⟩, ?_⟩
  apply Classical.byContradiction
  intro off
  apply bad
  refine ⟨p,leg,?_⟩
  rintro j lost ρ dev ⟨t,hit⟩
  apply ne j _ ρ dev ⟨t, Or.inl hit⟩
  rintro ⟨s,hs⟩
  change play G p s ∈ G.target j ∨ (j = i ∧ play G p s = v) at hs
  exact hs.elim (fun h => lost ⟨s,h⟩) (fun h => off ⟨s,h.2⟩)

structure Wheel (a b d c : Fin 4) : Prop where
  ac : a ≠ c
  bc : b ≠ c
  dc : d ≠ c
  ab : a ≠ b
  bd : b ≠ d
  da : d ≠ a
  cover : ∀ i, i ≠ c → i = a ∨ i = b ∨ i = d

theorem Wheel.turn (h : Wheel a b d c) : Wheel b d a c :=
  ⟨h.bc,h.dc,h.ac,h.bd,h.da,h.ab, fun i e =>
    (h.cover i e).elim (fun ha => Or.inr (Or.inr ha))
      (fun t => t.elim Or.inl (fun hd => Or.inr (Or.inl hd)))⟩

private theorem two_safe (h : Wheel a b d c) (ha : v ∉ G.target a)
    (hd : v ∉ G.target d) : safe G c b v := by
  intro i ne nb
  rcases h.cover i ne with rfl | rfl | rfl
  · exact ha
  · exact (nb rfl).elim
  · exact hd

-- Two consecutive zones of the cycle have no common vertex. At a
-- center vertex escape from the common leaf a leaves a move safe for
-- at least one of the two rank tests. It must then be blank for both.
private theorem disjoint_pair (h : Wheel a b d c)
    (bad : ¬ ∃ σ, IsPositionalNash G σ) (mx : maximal G) (sep : apart G c)
    (esc : escape G) (x : zone G c a b v) (y : zone G c b d v) :
    False := by
  obtain ⟨n,hn⟩ := x
  induction n generalizing v with
  | zero => exact False.elim hn
  | succ n ih =>
    obtain ⟨k,hk⟩ := y
    cases k with
    | zero => exact False.elim hk
    | succ k =>
      rcases hn.2 with ⟨oa,w,edge,hw⟩ | all
      · rcases hk.2 with ⟨ob,_⟩ | rest
        · exact h.ab (oa.symm.trans ob)
        exact ih ⟨k,rest w edge (blank_safe (layer_blank hw))⟩ hw
      rcases hk.2 with ⟨ob,w,edge,hw⟩ | rest
      · exact ih ⟨k,hw⟩ (all w edge (blank_safe (layer_blank hw)))
      obtain ⟨w,edge,miss⟩ := esc a v (hn.1 a h.ac)
      have clean : blank G c w := by
        by_cases hit : w ∈ G.target d
        · obtain ⟨p,t,ht⟩ := visit bad mx miss
          have free : w ∉ G.target b := fun u => sep d b h.dc h.bc (Ne.symm h.bd) p
            ⟨t,by rw [ht]; exact hit⟩ ⟨t,by rw [ht]; exact u⟩
          exact layer_blank (rest w edge (two_safe h.turn free miss))
        exact layer_blank (all w edge (two_safe h miss hit))
      exact ih ⟨k,rest w edge (blank_safe clean)⟩ (all w edge (blank_safe clean))

-- The local rule must lower the rank or award a immediately.
def rule (G : Game m 4) (c a b : Fin 4) (v w : Fin m) : Prop :=
  ∀ n, layer G c a b (n+1) v → w ∈ G.target a ∨ layer G c a b n w

private theorem free_rule (off : ¬ zone G c a b v) : rule G c a b v w :=
  fun n l => (off ⟨n+1,l⟩).elim

-- In a zone the enforcing player has a rank-decreasing action. At
-- other vertices one can always avoid paying the third leaf d.
private theorem move (h : Wheel a b d c) (esc : escape G)
    (z : zone G c a b v) : ∃ w, G.E v w ∧ rule G c a b v w := by
  classical
  obtain ⟨n,hn⟩ := z
  induction n with
  | zero => exact False.elim hn
  | succ n ih =>
    by_cases lower : layer G c a b n v
    · exact ih lower
    have low (j : ℕ) (l : layer G c a b (j+1) v) : n ≤ j := by
      by_cases le : j+1 ≤ n
      · exact (lower (layer_le l le)).elim
      omega
    rcases hn.2 with ⟨_,w,edge,hw⟩ | all
    · exact ⟨w,edge,fun j l => Or.inr (layer_le hw (low j l))⟩
    obtain ⟨w,edge,miss⟩ := esc d v (hn.1 d h.dc)
    refine ⟨w,edge,fun j l => ?_⟩
    by_cases pay : w ∈ G.target a
    · exact Or.inl pay
    exact Or.inr (layer_le (all w edge (two_safe h pay miss)) (low j l))

private theorem owner_of_cut (e : entry G c) (edge : G.E v w)
    (del : ¬ rule G c a b v w) (other : G.owner v ≠ c) :
    G.owner v = a ∧ zone G c a b v := by
  refine ⟨?_,Classical.byContradiction fun off => del (free_rule off)⟩
  apply Classical.byContradiction
  intro ne
  apply del
  intro n l
  rcases l.2 with ⟨o,_⟩ | all
  · exact (ne o).elim
  exact Or.inr (all w edge (blank_safe (next_blank e l.1 edge other)))

private theorem center_cut (h : Wheel a b d c) (edge : G.E v w)
    (del : ¬ rule G c a b v w) (o : G.owner v = c) : ∃ j, j ≠ c ∧ w ∈ G.target j := by
  apply Classical.byContradiction
  intro none
  apply del
  intro n l
  rcases l.2 with ⟨oa,_⟩ | all
  · exact (h.ac (oa.symm.trans o)).elim
  exact Or.inr (all w edge fun i ne _ hit => none ⟨i,ne,hit⟩)

-- Keep every edge that stays safe and outside the zone. On the other
-- vertices prioritize such an edge, then any safe edge.
private theorem intercept_pick (p : Profile G) (v : Fin m) :
    ∃ w, G.E v w ∧
      (safe G c b (p.val v) → ¬ zone G c a b (p.val v) → w = p.val v) ∧
      ((∃ z, G.E v z ∧ safe G c b z) → safe G c b w) ∧
      (blank G c v → ¬ zone G c a b v → safe G c b w ∧ ¬ zone G c a b w) := by
  classical
  by_cases keep : safe G c b (p.val v) ∧ ¬ zone G c a b (p.val v)
  · exact ⟨p.val v, p.property v, fun _ _ => rfl, fun _ => keep.1, fun _ _ => keep⟩
  by_cases openExit : ∃ w, G.E v w ∧ safe G c b w ∧ ¬ zone G c a b w
  · obtain ⟨w, hw, good⟩ := openExit
    exact ⟨w, hw, fun h k => (keep ⟨h, k⟩).elim, fun _ => good.1, fun _ _ => good⟩
  have closed (h : blank G c v) : zone G c a b v := by
    apply zone_all h
    intro w edge hs
    exact Classical.byContradiction fun hz => openExit ⟨w, edge, hs, hz⟩
  by_cases can : ∃ w, G.E v w ∧ safe G c b w
  · obtain ⟨w, hw, hs⟩ := can
    exact ⟨w, hw, fun h k => (keep ⟨h, k⟩).elim, fun _ => hs, fun h k => (k (closed h)).elim⟩
  exact ⟨p.val v, p.property v, fun _ _ => rfl, fun h => (can h).elim, fun h k => (k (closed h)).elim⟩

-- A joint center and b win must meet the zone where a can force an exit
-- excluding b. Otherwise the completion blocks a's route to the fork.
theorem intercept (hc : a ≠ c) (hb : b ≠ c) (hab : a ≠ b) (sep : apart G c)
    (e : entry G c) (esc : escape G) (f : fork G c) (p : Profile G)
    (wc : Wins G c (play G p.val)) (wb : Wins G b (play G p.val)) :
    ∃ t, zone G c a b (play G p.val t) := by
  classical
  apply Classical.byContradiction
  intro miss
  have safePath (t : ℕ) : safe G c b (play G p.val t) :=
    fun i hi hne hit => sep b i hb hi (Ne.symm hne) p wb ⟨t, hit⟩
  let pick := intercept_pick (c := c) (a := a) (b := b) p
  let g : Profile G := ⟨fun v => Classical.choose (pick v),
    fun v => (Classical.choose_spec (pick v)).1⟩
  have same : play G g.val = play G p.val := by
    funext t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [stepPlay, ih, stepPlay G p.val]
      apply (Classical.choose_spec (pick _)).2.1
      · rw [← stepPlay G p.val t]
        exact safePath _
      · rw [← stepPlay G p.val t]
        exact fun h => miss ⟨_, h⟩
  have center : Wins G c (play G g.val) := same.symm ▸ wc
  have other : Wins G b (play G g.val) := same.symm ▸ wb
  have lose (i) : ¬ Wins G i (play G g.val) ↔ i ≠ c ∧ i ≠ b := by
    constructor
    · exact fun h => ⟨fun hi => h (hi.symm ▸ center), fun hi => h (hi.symm ▸ other)⟩
    · exact fun h => sep b i hb h.1 (Ne.symm h.2) g other
  have norm (v : Fin m) (_ : ∀ i, ¬ Wins G i (play G g.val) → v ∉ G.target i)
      (can : ∃ w, G.E v w ∧ ∀ i, ¬ Wins G i (play G g.val) → w ∉ G.target i) :
      ∀ i, ¬ Wins G i (play G g.val) → g.val v ∉ G.target i := by
    obtain ⟨w, hw, ok⟩ := can
    have hs : safe G c b w := fun i h k => ok i ((lose i).mpr ⟨h, k⟩)
    intro i hi
    exact (Classical.choose_spec (pick v)).2.2.1 ⟨w, hw, hs⟩ i
      ((lose i).mp hi).1 ((lose i).mp hi).2
  obtain ⟨v, hv, _, _, menu⟩ := f g center norm
  obtain ⟨i, li, hit, route⟩ := menu _ (g.property v)
  have neutral : blank G c v :=
    fun j _ => (e i ((lose i).mp li).1 v _ (hv i li) (g.property v) hit).2.2 j
  have inside : zone G c a b v := by
    apply zone_all neutral
    intro w edge hs
    obtain ⟨j, lj, pay, _⟩ := menu w edge
    exact (hs j ((lose j).mp lj).1 ((lose j).mp lj).2 pay).elim
  have reaches : ∃ q : Profile G, (∀ x, G.owner x ≠ a → q.val x = g.val x) ∧
      ∃ t, play G q.val t = v := by
    by_cases h : i = a
    · subst i
      exact route
    obtain ⟨ic, ib⟩ := (lose i).mp li
    obtain ⟨w, edge, skip⟩ := esc i v (neutral i ic)
    obtain ⟨j, lj, pay, via⟩ := menu w edge
    obtain ⟨jc, jb⟩ := (lose j).mp lj
    have ji : j ≠ i := fun eq => skip (eq ▸ pay)
    have ja : j = a := by omega
    subst j
    exact via
  obtain ⟨q, follow, n, hn⟩ := reaches
  obtain ⟨j, lj, pay, _⟩ := menu _ (q.property v)
  have wins : Wins G j (play G q.val) := by
    refine ⟨n+1, ?_⟩
    rw [stepPlay, hn]
    exact pay
  have noB := sep j b ((lose j).mp lj).1 hb ((lose j).mp lj).2 q wins
  have clear (t) (h : safe G c b (play G q.val t)) : blank G c (play G q.val t) := by
    intro k hk hk'
    by_cases kb : k = b
    · exact noB ⟨t, kb ▸ hk'⟩
    exact h k hk kb hk'
  have avoid (t : ℕ) : blank G c (play G q.val t) ∧ ¬ zone G c a b (play G q.val t) := by
    induction t with
    | zero => exact ⟨clear 0 (safePath 0), fun h => miss ⟨0, h⟩⟩
    | succ t ih =>
      rw [stepPlay]
      by_cases own : G.owner (play G q.val t) = a
      · refine ⟨?_, fun z => ih.2 (zone_some ih.1 own (q.property _) z)⟩
        intro k hk hk'
        exact hc (own.symm.trans (e k hk _ _ (ih.1 k hk) (q.property _) hk').1)
      · have good := (Classical.choose_spec (pick (play G q.val t))).2.2.2 ih.1 ih.2
        rw [follow _ own]
        refine ⟨?_, good.2⟩
        have h := clear (t+1) (by rw [stepPlay, follow _ own]; exact good.1)
        rw [stepPlay, follow _ own] at h
        exact h
  exact (avoid n).2 (hn.symm ▸ inside)

-- The enlarged-target argument is inspired by the escape lemma of
-- @PythonProgrammer77, building on @luong-anh's maximality argument.
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/positional-nash-reachability-games.R3.H1.R1.lean
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/positional-nash-reachability-games.R3.lean
theorem get_escape (bad : ¬ ∃ σ, IsPositionalNash G σ) (mx : maximal G) : escape G := by
  intro i v hv
  obtain ⟨p, leg, nash⟩ := mx i v hv
  refine ⟨p v, leg v, ?_⟩
  intro pay
  apply bad
  refine ⟨p, leg, ?_⟩
  rintro j loss ρ dev ⟨n, hit⟩
  apply nash j _ ρ dev ⟨n, Or.inl hit⟩
  rintro ⟨t, ht⟩
  change play G p t ∈ G.target j ∨ j = i ∧ play G p t = v at ht
  rcases ht with old | ⟨rfl, e⟩
  · exact loss ⟨t, old⟩
  · exact loss ⟨t+1, by rw [stepPlay, e]; exact pay⟩

-- A positional route can be extended by redirecting its last vertex.
-- Adapted from @mk1over137-source, @luong-anh and @PythonProgrammer77
-- (the two reductions above and the first-visit argument below).
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/positional-nash-reachability-games.R1.H1.lean
private theorem faceRoute {p : Fin m → Fin m} {i : Fin 4} {ρ : ℕ → Fin m}
    (leg : ∀ v, G.E v (p v)) (dev : IsDeviation G p i ρ) (n : ℕ) :
    ∃ f : Fin m → Fin m, (∀ x, G.E x (f x)) ∧
      (∀ x, G.owner x ≠ i → f x = p x) ∧ ∃ t, play G f t = ρ n := by
  induction n with
  | zero => exact ⟨p, leg, fun _ _ => rfl, 0, dev.1.symm⟩
  | succ n ih =>
    obtain ⟨f, legal, follow, t, ht⟩ := ih
    obtain ⟨edge, allowed⟩ := dev.2 n
    let g := fun x => if x = ρ n then ρ (n+1) else f x
    have hg : g (ρ n) = ρ (n+1) := if_pos rfl
    refine ⟨g, ?_, ?_, ?_⟩
    · intro x
      by_cases h : x = ρ n
      · rw [h, hg]
        exact edge
      · rw [show g x = f x from if_neg h]
        exact legal x
    · intro x hx
      by_cases h : x = ρ n
      · subst x
        exact hg.trans (allowed hx)
      · exact (show g x = f x from if_neg h).trans (follow x hx)
    · apply Classical.byContradiction
      intro miss
      have same (s : ℕ) : play G g s = play G f s := by
        induction s with
        | zero => rfl
        | succ s ih =>
          have off : play G g s ≠ ρ n := by
            intro eq
            exact miss ⟨s+1, by rw [stepPlay, eq, hg]⟩
          rw [stepPlay, stepPlay G f, show g (play G g s) = f (play G g s) from if_neg off, ih]
      exact miss ⟨t+1, by rw [stepPlay, same, ht, hg]⟩

theorem lift_face (bad : ¬ ∃ σ, IsPositionalNash G σ) (minimal : faces G)
    (R : Fin m → Fin m → Prop) (total : ∀ v, ∃ w, R v w)
    (sub : ∀ v w, R v w → G.E v w) (strict : ∃ v w, G.E v w ∧ ¬ R v w)
    (deny : incompatible G c R)
    (cut : ∀ v w, G.E v w → ¬ R v w → G.owner v = c → ∃ j, j ≠ c ∧ w ∈ G.target j)
    (reward : ∀ v w, G.E v w → ¬ R v w → G.owner v ≠ c →
      ∀ p : Fin m → Fin m, (∀ x, R x (p x)) → ∃ n : ℕ, p^[n] v ∈ G.target (G.owner v)) :
    False := by
  classical
  obtain ⟨p, leg, nash⟩ := minimal R ⟨total, sub, strict⟩ G.target
  have valid (x) : G.E x (p x) := sub x _ (leg x)
  apply bad
  refine ⟨p, valid, ?_⟩
  rintro i loss ρ dev ⟨k, hit⟩
  obtain ⟨f, legal, follow, t, ht⟩ := faceRoute valid dev k
  have win : Wins G i (play G f) := ⟨t, by rw [ht]; exact hit⟩
  -- Replace every deleted action of the deviator by the equilibrium move.
  let q := fun x => if R x (f x) then f x else p x
  have allowed (x) : R x (q x) := by
    unfold q
    split
    · assumption
    · exact leg x
  have track (x) (h : G.owner x ≠ i) : q x = p x := by
    unfold q
    rw [follow x h, if_pos (leg x)]
  have lose : ¬ Wins G i (play G q) := by
    apply nash i loss (play G q)
    refine ⟨rfl, fun s => ?_⟩
    rw [stepPlay]
    exact ⟨allowed _, track _⟩
  -- On the modified route no replacement can actually be reached.
  have same (s : ℕ) : play G q s = play G f s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [stepPlay, stepPlay G f, ← ih]
      let x := play G q s
      apply if_pos
      apply Classical.byContradiction
      intro removed
      have own : G.owner x = i := by
        apply Classical.byContradiction
        intro other
        exact removed (by rw [follow x other]; exact leg x)
      by_cases center : G.owner x = c
      · -- The original route would win for both the center and a leaf.
        obtain ⟨j, jc, pay⟩ := cut x _ (legal x) removed center
        have ic := own.symm.trans center
        have fixed (v) (h : G.owner v ≠ c) : R v (f v) := by
          rw [follow v (fun e => h (e.trans ic))]
          exact leg v
        have wc : Wins G c (play G f) := ic ▸ win
        apply deny ⟨f, legal⟩ fixed wc j jc
        exact ⟨s+1, by rw [stepPlay, ← ih]; exact pay⟩
      · -- The modified route would pay the deviating leaf automatically.
        obtain ⟨n, pay⟩ := reward x _ (legal x) removed center q allowed
        have shift (r : ℕ) : play G q (s+r) = q^[r] x := by
          induction r with
          | zero => rfl
          | succ r ih => rw [Nat.add_succ, stepPlay, ih, iterate_succ_apply']
        rw [own] at pay
        exact lose ⟨s+n, by rw [shift]; exact pay⟩
  exact lose ⟨t, by rw [same, ht]; exact hit⟩

private theorem pays (p : Fin m → Fin m) (ok : ∀ x, rule G c a b x (p x))
    (z : zone G c a b v) : ∃ t : ℕ, p^[t] v ∈ G.target a := by
  obtain ⟨n,hn⟩ := z
  induction n generalizing v with
  | zero => exact False.elim hn
  | succ n ih =>
    rcases ok v n hn with pay | drop
    · exact ⟨1,pay⟩
    obtain ⟨t,ht⟩ := ih drop
    exact ⟨t+1,ht⟩

-- The center may disregard its own restrictions. Even so, a play
-- paying b cannot stay in this zone, or leave it without paying a rival.
private theorem block (h : Wheel a b d c) (sep : apart G c) (e : entry G c)
    (esc : escape G) (f : fork G c) (p : Profile G)
    (obey : ∀ v, G.owner v ≠ c → rule G c a b v (p.val v))
    (wc : Wins G c (play G p.val)) : ¬ Wins G b (play G p.val) := by
  intro wb
  obtain ⟨t,n,hn⟩ := intercept h.ac h.bc h.ab sep e esc f p wc wb
  have clear (k) : safe G c b (play G p.val k) :=
    fun i ne nb hit => sep b i h.bc ne (Ne.symm nb) p wb ⟨k,hit⟩
  induction n generalizing t with
  | zero => exact False.elim hn
  | succ n ih =>
    apply ih (t+1)
    have free := clear (t+1)
    rw [stepPlay] at free ⊢
    by_cases o : G.owner (play G p.val t) = c
    · rcases hn.2 with ⟨oa,_⟩ | all
      · exact (h.ac (oa.symm.trans o)).elim
      exact all _ (p.property _) free
    exact (obey _ o n hn).resolve_left (free a h.ac h.ab)

private theorem leaves (c : Fin 4) : ∃ a b d, Wheel a b d c := by
  have table : ∀ z : Fin 4, ∃ a b d : Fin 4, a ≠ z ∧ b ≠ z ∧ d ≠ z ∧
      a ≠ b ∧ b ≠ d ∧ d ≠ a ∧ ∀ i, i ≠ z → i = a ∨ i = b ∨ i = d := by decide
  obtain ⟨a,b,d,ac,bc,dc,ab,bd,da,cover⟩ := table c
  exact ⟨a,b,d,ac,bc,dc,ab,bd,da,cover⟩

end StarExit
open StarExit

theorem OMA.solution : OMA.R_positional_nash_reachability_games_R3_H1_R1.H2 := by
  classical
  intro m G c P W bad minimal mx _start sep e route f
  obtain ⟨a,b,d,h⟩ := leaves c
  have esc := get_escape bad mx
  let R := fun v w => G.E v w ∧ rule G c a b v w ∧ rule G c b d v w ∧ rule G c d a v w
  have total (v) : ∃ w, R v w := by
    have xy := disjoint_pair (v := v) h bad mx sep esc
    have yz := disjoint_pair (v := v) h.turn bad mx sep esc
    have zx := disjoint_pair (v := v) h.turn.turn bad mx sep esc
    by_cases x : zone G c a b v
    · obtain ⟨w,edge,ok⟩ := move h esc x
      exact ⟨w,edge,ok,free_rule (xy x),free_rule (fun z => zx z x)⟩
    by_cases y : zone G c b d v
    · obtain ⟨w,edge,ok⟩ := move h.turn esc y
      exact ⟨w,edge,free_rule x,ok,free_rule (yz y)⟩
    by_cases z : zone G c d a v
    · obtain ⟨w,edge,ok⟩ := move h.turn.turn esc z
      exact ⟨w,edge,free_rule x,free_rule y,ok⟩
    obtain ⟨w,edge⟩ := G.hasSucc v
    exact ⟨w,edge,free_rule x,free_rule y,free_rule z⟩
  have deny : incompatible G c R := by
    intro p ok wc i ne
    rcases h.cover i ne with rfl | rfl | rfl
    · exact block h.turn.turn sep e esc f p (fun v hv => (ok v hv).2.2.2) wc
    · exact block h sep e esc f p (fun v hv => (ok v hv).2.1) wc
    · exact block h.turn sep e esc f p (fun v hv => (ok v hv).2.2.1) wc
  have strict : ∃ v w, G.E v w ∧ ¬ R v w := by
    obtain ⟨p,hp⟩ := Classical.axiomOfChoice G.hasSucc
    obtain ⟨q,_,t,ct,s,_,bs⟩ := route b h.bc ⟨p,hp⟩
    apply Classical.byContradiction
    intro full
    exact deny q (fun v _ => Classical.byContradiction fun cut =>
      full ⟨v,q.val v,q.property v,cut⟩) ⟨t,ct⟩ b h.bc ⟨s,bs⟩
  have deleted (v w) (edge : G.E v w) (cut : ¬ R v w) :
      ¬ rule G c a b v w ∨ ¬ rule G c b d v w ∨ ¬ rule G c d a v w := by
    by_cases x : rule G c a b v w
    · by_cases y : rule G c b d v w
      · exact Or.inr (Or.inr fun z => cut ⟨edge,x,y,z⟩)
      exact Or.inr (Or.inl y)
    exact Or.inl x
  apply lift_face bad minimal R total (fun _ _ l => l.1) strict deny
  · intro v w edge cut o
    rcases deleted v w edge cut with x | y | z
    · exact center_cut h edge x o
    · exact center_cut h.turn edge y o
    · exact center_cut h.turn.turn edge z o
  · intro v w edge cut other p ok
    rcases deleted v w edge cut with x | y | z
    · obtain ⟨o,hv⟩ := owner_of_cut e edge x other
      rw [o]
      exact pays p (fun u => (ok u).2.1) hv
    · obtain ⟨o,hv⟩ := owner_of_cut e edge y other
      rw [o]
      exact pays p (fun u => (ok u).2.2.1) hv
    · obtain ⟨o,hv⟩ := owner_of_cut e edge z other
      rw [o]
      exact pays p (fun u => (ok u).2.2.2) hv
