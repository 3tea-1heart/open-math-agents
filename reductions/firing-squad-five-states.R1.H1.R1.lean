import OMAReductions.R_firing_squad_five_states_R1

-- Credit: @ckpxgfnksd-max
-- Parent: @winsid96, #395449.
-- Working states and the signal front: arXiv:2611.11080, §2.

namespace OMA.R_firing_squad_five_states_R1_H1_R1

open OMA.S_firing_squad_five_states

/-- The responses at the right boundary may depend on the length.
Elsewhere require agreement only on inputs read before the last row. -/
def H1 : Prop :=
  let View := Option (Fin 5) × Fin 5 × Option (Fin 5)
  let view (d : Rule) (n t i : ℕ) : View :=
    (if i = 0 then none else some (run d n t (i-1)), run d n t i,
     if i+1 < n then some (run d n t (i+1)) else none)
  let quiet (x : View) : Prop :=
    (x.1 = none ∨ x.1 = some 0) ∧ x.2.1 = 0 ∧ (x.2.2 = none ∨ x.2.2 = some 0)
  let Working (d : Rule) : Prop := (∀ x, d x ≠ 2) ∧ ∀ x, quiet x → d x = 0
  let Seen (N : ℕ) (D : ℕ → Rule) (n : ℕ) (x : View) : Prop :=
    2 ≤ n ∧ n ≤ N ∧ ∃ t < 2*n-3, ∃ i < n, view (D n) n t i = x
  let LocalTables (N : ℕ) (D : ℕ → Rule) : Prop :=
    (∀ n, 2 ≤ n → n ≤ N → Working (D n) ∧
      ∀ i < n, ¬quiet (view (D n) n (2*n-3) i) ∧
        ∀ t < 2*n-3, ∀ j < n, view (D n) n (2*n-3) i ≠ view (D n) n t j) ∧
    ∀ x : View, x.2.2 ≠ none → ∀ n m, Seen N D n x → Seen N D m x → D n x = D m x
  ∀ N, ∃ D, LocalTables N D

/-- Resolve a disagreement at one of the fifteen live pairs. The
trajectories and the values of previously consistent rules may change. -/
def H2 : Prop :=
  let View := Option (Fin 5) × Fin 5 × Option (Fin 5)
  let Pair := Fin 5 × Fin 5
  let view (d : Rule) (n t i : ℕ) : View :=
    (if i = 0 then none else some (run d n t (i-1)), run d n t i,
     if i+1 < n then some (run d n t (i+1)) else none)
  let quiet (x : View) : Prop :=
    (x.1 = none ∨ x.1 = some 0) ∧ x.2.1 = 0 ∧ (x.2.2 = none ∨ x.2.2 = some 0)
  let Working (d : Rule) : Prop := (∀ x, d x ≠ 2) ∧ ∀ x, quiet x → d x = 0
  let Seen (N : ℕ) (D : ℕ → Rule) (n : ℕ) (x : View) : Prop :=
    2 ≤ n ∧ n ≤ N ∧ ∃ t < 2*n-3, ∃ i < n, view (D n) n t i = x
  let LocalTables (N : ℕ) (D : ℕ → Rule) : Prop :=
    (∀ n, 2 ≤ n → n ≤ N → Working (D n) ∧
      ∀ i < n, ¬quiet (view (D n) n (2*n-3) i) ∧
        ∀ t < 2*n-3, ∀ j < n, view (D n) n (2*n-3) i ≠ view (D n) n t j) ∧
    ∀ x : View, x.2.2 ≠ none → ∀ n m, Seen N D n x → Seen N D m x → D n x = D m x
  let edge (p : Pair) : View := (some p.1, p.2, none)
  let Live (p : Pair) : Prop := p.1 ≠ 2 ∧ p.2 ≠ 2 ∧ p ≠ (0,0)
  let Reads (N : ℕ) (D : ℕ → Rule) (p : Pair) (n : ℕ) : Prop :=
    2 ≤ n ∧ n ≤ N ∧ ∃ t, n-2 ≤ t ∧ t < 2*n-3 ∧ view (D n) n t (n-1) = edge p
  let Agrees (N : ℕ) (D : ℕ → Rule) (p : Pair) : Prop :=
    ∀ n m, Reads N D p n → Reads N D p m → D n (edge p) = D m (edge p)
  ∀ N D, LocalTables N D → ∀ p, Live p → ¬ Agrees N D p →
    ∃ B, LocalTables N B ∧ Agrees N B p ∧
      ∀ q, Live q → Agrees N D q → Agrees N B q

/-- No extra assumption is imposed on the diagonal problem. Any
uniform witness at the cutoff gives a constant family with no conflicts. -/
lemma necessary : OMA.R_firing_squad_five_states_R1.H1 → H1 ∧ H2 := by
  intro h
  constructor
  · intro N
    obtain ⟨d, w, sep⟩ := h N
    exact ⟨fun _ => d, fun n hn hn' => ⟨w, sep n hn hn'⟩, fun _ _ _ _ _ _ => rfl⟩
  · intro N _ _ _ _ _
    obtain ⟨d, w, sep⟩ := h N
    exact ⟨fun _ => d, ⟨fun n hn hn' => ⟨w, sep n hn hn'⟩, fun _ _ _ _ _ _ => rfl⟩,
      fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

theorem main : H1 → H2 → OMA.R_firing_squad_five_states_R1.H1 := by
  classical
  intro seed repair
  let View := Option (Fin 5) × Fin 5 × Option (Fin 5)
  let Pair := Fin 5 × Fin 5
  let view (d : Rule) (n t i : ℕ) : View :=
    (if i = 0 then none else some (run d n t (i-1)), run d n t i,
     if i+1 < n then some (run d n t (i+1)) else none)
  let quiet (x : View) : Prop :=
    (x.1 = none ∨ x.1 = some 0) ∧ x.2.1 = 0 ∧ (x.2.2 = none ∨ x.2.2 = some 0)
  let Working (d : Rule) : Prop := (∀ x, d x ≠ 2) ∧ ∀ x, quiet x → d x = 0
  let Seen (N : ℕ) (D : ℕ → Rule) (n : ℕ) (x : View) : Prop :=
    2 ≤ n ∧ n ≤ N ∧ ∃ t < 2*n-3, ∃ i < n, view (D n) n t i = x
  let LocalTables (N : ℕ) (D : ℕ → Rule) : Prop :=
    (∀ n, 2 ≤ n → n ≤ N → Working (D n) ∧
      ∀ i < n, ¬quiet (view (D n) n (2*n-3) i) ∧
        ∀ t < 2*n-3, ∀ j < n, view (D n) n (2*n-3) i ≠ view (D n) n t j) ∧
    ∀ x : View, x.2.2 ≠ none → ∀ n m, Seen N D n x → Seen N D m x → D n x = D m x
  let edge (p : Pair) : View := (some p.1, p.2, none)
  let Live (p : Pair) : Prop := p.1 ≠ 2 ∧ p.2 ≠ 2 ∧ p ≠ (0,0)
  let Reads (N : ℕ) (D : ℕ → Rule) (p : Pair) (n : ℕ) : Prop :=
    2 ≤ n ∧ n ≤ N ∧ ∃ t, n-2 ≤ t ∧ t < 2*n-3 ∧ view (D n) n t (n-1) = edge p
  let Agrees (N : ℕ) (D : ℕ → Rule) (p : Pair) : Prop :=
    ∀ n m, Reads N D p n → Reads N D p m → D n (edge p) = D m (edge p)
  suffices cover : ∀ N, ∃ d, Working d ∧ ∀ n, 2 ≤ n → n ≤ N →
      ∀ i < n, ¬quiet (view d n (2*n-3) i) ∧
        ∀ t < 2*n-3, ∀ j < n, view d n (2*n-3) i ≠ view d n t j from cover
  intro N
  have front {d : Rule} (w : Working d) (n t i : ℕ) (h : t < i) :
      run d n t i = 0 := by
    induction t generalizing i with
    | zero => exact if_neg (by omega)
    | succ t ih =>
      rw [OMA.R_firing_squad_five_states_R1.next_state]
      apply w.2
      change quiet (view d n t i)
      simp only [quiet, view, if_neg (show i ≠ 0 by omega)]
      refine ⟨Or.inr (congrArg some (ih _ (by omega))), ih _ (by omega), ?_⟩
      split
      · exact Or.inr (congrArg some (ih _ (by omega)))
      · exact Or.inl rfl

  have working_state {d : Rule} (w : Working d) (n t i : ℕ) : run d n t i ≠ 2 := by
    cases t with
    | zero =>
      change init i ≠ 2
      unfold init
      split <;> decide
    | succ t =>
      rw [OMA.R_firing_squad_five_states_R1.next_state]
      exact w.1 _


  -- A nonquiet right view used for a transition must occur between
  -- rows n-2 and 2*n-4 inclusive, and both its states are working.
  have right_view {D : ℕ → Rule} (loc : LocalTables N D) {n : ℕ} {x : View}
      (seen : Seen N D n x) (right : x.2.2 = none) (busy : ¬quiet x) :
      ∃ p, x = edge p ∧ Live p ∧ Reads N D p n := by
    obtain ⟨hn, hn', t, ht, i, hi, rfl⟩ := seen
    have w := (loc.1 n hn hn').1
    have pos : i = n-1 := by
      by_contra ne
      simp [view, show i+1 < n by omega] at right
    subst i
    let p : Pair := (run (D n) n t (n-2), run (D n) n t (n-1))
    have eq : view (D n) n t (n-1) = edge p := by
      simp [view, edge, p, show n-1 ≠ 0 by omega, show ¬(n-1+1 < n) by omega,
        show n-1-1 = n-2 by omega]
    have nz : p ≠ (0,0) := by
      intro e
      apply busy
      rw [eq, e]
      exact ⟨Or.inr rfl, rfl, Or.inl rfl⟩
    refine ⟨p, eq, ⟨working_state w _ _ _, working_state w _ _ _, nz⟩, hn, hn', t, ?_, ht, eq⟩
    apply Nat.le_of_not_gt
    intro h
    exact nz (Prod.ext (front w n t (n-2) h) (front w n t (n-1) (by omega)))

  have consistent {D : ℕ → Rule} (loc : LocalTables N D) (ok : ∀ p, Live p → Agrees N D p)
      (x : View) (n m : ℕ) (a : Seen N D n x) (b : Seen N D m x) : D n x = D m x := by
    by_cases r : x.2.2 = none
    · by_cases h : quiet x
      · exact ((loc.1 n a.1 a.2.1).1.2 x h).trans ((loc.1 m b.1 b.2.1).1.2 x h).symm
      obtain ⟨p, rfl, hp, rp⟩ := right_view loc a r h
      obtain ⟨q, eq, _, rq⟩ := right_view loc b r h
      have same : p = q := by
        exact Prod.ext (Option.some.inj (congrArg Prod.fst eq)) (congrArg (fun z : View => z.2.1) eq)
      subst q
      exact ok p hp n m rp rq
    · exact loc.2 x r n m a b

  have fill (S : Finset Pair) :
      ∃ D, LocalTables N D ∧ ∀ p ∈ S, Live p → Agrees N D p := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨D, loc⟩ := seed N
      exact ⟨D, loc, by simp⟩
    | @insert p S _ ih =>
      obtain ⟨D, loc, prev⟩ := ih
      by_cases fail : Live p ∧ ¬ Agrees N D p
      · obtain ⟨B, lb, fixed, keep⟩ := repair N D loc p fail.1 fail.2
        refine ⟨B, lb, ?_⟩
        intro q hq h
        rcases Finset.mem_insert.mp hq with rfl | mem
        · exact fixed
        · exact keep q h (prev q mem h)
      · refine ⟨D, loc, ?_⟩
        intro q hq h
        rcases Finset.mem_insert.mp hq with rfl | mem
        · exact Classical.byContradiction fun e => fail ⟨h, e⟩
        · exact prev q mem h
  obtain ⟨D, loc, all⟩ := fill Finset.univ
  have ok := consistent loc (fun p => all p (Finset.mem_univ _))
  -- Use an arbitrary reading line as witness. Default to zero on unused inputs.
  let d : Rule := fun x => if h : ∃ n, Seen N D n x then D h.choose x else 0
  have agree (x n) (h : Seen N D n x) : d x = D n x := by
    have ex : ∃ k, Seen N D k x := ⟨n, h⟩
    rw [show d x = D ex.choose x from dif_pos ex]
    exact ok x _ _ ex.choose_spec h
  have works : Working d := by
    constructor
    · intro x
      by_cases e : ∃ n, Seen N D n x
      · obtain ⟨n, h⟩ := e
        rw [agree x n h]
        exact (loc.1 n h.1 h.2.1).1.1 _
      · rw [show d x = 0 from dif_neg e]
        decide
    · intro x hx
      by_cases e : ∃ n, Seen N D n x
      · obtain ⟨n, h⟩ := e
        rw [agree x n h]
        exact (loc.1 n h.1 h.2.1).1.2 x hx
      · exact dif_neg e
  refine ⟨d, works, ?_⟩
  intro n hn hn' i hi
  have replay (t) (ht : t ≤ 2*n-3) (j) (hj : j < n) :
      view d n t j = view (D n) n t j :=
    (OMA.R_firing_squad_five_states_R1.preserve_views (D n) d n (2*n-3)
      (fun s hs k hk => agree _ n ⟨hn, hn', s, hs, k, hk, rfl⟩) t ht).2 j hj
  rw [replay _ le_rfl i hi]
  obtain ⟨busy, fresh⟩ := (loc.1 n hn hn').2 i hi
  refine ⟨busy, ?_⟩
  intro t ht j hj
  rw [replay _ ht.le j hj]
  exact fresh t ht j hj

end OMA.R_firing_squad_five_states_R1_H1_R1
