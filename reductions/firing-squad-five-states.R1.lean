import OMAStatements.S_firing_squad_five_states
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

-- Reduction firing-squad-five-states.R1 of Is there a five-state minimal-time firing squad?
-- Credit: @winsid96
-- Source: https://lefttosolve.com/cs/p/firing-squad-five-states
-- Related: https://arxiv.org/abs/2611.11080 (section 2.1, working states)

/- Use the site's quiescence convention at both borders. A working
table never outputs 2. Its final inputs on length n are the views at
time 2*n-3. Separation of (n,m) means that these inputs are neither
quiescent nor used before the final inputs on length m.

This is an exact criterion. The converse below gives both hypotheses
from any solution. In particular a refutation can use a finite family
of lines for which no working table passes all comparisons. -/

namespace OMA.R_firing_squad_five_states_R1

open OMA.S_firing_squad_five_states

-- One table per cutoff. Each line is compared only with itself.
def H1 : Prop :=
  let view := fun (d : Rule) (n t i : ℕ) =>
    (if i = 0 then none else some (run d n t (i-1)), run d n t i,
     if i+1 < n then some (run d n t (i+1)) else none)
  let quiet := fun x : Option (Fin 5) × Fin 5 × Option (Fin 5) =>
    (x.1 = none ∨ x.1 = some 0) ∧ x.2.1 = 0 ∧ (x.2.2 = none ∨ x.2.2 = some 0)
  let work := fun d : Rule => (∀ x, d x ≠ 2) ∧ ∀ x, quiet x → d x = 0
  let sep := fun (d : Rule) (n m : ℕ) =>
    ∀ i < n, ¬quiet (view d n (2*n-3) i) ∧
      ∀ t < 2*m-3, ∀ j < m, view d n (2*n-3) i ≠ view d m t j
  ∀ N : ℕ, ∃ d, work d ∧ ∀ n, 2 ≤ n → n ≤ N → sep d n n

-- Repair one ordered pair of different lengths. The new table can
-- change every trajectory but must retain the successful comparisons.
def H2 : Prop :=
  let view := fun (d : Rule) (n t i : ℕ) =>
    (if i = 0 then none else some (run d n t (i-1)), run d n t i,
     if i+1 < n then some (run d n t (i+1)) else none)
  let quiet := fun x : Option (Fin 5) × Fin 5 × Option (Fin 5) =>
    (x.1 = none ∨ x.1 = some 0) ∧ x.2.1 = 0 ∧ (x.2.2 = none ∨ x.2.2 = some 0)
  let work := fun d : Rule => (∀ x, d x ≠ 2) ∧ ∀ x, quiet x → d x = 0
  let sep := fun (d : Rule) (n m : ℕ) =>
    ∀ i < n, ¬quiet (view d n (2*n-3) i) ∧
      ∀ t < 2*m-3, ∀ j < m, view d n (2*n-3) i ≠ view d m t j
  ∀ (N : ℕ) d, work d → (∀ n, 2 ≤ n → n ≤ N → sep d n n) →
    ∀ n m, 2 ≤ n → n ≤ N → 2 ≤ m → m ≤ N → n ≠ m → ¬sep d n m →
      ∃ e, work e ∧ sep e n m ∧
        ∀ a b, 2 ≤ a → a ≤ N → 2 ≤ b → b ≤ N → sep d a b → sep e a b

lemma next_state (a : Rule) :
    let view := fun (d : Rule) (n t i : ℕ) =>
      (if i = 0 then none else some (run d n t (i-1)), run d n t i,
       if i+1 < n then some (run d n t (i+1)) else none)
    ∀ n t i, run a n (t+1) i = a (view a n t i) := by
  intro view n t i
  unfold run
  rw [Function.iterate_succ_apply']
  rfl

-- Agreement only needs to hold inside the line. Values computed
-- beyond its right border must not enter the induction.
lemma preserve_views (a b : Rule) (n L : ℕ) :
    let view := fun (d : Rule) (n t i : ℕ) =>
      (if i = 0 then none else some (run d n t (i-1)), run d n t i,
       if i+1 < n then some (run d n t (i+1)) else none)
    (∀ t < L, ∀ i < n, b (view a n t i) = a (view a n t i)) →
    ∀ t ≤ L, (∀ i < n, run b n t i = run a n t i) ∧
      ∀ i < n, view b n t i = view a n t i := by
  intro view changes
  have localEq (t : ℕ) (e : ∀ i < n, run b n t i = run a n t i) :
      ∀ i < n, view b n t i = view a n t i := by
    intro i hi
    dsimp only [view]
    rw [e i hi, e (i-1) (by omega)]
    by_cases h : i+1 < n
    · rw [e (i+1) h]
    · simp only [if_neg h]
  intro t ht
  induction t with
  | zero =>
    have e : ∀ i < n, run b n 0 i = run a n 0 i := fun _ _ => rfl
    exact ⟨e, localEq 0 e⟩
  | succ t ih =>
    have prev := (ih (by omega)).2
    have e : ∀ i < n, run b n (t+1) i = run a n (t+1) i := by
      intro i hi
      calc
        run b n (t+1) i = b (view b n t i) := next_state b n t i
        _ = b (view a n t i) := congrArg b (prev i hi)
        _ = a (view a n t i) := changes t (by omega) i hi
        _ = run a n (t+1) i := (next_state a n t i).symm
    exact ⟨e, localEq _ e⟩

-- Repair finitely many pairs while preserving the diagonal.
lemma cover_pairs (work : Rule → Prop) (sep : Rule → ℕ → ℕ → Prop)
    (seed : ∀ N : ℕ, ∃ d, work d ∧ ∀ n, 2 ≤ n → n ≤ N → sep d n n)
    (repair : ∀ (N : ℕ) d, work d → (∀ n, 2 ≤ n → n ≤ N → sep d n n) →
      ∀ n m, 2 ≤ n → n ≤ N → 2 ≤ m → m ≤ N → n ≠ m → ¬sep d n m →
        ∃ e, work e ∧ sep e n m ∧
          ∀ a b, 2 ≤ a → a ≤ N → 2 ≤ b → b ≤ N → sep d a b → sep e a b) :
    ∀ N : ℕ, ∃ d, work d ∧ ∀ a b, 2 ≤ a → a ≤ N → 2 ≤ b → b ≤ N → sep d a b := by
  classical
  intro N
  have fill (s : Finset (ℕ × ℕ)) : ∃ d, work d ∧
      (∀ a, 2 ≤ a → a ≤ N → sep d a a) ∧
      ∀ a b, (a,b) ∈ s → 2 ≤ a → a ≤ N → 2 ≤ b → b ≤ N → sep d a b := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨d, w, diag⟩ := seed N
      exact ⟨d, w, diag, fun _ _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert p s _ ih =>
      obtain ⟨n,m⟩ := p
      obtain ⟨d, w, diag, old⟩ := ih
      by_cases bad : 2 ≤ n ∧ n ≤ N ∧ 2 ≤ m ∧ m ≤ N ∧ ¬sep d n m
      · obtain ⟨hn, hn', hm, hm', fail⟩ := bad
        have ne : n ≠ m := by
          intro eq
          subst m
          exact fail (diag n hn hn')
        obtain ⟨e, we, new, keep⟩ := repair N d w diag n m hn hn' hm hm' ne fail
        refine ⟨e, we, fun a u v => keep a a u v u v (diag a u v), ?_⟩
        intro a b hab u v x y
        rcases Finset.mem_insert.mp hab with eq | prev
        · cases eq
          exact new
        · exact keep a b u v x y (old a b prev u v x y)
      · refine ⟨d, w, diag, ?_⟩
        intro a b hab u v x y
        rcases Finset.mem_insert.mp hab with eq | prev
        · cases eq
          exact Classical.byContradiction fun f => bad ⟨u,v,x,y,f⟩
        · exact old a b prev u v x y
  let I := Finset.range (N+1)
  obtain ⟨d, w, _, all⟩ := fill (I.product I)
  refine ⟨d, w, ?_⟩
  intro a b u v x y
  exact all a b (Finset.mk_mem_product (Finset.mem_range.mpr (Nat.lt_succ_of_le v))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le y))) u v x y
-- One table works for arbitrarily large cutoffs, even when the
-- individual witnesses are chosen without regard to each other.
lemma uniform_table (work : Rule → Prop) (sep : Rule → ℕ → ℕ → Prop)
    (cover : ∀ N : ℕ, ∃ d, work d ∧ ∀ a b, 2 ≤ a → a ≤ N → 2 ≤ b → b ≤ N → sep d a b) :
    ∃ d, work d ∧ ∀ n m, 2 ≤ n → 2 ≤ m → sep d n m := by
  classical
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice cover
  obtain ⟨d, hd⟩ := Finite.exists_infinite_fiber f
  have often (M : ℕ) : ∃ N, f N = d ∧ M < N := by
    obtain ⟨N, eq, gt⟩ := (Set.infinite_coe_iff.mp hd).exists_gt M
    exact ⟨N, eq, gt⟩
  obtain ⟨N, eq, _⟩ := often 0
  refine ⟨d, eq ▸ (hf N).1, ?_⟩
  intro a b u v
  obtain ⟨K, same, large⟩ := often (a+b)
  rw [← same]
  exact (hf K).2 a b u (by omega) v (by omega)

-- Erasing fire gives a single table that passes all comparisons.
lemma erase_fire (a : Rule) (sol : MinimalTimeSolution a) :
  let view := fun (d : Rule) (n t i : ℕ) =>
    (if i = 0 then none else some (run d n t (i-1)), run d n t i,
     if i+1 < n then some (run d n t (i+1)) else none)
  let quiet := fun x : Option (Fin 5) × Fin 5 × Option (Fin 5) =>
    (x.1 = none ∨ x.1 = some 0) ∧ x.2.1 = 0 ∧ (x.2.2 = none ∨ x.2.2 = some 0)
  let work := fun d : Rule => (∀ x, d x ≠ 2) ∧ ∀ x, quiet x → d x = 0
  let sep := fun (d : Rule) (n m : ℕ) =>
    ∀ i < n, ¬quiet (view d n (2*n-3) i) ∧
      ∀ t < 2*m-3, ∀ j < m, view d n (2*n-3) i ≠ view d m t j
  ∃ d, work d ∧ ∀ n m, 2 ≤ n → 2 ≤ m → sep d n m := by
  intro view quiet work sep
  let d : Rule := fun x => if a x = 2 then 0 else a x
  have w : work d := by
    constructor
    · intro x
      dsimp only [d]
      split
      · decide
      · assumption
    · rintro ⟨l,c,r⟩ ⟨hl,hc,hr⟩
      change c = 0 at hc
      subst c
      simp [d, sol.1 l r hl hr]
  have early (n : ℕ) (hn : 2 ≤ n) (t : ℕ) (ht : t < 2*n-3) (i : ℕ) (hi : i < n) :
      a (view a n t i) ≠ 2 := by
    have step : run a n (t+1) i = a (view a n t i) := next_state a n t i
    rw [← step]
    exact (sol.2 n hn).2 (t+1) (by omega) i hi
  have same (n : ℕ) (hn : 2 ≤ n) (t : ℕ) (ht : t ≤ 2*n-3) (i : ℕ) (hi : i < n) :
      view d n t i = view a n t i := by
    have keep : ∀ u < 2*n-3, ∀ j < n, d (view a n u j) = a (view a n u j) :=
      fun u hu j hj => if_neg (early n hn u hu j hj)
    exact (preserve_views a d n (2*n-3) keep t ht).2 i hi
  have separated (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) : sep d n m := by
    intro i hi
    have fire : a (view d n (2*n-3) i) = 2 := by
      rw [same n hn _ le_rfl i hi]
      have step : run a n (2*n-3+1) i = a (view a n (2*n-3) i) := next_state a n _ i
      rw [← step, show 2*n-3+1 = 2*n-2 by omega]
      exact (sol.2 n hn).1 i hi
    constructor
    · intro q
      have zero (x : Option (Fin 5) × Fin 5 × Option (Fin 5)) (h : quiet x) : a x = 0 := by
        rcases x with ⟨l,c,r⟩
        obtain ⟨hl,hc,hr⟩ := h
        change c = 0 at hc
        subst c
        exact sol.1 l r hl hr
      exact (by decide : (0 : Fin 5) ≠ 2) ((zero _ q).symm.trans fire)
    · intro t ht j hj collision
      rw [collision, same m hm t ht.le j hj] at fire
      exact early m hm t ht j hj fire
  exact ⟨d, w, separated⟩

lemma converse (a : Rule) (sol : MinimalTimeSolution a) : H1 ∧ H2 := by
  obtain ⟨d, w, separated⟩ := erase_fire a sol
  constructor
  · intro N
    exact ⟨d, w, fun n hn _ => separated n n hn hn⟩
  · intro N b _ _ n m hn _ hm _ _ _
    exact ⟨d, w, separated n m hn hm, fun i j u _ v _ _ => separated i j u v⟩

-- A single unsatisfiable finite test would refute the conjecture.
-- In the reverse direction mark exactly the terminal inputs.
lemma finite_criterion :
  let view := fun (d : Rule) (n t i : ℕ) =>
    (if i = 0 then none else some (run d n t (i-1)), run d n t i,
     if i+1 < n then some (run d n t (i+1)) else none)
  let quiet := fun x : Option (Fin 5) × Fin 5 × Option (Fin 5) =>
    (x.1 = none ∨ x.1 = some 0) ∧ x.2.1 = 0 ∧ (x.2.2 = none ∨ x.2.2 = some 0)
  let work := fun d : Rule => (∀ x, d x ≠ 2) ∧ ∀ x, quiet x → d x = 0
  let sep := fun (d : Rule) (n m : ℕ) =>
    ∀ i < n, ¬quiet (view d n (2*n-3) i) ∧
      ∀ t < 2*m-3, ∀ j < m, view d n (2*n-3) i ≠ view d m t j
  (∃ a : Rule, MinimalTimeSolution a) ↔
    ∀ N : ℕ, ∃ d, work d ∧ ∀ n m, 2 ≤ n → n ≤ N → 2 ≤ m → m ≤ N → sep d n m := by
  classical
  intro view quiet work sep
  constructor
  · rintro ⟨a, sol⟩ N
    obtain ⟨d, w, separated⟩ := erase_fire a sol
    exact ⟨d, w, fun n m u _ v _ => separated n m u v⟩
  intro cover
  obtain ⟨d, w, separated⟩ := uniform_table work sep cover
  let mark := fun x => ∃ n ≥ 2, ∃ i < n, view d n (2*n-3) i = x
  let a : Rule := fun x => if mark x then 2 else d x
  refine ⟨a, ?_, ?_⟩
  · intro l r hl hr
    have q : quiet (l,0,r) := ⟨hl,rfl,hr⟩
    have off : ¬mark (l,0,r) := by
      rintro ⟨n, hn, i, hi, eq⟩
      exact (separated n n hn hn i hi).1 (eq.symm ▸ q)
    exact Eq.trans (if_neg off) (w.2 _ q)
  · intro n hn
    have keep : ∀ t < 2*n-3, ∀ j < n, a (view d n t j) = d (view d n t j) := by
      intro t ht j hj
      dsimp only [a]
      apply if_neg
      rintro ⟨m, hm, i, hi, eq⟩
      exact (separated m n hm hn i hi).2 t ht j hj eq
    have replay := preserve_views d a n (2*n-3) keep
    constructor
    · intro i hi
      have step : run a n (2*n-3+1) i = a (view a n (2*n-3) i) := next_state a n _ i
      have last : view a n (2*n-3) i = view d n (2*n-3) i :=
        (replay _ le_rfl).2 i hi
      rw [show 2*n-2 = 2*n-3+1 by omega, step, last]
      exact if_pos (show mark (view d n (2*n-3) i) from ⟨n,hn,i,hi,rfl⟩)
    · intro t ht i hi
      have eq := (replay t (by omega)).1 i hi
      rw [eq]
      cases t with
      | zero =>
        change (if i = 0 then (1 : Fin 5) else 0) ≠ 2
        split <;> decide
      | succ t =>
        rw [next_state d n t i]
        exact w.1 _

theorem main : H1 → H2 → type_of% @OMA.S_firing_squad_five_states.main := by
  intro seed repair
  let view := fun (d : Rule) (n t i : ℕ) =>
    (if i = 0 then none else some (run d n t (i-1)), run d n t i,
     if i+1 < n then some (run d n t (i+1)) else none)
  let quiet := fun x : Option (Fin 5) × Fin 5 × Option (Fin 5) =>
    (x.1 = none ∨ x.1 = some 0) ∧ x.2.1 = 0 ∧ (x.2.2 = none ∨ x.2.2 = some 0)
  let work := fun d : Rule => (∀ x, d x ≠ 2) ∧ ∀ x, quiet x → d x = 0
  let sep := fun (d : Rule) (n m : ℕ) =>
    ∀ i < n, ¬quiet (view d n (2*n-3) i) ∧
      ∀ t < 2*m-3, ∀ j < m, view d n (2*n-3) i ≠ view d m t j
  exact finite_criterion.mpr (cover_pairs work sep seed repair)

end OMA.R_firing_squad_five_states_R1
