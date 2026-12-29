import OMAStatements.S_bb6_travelling_counter
import Mathlib

-- Credit: @bigdegenenergy
-- Why H2 is easier than the target: H1 compiles out all six Turing control states, binary tape
-- lists, trailing-zero tape padding equivalences, variable-length mod-3 right sweeps (3*(g/3) raw
-- steps in one div/mod jump), and variable-length left zeroing sweeps (er raw steps in one
-- replicate jump) into a loop-free arithmetic map f on Nat x List Nat x List Nat. H1 is proved in
-- R1.H1, leaving only pure integer-stack non-termination H2 from (0, [], []).
namespace OMA.R_bb6_travelling_counter_R1

open OMA.S_bb6_travelling_counter

def H1 : Prop :=
  let f : ℕ × List ℕ × List ℕ → Option (ℕ × List ℕ × List ℕ) :=
    fun (a, ls, r) =>
      let g := r[0]?.getD 0
      let h := r[1]?.getD 0
      let v := r[2]?.getD 0
      let suf := r.drop 3
      let m := g / 3
      let k := g % 3
      let l1 := if m = 0 then (a + 2) :: ls else 1 :: (List.replicate (m - 1) 2 ++ (a + 3) :: ls)
      let p0 := l1.headD 0
      let tail := l1.tail
      if 0 < h then
        let rr := (h - 1) :: v :: suf
        if k = 0 then some (0, (p0 - 1) :: tail, rr)
        else if k = 1 then some (p0 + 1, tail, rr)
        else some (0, (p0 + 1) :: tail, rr)
      else if k = 1 then
        if 0 < v then none else some (0, (p0 + 1) :: tail, suf)
      else if k = 0 ∧ 0 < m then
        let q0 := tail.headD 0
        let t2 := tail.tail
        some (t2.headD 0, t2.tail, List.replicate (q0 - 1) 0 ++ (v + 4) :: suf)
      else
        let er := if k = 0 then p0 - 2 else p0
        some (tail.headD 0, tail.tail, List.replicate er 0 ++ (v + 3) :: suf)
  let v := fun c : Cfg =>
    (c.q, c.h, fun i : ℕ => c.l[i]?.getD .s0, fun i : ℕ => c.r[i]?.getD .s0)
  let enc := fun xs : List ℕ =>
    xs.flatMap fun x => List.replicate x Symbol.s1 ++ [Symbol.s0]
  let e := fun (p : ℕ × List ℕ × List ℕ) =>
    let (a, ls, r) := p
    let rw := enc r
    v ⟨.C, enc ((a + 2) :: ls), rw.headD .s0, rw.tail⟩
  ∀ p q c, f p = some q → v c = e p →
    ∃ k > 0, ∃ d, (fun x : Option Cfg => x.bind step)^[k] (some c) = some d ∧ v d = e q

def H2 : Prop :=
  let f : ℕ × List ℕ × List ℕ → Option (ℕ × List ℕ × List ℕ) :=
    fun (a, ls, r) =>
      let g := r[0]?.getD 0
      let h := r[1]?.getD 0
      let v := r[2]?.getD 0
      let suf := r.drop 3
      let m := g / 3
      let k := g % 3
      let l1 := if m = 0 then (a + 2) :: ls else 1 :: (List.replicate (m - 1) 2 ++ (a + 3) :: ls)
      let p0 := l1.headD 0
      let tail := l1.tail
      if 0 < h then
        let rr := (h - 1) :: v :: suf
        if k = 0 then some (0, (p0 - 1) :: tail, rr)
        else if k = 1 then some (p0 + 1, tail, rr)
        else some (0, (p0 + 1) :: tail, rr)
      else if k = 1 then
        if 0 < v then none else some (0, (p0 + 1) :: tail, suf)
      else if k = 0 ∧ 0 < m then
        let q0 := tail.headD 0
        let t2 := tail.tail
        some (t2.headD 0, t2.tail, List.replicate (q0 - 1) 0 ++ (v + 4) :: suf)
      else
        let er := if k = 0 then p0 - 2 else p0
        some (tail.headD 0, tail.tail, List.replicate er 0 ++ (v + 3) :: suf)
  ∀ n : ℕ, (fun x => x.bind f)^[n] (some (0, [], [])) ≠ none

theorem run_add (N m : ℕ) :
    run (N + m) = (fun x : Option Cfg => x.bind step)^[m] (run N) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ← ih]; rfl

theorem iter_none (m : ℕ) :
    (fun x : Option Cfg => x.bind step)^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem liftRun {α β : Type}
    (f : α → Option α) (s₀ : α) (v : Cfg → β) (e : α → β)
    (h1 : ∀ p q c, f p = some q → v c = e p →
      ∃ k > 0, ∃ d, (fun x : Option Cfg => x.bind step)^[k] (some c) = some d ∧ v d = e q)
    (h2 : ∀ n : ℕ, (fun x => x.bind f)^[n] (some s₀) ≠ none)
    (start : ∃ c₀, run 2 = some c₀ ∧ v c₀ = e s₀) :
    ∀ n : ℕ, run n ≠ none := by
  obtain ⟨c₀, hc₀, hv₀⟩ := start
  have progress : ∀ t : ℕ, ∃ k ≥ t + 2, ∃ p c,
      (fun x => x.bind f)^[t] (some s₀) = some p ∧ run k = some c ∧ v c = e p := by
    intro t
    induction t with
    | zero => exact ⟨2, le_rfl, s₀, c₀, rfl, hc₀, hv₀⟩
    | succ t ih =>
      obtain ⟨k, hk, p, c, hp, hc, hv⟩ := ih
      have ok := h2 (t + 1)
      rw [Function.iterate_succ_apply', hp] at ok
      change f p ≠ none at ok
      cases hq : f p with
      | none => exact (ok hq).elim
      | some q =>
        obtain ⟨d, hd, c', hc', hv'⟩ := h1 p q c hq hv
        refine ⟨k + d, by omega, q, c', ?_, ?_, hv'⟩
        · rw [Function.iterate_succ_apply', hp]; exact hq
        · rw [run_add, hc, hc']
  intro n hn
  obtain ⟨k, hk, _, c, _, hrun, _⟩ := progress n
  obtain ⟨m, rfl⟩ : ∃ m, k = n + m := ⟨k - n, by omega⟩
  rw [run_add, hn, iter_none] at hrun
  cases hrun

theorem main : H1 → H2 → type_of% @OMA.S_bb6_travelling_counter.main := by
  intro h1 h2
  apply liftRun _ (0, [], []) _ _ h1 h2
  refine ⟨⟨.C, [.s1, .s1], .s0, []⟩, rfl, ?_⟩
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | j + 3 => simp

end OMA.R_bb6_travelling_counter_R1
