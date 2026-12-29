import OMAReductions.R_reversible_3_states_3_symbols_R2

-- @Falcury. For @TheBeems' reduction. The original model and Lean
-- statement are by @thatoneguy006. We use exactly its two-list input.
open OMA.S_reversible_3_states_3_symbols

namespace MovingTape

def move (r : Quint) (c : Input) : Input :=
  if r.d = -1 then (r.q, c.2.2.headI :: r.t :: c.2.1.tail, c.2.2.tail)
  else if r.d = 0 then (r.q, r.t :: c.2.1.tail, c.2.2)
  else (r.q, c.2.1.tail, r.t :: c.2.2)

-- Tables are fixed. The first matching rule suffices by determinism.
def tick : List Quint → Input → Bool × Input
  | [], c => (true,c)
  | r::rs, c =>
    if r.p = c.1 ∧ r.s = c.2.1.headI then (false, move r c)
    else tick rs c

def step (T : List Quint) (c : Input) := (tick T c).2
def stopped (T : List Quint) (c : Input) (n : ℕ) :=
  (tick T ((step T)^[n] c)).1

lemma move_prim (r : Quint) : Primrec (move r) := by
  have R : Primrec (fun c : Input => c.2.1) := Primrec.fst.comp .snd
  have L : Primrec (fun c : Input => c.2.2) := Primrec.snd.comp .snd
  have tailR := Primrec.list_tail.comp R
  have write := Primrec.list_cons.comp (Primrec.const r.t) tailR
  unfold move
  by_cases h : r.d = -1
  · simp only [h,if_true]
    exact (Primrec.const r.q).pair
      ((Primrec.list_cons.comp (Primrec.list_headI.comp L) write).pair
        (Primrec.list_tail.comp L))
  simp only [if_neg h]
  by_cases e : r.d = 0
  · simp only [e,if_true]
    exact (Primrec.const r.q).pair (write.pair L)
  simp only [if_neg e]
  exact (Primrec.const r.q).pair (tailR.pair (Primrec.list_cons.comp (.const r.t) L))

lemma tick_prim (T : List Quint) : Primrec (tick T) := by
  induction T with
  | nil => exact (Primrec.const true).pair .id
  | cons r rs ih =>
    have st : Primrec (fun c : Input => c.1) := .fst
    have sym : Primrec (fun c : Input => c.2.1.headI) := Primrec.list_headI.comp (Primrec.fst.comp .snd)
    have h := (Primrec.eq.comp (.const r.p) st).and (Primrec.eq.comp (.const r.s) sym)
    exact Primrec.ite h ((Primrec.const false).pair (move_prim r)) ih

lemma stopped_prim (T : List Quint) :
    Primrec fun p : Input × ℕ => stopped T p.1 p.2 := by
  have s : Primrec (step T) := Primrec.snd.comp (tick_prim T)
  exact Primrec.fst.comp ((tick_prim T).comp
    (Primrec.nat_iterate Primrec.snd Primrec.fst (s.comp₂ .right)))

-- The two lists are oriented outwards from the current head.
def Represents (c : Input) (a : ID) : Prop :=
  a.st = c.1 ∧
  (∀ n : ℕ, a.tape (a.pos + n) = c.2.1.getD n 0) ∧
  (∀ n : ℕ, a.tape (a.pos - n - 1) = c.2.2.getD n 0)

lemma initial (c : Input) : Represents c (start c) := by
  refine ⟨rfl,?_,?_⟩
  · intro n
    simp [start]
  · intro n
    simp only [start]
    rw [if_neg (by omega)]
    congr 1
    omega

lemma head (l : List ℕ) : l.getD 0 0 = l.headI := by cases l <;> rfl
lemma rest (l : List ℕ) (n : ℕ) : l.tail.getD n 0 = l.getD (n+1) 0 := by
  cases l with
  | nil => simp
  | cons a l => rfl

def write (a : ID) (r : Quint) : ID :=
  ⟨r.q, a.pos + r.d, fun i => if i = a.pos then r.t else a.tape i⟩

lemma consistent {c : Input} {a : ID} (h : Represents c a) (r : Quint)
    (hd : r.d = -1 ∨ r.d = 0 ∨ r.d = 1) :
    Represents (move r c) (write a r) := by
  obtain ⟨_,R,L⟩ := h
  rcases hd with hd|hd|hd
  · simp only [Represents,move,write,hd,if_true,true_and]
    constructor
    · rintro (_|(_|n))
      · rw [if_neg (by omega),show a.pos + -1 + (↑(0:ℕ):ℤ) = a.pos - 0 - 1 by omega]
        change a.tape (a.pos - 0 - 1) = c.2.2.headI
        simpa only [Nat.cast_zero,head] using L 0
      · rw [if_pos (by omega)]
        rfl
      · rw [if_neg (by omega),
          show a.pos + -1 + (↑(n+2):ℤ) = a.pos + (↑(n+1):ℤ) by omega,R]
        exact (rest c.2.1 n).symm
    · intro n
      rw [if_neg (by omega),
        show a.pos + -1 - n - 1 = a.pos - (↑(n+1):ℤ) - 1 by omega,L,rest]
  · simp only [Represents,move,write,hd,show (0:ℤ)≠-1 by decide,if_false,if_true,true_and]
    constructor
    · rintro (_|n)
      · rw [if_pos (by omega)]
        rfl
      · rw [if_neg (by omega),add_zero,R]
        exact (rest c.2.1 n).symm
    · intro n
      rw [if_neg (by omega),add_zero,L]
  · simp only [Represents,move,write,hd,show (1:ℤ)≠-1 by decide,
      show (1:ℤ)≠0 by decide,if_false,true_and]
    constructor
    · intro n
      rw [if_neg (by omega),show a.pos + 1 + n = a.pos + (↑(n+1):ℤ) by omega,R,rest]
    · rintro (_|n)
      · rw [if_pos (by omega)]
        rfl
      · rw [if_neg (by omega),
          show a.pos + 1 - (↑(n+1):ℤ) - 1 = a.pos - n - 1 by omega,L]
        rfl

lemma tick_hit {T : List Quint} (det : Deterministic T) (c : Input) (r : Quint)
    (hr : r ∈ T) (hp : r.p = c.1) (hs : r.s = c.2.1.headI) :
    tick T c = (false,move r c) := by
  induction T with
  | nil => simp at hr
  | cons q qs ih =>
    rw [tick]
    split
    · next eq =>
        rw [det q (by simp) r hr (eq.1.trans hp.symm) (eq.2.trans hs.symm)]
    · next no =>
        rcases List.mem_cons.mp hr with h|h
        · subst q; exact (no ⟨hp,hs⟩).elim
        · exact ih (fun x hx y hy => det x (by simp [hx]) y (by simp [hy])) h

lemma tick_miss {T : List Quint} (c : Input)
    (miss : ∀ r ∈ T, r.p = c.1 → r.s = c.2.1.headI → False) :
    (tick T c).1 = true := by
  induction T with
  | nil => rfl
  | cons r rs ih =>
    rw [tick,if_neg (fun h => miss r (by simp) h.1 h.2)]
    exact ih fun q hq => miss q (by simp [hq])

lemma read_head {c : Input} {a : ID} (h : Represents c a) :
    a.tape a.pos = c.2.1.headI := by
  simpa only [Nat.cast_zero,add_zero,head] using h.2.1 0

def Trace (T : List Quint) (a : ID) (n : ℕ) :=
  ∃ b : ℕ → ID, b 0 = a ∧ (∀ i < n, StepR T (b i) (b (i+1))) ∧
    ∀ x, ¬ StepR T (b n) x

lemma trace {T : List Quint} (det : Deterministic T) (sz : Size T 3 3)
    {a : ID} (ha : Halts T a) {c : Input} (h : Represents c a) :
    ∃ n, stopped T c n = true ∧ (∀ i < n, stopped T c i = false) ∧ Trace T a n := by
  induction ha generalizing c with
  | now a no =>
    refine ⟨0,?_,by simp,fun _ => a,rfl,by simp,no⟩
    apply tick_miss
    intro r hr ep es
    exact no (write a r) ⟨r, hr, ep.trans h.1.symm, es.trans (read_head h).symm,rfl⟩
  | later a b hab _ ih =>
    have e := hab
    obtain ⟨r,hr,hp,hs,rfl⟩ := e
    have hit := tick_hit det c r hr (hp.trans h.1) (hs.trans (read_head h))
    obtain ⟨n,done,early,b,hb,hb',last⟩ := ih (consistent h r (sz r hr).2.2.2.2)
    have recStep (i : ℕ) : stopped T c (i+1) = stopped T (move r c) i := by
      unfold stopped
      rw [Function.iterate_succ_apply,show step T c = move r c from congrArg Prod.snd hit]
    refine ⟨n+1,(recStep _).trans done,?_,fun i => Nat.casesOn i a b,rfl,?_,last⟩
    · rintro (_|i) hi
      · exact congrArg Prod.fst hit
      · exact (recStep i).trans (early i (by omega))
    · rintro (_|i) hi
      · change StepR T a (b 0)
        rwa [hb]
      · exact hb' i (by omega)

end MovingTape

open MovingTape

-- On other inputs let the search succeed immediately. On a valid halting
-- input the first success is exactly the number of genuine transitions.
theorem OMA.solution : OMA.R_reversible_3_states_3_symbols_R2.H1 := by
  intro T det _ sz dec
  obtain ⟨f,hf,hdec⟩ := ComputablePred.computable_iff.mp dec
  let P (c : Input) (n : ℕ) := (cond (f c) (stopped T c n) true) = true
  have hc : ComputablePred (fun p : Input × ℕ => P p.1 p.2) := by
    exact ComputablePred.computable_iff.mpr ⟨_,
      (hf.comp Computable.fst).cond (stopped_prim T).to_comp (Computable.const true),rfl⟩
  have yes (c : Input) : valid 3 3 c ∧ Halts T (start c) ↔ f c = true :=
    Iff.of_eq (congrFun hdec c)
  have ex (c : Input) : ∃ n, P c n := by
    by_cases h : f c = true
    · obtain ⟨n,hn,_⟩ := MovingTape.trace det sz ((yes c).mpr h).2 (initial c)
      exact ⟨n,by simpa only [P,h,cond_true] using hn⟩
    · exact ⟨0,by simp [P,Bool.eq_false_iff.mpr h]⟩
  refine ⟨fun c => Nat.find (ex c), Computable.find hc ex, ?_⟩
  intro c hv hh
  have h := (yes c).mp ⟨hv,hh⟩
  obtain ⟨n,hn,before,path⟩ := MovingTape.trace det sz hh (initial c)
  have he : Nat.find (ex c) = n := by
    apply le_antisymm
    · exact Nat.find_min' (ex c) (by simpa only [P,h,cond_true] using hn)
    · by_contra! hlt
      have spec : stopped T c (Nat.find (ex c)) = true := by
        simpa only [P,h,cond_true] using Nat.find_spec (ex c)
      rw [before _ hlt] at spec
      contradiction
  change Trace T (start c) (Nat.find (ex c))
  rwa [he]
