import OMAStatements.S_bb25_two_overflows
import Mathlib.Tactic

-- Statement credit @thatoneguy006. See mxdys and Valtteri Aurela's
-- busycoqtesting column analysis for the competing overflows.
namespace OMA.R_bb25_two_overflows_R1
open OMA.S_bb25_two_overflows State Symbol

theorem link {a b c : Cfg} {m n : ℕ}
    (f : (fun o : Option Cfg => o.bind step)^[m] (some a) = some b)
    (g : (fun o : Option Cfg => o.bind step)^[n] (some b) = some c) :
    (fun o : Option Cfg => o.bind step)^[m+n] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, f, g]


-- True stands for 1 and false for 4. A B excursion works on pairs.
-- go returns both the rewritten word and the number of cells inspected.
-- Charging one for a read of the final 3 distinguishes failure.
set_option maxHeartbeats 2000000 in
theorem trip :
    let go := fun w : List Bool =>
      List.rec (motive := fun _ => Option Bool → List Bool × ℕ)
        (fun p => match p with
          | none => ([],1)
          | some a => ([a,!a,false],0))
        (fun x xs recFn p => match p with
          | none =>
            let z := recFn (some x)
            (z.1,z.2+1)
          | some a =>
            if a && !x then (true :: true :: xs,1) else
            let z := recFn none
            (a :: (if a then false else x) :: z.1,z.2+1)) w none
    let tape := fun w : List Bool => w.map (fun x => if x then s1 else s4) ++ [s3]
    let enter := fun (l : List Symbol) (w : List Bool) =>
      Cfg.mk B l ((tape w).headD s0) (tape w).tail
    let leave := fun (l : List Symbol) (w : List Bool) =>
      Cfg.mk A l.tail (l.headD s0) (tape w)
    ∀ (w : List Bool) (l : List Symbol), (go w).2 ≤ w.length →
      ∃ n : ℕ, (fun o : Option Cfg => o.bind step)^[n]
        (some (enter l w)) = some (leave l (go w).1) := by
  intro go tape enter leave w
  have pair (a b : Bool) (u : List Bool) :
      go (a :: b :: u) =
        if a && !b then (true :: true :: u,2) else
        (a :: (if a then false else b) :: (go u).1,(go u).2+2) := by
    cases a <;> cases b <;> rfl
  induction w using List.twoStepInduction with
  | nil =>
    intro l h
    exact absurd (show 1 ≤ 0 from h) (by decide)
  | singleton a =>
    intro l _
    cases a
    · exact ⟨11,rfl⟩
    · exact ⟨9,rfl⟩
  | cons_cons a b u ih _ =>
    intro l h
    rw [pair] at h ⊢
    cases a <;> cases b <;> simp only [Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, if_false, if_true,
      List.length_cons] at h ⊢
    · obtain ⟨k,hk⟩ := ih (s2 :: s2 :: l) (by omega)
      exact ⟨4+k+2,link (link (m := 4) (by rfl) hk) (by rfl)⟩
    · obtain ⟨k,hk⟩ := ih (s2 :: s3 :: l) (by omega)
      exact ⟨2+k+4,link (link (m := 2) (by rfl) hk) (by rfl)⟩
    · exact ⟨3,rfl⟩
    · obtain ⟨k,hk⟩ := ih (s2 :: s4 :: l) (by omega)
      exact ⟨2+k+2,link (link (m := 2) (by rfl) hk) (by rfl)⟩

theorem sizes :
    let go := fun w : List Bool =>
      List.rec (motive := fun _ => Option Bool → List Bool × ℕ)
        (fun p => match p with
          | none => ([],1)
          | some a => ([a,!a,false],0))
        (fun x xs recFn p => match p with
          | none =>
            let z := recFn (some x)
            (z.1,z.2+1)
          | some a =>
            if a && !x then (true :: true :: xs,1) else
            let z := recFn none
            (a :: (if a then false else x) :: z.1,z.2+1)) w none
    ∀ w : List Bool, w.length ≤ (go w).1.length ∧
      (go w).1.length % 2 = w.length % 2 ∧
      (w.length % 2 = 1 → (go w).2 ≤ w.length) := by
  intro go w
  have pair (a b : Bool) (u : List Bool) :
      go (a :: b :: u) =
        if a && !b then (true :: true :: u,2) else
        (a :: (if a then false else b) :: (go u).1,(go u).2+2) := by
    cases a <;> cases b <;> rfl
  induction w using List.twoStepInduction with
  | nil => exact ⟨Nat.le_refl _,rfl,by simp⟩
  | singleton a => exact ⟨show 1 ≤ 3 by decide,show 3 % 2 = 1 % 2 by decide,fun _ => show 1 ≤ 1 by decide⟩
  | cons_cons a b u ih _ =>
    rw [pair]
    split <;> simp only [List.length_cons, show ∀ n : ℕ, n+1+1 = n+2 from fun _ => rfl,
      Nat.add_mod_right] <;> refine ⟨by omega,by first | trivial | exact ih.2.1,?_⟩ <;> intro hx
    · omega
    · have hh := ih.2.2 (by omega)
      omega

theorem padding :
    let go := fun w : List Bool =>
      List.rec (motive := fun _ => Option Bool → List Bool × ℕ)
        (fun p => match p with
          | none => ([],1)
          | some a => ([a,!a,false],0))
        (fun x xs recFn p => match p with
          | none =>
            let z := recFn (some x)
            (z.1,z.2+1)
          | some a =>
            if a && !x then (true :: true :: xs,1) else
            let z := recFn none
            (a :: (if a then false else x) :: z.1,z.2+1)) w none
    let pad := fun (k : ℕ) (w : List Bool) => List.replicate (2*k) false ++ w
    ∀ (k : ℕ) (w : List Bool),
      go (pad k w) = (pad k (go w).1,(go w).2+2*k) := by
  intro go pad k w
  have pair (a b : Bool) (u : List Bool) :
      go (a :: b :: u) =
        if a && !b then (true :: true :: u,2) else
        (a :: (if a then false else b) :: (go u).1,(go u).2+2) := by
    cases a <;> cases b <;> rfl
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp (v : List Bool) : pad (k+1) v = false :: false :: pad k v := by
      simp only [pad, Nat.mul_succ, List.replicate_succ, List.cons_append]
    rw [hp, pair, ih, hp]
    simp [Nat.mul_succ, Nat.add_assoc]


-- A0 launches the first trip, A1 the second. A2 retreats to
-- the next fresh zero, adding a 4 to the left of the word.
theorem epoch :
    let go := fun w : List Bool =>
      List.rec (motive := fun _ => Option Bool → List Bool × ℕ)
        (fun p => match p with
          | none => ([],1)
          | some a => ([a,!a,false],0))
        (fun x xs recFn p => match p with
          | none =>
            let z := recFn (some x)
            (z.1,z.2+1)
          | some a =>
            if a && !x then (true :: true :: xs,1) else
            let z := recFn none
            (a :: (if a then false else x) :: z.1,z.2+1)) w none
    let f := fun w => (go w).1
    let tape := fun w : List Bool => w.map (fun x => if x then s1 else s4) ++ [s3]
    let pad := fun (k : ℕ) (w : List Bool) => List.replicate (2*k) false ++ w
    let wall := fun k w => Cfg.mk A [] s0 (tape (pad k w))
    ∀ (k : ℕ) (w : List Bool), (go w).2 ≤ w.length → (go (f w)).2 ≤ (f w).length →
      ∃ n : ℕ, 0 < n ∧ (fun o : Option Cfg => o.bind step)^[n]
        (some (wall k w)) = some (wall k (false :: f (f w))) := by
  intro go f tape pad wall k w hw hv
  have safe (u : List Bool) (h : (go u).2 ≤ u.length) :
      (go (pad k u)).2 ≤ (pad k u).length := by
    have hpad : go (pad k u) = (pad k (f u),(go u).2+2*k) := padding k u
    rw [hpad]
    simp only [pad, List.length_append, List.length_replicate]
    omega
  have act (u : List Bool) : (go (pad k u)).1 = pad k (f u) :=
    congrArg Prod.fst (padding k u)
  obtain ⟨m,hm⟩ := trip (pad k w) [s1] (safe w hw)
  obtain ⟨n,hn⟩ := trip (pad k (f w)) [s2] (safe (f w) hv)
  change _ = some (Cfg.mk A [] s1 (tape (go (pad k w)).1)) at hm
  change _ = some (Cfg.mk A [] s2 (tape (go (pad k (f w))).1)) at hn
  rw [act] at hm hn
  have comm (u : List Bool) : pad k (false :: u) = false :: pad k u := by
    have e := List.replicate_add (2*k) 1 false
    rw [List.replicate_succ] at e
    simpa [pad] using congrArg (· ++ u) e.symm
  refine ⟨1+m+1+n+1,by omega,?_⟩
  change _ = some (Cfg.mk A [] s0 (tape (pad k (false :: f (f w)))))
  rw [comm]
  exact link (link (link (n := 1) (link (m := 1) (by rfl) hm) (by rfl)) hn) (by rfl)

theorem initial : run 36 = some (Cfg.mk A [] s0 [s4,s4,s1,s4,s1,s4,s3]) := by
  rfl

theorem clock_add (n m : ℕ) :
    run (n+m) = (fun o : Option Cfg => o.bind step)^[m] (run n) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ← ih]; rfl


-- H1 gives a lower envelope for the available word length.
def H1 : Prop :=
    let go := fun w : List Bool =>
      List.rec (motive := fun _ => Option Bool → List Bool × ℕ)
        (fun p => match p with
          | none => ([],1)
          | some a => ([a,!a,false],0))
        (fun x xs recFn p => match p with
          | none =>
            let z := recFn (some x)
            (z.1,z.2+1)
          | some a =>
            if a && !x then (true :: true :: xs,1) else
            let z := recFn none
            (a :: (if a then false else x) :: z.1,z.2+1)) w none
    let f := fun w => (go w).1
    let next := fun w => (f (f (false :: f (f w)))).tail
    let orbit := fun n : ℕ => next^[n] [true,false,true,false]
    let bound := fun n : ℕ => 2 * (if n < 4 then n+2 else 3 * (n+1).log2 - 2)
    ∀ n : ℕ, bound n ≤ (orbit n).length

-- H2 gives an upper envelope for the two even-phase scans.
def H2 : Prop :=
    let go := fun w : List Bool =>
      List.rec (motive := fun _ => Option Bool → List Bool × ℕ)
        (fun p => match p with
          | none => ([],1)
          | some a => ([a,!a,false],0))
        (fun x xs recFn p => match p with
          | none =>
            let z := recFn (some x)
            (z.1,z.2+1)
          | some a =>
            if a && !x then (true :: true :: xs,1) else
            let z := recFn none
            (a :: (if a then false else x) :: z.1,z.2+1)) w none
    let f := fun w => (go w).1
    let next := fun w => (f (f (false :: f (f w)))).tail
    let orbit := fun n : ℕ => next^[n] [true,false,true,false]
    let bound := fun n : ℕ => 2 * (if n < 4 then n+2 else 3 * (n+1).log2 - 2)
    ∀ n : ℕ, (go (orbit n)).2 ≤ bound n ∧ (go (f (orbit n))).2 ≤ bound n

theorem main : H1 → H2 → type_of% @OMA.S_bb25_two_overflows.main := by
  intro h1 h2
  let go := fun w : List Bool =>
    List.rec (motive := fun _ => Option Bool → List Bool × ℕ)
      (fun p => match p with
        | none => ([],1)
        | some a => ([a,!a,false],0))
      (fun x xs recFn p => match p with
        | none =>
          let z := recFn (some x)
          (z.1,z.2+1)
        | some a =>
          if a && !x then (true :: true :: xs,1) else
          let z := recFn none
          (a :: (if a then false else x) :: z.1,z.2+1)) w none
  let f := fun w => (go w).1
  let tape := fun w : List Bool => w.map (fun x => if x then s1 else s4) ++ [s3]
  let pad := fun (k : ℕ) (w : List Bool) => List.replicate (2*k) false ++ w
  let wall := fun k w => Cfg.mk A [] s0 (tape (pad k w))
  let next := fun w => (f (f (false :: f (f w)))).tail
  let orbit := fun n : ℕ => next^[n] [true,false,true,false]
  let bound := fun n : ℕ => 2 * (if n < 4 then n+2 else 3 * (n+1).log2 - 2)
  have front (w : List Bool) : ∃ v, f (false :: w) = false :: v := by
    cases w with
    | nil => exact ⟨[true,false],rfl⟩
    | cons a w => exact ⟨a :: f w,rfl⟩
  have live (n : ℕ) : (orbit n).length % 2 = 0 ∧
      ∃ m : ℕ, n ≤ m ∧ run m = some (wall (n+1) (orbit n)) := by
    induction n with
    | zero => exact ⟨show 4 % 2 = 0 by decide,36,Nat.zero_le _,initial⟩
    | succ n ih =>
      obtain ⟨he,m,hm,hr⟩ := ih
      let w := orbit n
      let u := false :: f (f w)
      have len (v : List Bool) : v.length ≤ (f v).length := (sizes v).1
      have par (v : List Bool) : (f v).length % 2 = v.length % 2 := (sizes v).2.1
      have odd : u.length % 2 = 1 := by
        have e : (f (f w)).length % 2 = 0 := (par _).trans ((par _).trans he)
        change ((f (f w)).length+1) % 2 = 1
        omega
      obtain ⟨i,hi,ai⟩ := epoch (n+1) w ((h2 n).1.trans (h1 n))
        ((h2 n).2.trans ((h1 n).trans (len w)))
      obtain ⟨j,hj,aj⟩ := epoch (n+1) u ((sizes u).2.2 odd)
        ((sizes (f u)).2.2 ((par u).trans odd))
      obtain ⟨a,ha⟩ := front (f (f w))
      obtain ⟨b,hb⟩ := front a
      have e : f (f u) = false :: b := (congrArg f ha).trans hb
      have en : orbit (n+1) = b := by
        rw [show orbit (n+1) = next w from Function.iterate_succ_apply' ..]
        change (f (f u)).tail = b
        rw [e]
        rfl
      have p : (f (f u)).length % 2 = 1 := (par _).trans ((par _).trans odd)
      rw [e, List.length_cons] at p
      rw [en]
      refine ⟨by omega,m+(i+j),by omega,?_⟩
      have eq : wall (n+1) (false :: f (f u)) = wall (n+1+1) b := by
        rw [e]
        change Cfg.mk A [] s0 (tape (List.replicate (2*(n+1)) false ++ false :: false :: b)) = _
        have hp : pad (n+1+1) b = pad (n+1) (false :: false :: b) := by
          unfold pad
          rw [Nat.mul_succ 2 (n+1), List.replicate_add, List.append_assoc]
          rfl
        exact congrArg (fun v => Cfg.mk A [] s0 (tape v)) hp.symm
      rw [clock_add, hr, ← eq]
      exact link ai aj
  intro n halt
  obtain ⟨_,m,hm,hr⟩ := live n
  have stuck (k : ℕ) : run (n+k) = none := by
    induction k with
    | zero => exact halt
    | succ k ih => rw [← Nat.add_assoc,run,ih]; rfl
  have hs := stuck (m-n)
  rw [Nat.add_sub_of_le hm,hr] at hs
  contradiction

end OMA.R_bb25_two_overflows_R1
