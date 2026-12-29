import OMAStatements.S_bb25_ca_2lb
import Mathlib.Tactic

-- Machine credited to @thatoneguy006. See @Harry-Jing's desk notes
-- and Valtteri Aurela's busycoqtesting, line 34, for the sweep analysis.
namespace OMA.R_bb25_ca_2lb_R1
open OMA.S_bb25_ca_2lb State Symbol

theorem link {a b c : Cfg} {m n : ℕ}
    (f : (fun o : Option Cfg => o.bind step)^[m] (some a) = some b)
    (g : (fun o : Option Cfg => o.bind step)^[n] (some b) = some c) :
    (fun o : Option Cfg => o.bind step)^[m+n] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, f, g]

-- The list is the processed part of the tape, nearest first.
-- A true marks a surviving opening. Its physical symbol is 2.
-- Below this list is a guard encoding the unmatched-closing count.
theorem reflectClose :
    let guard := fun d : ℕ => match d with
      | 0 => [s1] | 1 => [s2] | 2 => [s3]
      | 3 => [s3,s1,s4,s3,s1] | 4 => [s3,s2,s4,s3,s1] | _ => [s3,s3,s4,s3,s1]
    let pile := fun (s : List Bool) (d : ℕ) =>
      s.map (fun b => if b then s2 else s3) ++ guard d
    let back := fun (q : State) (l r : List Symbol) =>
      Cfg.mk q l.tail (l.headD s0) r
    let fwd := fun (l r : List Symbol) => Cfg.mk B l (r.headD s0) r.tail
    ∀ (s : List Bool) (d : ℕ) (r : List Symbol),
      (if true ∈ s then d else d+1) ≤ 5 →
      ∃ n : ℕ, (fun o : Option Cfg => o.bind step)^[n]
        (some (back B (pile s d) r)) =
        some (fwd (pile (s.replace true false) (if true ∈ s then d else d+1)) r) := by
  intro guard pile back fwd s
  induction s with
  | nil =>
    intro d r h
    simp at h
    interval_cases d
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨17, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨3, rfl⟩
  | cons b s ih =>
    intro d r h
    cases b with
    | true =>
      simp only [List.mem_cons, true_or, if_true]
      exact ⟨1, rfl⟩
    | false =>
      simp only [List.mem_cons, Bool.true_eq_false, false_or] at h ⊢
      obtain ⟨m, hm⟩ := ih d (s2 :: r) h
      exact ⟨1+m+1, link (link (m := 1) (by rfl) hm) (by rfl)⟩

theorem outPass :
    let guard := fun d : ℕ => match d with
      | 0 => [s1] | 1 => [s2] | 2 => [s3]
      | 3 => [s3,s1,s4,s3,s1] | 4 => [s3,s2,s4,s3,s1] | _ => [s3,s3,s4,s3,s1]
    let pile := fun (s : List Bool) (d : ℕ) =>
      s.map (fun b => if b then s2 else s3) ++ guard d
    let fwd := fun (l r : List Symbol) => Cfg.mk B l (r.headD s0) r.tail
    let val := fun x : ℕ => if x = 1 then s1 else if x = 3 then s3 else s2
    let tape := fun w : List ℕ => w.map val ++ [s0]
    let pop := fun z : List Bool × ℕ =>
      (z.1.replace true false, if true ∈ z.1 then z.2 else z.2+1)
    let push := fun (z : List Bool × ℕ) (x : ℕ) =>
      let t := if x = 3 then pop z else z
      (decide (x = 1) :: t.1, t.2)
    ∀ (w : List ℕ) (z : List Bool × ℕ), (w.foldl push z).2 ≤ 5 →
      ∃ n : ℕ, (fun o : Option Cfg => o.bind step)^[n]
        (some (fwd (pile z.1 z.2) (tape w))) =
        some (fwd (pile (w.foldl push z).1 (w.foldl push z).2) [s0]) := by
  intro guard pile fwd val tape pop push w
  have mono (v : List ℕ) (z : List Bool × ℕ) :
      z.2 ≤ (v.foldl push z).2 := by
    induction v generalizing z with
    | nil => exact Nat.le_refl _
    | cons x v ih =>
      apply Nat.le_trans _ (ih (push z x))
      simp only [push, pop]
      split_ifs <;> simp
  induction w with
  | nil => exact fun _ _ => ⟨0, rfl⟩
  | cons x w ih =>
    rintro ⟨s,d⟩ h
    have hnext := (mono w (push (s,d) x)).trans h
    obtain ⟨n, hn⟩ := ih (push (s,d) x) h
    by_cases h3 : x = 3
    · subst x
      obtain ⟨m, hm⟩ := reflectClose s d (s2 :: tape w) hnext
      exact ⟨1+m+1+n, link (link (n := 1) (link (m := 1) (by rfl) hm) (by rfl)) hn⟩
    by_cases h1 : x = 1
    · subst x
      exact ⟨1+n, link (m := 1) (by rfl) hn⟩
    · have ep : push (s,d) x = (false :: s,d) := by simp [push,h1,h3]
      rw [List.foldl_cons, ep]
      rw [ep] at hn
      have et : tape (x :: w) = s2 :: tape w := by simp [tape, val, h1, h3]
      rw [et]
      exact ⟨1+n, link (m := 1) (by rfl) hn⟩

-- In the return phase a two sends a carry one place to the right.
set_option maxHeartbeats 1500000 in
theorem inPass :
    let guard := fun d : ℕ => match d with
      | 0 => [s1] | 1 => [s2] | 2 => [s3]
      | 3 => [s3,s1,s4,s3,s1] | 4 => [s3,s2,s4,s3,s1] | _ => [s3,s3,s4,s3,s1]
    let pile := fun (s : List Bool) (d : ℕ) =>
      s.map (fun b => if b then s2 else s3) ++ guard d
    let back := fun (q : State) (l r : List Symbol) =>
      Cfg.mk q l.tail (l.headD s0) r
    let val := fun x : ℕ => if x = 1 then s1 else if x = 3 then s3 else s2
    let tape := fun w : List ℕ => w.map val ++ [s0]
    let carry := fun w : List ℕ =>
      (if w.headD 0 = 3 then 1 else 2) :: w.tail
    let put := fun (w : List ℕ) (b : Bool) => if b then 3 :: carry w else 1 :: w
    let header := fun d : ℕ => match d with
      | 0 => [2] | 1 => [3] | 2 => [1]
      | 3 => [2,1,3,2,1] | 4 => [2,1,3,3,2] | _ => [2,1,3,1,1]
    let emit := fun z : List Bool × ℕ =>
      let w := z.1.foldl put []
      header z.2 ++ (if z.2 = 1 then carry w else w)
    ∀ (s : List Bool) (d : ℕ), d ≤ 5 →
      ∃ n : ℕ, (fun o : Option Cfg => o.bind step)^[n]
        (some (back A (pile s d) [s0])) = some ⟨A,[],s0,tape (emit (s,d))⟩ := by
  intro guard pile back val tape carry put header emit s d hd
  let ok := fun w : List ℕ => w = [] ∨ w.headD 0 = 1 ∨ w.headD 0 = 3
  have ret (t : List Bool) (w : List ℕ) (hw : ok w) :
      ∃ n : ℕ, (fun o : Option Cfg => o.bind step)^[n]
        (some (back A (pile t d) (tape w))) =
        some ⟨A,[],s0,tape (header d ++
          (if d = 1 then carry (t.foldl put w) else t.foldl put w))⟩ := by
    induction t generalizing w with
    | nil =>
      interval_cases d
      · exact ⟨1,rfl⟩
      · rcases w with _ | ⟨x,xs⟩
        · exact ⟨5,rfl⟩
        · rcases hw with h | h | h
          · contradiction
          · change x = 1 at h
            subst x
            exact ⟨3,rfl⟩
          · change x = 3 at h
            subst x
            exact ⟨3,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨5,rfl⟩
      · exact ⟨7,rfl⟩
      · exact ⟨5,rfl⟩
    | cons b t ih =>
      obtain ⟨m, hm⟩ := ih (put w b) (by cases b <;> simp [ok, put, List.headD])
      cases b with
      | false => exact ⟨1+m, link (m := 1) (by rfl) hm⟩
      | true =>
        rcases w with _ | ⟨x,xs⟩
        · exact ⟨5+m, link (m := 5) (by rfl) hm⟩
        · rcases hw with h | h | h
          · contradiction
          · change x = 1 at h
            subst x
            exact ⟨3+m, link (m := 3) (by rfl) hm⟩
          · change x = 3 at h
            subst x
            exact ⟨3+m, link (m := 3) (by rfl) hm⟩
  exact ret s [] (Or.inl rfl)

-- A suffix with debt k has exactly the effect of k pops on the
-- older stack. The new cells lie above the result of those pops.
set_option maxHeartbeats 1500000 in
theorem splitScan :
    let pop := fun z : List Bool × ℕ =>
      (z.1.replace true false, if true ∈ z.1 then z.2 else z.2+1)
    let push := fun (z : List Bool × ℕ) (x : ℕ) =>
      let t := if x = 3 then pop z else z
      (decide (x = 1) :: t.1, t.2)
    let read := fun u : List ℕ => u.foldl push ([],0)
    ∀ u v : List ℕ, read (u ++ v) =
      ((read v).1 ++ (pop^[(read v).2] (read u)).1, (pop^[(read v).2] (read u)).2) := by
  intro pop push read u v
  let join := fun z : List Bool × ℕ =>
    (z.1 ++ (pop^[z.2] (read u)).1, (pop^[z.2] (read u)).2)
  have popJoin (z : List Bool × ℕ) : pop (join z) = join (pop z) := by
    obtain ⟨s,d⟩ := z
    induction s with
    | nil => simp [join,pop,Function.iterate_succ_apply']
    | cons b s ih =>
      cases b with
      | true => simp [pop,join,List.replace]
      | false =>
        have eq (a : List Bool) (i : ℕ) :
            pop (false :: a,i) = (false :: (pop (a,i)).1,(pop (a,i)).2) := by
          simp [pop,List.replace]
        have eqj (a : List Bool) (i : ℕ) :
            join (false :: a,i) = (false :: (join (a,i)).1,(join (a,i)).2) := rfl
        rw [eqj, eq, ih, eq, eqj]
  have hom (z : List Bool × ℕ) (x : ℕ) : push (join z) x = join (push z x) := by
    by_cases h : x = 3
    · simp only [push, if_pos h, popJoin]
      rfl
    · simp only [push, if_neg h]
      rfl
  have all (w : List ℕ) (z : List Bool × ℕ) :
      w.foldl push (join z) = join (w.foldl push z) := by
    induction w generalizing z with
    | nil => rfl
    | cons x w ih => rw [List.foldl_cons, hom, ih]; rfl
  unfold read
  rw [List.foldl_append]
  exact all v ([],0)

theorem sizes :
    let pop := fun z : List Bool × ℕ =>
      (z.1.replace true false, if true ∈ z.1 then z.2 else z.2+1)
    let push := fun (z : List Bool × ℕ) (x : ℕ) =>
      let t := if x = 3 then pop z else z
      (decide (x = 1) :: t.1, t.2)
    ∀ (w : List ℕ) (n : ℕ), (pop^[n] (w.foldl push ([],0))).1.length = w.length := by
  intro pop push w n
  have lenp (z : List Bool × ℕ) : (pop z).1.length = z.1.length := by simp [pop]
  have lens (u : List ℕ) (z : List Bool × ℕ) :
      (u.foldl push z).1.length = u.length + z.1.length := by
    induction u generalizing z with
    | nil => simp
    | cons x u ih =>
      rw [List.foldl_cons, ih, List.length_cons]
      split <;> simp only [List.length_cons, lenp] <;> omega
  induction n with
  | zero => simpa using lens w ([],0)
  | succ n ih => rw [Function.iterate_succ_apply',lenp,ih]

-- Even a carry into the first cell of the suffix cannot change
-- any of the retained output digits.
theorem keepNine :
    let carry := fun w : List ℕ =>
      (if w.headD 0 = 3 then 1 else 2) :: w.tail
    let put := fun (w : List ℕ) (b : Bool) => if b then 3 :: carry w else 1 :: w
    let header := fun d : ℕ => match d with
      | 0 => [2] | 1 => [3] | 2 => [1]
      | 3 => [2,1,3,2,1] | 4 => [2,1,3,3,2] | _ => [2,1,3,1,1]
    let emit := fun z : List Bool × ℕ =>
      let w := z.1.foldl put []
      header z.2 ++ (if z.2 = 1 then carry w else w)
    ∀ (s t : List Bool) (d : ℕ), s.length = 9 → d ≤ 5 →
      (emit (t ++ s,d)).take 9 = (emit (s,d)).take 9 := by
  intro carry put header emit s t d hs hd
  have same (a b : List ℕ) (k : ℕ) (h : a.take k = b.take k) :
      (carry a).take k = (carry b).take k := by
    cases k with
    | zero => simp
    | succ k =>
      have hh := congrArg (fun v : List ℕ => v.headD 0) h
      have ht := congrArg List.tail h
      cases a <;> cases b <;> simp [List.headD,carry] at hh ht ⊢ <;> simp_all
      rfl
  have localEq (u : List Bool) (a b : List ℕ) (k : ℕ) (hk : k ≤ u.length) :
      (u.foldl put a).take k = (u.foldl put b).take k := by
    induction u using List.reverseRecOn generalizing k with
    | nil => simp at hk; simp [hk]
    | append_singleton u x ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases k with
      | zero => simp
      | succ k =>
        have h := ih k (by simpa using hk)
        cases x
        · simpa [put] using h
        · simpa [put] using same _ _ _ h
  have h8 := localEq s (t.foldl put []) [] 8 (by omega)
  have h4 := localEq s (t.foldl put []) [] 4 (by omega)
  have hc := same _ _ _ h8
  simp only [emit, List.foldl_append]
  interval_cases d <;> simp [header, List.take_succ_cons, h8,h4,hc]

set_option maxRecDepth 20000 in
theorem initial :
    run 109 = some ⟨A,[],s0,[s2,s1,s3,s1,s2,s1,s3,s1,s2,s0]⟩ := by rfl

theorem clock_add (n m : ℕ) :
    run (n+m) = (fun o : Option Cfg => o.bind step)^[m] (run n) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ← ih]; rfl

-- The cut at nine cells is from the line34_left report.
-- H1 is a finite certificate problem (65 words suffice). The external
-- debt k is free to change adversarially from one round to the next.
def H1 : Prop :=
    let pop := fun z : List Bool × ℕ =>
      (z.1.replace true false, if true ∈ z.1 then z.2 else z.2+1)
    let push := fun (z : List Bool × ℕ) (x : ℕ) =>
      let t := if x = 3 then pop z else z
      (decide (x = 1) :: t.1, t.2)
    let carry := fun w : List ℕ =>
      (if w.headD 0 = 3 then 1 else 2) :: w.tail
    let put := fun (w : List ℕ) (b : Bool) => if b then 3 :: carry w else 1 :: w
    let header := fun d : ℕ => match d with
      | 0 => [2] | 1 => [3] | 2 => [1]
      | 3 => [2,1,3,2,1] | 4 => [2,1,3,3,2] | _ => [2,1,3,1,1]
    let emit := fun z : List Bool × ℕ =>
      let w := z.1.foldl put []
      header z.2 ++ (if z.2 = 1 then carry w else w)
    ∃ G : List (List ℕ), [2,1,3,1,2,1,3,1,2] ∈ G ∧
      ∀ u ∈ G, u.length = 9 ∧ ∀ k : Fin 6,
        let z := pop^[k.val] (u.foldl push ([],0))
        z.2 ≤ 5 ∧ (emit z).take 9 ∈ G

-- H2 concerns only the unbounded suffix of an explicit word sequence.
-- The map is total, even on inputs that exceed the guard capacity.
def H2 : Prop :=
    let pop := fun z : List Bool × ℕ =>
      (z.1.replace true false, if true ∈ z.1 then z.2 else z.2+1)
    let push := fun (z : List Bool × ℕ) (x : ℕ) =>
      let t := if x = 3 then pop z else z
      (decide (x = 1) :: t.1, t.2)
    let carry := fun w : List ℕ =>
      (if w.headD 0 = 3 then 1 else 2) :: w.tail
    let put := fun (w : List ℕ) (b : Bool) => if b then 3 :: carry w else 1 :: w
    let header := fun d : ℕ => match d with
      | 0 => [2] | 1 => [3] | 2 => [1]
      | 3 => [2,1,3,2,1] | 4 => [2,1,3,3,2] | _ => [2,1,3,1,1]
    let emit := fun z : List Bool × ℕ =>
      let w := z.1.foldl put []
      header z.2 ++ (if z.2 = 1 then carry w else w)
    let read := fun w : List ℕ => w.foldl push ([],0)
    let next := fun w : List ℕ => emit (read w)
    ∀ n : ℕ, (read ((next^[n] [2,1,3,1,2,1,3,1,2]).drop 9)).2 ≤ 5

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → type_of% @OMA.S_bb25_ca_2lb.main := by
  intro h1 h2
  let pop := fun z : List Bool × ℕ =>
    (z.1.replace true false, if true ∈ z.1 then z.2 else z.2+1)
  let push := fun (z : List Bool × ℕ) (x : ℕ) =>
    let t := if x = 3 then pop z else z
    (decide (x = 1) :: t.1, t.2)
  let carry := fun w : List ℕ =>
    (if w.headD 0 = 3 then 1 else 2) :: w.tail
  let put := fun (w : List ℕ) (b : Bool) => if b then 3 :: carry w else 1 :: w
  let header := fun d : ℕ => match d with
    | 0 => [2] | 1 => [3] | 2 => [1]
    | 3 => [2,1,3,2,1] | 4 => [2,1,3,3,2] | _ => [2,1,3,1,1]
  let emit := fun z : List Bool × ℕ =>
    let w := z.1.foldl put []
    header z.2 ++ (if z.2 = 1 then carry w else w)
  let val := fun x : ℕ => if x = 1 then s1 else if x = 3 then s3 else s2
  let tape := fun w : List ℕ => w.map val ++ [s0]
  let read := fun w : List ℕ => w.foldl push ([],0)
  let next := fun w : List ℕ => emit (read w)
  let orbit := fun n : ℕ => next^[n] [2,1,3,1,2,1,3,1,2]
  let wall := fun w : List ℕ => Cfg.mk A [] s0 (tape w)
  obtain ⟨G,hg,hclosed⟩ := h1
  have control (w : List ℕ) (hw : w.take 9 ∈ G) (he : (read (w.drop 9)).2 ≤ 5) :
      (read w).2 ≤ 5 ∧ (next w).take 9 ∈ G := by
    let u := w.take 9
    let v := w.drop 9
    let k := (read v).2
    let z := pop^[k] (read u)
    have hu : u.length = 9 := (hclosed u hw).1
    have hz : z.2 ≤ 5 ∧ (emit z).take 9 ∈ G :=
      (hclosed u hw).2 ⟨k, Nat.lt_succ_of_le he⟩
    have eq : read w = ((read v).1 ++ z.1, z.2) := by
      have h : read (u ++ v) = ((read v).1 ++ z.1, z.2) := splitScan u v
      rwa [show u ++ v = w from List.take_append_drop ..] at h
    have size : z.1.length = 9 := (sizes u k).trans hu
    change (read w).2 ≤ 5 ∧ (emit (read w)).take 9 ∈ G
    rw [eq, keepNine z.1 (read v).1 z.2 size hz.1]
    exact hz
  have live (n : ℕ) : (orbit n).take 9 ∈ G ∧
      ∃ m : ℕ, n ≤ m ∧ run m = some (wall (orbit n)) := by
    induction n with
    | zero => exact ⟨hg,109,Nat.zero_le _,initial⟩
    | succ n ih =>
      obtain ⟨hg',m,hm,hr⟩ := ih
      obtain ⟨hd,hg''⟩ := control (orbit n) hg' (h2 n)
      obtain ⟨i,hi⟩ := outPass (orbit n) ([],0) hd
      obtain ⟨j,hj⟩ := inPass (read (orbit n)).1 (read (orbit n)).2 hd
      have visit : (fun o : Option Cfg => o.bind step)^[1+i+1+j] (some (wall (orbit n))) =
          some (wall (next (orbit n))) :=
        link (link (n := 1) (link (m := 1) (by rfl) hi) (by rfl)) hj
      rw [show orbit (n+1) = next (orbit n) from Function.iterate_succ_apply' ..]
      refine ⟨hg'',m+(1+i+1+j),by omega,?_⟩
      rw [clock_add,hr]
      exact visit
  intro n halt
  obtain ⟨_,m,hm,hr⟩ := live n
  have stuck (k : ℕ) : run (n+k) = none := by
    induction k with
    | zero => exact halt
    | succ k ih => rw [← Nat.add_assoc,run,ih]; rfl
  have hs := stuck (m-n)
  rw [Nat.add_sub_of_le hm,hr] at hs
  contradiction

end OMA.R_bb25_ca_2lb_R1
