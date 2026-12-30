import OMAStatements.S_bb6_two_unused_counter
import Mathlib.Tactic
namespace OMA.R_bb6_two_unused_counter_R1
open OMA.S_bb6_two_unused_counter
open State

-- Five-cell counter interpretation from @yaosio's informal analysis.
-- Each gap lists the zeros before a one, starting at the head of D.
-- The remaining data are a flag and a little-endian word on the right.
-- H1 excludes the two halting offsets after the carry.
def H1 : Prop :=
  let off := fun (i : ℕ) => List.replicate i false
  let slide := fun (h : ℕ) (t : List ℕ) (a : Bool) (w : List Bool) =>
    (List.replicate (h%2) 0 ++ t, if h=2 then true else false,
      if h=2 then a::w else off (h/2-2) ++ true::a::w)
  let sub := fun (n : ℕ) (x : List ℕ) => if x.isEmpty then [] else (x.headD 0 - n)::x.tail
  let plain := fun (s j : ℕ) (t : List ℕ) (v : List Bool) (a b : Bool) =>
    ((if b then s+4 else if a then s+5 else s+3)::t, if b then a else !a,
      if b then off j ++ true::v else if a then off (j-1) ++ [true] else off j ++ [true])
  let move := fun (z : List ℕ × Bool × List Bool) =>
    let i := (z.1.takeWhile (· == 4)).length
    let x := z.1.dropWhile (· == 4)
    let a := z.2.1
    let w := z.2.2
    let j := (w.takeWhile id).length
    let y := w.dropWhile id
    if x.headD 5 = 0 then slide (5*i+2) (sub 1 x.tail) a w
    else if x.headD 5 = 3 then slide (5*i+4) x.tail a w
    else plain (5*i) j (sub 5 x) y.tail a (!y.isEmpty)
  ∀ n : ℕ, let x := (move^[n] ([],true,[true])).1.dropWhile (· == 4)
    x.headD 5 ≠ 1 ∧ x.headD 5 ≠ 2

-- H2 keeps the shift at gap zero from colliding with another one.
def H2 : Prop :=
  let off := fun (i : ℕ) => List.replicate i false
  let slide := fun (h : ℕ) (t : List ℕ) (a : Bool) (w : List Bool) =>
    (List.replicate (h%2) 0 ++ t, if h=2 then true else false,
      if h=2 then a::w else off (h/2-2) ++ true::a::w)
  let sub := fun (n : ℕ) (x : List ℕ) => if x.isEmpty then [] else (x.headD 0 - n)::x.tail
  let plain := fun (s j : ℕ) (t : List ℕ) (v : List Bool) (a b : Bool) =>
    ((if b then s+4 else if a then s+5 else s+3)::t, if b then a else !a,
      if b then off j ++ true::v else if a then off (j-1) ++ [true] else off j ++ [true])
  let move := fun (z : List ℕ × Bool × List Bool) =>
    let i := (z.1.takeWhile (· == 4)).length
    let x := z.1.dropWhile (· == 4)
    let a := z.2.1
    let w := z.2.2
    let j := (w.takeWhile id).length
    let y := w.dropWhile id
    if x.headD 5 = 0 then slide (5*i+2) (sub 1 x.tail) a w
    else if x.headD 5 = 3 then slide (5*i+4) x.tail a w
    else plain (5*i) j (sub 5 x) y.tail a (!y.isEmpty)
  ∀ n : ℕ, let x := (move^[n] ([],true,[true])).1.dropWhile (· == 4)
    x.headD 5 = 0 → x.tail.headD 5 ≠ 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
theorem main : H1 → H2 → type_of% @OMA.S_bb6_two_unused_counter.main := by
  intro h1 h2
  let d := fun (x r : List Bool) => (⟨D,x.tail,x.headD false,r⟩ : Cfg)
  let f := fun (q : State) (l y : List Bool) => (⟨q,l,y.headD false,y.tail⟩ : Cfg)
  let on := fun (i : ℕ) => List.replicate i true
  let off := fun (i : ℕ) => List.replicate i false
  let pack := fun (x : List ℕ) => x.flatMap fun i => off i ++ [true]
  let bits := fun (w : List Bool) => w.flatMap fun b => [true,b]
  let pad := fun (i : ℕ) => bits (off i)
  let right := fun (a : Bool) (w : List Bool) => true::false::true::a::bits w
  let tick :=  fun o : Option Cfg => o.bind step
  let R := fun (c z : Cfg) => ∃ k : ℕ, 0 < k ∧ tick^[k] (some c) = some z
  let slide := fun (h : ℕ) (t : List ℕ) (a : Bool) (w : List Bool) =>
    (List.replicate (h%2) 0 ++ t, if h=2 then true else false,
      if h=2 then a::w else off (h/2-2) ++ true::a::w)
  let atD := fun (z : List ℕ × Bool × List Bool) => d (pack z.1) (right z.2.1 z.2.2)
  let sub := fun (n : ℕ) (x : List ℕ) => if x.isEmpty then [] else (x.headD 0 - n)::x.tail
  let plain := fun (s j : ℕ) (t : List ℕ) (v : List Bool) (a b : Bool) =>
    ((if b then s+4 else if a then s+5 else s+3)::t, if b then a else !a,
      if b then off j ++ true::v else if a then off (j-1) ++ [true] else off j ++ [true])
  let move := fun (z : List ℕ × Bool × List Bool) =>
    let i := (z.1.takeWhile (· == 4)).length
    let x := z.1.dropWhile (· == 4)
    let a := z.2.1
    let w := z.2.2
    let j := (w.takeWhile id).length
    let y := w.dropWhile id
    if x.headD 5 = 0 then slide (5*i+2) (sub 1 x.tail) a w
    else if x.headD 5 = 3 then slide (5*i+4) x.tail a w
    else plain (5*i) j (sub 5 x) y.tail a (!y.isEmpty)

  have trans {c y z : Cfg} (h : R c y) (g : R y z) : R c z := by
    obtain ⟨m,hm,e⟩ := h
    obtain ⟨n,hn,u⟩ := g
    exact ⟨n+m, by omega,by rw [Function.iterate_add_apply,e,u]⟩

  have wipe (i : ℕ) (l y : List Bool) :
      R (f B l (on i ++ false::y)) (f C (true::(off i ++ l)) y) := by
    induction i generalizing l with
    | zero => exact ⟨1,by decide,rfl⟩
    | succ i ih =>
      rw [show off (i+1) = off i ++ [false] by exact List.replicate_succ',
        List.append_assoc]
      exact trans (y:=f B (false::l) (on i ++ false::y)) ⟨1,by decide,rfl⟩ (ih _)

  have walk (n : ℕ) (x y : List Bool) :
      R (f C (true::x) (on n ++ false::y)) (d (on n ++ x) (true::true::y)) := by
    induction n generalizing x with
    | zero => exact ⟨2,by decide,rfl⟩
    | succ n ih =>
      have e : on (n+1) ++ x = on n ++ true::x := by
        rw [show on (n+1) = on n ++ [true] from List.replicate_succ',List.append_assoc]
        rfl
      rw [e]
      exact trans (y:=f C (true::true::x) (on n ++ false::y)) ⟨1,by decide,rfl⟩ (ih _)

  have rim (n : ℕ) (x : List Bool) :
      R (f C (true::x) (on n)) (d (on n ++ x) [true,true]) := by
    induction n generalizing x with
    | zero => exact ⟨2,by decide,rfl⟩
    | succ n ih =>
      have e : on (n+1) ++ x = on n ++ true::x := by
        rw [show on (n+1) = on n ++ [true] from List.replicate_succ',List.append_assoc]
        rfl
      rw [e]
      exact trans (y:=f C (true::true::x) (on n)) ⟨1,by decide,rfl⟩ (ih _)

  have strip (i : ℕ) (x r : List Bool) (z : Cfg) (h : R z (d (on (2*i) ++ x) r)) :
      R z (d x (pad i ++ r)) := by
    induction i generalizing r with
    | zero => exact h
    | succ i ih =>
      have e : pad (i+1) ++ r = pad i ++ true::false::r := by
        simp only [pad,bits,off,List.replicate_succ',List.flatMap_append,List.append_assoc]
        rfl
      rw [e]
      apply ih
      rw [show 2*(i+1) = 2*i+2 by omega] at h
      exact trans h ⟨2,by decide,rfl⟩

  have addPair (x r : List Bool) :
      R (d (true::false::x) (true::false::r)) (d x (true::false::true::true::r)) :=
    ⟨8, by decide,rfl⟩

  have lead (i : ℕ) (x : List ℕ) (r : List Bool) (z : Cfg)
      (h : R (d (pack x) (on (5*i) ++ r)) z) :
      R (d (pack (List.replicate i 4 ++ x)) r) z := by
    induction i generalizing r with
    | zero => exact h
    | succ i ih =>
      have e : on (5*(i+1)) ++ r = on (5*i) ++ (on 5 ++ r) := by
        rw [mul_add, mul_one]
        simp only [on,List.replicate_add,List.append_assoc]
      rw [e] at h
      exact trans ⟨5,by decide,rfl⟩ (ih _ h)

  have bitrun (j : ℕ) : bits (on j) = on (2*j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show 2*(j+1)=2*j+2 by omega]
      exact congrArg (fun u => true::true::u) ih

  have digit (j : ℕ) (x : List Bool) (b : Bool) (v : List Bool) :
      let w := on j ++ if b then false::v else []
      R (f C (true::x) (true::true::bits w))
        (d (if b then true::x else x) (pad (j+1) ++ true::true::(if b then bits v else []))) := by
    intro w
    cases b
    · have e : true::true::bits w = on (2*(j+1)) := by
        simp only [w,Bool.false_eq_true,↓reduceIte,List.append_nil,bitrun]
        rw [show 2*(j+1)=2*j+2 by omega]
        rfl
      rw [e]
      exact strip (j+1) x [true,true] _ (rim _ x)
    · have e : true::true::bits w = on (2*(j+1)+1) ++ false::bits v := by
        change true::true::bits (on j ++ false::v) = _
        have ba : bits (on j ++ false::v) = bits (on j) ++ true::false::bits v :=
          List.flatMap_append
        rw [ba,bitrun,show 2*(j+1)=2*j+2 by omega,show on (2*j) ++ true::false::bits v =
          true::(on (2*j) ++ false::bits v) by
            change _ = on (2*j+1) ++ false::bits v
            rw [show on (2*j+1)=on (2*j) ++ [true] from List.replicate_succ',List.append_assoc]
            rfl]
        rfl
      rw [e]
      apply strip (j+1) (true::x) (true::true::bits v)
      have h := walk (2*(j+1)+1) x (bits v)
      rw [show on (2*(j+1)+1) = on (2*(j+1)) ++ [true] from List.replicate_succ',
        List.append_assoc,List.append_assoc] at h
      rw [show on (2*(j+1)+1) = on (2*(j+1)) ++ [true] from List.replicate_succ',
        List.append_assoc]
      exact h

  have base (x : List Bool) (s : ℕ) (a : Bool) (w : List Bool) :
      R (d (off 5 ++ x) (on s ++ right a w))
        (f C (true::(off (s+5) ++ true::x)) (true::a::bits w)) := by
    have e : on (s+5) ++ false::true::a::bits w =
        on 4 ++ (on s ++ right a w) := by
      rw [show s+5=4+(s+1) by omega]
      unfold on
      rw [List.replicate_add,List.append_assoc,show List.replicate (s+1) true = on s ++ [true] from List.replicate_succ',List.append_assoc]
      rfl
    have h := wipe (s+5) (true::x) (true::a::bits w)
    rw [e] at h
    exact trans ⟨5,by decide,rfl⟩ h

  have forward (s j : ℕ) (x v : List Bool) (a b : Bool) (hj : b=false → 0<j) :
      let w := on j ++ if b then false::v else []
      let gap := if b then s+4 else if a then s+5 else s+3
      let flag := if b then a else !a
      let y := if b then off j ++ true::v else if a then off (j-1) ++ [true] else off j ++ [true]
      R (f C (true::(off (s+5) ++ true::x)) (true::a::bits w))
        (d (off gap ++ true::x) (right flag y)) := by
    intro w gap flag y
    have e (j : ℕ) (v : List Bool) : bits (off j ++ true::v) = pad j ++ true::true::bits v :=
      List.flatMap_append
    cases a
    · have a0 : R (f C (true::(off (s+5) ++ true::x)) (true::false::bits w))
          (f C (true::true::(off (s+4) ++ true::x)) (true::true::bits w)) :=
        ⟨6,by decide,rfl⟩
      have h := trans a0 (digit j (true::(off (s+4) ++ true::x)) b v)
      cases b
      · change R _ (d (off (s+3) ++ true::x) (right true (off j ++ true::[])))
        unfold right
        rw [e]
        exact trans h (addPair _ _)
      · change R _ (d (off (s+4) ++ true::x) (right false (off j ++ true::v)))
        unfold right
        rw [e]
        exact trans h ⟨2,by decide,rfl⟩
    · have h := digit j (off (s+5) ++ true::x) b v
      cases b
      · cases j with
        | zero => exact False.elim (by have := hj rfl; omega)
        | succ j =>
          change R _ (d (off (s+5) ++ true::x) (right false (off j ++ true::[])))
          unfold right
          rw [e]
          exact h
      · change R _ (d (off (s+4) ++ true::x) (right true (off j ++ true::v)))
        unfold right
        rw [e]
        exact trans h (addPair _ _)

  have pc (m : ℕ) (l : List ℕ) : pack (m::l) = off m ++ true::pack l := by
    simp [pack,List.append_assoc]

  have ordinary (s j : ℕ) (l t : List ℕ) (v : List Bool) (a b : Bool)
      (hj : b=false → 0<j) (hl : (l=[] ∧ t=[]) ∨ ∃ m u, l=(m+5)::u ∧ t=m::u) :
      let w := on j ++ if b then false::v else []
      let gap := if b then s+4 else if a then s+5 else s+3
      let flag := if b then a else !a
      let y := if b then off j ++ true::v else if a then off (j-1) ++ [true] else off j ++ [true]
      R (d (pack l) (on s ++ right a w))
        (d (pack (gap::t)) (right flag y)) := by
    intro w gap flag y
    rw [pc]
    refine trans ?_ (forward s j (pack t) v a b hj)
    rcases hl with ⟨rfl,rfl⟩ | ⟨m,u,rfl,rfl⟩
    · have h := wipe (s+5) [true] (true::a::bits w)
      have e : on (s+5) ++ false::true::a::bits w =
          on 4 ++ (on s ++ right a w) := by
        rw [show s+5=4+(s+1) by omega]
        unfold on
        rw [List.replicate_add,List.append_assoc,show List.replicate (s+1) true = on s ++ [true] from List.replicate_succ',List.append_assoc]
        rfl
      rw [e] at h
      exact trans ⟨5,by decide,rfl⟩ h
    · rw [pc,pc]
      exact base (off m ++ true::pack u) s a w

  have rearr (h : ℕ) (t : List ℕ) (a : Bool) (w : List Bool) (z : Cfg)
      (hi : h=2 ∨ 4≤h)
      (hr : R z (d (on h ++ pack t) (true::true::true::a::bits w))) :
      R z (atD (slide h t a w)) := by
    have he : on h ++ pack t = on (2*(h/2)) ++ pack (List.replicate (h%2) 0 ++ t) := by
      have hl : pack (List.replicate (h%2) 0 ++ t) = on (h%2) ++ pack t := by
        rcases (show h%2=0 ∨ h%2=1 by omega) with e|e <;> rw [e] <;> rfl
      rw [hl,← List.append_assoc,show on (2*(h/2)) ++ on (h%2) = on h by
        unfold on; rw [← List.replicate_add,show 2*(h/2)+h%2=h by omega]]
    rw [he] at hr
    have u := strip _ _ _ _ hr
    unfold slide atD
    rcases hi with hi|hi
    · subst h
      exact u
    · rw [if_neg (by omega : ¬ h=2),if_neg (by omega : ¬ h=2)]
      change R _ (d _ (right false (off (h/2-2) ++ true::a::w)))
      have e : bits (off (h/2-2) ++ true::a::w) =
          pad (h/2-2) ++ true::true::true::a::bits w := List.flatMap_append
      unfold right
      rw [e]
      rw [show pad (h/2) = true::false::true::false::pad (h/2-2) by
        have g (j : ℕ) : pad (j+2) = true::false::true::false::pad j := rfl
        simpa only [show h/2-2+2=h/2 by omega] using g (h/2-2)] at u
      exact u

  have three (s : ℕ) (t : List ℕ) (a : Bool) (w : List Bool) :
      R (d (pack (3::t)) (on s ++ right a w)) (atD (slide (s+4) t a w)) := by
    apply rearr _ _ _ _ _ (by omega)
    have u := walk (s+4) (pack t) (true::a::bits w)
    have e : on (s+4) ++ false::true::a::bits w = on 3 ++ (on s ++ right a w) := by
      rw [show s+4=3+(s+1) by omega]
      unfold on
      rw [List.replicate_add,List.append_assoc,show List.replicate (s+1) true = on s ++ [true] from
        List.replicate_succ',List.append_assoc]
      rfl
    rw [e] at u
    exact trans ⟨4,by decide,rfl⟩ u

  have zeroGap (i : ℕ) (l t : List ℕ) (a : Bool) (w : List Bool)
      (hl : (l=[] ∧ t=[]) ∨ ∃ m u, l=(m+1)::u ∧ t=m::u) :
      R (d (pack (0::l)) (on (5*i) ++ right a w)) (atD (slide (5*i+2) t a w)) := by
    apply rearr _ _ _ _ _ (by omega)
    have u := walk (5*i+1) (true::pack t) (true::a::bits w)
    have e : on (5*i+1) ++ false::true::a::bits w = on (5*i) ++ right a w := by
      rw [show on (5*i+1) = on (5*i) ++ [true] from List.replicate_succ',List.append_assoc]
      rfl
    have g : on (5*i+2) ++ pack t = on (5*i+1) ++ true::pack t := by
      rw [show on (5*i+2) = on (5*i+1) ++ [true] from List.replicate_succ',List.append_assoc]
      rfl
    rw [e,← g] at u
    refine trans ?_ u
    rcases hl with ⟨rfl,rfl⟩|⟨m,v,rfl,rfl⟩
    · exact ⟨3,by decide,rfl⟩
    · rw [pc,pc,pc]
      exact ⟨3,by decide,rfl⟩

  have front (l : List ℕ) :
      let i := (l.takeWhile (· == 4)).length
      let x := l.dropWhile (· == 4)
      l = List.replicate i 4 ++ x ∧ x.headD 5 ≠ 4 := by
    induction l with
    | nil => decide
    | cons m l ih =>
      by_cases e : m=4
      · subst m
        exact ⟨congrArg (4 :: ·) ih.1,ih.2⟩
      · have hn : (m == 4) = false := by simpa using e
        simp [List.takeWhile,List.dropWhile,hn,e,List.headD]

  have rear (w : List Bool) (hw : w ≠ []) :
      let j := (w.takeWhile id).length
      let y := w.dropWhile id
      let b := !y.isEmpty
      w = on j ++ (if b then false::y.tail else []) ∧ (b=false → 0<j) := by
    cases w with
    | nil => contradiction
    | cons a w =>
      cases a with
      | false => exact ⟨rfl,by intro e; contradiction⟩
      | true =>
        have all (s : List Bool) : s = on (s.takeWhile id).length ++
            (if !(s.dropWhile id).isEmpty then false::(s.dropWhile id).tail else []) := by
          induction s with
          | nil => rfl
          | cons a s ih =>
            cases a
            · rfl
            · exact congrArg (true :: ·) ih
        exact ⟨all _,fun _ => Nat.succ_pos _⟩

  have minus (x : List ℕ) (n : ℕ) (h : n ≤ x.headD 5) :
      (x=[] ∧ sub n x=[]) ∨ ∃ m u, x=(m+n)::u ∧ sub n x=m::u := by
    cases x with
    | nil => exact .inl ⟨rfl,rfl⟩
    | cons k u =>
      change n ≤ k at h
      exact .inr ⟨k-n,u,by rw [Nat.sub_add_cancel h],rfl⟩

  have nonempty (z : List ℕ × Bool × List Bool) : (move z).2.2 ≠ [] := by
    unfold move
    dsimp only
    split_ifs <;> simp [slide,plain] <;> split_ifs <;> simp

  have join (z : List ℕ × Bool × List Bool) (hw : z.2.2 ≠ []) :
      let x := z.1.dropWhile (· == 4)
      (x.headD 5 ≠ 1 ∧ x.headD 5 ≠ 2) →
      (x.headD 5 = 0 → x.tail.headD 5 ≠ 0) →
      R (atD z) (atD (move z)) := by
    let i := (z.1.takeWhile (· == 4)).length
    let x := z.1.dropWhile (· == 4)
    let a := z.2.1
    let w := z.2.2
    let j := (w.takeWhile id).length
    let y := w.dropWhile id
    intro _ h g
    change x.headD 5 ≠ 1 ∧ x.headD 5 ≠ 2 at h
    change x.headD 5 = 0 → x.tail.headD 5 ≠ 0 at g
    have hf : z.1 = List.replicate i 4 ++ x ∧ x.headD 5 ≠ 4 := front _
    change R (d (pack z.1) (right a w)) (atD (move z))
    rw [hf.1]
    apply lead
    change R _ (atD (if x.headD 5 = 0 then slide (5*i+2) (sub 1 x.tail) a w
      else if x.headD 5 = 3 then slide (5*i+4) x.tail a w
      else plain (5*i) j (sub 5 x) y.tail a (!y.isEmpty)))
    split
    · next e =>
      have hx : x = 0::x.tail := by cases he : x <;> simp [he,List.headD] at e ⊢; exact e
      have hm := minus x.tail 1 (by specialize g e; omega)
      exact (show R _ _ from by
        conv => lhs; arg 1; rw [hx]
        exact zeroGap _ _ _ _ _ hm)
    split
    · next e =>
      have hx : x = 3::x.tail := by cases he : x <;> simp [he,List.headD] at e ⊢; exact e
      conv => lhs; arg 1; rw [hx]
      exact three _ _ _ _
    · have hr : w = on j ++ (if !y.isEmpty then false::y.tail else []) ∧
          ((!y.isEmpty)=false → 0<j) := rear w hw
      rw [hr.1]
      exact ordinary _ _ _ _ _ _ _ hr.2 (minus x 5 (by omega))

  let start : List ℕ × Bool × List Bool := ([],true,[true])
  let orbit := fun n : ℕ => move^[n] start
  have bound (n : ℕ) : (orbit n).2.2 ≠ [] ∧ ∃ t ≥ n, run t = some (atD (orbit n)) := by
    induction n with
    | zero => exact ⟨by change [true] ≠ []; simp,21,by decide,rfl⟩
    | succ n ih =>
      obtain ⟨hw,t,ht,e⟩ := ih
      have he : orbit (n+1) = move (orbit n) := Function.iterate_succ_apply' _ _ _
      rw [he]
      obtain ⟨k,hk,hg⟩ := join _ hw (h1 n) (h2 n)
      have add (j : ℕ) : run (t+j) = tick^[j] (some (atD (orbit n))) := by
        induction j with
        | zero => exact e
        | succ j ih =>
          rw [← Nat.add_assoc,run,ih,Function.iterate_succ_apply']
      exact ⟨nonempty _,t+k,by omega,(add k).trans hg⟩
  intro n hn
  have dead (j : ℕ) : run (n+j) = none := by
    induction j with
    | zero => exact hn
    | succ j ih => rw [← Nat.add_assoc,run,ih]; rfl
  obtain ⟨t,ht,he⟩ := (bound n).2
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [dead] at he
  contradiction

end OMA.R_bb6_two_unused_counter_R1
