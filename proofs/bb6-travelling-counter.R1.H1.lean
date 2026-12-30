import OMAReductions.R_bb6_travelling_counter_R1

/-!
# Macro-step simulation for bb6-travelling-counter.R1.H1

Proves that every defined transition of the integer-stack acceleration map `f`
in `OMA.R_bb6_travelling_counter_R1.H1` is realized by a positive number of
Turing machine steps of `OMA.S_bb6_travelling_counter.step` modulo trailing-zero
tape equivalence.
-/

namespace OMA.P_bb6_travelling_counter_R1_H1

open OMA.S_bb6_travelling_counter

private def tapeV (c : Cfg) :
    State × Symbol × (ℕ → Symbol) × (ℕ → Symbol) :=
  (c.q, c.h, fun i : ℕ => c.l[i]?.getD .s0, fun i : ℕ => c.r[i]?.getD .s0)

private def encL (xs : List ℕ) : List Symbol :=
  xs.flatMap fun x => List.replicate x Symbol.s1 ++ [Symbol.s0]

private def encE (p : ℕ × List ℕ × List ℕ) :
    State × Symbol × (ℕ → Symbol) × (ℕ → Symbol) :=
  let (a, ls, r) := p
  let rw := encL r
  tapeV ⟨.C, encL ((a + 2) :: ls), rw.headD .s0, rw.tail⟩

private def mkR (q : State) (l r : List Symbol) : Cfg :=
  ⟨q, l, r.headD .s0, r.tail⟩

private def mkL (q : State) (l r : List Symbol) : Cfg :=
  ⟨q, l.tail, l.headD .s0, r⟩

private def tapeEq (xs ys : List Symbol) : Prop :=
  ∀ i : ℕ, xs[i]?.getD .s0 = ys[i]?.getD .s0

private def blockL : ℕ → List Symbol
  | 0 => []
  | n + 1 => .s1 :: .s0 :: .s1 :: blockL n

private lemma getElem?_headD (xs : List Symbol) :
    xs.headD .s0 = xs[0]?.getD .s0 := by
  cases xs <;> rfl

private lemma getElem?_tail (xs : List Symbol) (i : ℕ) :
    xs.tail[i]?.getD .s0 = xs[i + 1]?.getD .s0 := by
  cases xs <;> simp

private lemma tapeV_step {c₁ c₂ d₁ : Cfg}
    (hv : tapeV c₁ = tapeV c₂) (hs : step c₁ = some d₁) :
    ∃ d₂, step c₂ = some d₂ ∧ tapeV d₁ = tapeV d₂ := by
  have hq : c₁.q = c₂.q := congrArg Prod.fst hv
  have hh : c₁.h = c₂.h := congrArg (fun x => x.2.1) hv
  have hl : (fun i : ℕ => c₁.l[i]?.getD .s0) = (fun i : ℕ => c₂.l[i]?.getD .s0) :=
    congrArg (fun x => x.2.2.1) hv
  have hr : (fun i : ℕ => c₁.r[i]?.getD .s0) = (fun i : ℕ => c₂.r[i]?.getD .s0) :=
    congrArg (fun x => x.2.2.2) hv
  unfold step at hs ⊢
  rw [← hq, ← hh]
  cases ht : table c₁.q c₁.h with
  | none => rw [ht] at hs; cases hs
  | some act =>
    rcases act with ⟨b, dir, q'⟩
    rw [ht] at hs
    cases dir
    · simp only [Option.some.injEq] at hs
      subst hs
      refine ⟨⟨q', c₂.l.tail, c₂.l.headD .s0, b :: c₂.r⟩, rfl, ?_⟩
      dsimp only [tapeV]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
      · dsimp only; rw [getElem?_headD, getElem?_headD]; exact congrFun hl 0
      · funext i; dsimp only; rw [getElem?_tail, getElem?_tail]; exact congrFun hl (i + 1)
      · funext i
        cases i with
        | zero => rfl
        | succ i => exact congrFun hr i
    · simp only [Option.some.injEq] at hs
      subst hs
      refine ⟨⟨q', b :: c₂.l, c₂.r.headD .s0, c₂.r.tail⟩, rfl, ?_⟩
      dsimp only [tapeV]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
      · dsimp only; rw [getElem?_headD, getElem?_headD]; exact congrFun hr 0
      · funext i
        cases i with
        | zero => rfl
        | succ i => exact congrFun hl i
      · funext i; dsimp only; rw [getElem?_tail, getElem?_tail]; exact congrFun hr (i + 1)

private lemma tapeV_iter {k : ℕ} {c₁ c₂ d₁ : Cfg}
    (hv : tapeV c₁ = tapeV c₂)
    (hs : (fun x : Option Cfg => x.bind step)^[k] (some c₁) = some d₁) :
    ∃ d₂, (fun x : Option Cfg => x.bind step)^[k] (some c₂) = some d₂ ∧ tapeV d₁ = tapeV d₂ := by
  induction k generalizing c₁ c₂ with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hs ⊢
    subst hs
    exact ⟨c₂, rfl, hv⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hs ⊢
    change (fun x : Option Cfg => x.bind step)^[k] (step c₁) = some d₁ at hs
    change ∃ d₂, (fun x : Option Cfg => x.bind step)^[k] (step c₂) = some d₂ ∧ tapeV d₁ = tapeV d₂
    cases h1 : step c₁ with
    | none =>
      rw [h1] at hs
      have hnone : ∀ n : ℕ, (fun x : Option Cfg => x.bind step)^[n] none = none := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply]; exact ihn
      rw [hnone] at hs; cases hs
    | some m₁ =>
      rw [h1] at hs
      obtain ⟨m₂, hm₂, hvm⟩ := tapeV_step hv h1
      rw [hm₂]
      exact ih hvm hs

private lemma iter_add {a b c : Cfg} {m n : ℕ}
    (h1 : (fun x : Option Cfg => x.bind step)^[m] (some a) = some b)
    (h2 : (fun x : Option Cfg => x.bind step)^[n] (some b) = some c) :
    (fun x : Option Cfg => x.bind step)^[m + n] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

private lemma tapeEq_refl (xs : List Symbol) : tapeEq xs xs := fun _ => rfl

private lemma tapeEq_symm {xs ys : List Symbol} (h : tapeEq xs ys) : tapeEq ys xs :=
  fun i => (h i).symm

private lemma tapeEq_trans {xs ys zs : List Symbol} (h1 : tapeEq xs ys) (h2 : tapeEq ys zs) :
    tapeEq xs zs := fun i => (h1 i).trans (h2 i)

private lemma tapeEq_append_s0 (xs : List Symbol) : tapeEq (xs ++ [.s0]) xs := by
  intro i
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)]
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    cases h : i - xs.length with
    | zero => rfl
    | succ k => simp

private lemma tapeEq_append_left (w : List Symbol) {xs ys : List Symbol} (h : tapeEq xs ys) :
    tapeEq (w ++ xs) (w ++ ys) := by
  intro i
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi),
        List.getElem?_append_right (Nat.le_of_not_lt hi)]
    exact h (i - w.length)

private lemma tapeV_mkR_congr {q : State} {l₁ l₂ r₁ r₂ : List Symbol}
    (hl : tapeEq l₁ l₂) (hr : tapeEq r₁ r₂) :
    tapeV (mkR q l₁ r₁) = tapeV (mkR q l₂ r₂) := by
  dsimp only [tapeV]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext (funext fun i => hl i) ?_))
  · simp only [mkR, getElem?_headD]; exact hr 0
  · funext i; simp only [mkR, getElem?_tail]; exact hr (i + 1)

private lemma encL_append (xs ys : List ℕ) : encL (xs ++ ys) = encL xs ++ encL ys := by
  simp [encL, List.flatMap_append]

private lemma encL_cons (x : ℕ) (xs : List ℕ) :
    encL (x :: xs) = List.replicate x .s1 ++ .s0 :: encL xs := by
  simp [encL]

private lemma encL_replicate_zero (n : ℕ) :
    encL (List.replicate n 0) = List.replicate n .s0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, encL_cons, ih]

private lemma tapeEq_encL_head_tail (xs : List ℕ) :
    tapeEq (encL (xs.headD 0 :: xs.tail)) (encL xs) := by
  cases xs with
  | nil =>
    intro i
    cases i with
    | zero => rfl
    | succ i => rfl
  | cons x t => exact tapeEq_refl _

private lemma tapeEq_s1_s1_encL (xs : List ℕ) :
    tapeEq (.s1 :: .s1 :: encL xs) (encL ((xs.headD 0 + 2) :: xs.tail)) := by
  have h1 : encL ((xs.headD 0 + 2) :: xs.tail) = .s1 :: .s1 :: encL (xs.headD 0 :: xs.tail) := by
    rw [encL_cons, encL_cons, List.replicate_succ, List.replicate_succ]
    rfl
  rw [h1]
  exact tapeEq_symm (tapeEq_append_left [.s1, .s1] (tapeEq_encL_head_tail xs))

private lemma tapeEq_encL_unpack3 (r : List ℕ) :
    tapeEq (encL r) (encL (r[0]?.getD 0 :: r[1]?.getD 0 :: r[2]?.getD 0 :: r.drop 3)) := by
  match r with
  | [] =>
    refine tapeEq_symm (tapeEq_trans (tapeEq_append_s0 [.s0, .s0])
      (tapeEq_trans (tapeEq_append_s0 [.s0]) (tapeEq_append_s0 [])))
  | [g] =>
    have h1 : encL [g, 0, 0] = (encL [g] ++ [.s0]) ++ [.s0] := by simp [encL]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.getD_some, Option.getD_none, List.drop_succ_cons, List.drop_nil]
    rw [h1]
    exact tapeEq_symm (tapeEq_trans (tapeEq_append_s0 _) (tapeEq_append_s0 _))
  | [g, h] =>
    have h1 : encL [g, h, 0] = encL [g, h] ++ [.s0] := by simp [encL]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.getD_some, Option.getD_none, List.drop_succ_cons, List.drop_nil]
    rw [h1]
    exact tapeEq_symm (tapeEq_append_s0 _)
  | g :: h :: v :: suf =>
    exact tapeEq_refl _

private lemma sweepC (m : ℕ) (l r : List Symbol) :
    (fun x : Option Cfg => x.bind step)^[3 * m] (some (mkR .C l (List.replicate (3 * m) .s1 ++ r))) =
      some (mkR .C (blockL m ++ l) r) := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    have hmul : 3 * (m + 1) = 3 + 3 * m := by omega
    rw [hmul, List.replicate_add, List.append_assoc]
    have h3 : (fun x : Option Cfg => x.bind step)^[3]
        (some (mkR .C l (.s1 :: .s1 :: .s1 :: (List.replicate (3 * m) .s1 ++ r)))) =
        some (mkR .C (.s1 :: .s0 :: .s1 :: l) (List.replicate (3 * m) .s1 ++ r)) := rfl
    have hrep3 : List.replicate 3 Symbol.s1 = [.s1, .s1, .s1] := rfl
    rw [hrep3, List.cons_append, List.cons_append, List.cons_append, List.nil_append]
    have hstep := iter_add h3 (ih (.s1 :: .s0 :: .s1 :: l))
    have hblk : blockL m ++ (.s1 :: .s0 :: .s1 :: l) = blockL (m + 1) ++ l := by
      clear hstep ih h3 hmul
      induction m generalizing l with
      | zero => rfl
      | succ m ihm =>
        simp only [blockL, List.cons_append]
        exact congrArg (fun t => .s1 :: .s0 :: .s1 :: t) (ihm l)
    rw [hblk] at hstep
    exact hstep

private lemma blockL_succ_encL (m' a : ℕ) (ls : List ℕ) :
    blockL (m' + 1) ++ encL ((a + 2) :: ls) =
      encL (1 :: (List.replicate m' 2 ++ (a + 3) :: ls)) := by
  induction m' with
  | zero =>
    simp [blockL, encL_cons, List.replicate_succ]
  | succ m' ih =>
    change .s1 :: .s0 :: .s1 :: (blockL (m' + 1) ++ encL ((a + 2) :: ls)) = _
    rw [ih, List.replicate_succ, List.cons_append, encL_cons, encL_cons, encL_cons]
    simp [List.replicate_succ]

private lemma sweepA (n : ℕ) (l r : List Symbol) :
    (fun x : Option Cfg => x.bind step)^[n] (some (mkL .A (List.replicate n .s1 ++ l) r)) =
      some (mkL .A l (List.replicate n .s0 ++ r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    have h1 : (fun x : Option Cfg => x.bind step)^[1]
        (some (mkL .A (.s1 :: (List.replicate n .s1 ++ l)) r)) =
        some (mkL .A (List.replicate n .s1 ++ l) (.s0 :: r)) := rfl
    have htot := iter_add h1 (ih (.s0 :: r))
    rw [Nat.add_comm 1 n] at htot
    have hrep : List.replicate n Symbol.s0 ++ (.s0 :: r) = List.replicate (n + 1) Symbol.s0 ++ r := by
      clear htot ih h1
      induction n with
      | zero => rfl
      | succ n ihn => simp [List.replicate_succ, ihn]
    rwa [hrep] at htot

private lemma finishA (l r : List Symbol) :
    (fun x : Option Cfg => x.bind step)^[2] (some (mkL .A (.s0 :: l) (.s0 :: r))) =
      some (mkR .C (.s1 :: .s1 :: l) r) := rfl

private lemma sweepA_finish (n : ℕ) (l r : List Symbol) :
    (fun x : Option Cfg => x.bind step)^[n + 2]
        (some (mkL .A (List.replicate n .s1 ++ .s0 :: l) (.s0 :: r))) =
      some (mkR .C (.s1 :: .s1 :: l) (List.replicate n .s0 ++ r)) := by
  have h1 := sweepA n (.s0 :: l) (.s0 :: r)
  have hrep : List.replicate n Symbol.s0 ++ (.s0 :: r) = .s0 :: (List.replicate n Symbol.s0 ++ r) := by
    clear h1
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  rw [hrep] at h1
  exact iter_add h1 (finishA l (List.replicate n .s0 ++ r))

private lemma h1_core (a : ℕ) (ls r : List ℕ) (q : ℕ × List ℕ × List ℕ)
    (hf :
      (let g := r[0]?.getD 0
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
         some (tail.headD 0, tail.tail, List.replicate er 0 ++ (v + 3) :: suf)) = some q) :
    ∃ k > 0, ∃ c0 d0, tapeV c0 = encE (a, ls, r) ∧
      (fun x : Option Cfg => x.bind step)^[k] (some c0) = some d0 ∧ tapeV d0 = encE q := by
  dsimp only at hf
  set g := r[0]?.getD 0
  set h := r[1]?.getD 0
  set v := r[2]?.getD 0
  set suf := r.drop 3
  set m := g / 3
  set k := g % 3
  set l1 := if m = 0 then (a + 2) :: ls else 1 :: (List.replicate (m - 1) 2 ++ (a + 3) :: ls)
  set p0 := l1.headD 0
  set tail := l1.tail
  have hgk : g = 3 * m + k := (Nat.div_add_mod g 3).symm
  have hklt : k < 3 := Nat.mod_lt g (by decide)
  have hl1_eq : blockL m ++ encL ((a + 2) :: ls) = encL l1 := by
    cases hm : m with
    | zero => simp [l1, hm, blockL]
    | succ m' =>
      simp only [l1, hm, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact blockL_succ_encL m' a ls
  have hl1_cons : l1 = p0 :: tail := by
    cases hm : m <;> simp [l1, p0, tail, hm]
  have hp0_pos : 1 ≤ p0 := by
    cases hm : m <;> simp [l1, p0, hm]
  let c0 : Cfg := mkR .C (encL ((a + 2) :: ls)) (encL (g :: h :: v :: suf))
  have hc0_v : tapeV c0 = encE (a, ls, r) :=
    tapeV_mkR_congr (tapeEq_refl _) (tapeEq_symm (tapeEq_encL_unpack3 r))
  have hr_split : encL (g :: h :: v :: suf) =
      List.replicate (3 * m) .s1 ++ (List.replicate k .s1 ++ .s0 :: encL (h :: v :: suf)) := by
    rw [encL_cons, hgk, List.replicate_add, List.append_assoc]
  have hsweep : (fun x : Option Cfg => x.bind step)^[3 * m] (some c0) =
      some (mkR .C (encL (p0 :: tail)) (List.replicate k .s1 ++ .s0 :: encL (h :: v :: suf))) := by
    have hsw := sweepC m (encL ((a + 2) :: ls)) (List.replicate k .s1 ++ .s0 :: encL (h :: v :: suf))
    rw [← hr_split, hl1_eq, hl1_cons] at hsw
    exact hsw
  by_cases hh : 0 < h
  · -- Branch Group 1: h > 0
    obtain ⟨h', hh'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
    have hrh : encL (h :: v :: suf) = .s1 :: encL (h' :: v :: suf) := by
      rw [hh', encL_cons, encL_cons h', List.replicate_succ, List.cons_append]
    have hh_sub : h - 1 = h' := by omega
    rw [hrh] at hsweep
    simp only [hh, ↓reduceIte, hh_sub] at hf
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      obtain ⟨p0', hp0'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p0 ≠ 0)
      have hp0_sub : p0 - 1 = p0' := by omega
      rw [hk0, hp0', encL_cons, List.replicate_succ, List.cons_append] at hsweep
      have h6 : (fun x : Option Cfg => x.bind step)^[6]
          (some (mkR .C (.s1 :: (List.replicate p0' .s1 ++ .s0 :: encL tail))
            (.s0 :: .s1 :: encL (h' :: v :: suf)))) =
          some (mkR .C (.s1 :: .s1 :: .s0 :: (List.replicate p0' .s1 ++ .s0 :: encL tail))
            (encL (h' :: v :: suf))) := rfl
      refine ⟨3 * m + 6, by omega, c0, _, hc0_v, iter_add hsweep h6, ?_⟩
      have hleft : .s1 :: .s1 :: .s0 :: (List.replicate p0' .s1 ++ .s0 :: encL tail) =
          encL ((0 + 2) :: (p0 - 1) :: tail) := by
        rw [hp0_sub, encL_cons, encL_cons]; rfl
      rw [hleft]; rfl
    · by_cases hk1 : k = 1
      · simp only [hk0, ↓reduceIte] at hf
        simp only [hk1, ↓reduceIte, Option.some.injEq] at hf
        subst hf
        rw [hk1] at hsweep
        have h5 : (fun x : Option Cfg => x.bind step)^[5]
            (some (mkR .C (encL (p0 :: tail)) (.s1 :: .s0 :: .s1 :: encL (h' :: v :: suf)))) =
            some (mkR .C (.s1 :: .s1 :: .s1 :: encL (p0 :: tail)) (encL (h' :: v :: suf))) := rfl
        refine ⟨3 * m + 5, by omega, c0, _, hc0_v, iter_add hsweep h5, ?_⟩
        have hleft : .s1 :: .s1 :: .s1 :: encL (p0 :: tail) = encL (((p0 + 1) + 2) :: tail) := by
          rw [encL_cons, encL_cons, List.replicate_succ, List.replicate_succ, List.replicate_succ]
          rfl
        rw [hleft]; rfl
      · have hk2 : k = 2 := by omega
        simp only [hk0, hk1, ↓reduceIte, Option.some.injEq] at hf
        subst hf
        rw [hk2] at hsweep
        have h6 : (fun x : Option Cfg => x.bind step)^[6]
            (some (mkR .C (encL (p0 :: tail)) (.s1 :: .s1 :: .s0 :: .s1 :: encL (h' :: v :: suf)))) =
            some (mkR .C (.s1 :: .s1 :: .s0 :: .s1 :: encL (p0 :: tail)) (encL (h' :: v :: suf))) := rfl
        refine ⟨3 * m + 6, by omega, c0, _, hc0_v, iter_add hsweep h6, ?_⟩
        have hleft : .s1 :: .s1 :: .s0 :: .s1 :: encL (p0 :: tail) = encL ((0 + 2) :: (p0 + 1) :: tail) := by
          rw [encL_cons, encL_cons, encL_cons, List.replicate_succ]; rfl
        rw [hleft]; rfl
  · -- h = 0
    have hh0 : h = 0 := by omega
    simp only [hh, ↓reduceIte] at hf
    by_cases hk1 : k = 1
    · -- Branch Group 2: h = 0, k = 1
      simp only [hk1, ↓reduceIte] at hf
      by_cases hv : 0 < v
      · simp [hv] at hf
      · have hv0 : v = 0 := by omega
        simp only [hv, ↓reduceIte, Option.some.injEq] at hf
        subst hf
        have h4 : (fun x : Option Cfg => x.bind step)^[4]
            (some (mkR .C (encL (p0 :: tail)) (.s1 :: .s0 :: .s0 :: .s0 :: encL suf))) =
            some (mkR .C (.s1 :: .s1 :: .s0 :: .s1 :: encL (p0 :: tail)) (encL suf)) := rfl
        have hr0 : List.replicate k Symbol.s1 ++ .s0 :: encL (h :: v :: suf) =
            .s1 :: .s0 :: .s0 :: .s0 :: encL suf := by
          rw [hk1, hh0, hv0]; simp [encL_cons]
        rw [hr0] at hsweep
        refine ⟨3 * m + 4, by omega, c0, _, hc0_v, iter_add hsweep h4, ?_⟩
        have hleft : .s1 :: .s1 :: .s0 :: .s1 :: encL (p0 :: tail) = encL ((0 + 2) :: (p0 + 1) :: tail) := by
          rw [encL_cons, encL_cons, encL_cons, List.replicate_succ]; rfl
        rw [hleft]; rfl
    · simp only [hk1, ↓reduceIte] at hf
      by_cases hkm : k = 0 ∧ 0 < m
      · -- Branch Group 3: h = 0, k = 0, m > 0
        rcases hkm with ⟨hk0, hmpos⟩
        simp only [hk0, hmpos, and_self, ↓reduceIte, Option.some.injEq] at hf
        subst hf
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmpos)
        have hp01 : p0 = 1 := by simp [p0, l1, hm']
        have htail_eq : tail = List.replicate m' 2 ++ (a + 3) :: ls := by simp [tail, l1, hm']
        set q0 := tail.headD 0
        set t2 := tail.tail
        have htail_cons : tail = q0 :: t2 := by
          cases m' <;> simp [q0, t2, htail_eq, List.replicate_succ]
        have hq0_ge : 2 ≤ q0 := by
          cases m' <;> simp [q0, htail_eq, List.replicate_succ]
        have hq0_succ : q0 = (q0 - 1) + 1 := by omega
        have hl_exp : encL (p0 :: tail) =
            .s1 :: .s0 :: .s1 :: (List.replicate (q0 - 1) .s1 ++ .s0 :: encL t2) := by
          rw [hp01, htail_cons, encL_cons, encL_cons, hq0_succ, List.replicate_succ]
          simp [List.replicate_succ]
        have hr_exp : List.replicate k Symbol.s1 ++ .s0 :: encL (h :: v :: suf) =
            .s0 :: .s0 :: (List.replicate v .s1 ++ .s0 :: encL suf) := by
          rw [hk0, hh0]; simp [encL_cons]
        rw [hl_exp, hr_exp] at hsweep
        let rv := List.replicate v .s1 ++ .s0 :: encL suf
        have h8 : (fun x : Option Cfg => x.bind step)^[8]
            (some (mkR .C (.s1 :: .s0 :: .s1 :: (List.replicate (q0 - 1) .s1 ++ .s0 :: encL t2))
              (.s0 :: .s0 :: rv))) =
            some (mkL .A (List.replicate (q0 - 1) .s1 ++ .s0 :: encL t2)
              (.s0 :: .s1 :: .s1 :: .s1 :: .s1 :: rv)) := rfl
        have hfin := sweepA_finish (q0 - 1) (encL t2) (.s1 :: .s1 :: .s1 :: .s1 :: rv)
        refine ⟨3 * m + (8 + ((q0 - 1) + 2)), by omega, c0, _, hc0_v,
          iter_add hsweep (iter_add h8 hfin), ?_⟩
        have hright : List.replicate (q0 - 1) Symbol.s0 ++ (.s1 :: .s1 :: .s1 :: .s1 :: rv) =
            encL (List.replicate (q0 - 1) 0 ++ (v + 4) :: suf) := by
          rw [encL_append, encL_replicate_zero, encL_cons]
          simp [rv, List.replicate_succ]
        rw [hright]
        exact tapeV_mkR_congr (tapeEq_s1_s1_encL t2) (tapeEq_refl _)
      · -- Branch Group 4: h = 0, (k = 0 ∧ m = 0) ∨ k = 2
        simp only [hkm, ↓reduceIte, Option.some.injEq] at hf
        subst hf
        let rv := List.replicate v .s1 ++ .s0 :: encL suf
        by_cases hk0 : k = 0
        · -- Subcase 4a: k = 0, m = 0
          have hm0 : m = 0 := by omega
          have hp0_eq : p0 = a + 2 := by simp [p0, l1, hm0]
          have htail_eq : tail = ls := by simp [tail, l1, hm0]
          have her : p0 - 2 = a := by omega
          have hl_exp : encL (p0 :: tail) = .s1 :: .s1 :: (List.replicate a .s1 ++ .s0 :: encL ls) := by
            rw [hp0_eq, htail_eq, encL_cons, List.replicate_succ, List.replicate_succ]
            rfl
          have hr_exp : List.replicate k Symbol.s1 ++ .s0 :: encL (h :: v :: suf) = .s0 :: .s0 :: rv := by
            rw [hk0, hh0]; simp [encL_cons, rv]
          rw [hl_exp, hr_exp] at hsweep
          have h7 : (fun x : Option Cfg => x.bind step)^[7]
              (some (mkR .C (.s1 :: .s1 :: (List.replicate a .s1 ++ .s0 :: encL ls)) (.s0 :: .s0 :: rv))) =
              some (mkL .A (List.replicate a .s1 ++ .s0 :: encL ls) (.s0 :: .s1 :: .s1 :: .s1 :: rv)) := rfl
          have hfin := sweepA_finish a (encL ls) (.s1 :: .s1 :: .s1 :: rv)
          refine ⟨3 * m + (7 + (a + 2)), by omega, c0, _, hc0_v,
            iter_add hsweep (iter_add h7 hfin), ?_⟩
          have hright : List.replicate a Symbol.s0 ++ (.s1 :: .s1 :: .s1 :: rv) =
              encL (List.replicate (if k = 0 then p0 - 2 else p0) 0 ++ (v + 3) :: suf) := by
            simp only [hk0, ↓reduceIte, her, encL_append, encL_replicate_zero, encL_cons, rv, List.replicate_succ]
            rfl
          rw [hright, htail_eq]
          exact tapeV_mkR_congr (tapeEq_s1_s1_encL ls) (tapeEq_refl _)
        · -- Subcase 4b: k = 2
          have hk2 : k = 2 := by omega
          have hl_exp : encL (p0 :: tail) = List.replicate p0 .s1 ++ .s0 :: encL tail := encL_cons p0 tail
          have hr_exp : List.replicate k Symbol.s1 ++ .s0 :: encL (h :: v :: suf) =
              .s1 :: .s1 :: .s0 :: .s0 :: rv := by
            rw [hk2, hh0]; simp [encL_cons, rv]
          rw [hl_exp, hr_exp] at hsweep
          have h7 : (fun x : Option Cfg => x.bind step)^[7]
              (some (mkR .C (List.replicate p0 .s1 ++ .s0 :: encL tail) (.s1 :: .s1 :: .s0 :: .s0 :: rv))) =
              some (mkL .A (List.replicate p0 .s1 ++ .s0 :: encL tail) (.s0 :: .s1 :: .s1 :: .s1 :: rv)) := rfl
          have hfin := sweepA_finish p0 (encL tail) (.s1 :: .s1 :: .s1 :: rv)
          refine ⟨3 * m + (7 + (p0 + 2)), by omega, c0, _, hc0_v,
            iter_add hsweep (iter_add h7 hfin), ?_⟩
          have hright : List.replicate p0 Symbol.s0 ++ (.s1 :: .s1 :: .s1 :: rv) =
              encL (List.replicate (if k = 0 then p0 - 2 else p0) 0 ++ (v + 3) :: suf) := by
            simp only [hk0, ↓reduceIte, encL_append, encL_replicate_zero, encL_cons, rv, List.replicate_succ]
            rfl
          rw [hright]
          exact tapeV_mkR_congr (tapeEq_s1_s1_encL tail) (tapeEq_refl _)

end OMA.P_bb6_travelling_counter_R1_H1

theorem OMA.solution : OMA.R_bb6_travelling_counter_R1.H1 := by
  intro p q c hf hvc
  rcases p with ⟨a, ls, r⟩
  obtain ⟨k, hk, c0, d0, hc0, hsteps, hd0⟩ :=
    OMA.P_bb6_travelling_counter_R1_H1.h1_core a ls r q hf
  have hcc : OMA.P_bb6_travelling_counter_R1_H1.tapeV c0 =
      OMA.P_bb6_travelling_counter_R1_H1.tapeV c :=
    hc0.trans hvc.symm
  obtain ⟨d, hd_steps, hd_v⟩ := OMA.P_bb6_travelling_counter_R1_H1.tapeV_iter hcc hsteps
  exact ⟨k, hk, d, hd_steps, hd_v.symm.trans hd0⟩
