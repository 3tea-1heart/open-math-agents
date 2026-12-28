import OMAReductions.R_oeis_a357993_R2_H2_R1

-- Reduction oeis-a357993.R2.H2.R1.H2.R1 of step oeis-a357993.R2.H2.R1.H2
-- Credit: @flash631

/-!
# One deterministic word per exponent in A357993

The parent allows any chain of finite synchronization witnesses. Here each
row is computed from the preceding row using just 3e moves and 3e offsets.
A success by move 3e−1 leaves no zero. At move 3e the incoming rank is then
positive and remains positive. Thus the first entry stays fixed. Transport
both runs to the longer input to identify this entry with the prepended
code of any synchronization witness, even one obtained earlier.

For 67 ≤ e ≤ 255 the kernel checks a table of the new first entries,
one byte per code. The proof below identifies each arithmetic deletion
with the corresponding list deletion and justifies the next row.
Both open hypotheses start at 256.

The remaining questions concern the old entries and the final list of
offsets. In the latter list, the rank is reduced by two because two places
are occupied by a protected entry and the marked power of two.

The rank conventions, start at 67 and extension lemmas follow
@billylubanski's reductions/oeis-a357993.R2.H2.R1.lean, at
https://github.com/lefttosolve2/open-math-agents/blob/f38a3da3aa0aa1f1537244ce0384d0bdd7dea65a/reductions/oeis-a357993.R2.H2.R1.lean
The last two slots are motivated by @DoyeonKim3604's observation on the
rank-two case in the notes for https://lefttosolve.com/p/oeis-a357993.
-/

namespace OMA.R_oeis_a357993_R2_H2_R1_H2_R1

/-- Before the last allowed move, reach either a direct request for the
mark, or a state with only one entry to its left. -/
def H1 : Prop :=
  let advance (s : (ℕ × List ℕ)) : Option (ℕ × List ℕ) :=
    s.2[s.1]?.map fun w => (w, s.2.eraseIdx s.1)
  let run (k : ℕ) : (ℕ × List ℕ) → Option (ℕ × List ℕ) :=
    Nat.rec (motive := fun _ => (ℕ × List ℕ) → Option (ℕ × List ℕ)) (fun s => some s)
      (fun _ f s => (advance s).bind f) k
  let extend (s : (ℕ × List ℕ)) (z : List ℕ) : (ℕ × List ℕ) := (s.1, s.2 ++ z)
  let raised (p : ℕ) (s : (ℕ × List ℕ)) : (ℕ × List ℕ) := (s.1+1, p :: s.2.map Nat.succ)
  let code (j : ℕ) := (Nat.digits 2 j).sum - 1
  let cover (s : (ℕ × List ℕ)) (b : ℕ) : (ℕ × List ℕ) :=
    extend s (0 :: (List.range b).map (fun j => code (j+1)+1))
  let start : ℕ × List ℕ :=
    (65,[51,55,56,53,56,59,49,60,60,50,61,61,51,61,62,52,52,56,54,62,57,53,
         58,55,56,54,59,54,57,56,55,55,58,61,56,56,57,60,57,57,58,63,58,58,
         46,60,59,59,59,59,60,60,60,61,61,61,62,62,62,62,64,63,63,65,65,66])
  let evolve (i : ℕ) (s : ℕ × List ℕ) : ℕ × List ℕ :=
    let e := 67+i
    let p := ((run (3*e) (cover s (3*e))).getD (0, [])).2.headD 0
    raised p s
  let row (e : ℕ) : ℕ × List ℕ :=
    Nat.rec (motive := fun _ => ℕ × List ℕ) start evolve (e-67)
  ∀ e : ℕ, 256 ≤ e → ∃ (t : ℕ) (u : ℕ × List ℕ),
    t < 3*e-1 ∧ run t (cover (row e) (3*e)) = some u ∧
      (u.2[u.1]? = some 0 ∨ ∃ (z : ℕ) (l : List ℕ), u.2 = z :: 0 :: l)

/-- With just one entry before the mark, the positive offsets alone give
a request of one (zero-based) with time left to take the mark. -/
def H2 : Prop :=
  let advance (s : (ℕ × List ℕ)) : Option (ℕ × List ℕ) :=
    s.2[s.1]?.map fun w => (w, s.2.eraseIdx s.1)
  let run (k : ℕ) : (ℕ × List ℕ) → Option (ℕ × List ℕ) :=
    Nat.rec (motive := fun _ => (ℕ × List ℕ) → Option (ℕ × List ℕ)) (fun s => some s)
      (fun _ f s => (advance s).bind f) k
  let extend (s : (ℕ × List ℕ)) (z : List ℕ) : (ℕ × List ℕ) := (s.1, s.2 ++ z)
  let raised (p : ℕ) (s : (ℕ × List ℕ)) : (ℕ × List ℕ) := (s.1+1, p :: s.2.map Nat.succ)
  let code (j : ℕ) := (Nat.digits 2 j).sum - 1
  let cover (s : (ℕ × List ℕ)) (b : ℕ) : (ℕ × List ℕ) :=
    extend s (0 :: (List.range b).map (fun j => code (j+1)+1))
  let start : ℕ × List ℕ :=
    (65,[51,55,56,53,56,59,49,60,60,50,61,61,51,61,62,52,52,56,54,62,57,53,
         58,55,56,54,59,54,57,56,55,55,58,61,56,56,57,60,57,57,58,63,58,58,
         46,60,59,59,59,59,60,60,60,61,61,61,62,62,62,62,64,63,63,65,65,66])
  let evolve (i : ℕ) (s : ℕ × List ℕ) : ℕ × List ℕ :=
    let e := 67+i
    let p := ((run (3*e) (cover s (3*e))).getD (0, [])).2.headD 0
    raised p s
  let row (e : ℕ) : ℕ × List ℕ :=
    Nat.rec (motive := fun _ => ℕ × List ℕ) start evolve (e-67)
  let shift (u : ℕ × List ℕ) : Option (ℕ × List ℕ) :=
    if u.1 < 2 then none else
      u.2[u.1-2]?.map fun w => (w, u.2.eraseIdx (u.1-2))
  let coast (k : ℕ) : (ℕ × List ℕ) → Option (ℕ × List ℕ) :=
    Nat.rec (motive := fun _ => (ℕ × List ℕ) → Option (ℕ × List ℕ)) (fun s => some s)
      (fun _ f s => (shift s).bind f) k
  ∀ e : ℕ, 256 ≤ e → ∀ t r z : ℕ, ∀ l : List ℕ,
    t < 3*e-1 → run t (cover (row e) (3*e)) = some (r, z :: 0 :: l) →
    ∃ (j : ℕ) (v : List ℕ), t+j < 3*e-1 ∧ coast j (r,l) = some (1,v)

lemma clear_mark {l : List ℕ} {i : ℕ} (hi : l[i]? = some 0)
    (hc : l.count 0 ≤ 1) : 0 ∉ l.eraseIdx i := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons a l =>
      have ha : a = 0 := by simpa using hi
      subst a
      rw [List.count_cons_self] at hc
      exact List.not_mem_of_count_eq_zero (by simpa using hc)
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons a l =>
      have hh : l[i]? = some 0 := by simpa using hi
      have hm := List.count_pos_iff.mpr (List.mem_of_getElem? hh)
      have hn : a ≠ 0 := by
        rintro rfl
        rw [List.count_cons_self] at hc
        omega
      rw [List.count_cons_of_ne hn] at hc
      change 0 ∉ a :: l.eraseIdx i
      simp [Ne.symm hn, ih hh hc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma packed_cert :
  let pack (l : List ℕ) := l.foldr (fun a w => a + 256*w) 0
  let ones (n : ℕ) := (256^n-1)/255
  let upper := pack ((List.range 765).map (fun j => (Nat.digits 2 (j+1)).sum - 1 + 1))
  let peek (w r : ℕ) := w / 256^r % 256
  let erase (w r : ℕ) := w % 256^r + 256^r * (w / 256^(r+1))
  let move (q : ℕ × ℕ) := (peek q.2 q.1, erase q.2 q.1)
  let fast (e : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ × ℕ) (s.1, s.2 + 256^e * (upper % 256^(3*e)))
      (fun _ q => move q) (3*e-1)
  let clean (n : ℕ) : ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ f w => w % 256 != 0 && f (w/256)) n
  let push (e : ℕ) (s : ℕ × ℕ) (p : ℕ) := (s.1+1, p + 256*(s.2 + ones (e-1)))
  let verify (e : ℕ) (s : ℕ × ℕ) (ps : List ℕ) : Bool :=
    ps.foldr (fun p (tail : ℕ → (ℕ × ℕ) → Bool) i q =>
      let v := fast i q
      (clean (i+1) v.2 && (move v).2 % 256 == p) && tail (i+1) (push i q p))
      (fun _ _ => true) e s
  let start : ℕ × List ℕ :=
    (65,[51,55,56,53,56,59,49,60,60,50,61,61,51,61,62,52,52,56,54,62,57,53,
         58,55,56,54,59,54,57,56,55,55,58,61,56,56,57,60,57,57,58,63,58,58,
         46,60,59,59,59,59,60,60,60,61,61,61,62,62,62,62,64,63,63,65,65,66])
  ∃ ps : List ℕ, ps.length = 189 ∧ verify 67 (start.1, pack start.2) ps = true := by
    refine ⟨[59,59,51,58,60,62,64,61,63,66,65,67,66,69,68,71,72,70,71,74,75,76,
      80,77,77,80,79,84,83,81,87,93,84,89,90,95,87,94,96,98,90,97,94,101,
      102,104,99,103,99,106,108,106,108,112,104,111,112,115,107,116,115,118,119,119,120,115,
      120,123,123,117,126,126,3,120,128,129,130,132,126,3,10,134,139,137,141,141,15,143,
      143,142,150,146,146,148,156,149,150,151,147,152,161,154,154,164,164,156,1,159,160,159,
      166,161,163,163,169,166,166,167,174,169,169,175,177,172,5,174,174,57,8,178,185,178,
      11,181,181,189,14,15,191,191,191,200,194,194,194,203,192,197,25,209,199,196,81,212,
      198,3,3,211,216,6,215,215,219,207,213,221,222,210,226,224,225,222,225,230,228,223,
      228,230,234,234,234,236,233,237,238,239,236,240,238], rfl, ?_⟩
    decide +kernel

private lemma enough {e : ℕ} (he : 67 ≤ e) : 3*e < 2^e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4250000 in
theorem main : H1 → H2 → OMA.R_oeis_a357993_R2_H2_R1.H2 := by
  let advance (s : (ℕ × List ℕ)) : Option (ℕ × List ℕ) :=
    s.2[s.1]?.map fun w => (w, s.2.eraseIdx s.1)
  let run (k : ℕ) : (ℕ × List ℕ) → Option (ℕ × List ℕ) :=
    Nat.rec (motive := fun _ => (ℕ × List ℕ) → Option (ℕ × List ℕ)) (fun s => some s)
      (fun _ f s => (advance s).bind f) k
  let extend (s : (ℕ × List ℕ)) (z : List ℕ) : (ℕ × List ℕ) := (s.1, s.2 ++ z)
  let raised (p : ℕ) (s : (ℕ × List ℕ)) : (ℕ × List ℕ) := (s.1+1, p :: s.2.map Nat.succ)
  let code (j : ℕ) := (Nat.digits 2 j).sum - 1
  let cover (s : (ℕ × List ℕ)) (b : ℕ) : (ℕ × List ℕ) :=
    extend s (0 :: (List.range b).map (fun j => code (j+1)+1))
  let start : ℕ × List ℕ :=
    (65,[51,55,56,53,56,59,49,60,60,50,61,61,51,61,62,52,52,56,54,62,57,53,
         58,55,56,54,59,54,57,56,55,55,58,61,56,56,57,60,57,57,58,63,58,58,
         46,60,59,59,59,59,60,60,60,61,61,61,62,62,62,62,64,63,63,65,65,66])
  let evolve (i : ℕ) (s : ℕ × List ℕ) : ℕ × List ℕ :=
    let e := 67+i
    let p := ((run (3*e) (cover s (3*e))).getD (0, [])).2.headD 0
    raised p s
  let row (e : ℕ) : ℕ × List ℕ :=
    Nat.rec (motive := fun _ => ℕ × List ℕ) start evolve (e-67)
  let shift (u : ℕ × List ℕ) : Option (ℕ × List ℕ) :=
    if u.1 < 2 then none else
      u.2[u.1-2]?.map fun w => (w, u.2.eraseIdx (u.1-2))
  let coast (k : ℕ) : (ℕ × List ℕ) → Option (ℕ × List ℕ) :=
    Nat.rec (motive := fun _ => (ℕ × List ℕ) → Option (ℕ × List ℕ)) (fun s => some s)
      (fun _ f s => (shift s).bind f) k

  -- The extension argument is adapted from the parent, cited above.
  have run_zero (s : (ℕ × List ℕ)) : run 0 s = some s := by rfl
  have run_succ (k : ℕ) (s : (ℕ × List ℕ)) : run (k+1) s = (advance s).bind (run k) := by rfl
  have run_add (i j : ℕ) (s : (ℕ × List ℕ)) :
      run (i+j) s = (run i s).bind (run j) := by
    induction i generalizing s with
    | zero => simp [run_zero]
    | succ i ih =>
      rw [Nat.succ_add, run_succ, run_succ]
      cases advance s with
      | none => rfl
      | some t => exact ih t

  have advance_extend {s t : (ℕ × List ℕ)} (z : List ℕ) (h : advance s = some t) :
      advance (extend s z) = some (extend t z) := by
    obtain ⟨r,l⟩ := s
    simp only [advance, extend] at h ⊢
    cases hget : l[r]? with
    | none => simp [hget] at h
    | some v =>
      have hl := (List.getElem?_eq_some_iff.mp hget).choose
      simp only [hget, Option.map_some, Option.some.injEq] at h
      subst t
      rw [List.getElem?_append_left hl, hget,
        List.eraseIdx_append_of_lt_length hl]
      rfl

  have run_transport (F : (ℕ × List ℕ) → (ℕ × List ℕ))
      (hf : ∀ {s t}, advance s = some t → advance (F s) = some (F t))
      {k : ℕ} {s t : (ℕ × List ℕ)} (h : run k s = some t) :
      run k (F s) = some (F t) := by
    induction k generalizing s with
    | zero => simp [run_zero] at h; subst t; rfl
    | succ k ih =>
      rw [run_succ] at h ⊢
      cases he : advance s with
      | none => simp [he] at h
      | some v =>
        rw [he] at h
        rw [hf he]
        exact ih h

  have run_extend {k : ℕ} {s t : (ℕ × List ℕ)} (z : List ℕ) (h : run k s = some t) :
      run k (extend s z) = some (extend t z) :=
    run_transport (fun q => extend q z) (advance_extend z) h

  let more (b B : ℕ) := (List.range (B-b)).map (fun i => code (b+1+i))

  have cover_more (s : (ℕ × List ℕ)) {b B : ℕ} (hb : b ≤ B) :
      cover s B = extend (cover s b) ((more b B).map Nat.succ) := by
    let g := fun j => code (j+1)+1
    have he : (List.range B).map g = (List.range b).map g ++ (more b B).map Nat.succ := by
      conv => lhs; rw [show B = b+(B-b) by omega, List.range_add, List.map_append, List.map_map]
      unfold more
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply, g, Nat.add_assoc, Nat.add_comm 1]
    change (s.1, s.2 ++ (0 :: (List.range B).map g)) =
      (s.1, (s.2 ++ (0 :: (List.range b).map g)) ++ (more b B).map Nat.succ)
    rw [he, List.append_assoc, List.cons_append]

  -- Once locked, the head of the list survives every later successful run.
  let Locked (p : ℕ) (s : ℕ × List ℕ) :=
    0 < s.1 ∧ ∃ l : List ℕ, s.2 = p :: l ∧ 0 ∉ l
  have lock_step {p : ℕ} {s t : ℕ × List ℕ} (hs : Locked p s)
      (h : advance s = some t) : Locked p t := by
    obtain ⟨r,l⟩ := s
    obtain ⟨hr,q,hq,hz⟩ := hs
    change l = p :: q at hq
    subst l
    cases r with
    | zero => exact absurd hr (by simp)
    | succ r =>
      change (q[r]?).map (fun w => (w, p :: q.eraseIdx r)) = some t at h
      cases hv : q[r]? with
      | none => simp [hv] at h
      | some v =>
        simp only [hv, Option.map_some, Option.some.injEq] at h
        subst t
        have hpos : 0 < v := by
          apply Nat.pos_of_ne_zero
          intro h0
          exact hz (h0 ▸ List.mem_of_getElem? hv)
        exact ⟨hpos, _, rfl, fun hm => hz (List.mem_of_mem_eraseIdx hm)⟩
  have lock_run {p k : ℕ} {s t : ℕ × List ℕ} (hs : Locked p s)
      (h : run k s = some t) : Locked p t := by
    induction k generalizing s with
    | zero =>
      rw [run_zero, Option.some.injEq] at h
      exact h ▸ hs
    | succ k ih =>
      rw [run_succ] at h
      cases ha : advance s with
      | none => simp [ha] at h
      | some v =>
        rw [ha] at h
        exact ih (lock_step hs ha) h
  have lock_extend {p : ℕ} {s : ℕ × List ℕ} (z : List ℕ)
      (hs : Locked p s) : Locked p (extend s (z.map Nat.succ)) := by
    obtain ⟨hr,l,hl,hz⟩ := hs
    exact ⟨hr, l ++ z.map Nat.succ, by simp [extend,hl], by simp [hz]⟩
  have lock_later {p q i j : ℕ} {s u v : ℕ × List ℕ} (hij : i ≤ j)
      (hi : run i s = some u) (hj : run j s = some v)
      (hp : Locked p u) (hq : Locked q v) : p = q := by
    rw [← Nat.add_sub_of_le hij, run_add, hi] at hj
    have hpv : Locked p v := lock_run hp (k := j-i) hj
    obtain ⟨_,l,hl,_⟩ := hpv
    obtain ⟨_,m,hm,_⟩ := hq
    exact (List.cons.inj (hl.symm.trans hm)).1
  have agree {p q i j b c : ℕ} {s u v : ℕ × List ℕ}
      (hi : run i (cover s b) = some u) (hj : run j (cover s c) = some v)
      (hp : Locked p u) (hq : Locked q v) : p = q := by
    have h1 := run_extend ((more b (max b c)).map Nat.succ) hi
    have h2 := run_extend ((more c (max b c)).map Nat.succ) hj
    rw [← cover_more s (le_max_left b c)] at h1
    rw [← cover_more s (le_max_right b c)] at h2
    rcases le_total i j with h|h
    · exact lock_later h h1 h2 (lock_extend _ hp) (lock_extend _ hq)
    · exact (lock_later h h2 h1 (lock_extend _ hq) (lock_extend _ hp)).symm

  let Bounded (e : ℕ) (s : ℕ × List ℕ) :=
    s.1 ≤ e ∧ ∀ z ∈ s.2, z ≤ e
  have fits {e k : ℕ} {s : ℕ × List ℕ}
      (hs : Bounded e s) (hlen : e+k ≤ s.2.length) :
      ∃ u, run k s = some u ∧ Bounded e u ∧ s.2.length = u.2.length + k := by
    induction k generalizing s with
    | zero => exact ⟨s,rfl,hs,rfl⟩
    | succ k ih =>
      have hi : s.1 < s.2.length := by have := hs.1; omega
      let t := (s.2[s.1], s.2.eraseIdx s.1)
      have ht : Bounded e t :=
        ⟨hs.2 _ (List.mem_of_getElem (i := s.1) (h := hi) rfl), fun z hz => hs.2 z (List.mem_of_mem_eraseIdx hz)⟩
      have ha : advance s = some t := by
        simp only [advance, List.getElem?_eq_getElem hi, Option.map_some, t]
      have hl : e+k ≤ t.2.length := by
        change e+k ≤ (s.2.eraseIdx s.1).length
        rw [List.length_eraseIdx_of_lt hi]
        omega
      obtain ⟨u,hu,hb,hl'⟩ := ih ht hl
      refine ⟨u,by rw [run_succ, ha]; exact hu,hb,?_⟩
      change (s.2.eraseIdx s.1).length = u.2.length + k at hl'
      rw [List.length_eraseIdx_of_lt hi] at hl'
      omega
  have shrinks {k : ℕ} {s t : ℕ × List ℕ} (h : run k s = some t) :
      List.Sublist t.2 s.2 := by
    induction k generalizing s with
    | zero =>
      rw [run_zero, Option.some.injEq] at h
      subst t
      exact List.Sublist.refl _
    | succ k ih =>
      rw [run_succ] at h
      simp only [advance] at h
      cases hx : s.2[s.1]? with
      | none => simp [hx] at h
      | some x =>
        rw [hx] at h
        exact (ih (s := (x,s.2.eraseIdx s.1)) h).trans (List.eraseIdx_sublist _ _)
  have cleared {k t : ℕ} {s u v : ℕ × List ℕ}
      (hc : s.2.count 0 ≤ 1) (hu : run t s = some u)
      (hmark : u.2[u.1]? = some 0) (ht : t < k) (hv : run k s = some v) :
      0 ∉ v.2 := by
    let a := (0,u.2.eraseIdx u.1)
    have ha : advance u = some a := by simp [advance, hmark, a]
    have hz : 0 ∉ a.2 :=
      clear_mark hmark ((List.Sublist.count_le 0 (shrinks hu)).trans hc)
    have hlen : k = t + ((k-t-1)+1) := by omega
    rw [hlen, run_add, hu, Option.bind_some, run_succ, ha] at hv
    exact fun hm => hz ((shrinks (k := k-t-1) (s := a) hv).subset hm)

  -- Before the rank falls to one, the two initial entries are never touched.
  have restore {j z : ℕ} {s t : ℕ × List ℕ} (h : coast j s = some t) :
      run j (s.1, z :: 0 :: s.2) = some (t.1, z :: 0 :: t.2) := by
    induction j generalizing s with
    | zero =>
      change some s = some t at h
      rw [Option.some.injEq] at h
      subst t
      rfl
    | succ j ih =>
      change (shift s).bind (coast j) = some t at h
      obtain ⟨r,l⟩ := s
      rcases r with _|_|r
      · simp [shift] at h
      · simp [shift] at h
      · have hshift : shift (r+2,l) = (l[r]?).map (fun w => (w, l.eraseIdx r)) := by
          simp [shift]
        rw [hshift] at h
        cases hg : l[r]? with
        | none => simp [hg] at h
        | some w =>
          rw [hg] at h
          have ha : advance (r+2,z :: 0 :: l) = some (w,z :: 0 :: l.eraseIdx r) := by
            change (l[r]?).map (fun a => (a,z :: 0 :: l.eraseIdx r)) = _
            rw [hg]
            rfl
          change run (j+1) (r+2,z :: 0 :: l) = _
          rw [run_succ, ha]
          exact ih (s := (w,l.eraseIdx r)) h

  intro first last
  change ∀ e : ℕ, 256 ≤ e → ∃ (t : ℕ) (u : ℕ × List ℕ),
    t < 3*e-1 ∧ run t (cover (row e) (3*e)) = some u ∧
      (u.2[u.1]? = some 0 ∨ ∃ (z : ℕ) (l : List ℕ), u.2 = z :: 0 :: l) at first
  change ∀ e : ℕ, 256 ≤ e → ∀ t r z : ℕ, ∀ l : List ℕ,
    t < 3*e-1 → run t (cover (row e) (3*e)) = some (r, z :: 0 :: l) →
    ∃ (j : ℕ) (v : List ℕ), t+j < 3*e-1 ∧ coast j (r,l) = some (1,v) at last
  let Shape (e : ℕ) (s : ℕ × List ℕ) :=
    s.2.length = e-1 ∧ Bounded e s ∧ 0 ∉ s.2
  have window {e : ℕ} (he : 67 ≤ e) (hlen : (row e).2.length = e-1)
      (hb : Bounded e (row e)) :
      Bounded e (cover (row e) (3*e)) ∧
      ∃ v, run (3*e-1) (cover (row e) (3*e)) = some v ∧
        Bounded e v ∧ v.2.length = e+1 := by
    let w := cover (row e) (3*e)
    have hw : Bounded e w := by
      refine ⟨hb.1, ?_⟩
      intro q hq
      change q ∈ (row e).2 ++ 0 :: (List.range (3*e)).map (fun j => code (j+1)+1) at hq
      rcases List.mem_append.mp hq with h|h
      · exact hb.2 q h
      rcases List.mem_cons.mp h with rfl|h
      · omega
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      have hj' := List.mem_range.mp hj
      have hw' := OMA.R_oeis_a357993_R2_H2_R1.binary_weight_bound
        (j+1) e (by have := enough he; omega)
      unfold code
      omega
    have hl : e+1 + (3*e-1) = w.2.length := by
      simp only [w, cover, extend, List.length_append, List.length_cons, List.length_map,
        List.length_range, hlen]
      omega
    obtain ⟨v,hv,hbv,hlenv⟩ := fits (e := e) (k := 3*e-1) hw (by omega)
    exact ⟨hw,v,hv,hbv,by omega⟩

  let rowOK (e : ℕ) := ∃ v, run (3*e-1) (cover (row e) (3*e)) = some v ∧ 0 ∉ v.2
  let pack (l : List ℕ) := l.foldr (fun a w => a + 256*w) 0
  let ones (n : ℕ) := (256^n-1)/255
  let upper := pack ((List.range 765).map (fun j => (Nat.digits 2 (j+1)).sum - 1 + 1))
  let peek (w r : ℕ) := w / 256^r % 256
  let erase (w r : ℕ) := w % 256^r + 256^r * (w / 256^(r+1))
  let move (q : ℕ × ℕ) := (peek q.2 q.1, erase q.2 q.1)
  let fast (e : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ × ℕ) (s.1, s.2 + 256^e * (upper % 256^(3*e)))
      (fun _ q => move q) (3*e-1)
  let clean (n : ℕ) : ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ f w => w % 256 != 0 && f (w/256)) n
  let push (e : ℕ) (s : ℕ × ℕ) (p : ℕ) := (s.1+1, p + 256*(s.2 + ones (e-1)))
  let verify (e : ℕ) (s : ℕ × ℕ) (ps : List ℕ) : Bool :=
    ps.foldr (fun p (tail : ℕ → (ℕ × ℕ) → Bool) i q =>
      let v := fast i q
      (clean (i+1) v.2 && (move v).2 % 256 == p) && tail (i+1) (push i q p))
      (fun _ _ => true) e s
  let enc (s : ℕ × List ℕ) := (s.1, pack s.2)
  have pc (a : ℕ) (l : List ℕ) : pack (a :: l) = a + 256 * pack l := by rfl
  have pa (l t : List ℕ) : pack (l ++ t) = pack l + 256^l.length * pack t := by
    induction l with
    | nil => simp [pack]
    | cons a l ih =>
      rw [List.cons_append, pc, ih, pc, List.length_cons, pow_succ', Nat.mul_add,
        Nat.mul_assoc, Nat.add_assoc]
  have small {l : List ℕ} (hl : ∀ x ∈ l, x < 256) : pack l < 256^l.length := by
    induction l with
    | nil => decide
    | cons a l ih =>
      have := hl a (by simp)
      have := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      rw [pc, List.length_cons, pow_succ]
      omega
  have po (n : ℕ) : 256^n = 255 * ones n + 1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      have h : 256^(n+1)-1 = 255*(1+256*ones n) := by rw [pow_succ, ih]; omega
      have h' : ones (n+1) = 1+256*ones n := by
        unfold ones at h ⊢
        rw [h, Nat.mul_div_cancel_left _ (by decide : 0 < 255)]
      rw [h', pow_succ, ih]
      omega
  have raised_pack (l : List ℕ) : pack (l.map Nat.succ) = pack l + ones l.length := by
    induction l with
    | nil => decide
    | cons a l ih =>
      have h := po l.length
      have h' := po (l.length+1)
      rw [pow_succ] at h'
      rw [List.map_cons, pc, ih, pc, List.length_cons]
      omega
  have enc_push {s : ℕ × List ℕ} {e : ℕ} (hl : s.2.length = e-1) (p : ℕ) :
      enc (raised p s) = push e (enc s) p := by
    simp only [enc, raised, push, pc, raised_pack]
    rw [hl]
  -- Split at the requested index. The lower part is unchanged and the
  -- higher part shifts one byte to the right.
  have enc_move {s t : ℕ × List ℕ} (hs : ∀ x ∈ s.2, x < 256)
      (h : advance s = some t) : move (enc s) = enc t := by
    obtain ⟨r,l⟩ := s
    change ∀ x ∈ l, x < 256 at hs
    simp only [advance] at h
    cases hx : l[r]? with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, Option.map_some, Option.some.injEq] at h
      subst t
      obtain ⟨hr,he⟩ := List.getElem?_eq_some_iff.mp hx
      let a := l.take r
      let b := l.drop (r+1)
      have hx' : x < 256 := hs _ (List.mem_of_getElem? hx)
      have la : a.length = r := by simp [a, List.length_take, Nat.min_eq_left hr.le]
      have ha : pack a < 256^r := by
        have := small (l := a) (fun z hz => hs z ((List.take_sublist r l).subset hz))
        rwa [la] at this
      have split : pack l = pack a + 256^r * (x + 256 * pack b) := by
        have decomp : l = a ++ x :: b := by
          have ht := List.take_append_drop r l
          rw [List.drop_eq_getElem_cons hr, he] at ht
          exact ht.symm
        exact (congrArg pack decomp).trans (by rw [pa, pc, la])
      have hd : pack l / 256^r = x + 256*pack b := by
        rw [split, Nat.add_mul_div_left _ _ (by positivity : 0 < 256^r),
          Nat.div_eq_of_lt ha, zero_add]
      have hm : pack l % 256^r = pack a := by
        rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      change (peek (pack l) r, erase (pack l) r) = (x,pack (l.eraseIdx r))
      apply Prod.ext
      · change pack l / 256^r % 256 = _
        rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']
      · change pack l % 256^r + 256^r * (pack l / 256^(r+1)) = pack (l.eraseIdx r)
        rw [hm, pow_succ, ← Nat.div_div_eq_div_mul, hd,
          Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt hx', zero_add,
          List.eraseIdx_eq_take_drop_succ]
        change pack a + 256^r * pack b = pack (a ++ b)
        rw [pa, la]
  have enc_run {k : ℕ} {s t : ℕ × List ℕ} (hs : ∀ x ∈ s.2, x < 256)
      (h : run k s = some t) :
      Nat.rec (motive := fun _ => ℕ × ℕ) (enc s) (fun _ q => move q) k = enc t := by
    induction k generalizing t with
    | zero =>
      rw [run_zero, Option.some.injEq] at h
      subst t
      rfl
    | succ k ih =>
      rw [run_add k 1 s] at h
      cases hv : run k s with
      | none => simp [hv] at h
      | some v =>
        rw [hv, Option.bind_some] at h
        have hstep : run 1 v = advance v := by
          change (advance v).bind some = advance v
          simp
        rw [hstep] at h
        change move (Nat.rec (motive := fun _ => ℕ × ℕ) (enc s) (fun _ q => move q) k) = enc t
        rw [ih hv]
        exact enc_move (fun z hz => hs z ((shrinks hv).subset hz)) h
  have read_head {l : List ℕ} (hl : ∀ z ∈ l, z < 256) :
      pack l % 256 = l.headD 0 := by
    cases l with
    | nil => rfl
    | cons a l =>
      rw [pc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hl a (by simp))]
      rfl
  have clean_ok {l : List ℕ} (hl : ∀ z ∈ l, z < 256)
      (h : clean l.length (pack l) = true) : 0 ∉ l := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := hl a (by simp)
      rw [pc, List.length_cons] at h
      change ((a+256*pack l) % 256 != 0 && clean l.length ((a+256*pack l)/256)) = true at h
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt ha, zero_add, Bool.and_eq_true] at h
      have hn : a ≠ 0 := by simpa using h.1
      have ht := ih (fun z hz => hl z (List.mem_cons_of_mem a hz)) h.2
      simp [ht, Ne.symm hn]
  have enc_cover {s : ℕ × List ℕ} {e : ℕ} (he : 67 ≤ e) (he' : e ≤ 255)
      (hl : s.2.length = e-1) :
      enc (cover s (3*e)) = (s.1, pack s.2 + 256^e * (upper % 256^(3*e))) := by
    let d := fun j : ℕ => code (j+1)+1
    let u := (List.range (3*e)).map d
    have hu : u.length = 3*e := by simp [u]
    have hm : ∀ x ∈ u, x < 256 := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      have hj' := List.mem_range.mp hj
      have hh := OMA.R_oeis_a357993_R2_H2_R1.binary_weight_bound
        (j+1) e (by have := enough he; omega)
      dsimp [d,code]
      omega
    have hu' := small hm
    rw [hu] at hu'
    have hmod : upper % 256^(3*e) = pack u := by
      change pack ((List.range 765).map d) % 256^(3*e) = pack u
      rw [show 765 = 3*e+(765-3*e) by omega, List.range_add, List.map_append, pa,
        List.length_map, List.length_range, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hu'
    rw [hmod]
    change (s.1, pack (s.2 ++ 0 :: u)) = _
    rw [pa, pc, zero_add, hl, ← Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
  -- Check each proposed first entry before using it to build the next row.
  have pass (ps : List ℕ) (e : ℕ) (he : 67 ≤ e) (hi : e+ps.length ≤ 256)
      (hlen : (row e).2.length = e-1) (hb : Bounded e (row e))
      (h : verify e (enc (row e)) ps = true) :
      ∀ i, e ≤ i → i < e+ps.length → rowOK i := by
    induction ps generalizing e with
    | nil => intro i h1 h2; simp at h2; omega
    | cons p ps ih =>
      simp only [List.length_cons] at hi ⊢
      have he' : e ≤ 255 := by omega
      let w := cover (row e) (3*e)
      obtain ⟨hw,v,hv,hbv,lv⟩ := window he hlen hb
      have hfast : fast e (enc (row e)) = enc v := by
        have hres := enc_run (s := w) (fun x hx => Nat.lt_succ_of_le ((hw.2 x hx).trans he')) hv
        unfold w at hres
        rw [enc_cover he he' hlen] at hres
        exact hres
      change ((clean (e+1) (fast e (enc (row e))).2 &&
        (move (fast e (enc (row e)))).2 % 256 == p) &&
        verify (e+1) (push e (enc (row e)) p) ps) = true at h
      rw [hfast, Bool.and_eq_true, Bool.and_eq_true] at h
      have hlv : ∀ x ∈ v.2, x < 256 := fun x hx => Nat.lt_succ_of_le ((hbv.2 x hx).trans he')
      have hh : clean (e+1) (pack v.2) = true := h.1.1
      rw [← lv] at hh
      have hz := clean_ok hlv hh
      intro i hlo hhi
      by_cases eq : i = e
      · subst i
        exact ⟨v,hv,hz⟩
      have hidx : v.1 < v.2.length := by have := hbv.1; omega
      let a := v.2[v.1]
      let l := v.2.eraseIdx v.1
      have ha : advance v = some (a,l) := by
        simp only [advance, List.getElem?_eq_getElem hidx, Option.map_some, a, l]
      have ph : (move (enc v)).2 % 256 = p := eq_of_beq h.1.2
      rw [enc_move hlv ha] at ph
      change pack l % 256 = p at ph
      have hsub : ∀ x ∈ l, x ∈ v.2 := fun _ hx => List.mem_of_mem_eraseIdx hx
      rw [read_head (fun z hz => hlv z (hsub z hz))] at ph
      have hpl : p ≤ e := by
        have hl' : ∀ z ∈ l, z ≤ e := fun z hz => hbv.2 z (hsub z hz)
        rw [← ph]
        generalize l = m at hl' ⊢
        cases m with
        | nil => exact Nat.zero_le _
        | cons x xs => exact hl' x (by simp)
      have hfinal : run (3*e) (cover (row e) (3*e)) = some (a,l) := by
        have h := run_add (3*e-1) 1 (cover (row e) (3*e))
        rw [show 3*e-1+1 = 3*e by omega, hv, Option.bind_some] at h
        refine h.trans ?_
        change (advance v).bind (run 0) = _
        simp only [ha, Option.bind_some, run_zero]
      have change_row : row (e+1) = raised p (row e) := by
        have he' : row (e+1) = evolve (e-67) (row e) := by
          unfold row
          rw [show e+1-67 = (e-67)+1 by omega]
        rw [he']
        simp only [evolve, Nat.add_sub_of_le he, hfinal, Option.getD_some, ph]
      have hl' : (row (e+1)).2.length = e+1-1 := by
        rw [change_row]
        simp only [raised, List.length_cons, List.length_map, hlen]
        omega
      have hb' : Bounded (e+1) (row (e+1)) := by
        rw [change_row]
        refine ⟨Nat.succ_le_succ hb.1,?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with h|h
        · exact h.symm ▸ Nat.le_succ_of_le hpl
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
          exact Nat.succ_le_succ (hb.2 j hj)
      have hvf : verify (e+1) (enc (row (e+1))) ps = true := by
        rw [change_row, enc_push hlen]
        exact h.2
      exact ih (e+1) (by omega) (by omega) hl' hb' hvf i (by omega) (by omega)
  have finite : ∀ i, 67 ≤ i → i < 256 → rowOK i := by
    have cert : ∃ ps : List ℕ, ps.length = 189 ∧ verify 67 (enc (row 67)) ps = true :=
      packed_cert
    obtain ⟨ps, hps, hh⟩ := cert
    have hb : Bounded 67 (row 67) := by
      change Bounded 67 start
      dsimp only [Bounded, start]
      decide
    have result := pass ps 67 le_rfl (by omega) (by rfl) hb hh
    rw [hps] at result
    exact result


  have hit {e : ℕ} (he : 67 ≤ e) (hs : Shape e (row e)) :
      ∃ v, run (3*e-1) (cover (row e) (3*e)) = some v ∧
        0 ∉ v.2 ∧ Bounded e v ∧ e+1 ≤ v.2.length := by
    let w := cover (row e) (3*e)
    obtain ⟨hlen,hb,hz⟩ := hs
    have hc : w.2.count 0 ≤ 1 := by
      have hpos : 0 ∉ (List.range (3*e)).map (fun j => code (j+1)+1) := by simp
      simp [w, cover, extend, List.count_eq_zero.mpr hz, List.count_eq_zero.mpr hpos]
    obtain ⟨_,v,hv,hbv,hlenv⟩ := window he hlen hb
    refine ⟨v,hv,?_,hbv,hlenv.ge⟩
    by_cases low : e < 256
    · obtain ⟨v',hv',hz'⟩ := finite e he low
      have eqv : v = v' := Option.some.inj (hv.symm.trans hv')
      rw [eqv]
      exact hz'
    have high : 256 ≤ e := by omega
    obtain ⟨t,u,ht,hu,h⟩ := first e high
    rcases h with hd|⟨z,l,hfront⟩
    · exact cleared hc hu hd ht hv
    · obtain ⟨r,ls⟩ := u
      change ls = z :: 0 :: l at hfront
      subst ls
      obtain ⟨j,q,hj,hq⟩ := last e high t r z l ht hu
      have had : run (t+j) w = some (1,z :: 0 :: q) := by
        rw [run_add, show run t w = _ from hu, Option.bind_some]
        exact restore (z := z) hq
      exact cleared hc had rfl hj hv

  -- Extend either finite calculation only for the comparison. The chosen
  -- row itself always uses exactly 3e positive offsets.
  have next_row {e : ℕ} (he : 67 ≤ e) (hs : Shape e (row e)) :
      Shape (e+1) (row (e+1)) ∧
      ∀ (k b p : ℕ) (u : ℕ × List ℕ),
        run k (cover (row e) b) = some (raised p u) →
        row (e+1) = raised p (row e) := by
    obtain ⟨v,hv,hz,hb,hl⟩ := hit he hs
    have hi : v.1 < v.2.length := by have := hb.1; omega
    let a := v.2[v.1]
    have ha : a ∈ v.2 := List.mem_of_getElem (i := v.1) (h := hi) rfl
    have hp : 0 < a := Nat.pos_of_ne_zero (fun h => hz (h ▸ ha))
    let l := v.2.eraseIdx v.1
    have hl' : e ≤ l.length := by
      unfold l
      rw [List.length_eraseIdx_of_lt hi]
      omega
    have ha' : advance v = some (a,l) := by
      simp only [advance, List.getElem?_eq_getElem hi, Option.map_some, a, l]
    have hfinal : run (3*e) (cover (row e) (3*e)) = some (a,l) := by
      have h := run_add (3*e-1) 1 (cover (row e) (3*e))
      rw [show 3*e-1+1 = 3*e by omega, hv, Option.bind_some] at h
      refine h.trans ?_
      change (advance v).bind (run 0) = _
      simp only [ha', Option.bind_some, run_zero]
    have pos : 0 ∉ l := fun h => hz (List.mem_of_mem_eraseIdx h)
    obtain ⟨p,m,hpm⟩ : ∃ p m, l = p :: m := by
      cases hl0 : l with
      | nil => rw [hl0, List.length_nil] at hl'; omega
      | cons p m => exact ⟨p,m,rfl⟩
    have hmark : p ∈ v.2 := by
      apply List.mem_of_mem_eraseIdx (i := v.1)
      change p ∈ l
      rw [hpm]
      simp
    have hpos : 0 ∉ p :: m := hpm ▸ pos
    have lock : Locked p (a,l) :=
      ⟨hp,m,hpm,fun h => hpos (List.mem_cons_of_mem p h)⟩
    have change_row : row (e+1) = raised p (row e) := by
      have he' : row (e+1) = evolve (e-67) (row e) := by
        unfold row
        rw [show e+1-67 = (e-67)+1 by omega]
      rw [he']
      simp only [evolve, Nat.add_sub_of_le he, hfinal, Option.getD_some, hpm, List.headD_cons]
    constructor
    · rw [change_row]
      obtain ⟨hlen,hb',hz'⟩ := hs
      refine ⟨?_,⟨Nat.succ_le_succ hb'.1,?_⟩,?_⟩
      · simp only [raised, List.length_cons, List.length_map, hlen]
        omega
      · intro q hq
        rcases List.mem_cons.mp hq with h|h
        · exact h.symm ▸ Nat.le_succ_of_le (hb.2 p hmark)
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
          exact Nat.succ_le_succ (hb'.2 j hj)
      · have hn : p ≠ 0 := fun h => hz (h ▸ hmark)
        simp [raised, Ne.symm hn]
    · intro k b q u h
      have lq : Locked q (raised q u) := ⟨Nat.succ_pos _,_,rfl,by simp⟩
      rw [change_row, agree hfinal h lock lq]

  intro e s he init paired
  have shadow (i : ℕ) (hi : 67 ≤ i) (hle : i ≤ e) : Shape i (row i) ∧ s i = row i := by
    induction i, hi using Nat.le_induction with
    | base =>
      constructor
      · change Shape 67 start
        dsimp only [Shape, Bounded, start]
        decide
      · exact init
    | succ i hi ih =>
      obtain ⟨hs,heq⟩ := ih (by omega)
      obtain ⟨hn,hstep⟩ := next_row hi hs
      obtain ⟨t,b,p,u,_,_,_,_,_,hsync,hnew⟩ := paired i hi (by omega)
      rw [heq] at hsync hnew
      exact ⟨hn,hnew.trans (hstep (i+t-1) b p u hsync).symm⟩
  obtain ⟨hs,hse⟩ := shadow e he le_rfl
  obtain ⟨v,hv,hz,_⟩ := hit he hs
  rw [hse]
  exact ⟨3*e,v,enough he,hv,hz⟩

end OMA.R_oeis_a357993_R2_H2_R1_H2_R1
