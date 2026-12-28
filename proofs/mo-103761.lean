import OMAStatements.S_mo_103761
import Mathlib

-- Problem: mo-103761
-- Upstream: https://mathoverflow.net/questions/103761
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_103761

open OMA.S_mo_103761

theorem iter_mono (f : Nat → Nat) (h : ∀ n, 1 ≤ n → n < f n) (n : Nat) :
    Monotone (iterFn f · n) :=
  monotone_nat_of_le_succ fun k => by
    have := h (iterFn f k n)
    show _ ≤ f _
    omega

theorem fgh_gt : ∀ a n, 1 ≤ n → n < fgh a n
  | .zero, n, _ => n.lt_succ_self
  | .succ a, n, h => (fgh_gt a n h).trans_le (iter_mono _ (fgh_gt a) n h)
  | .lim g, n, h => fgh_gt (g n) n h

theorem iter_one (n : Nat) : ∀ k, iterFn (fgh (ordNat 0)) k n = n + k
  | 0 => rfl
  | k+1 => congrArg (·+1) (iter_one n k)

theorem fgh_one (n : Nat) : fgh (ordNat 1) n = 2*n :=
  (iter_one n n).trans (two_mul n).symm

theorem iter_two (n : Nat) : ∀ k, iterFn (fgh (ordNat 1)) k n = 2^k*n
  | 0 => (one_mul n).symm
  | k+1 => by rw [iterFn, iter_two n k, fgh_one, pow_succ', mul_assoc]

theorem growth : part1_fgh_growth :=
  ⟨fun _ => rfl, fgh_one, fun n => iter_two n n, fun _ => rfl, fgh_gt,
    fun a n h => iter_mono _ (fgh_gt a) n h,
    fun a n h =>
      (fgh_gt a _ (Nat.zero_lt_of_lt (fgh_gt a n (Nat.zero_lt_of_lt h)))).trans_le
        (iter_mono _ (fgh_gt a) n h),
    fun _ h => ⟨fgh_gt _ _ h, fgh_gt _ _ h⟩⟩

theorem ones_write (t : Tape) (b : Bool) (d : Dir) :
    tapeOnes (writeAndMove t b d) ≤ tapeOnes t + 1 := by
  rcases t with ⟨_|⟨_|_,_⟩,c,_|⟨_|_,_⟩⟩ <;> cases d <;> cases b <;> cases c <;>
    simp [writeAndMove, moveLeft, moveRight, tapeOnes, listOnes] <;> omega

theorem ones_steps (M : TM) (out : Tape) :
    ∀ t c, haltsAt M t c out → tapeOnes out ≤ t + tapeOnes c.tape
  | 0, _, ⟨_, e⟩ => e ▸ Nat.le_add_left _ _
  | t+1, c, h => by
    rcases e : M.trans c.state c.tape.cur with _|⟨q,b,d⟩ <;> simp only [haltsAt, step, e] at h
    have := ones_steps M out t _ h
    have := ones_write c.tape b d
    dsimp only at *
    omega

theorem lift_halts (M : TM) (m : Nat) (out : Tape) : ∀ t q tape, haltsAt M t ⟨q,tape⟩ out →
    haltsAt (composePrefix M m) t ⟨q.castAdd m, tape⟩ out
  | 0, q, tape, h => by simp_all [haltsAt, composePrefix]
  | t+1, q, tape, h => by
    rcases e : M.trans q tape.cur with _|⟨q',b,d⟩ <;> simp [haltsAt, step, composePrefix, e] at h ⊢
    exact lift_halts M m out t _ _ h

theorem prefix_halts (M : TM) (m : Nat) (out : Tape)
    (h : ∃ t, haltsAt M t ⟨M.start, unaryTape m⟩ out) :
    ∃ t, haltsAt (composePrefix M m) t ⟨(composePrefix M m).start, unaryTape 0⟩ out := by
  have aux : ∀ k j, j+k = m → ∃ t, haltsAt (composePrefix M m) t
      ⟨if h : M.states+j < M.states+m then ⟨_,h⟩ else M.start.castAdd m, unaryTape j⟩ out := by
    intro k
    induction k with
    | zero =>
      rintro j rfl
      simpa using h.imp fun _ => lift_halts M _ out _ _ _
    | succ k ih =>
      intro j e
      obtain ⟨t, ht⟩ := ih (j+1) (by omega)
      refine ⟨t+1, ?_⟩
      have : j < m := by omega
      by_cases h' : j+1 < m <;> simp [haltsAt, step, composePrefix, this, h', unaryTape, Nat.add_assoc] at ht ⊢ <;>
        exact ht
  cases m <;> simpa [composePrefix] using aux _ 0 (Nat.zero_add _)

theorem bridge : part2_tm_bb_bridge :=
  ⟨fun M t out => ones_steps M out t _, fun a M h m =>
    let ⟨t, out, ht, ho⟩ := h m
    let ⟨T, hT⟩ := prefix_halts M m out ⟨t, ht⟩
    have hle : fgh a m ≤ T := ho ▸ ones_steps _ _ _ _ hT
    ⟨rfl, ⟨T,out,hT,ho,hle⟩, fun _ hb => ho ▸ hb _ rfl _ _ hT,
      fun _ hb => hle.trans (hb _ rfl _ _ hT)⟩⟩

theorem ones_rep (n : Nat) (b : Bool) : listOnes (List.replicate n b) = if b then n else 0 := by
  induction n <;> cases b <;> simp [List.replicate_succ, listOnes, *]

theorem f0_computes : tmComputes tmF0 (fgh (ordNat 0)) := fun n =>
  ⟨1, _, ⟨rfl, rfl⟩, by
    cases n <;> simp [unaryTape, writeAndMove, moveRight, tapeOnes, listOnes, ones_rep,
      List.replicate_succ, ordNat, fgh] <;> omega⟩

def Good (n : Nat) (c : Config tmF1) : Prop := ∃ t out, haltsAt tmF1 t c out ∧ tapeOnes out = n

def R (q : Fin 8) (l r : List Bool) : Config tmF1 := ⟨q,l,r.headI,r.tail⟩

def L (q : Fin 8) (l r : List Bool) : Config tmF1 := ⟨q,l.tail,l.headI,r⟩

theorem goR {q q' b w l r n} (h : tmF1.trans q b = some (q',w,.R)) :
    Good n (R q' (w::l) r) → Good n ⟨q,l,b,r⟩
  | ⟨t,o,ht,ho⟩ => ⟨t+1,o,by simp only [haltsAt,step,h]; cases r <;> exact ht,ho⟩

theorem goL {q q' b w l r n} (h : tmF1.trans q b = some (q',w,.L)) :
    Good n (L q' l (w::r)) → Good n ⟨q,l,b,r⟩
  | ⟨t,o,ht,ho⟩ => ⟨t+1,o,by simp only [haltsAt,step,h]; cases l <;> exact ht,ho⟩

theorem scanR (q : Fin 8) (h : tmF1.trans q true = some (q,true,.R)) (n : Nat) (r : List Bool) :
    ∀ k l, Good n (R q (List.replicate k true ++ l) r) → Good n (R q l (List.replicate k true ++ r))
  | 0, _, g => g
  | k+1, _, g => goR h (scanR q h n r k _ (by rwa [List.append_cons, ← List.replicate_succ']))

theorem scanL (q : Fin 8) (h : tmF1.trans q true = some (q,true,.L)) (n : Nat) (l : List Bool) :
    ∀ k r, Good n (L q l (List.replicate k true ++ r)) → Good n (L q (List.replicate k true ++ l) r)
  | 0, _, g => g
  | k+1, _, g => goL h (scanL q h n l k _ (by rwa [List.append_cons, ← List.replicate_succ']))

theorem run : ∀ n z k tail, (∀ q l, R q l tail = ⟨q,l,false,List.replicate k true⟩) →
    Good (2*n+k) (R 1 (List.replicate z false) (List.replicate n true ++ tail))
  | 0, z, k, tail, h => by
    simp [h]
    exact ⟨0, _, ⟨rfl, rfl⟩, by simp [tapeOnes, ones_rep]⟩
  | n+1, z, k, tail, h => by
    rw [show 2*(n+1)+k = 2*n+(k+2) by omega]
    refine goR rfl (scanR 2 rfl _ _ n _ ?_)
    rw [h]
    refine goR rfl ?_
    rw [← List.append_nil (List.replicate k true)]
    refine scanR 3 rfl _ _ k _ (goR rfl (goL rfl (scanL 5 rfl _ _ (k+1) [true] ?_)))
    rw [← List.replicate_succ']
    have := run n (z+1) (k+2) (false::List.replicate (k+2) true) fun _ _ => rfl
    cases n with
    | zero => exact goL rfl (goR rfl this)
    | succ n =>
      refine goL rfl (goL rfl (scanL 7 rfl _ _ n _ (goR rfl ?_)))
      rwa [List.append_cons, ← List.replicate_succ']

theorem f1_computes : tmComputes tmF1 (fgh (ordNat 1)) := fun n => by
  have := run n 1 0 [] fun _ _ => rfl
  rw [List.append_nil] at this
  rw [fgh_one]
  exact goR rfl this

theorem loop_no_halt : ∀ t c out, ¬ haltsAt tmLoop t c out
  | 0, _, _, ⟨h, _⟩ => nomatch h
  | t+1, _, _, h => loop_no_halt t _ _ h

theorem witnesses : part3_witnesses := by
  have h1 := fun m => (bridge.2 _ _ f1_computes m).2.2
  simp only [fgh_one] at h1
  exact ⟨rfl, f0_computes, rfl, f1_computes,
    fun m h => Nat.not_succ_le_self m ((bridge.2 _ _ f0_computes m).2.2.2 m h),
    fun m _ h => by have := (h1 m).2 _ h; omega,
    fun m _ h => by have := (h1 m).1 _ h; omega,
    rfl, fun t _ => loop_no_halt t _ _⟩

end OMA.Aux_mo_103761

theorem OMA.solution : type_of% @OMA.S_mo_103761.main := by
  exact ⟨OMA.Aux_mo_103761.growth, OMA.Aux_mo_103761.bridge, OMA.Aux_mo_103761.witnesses⟩
