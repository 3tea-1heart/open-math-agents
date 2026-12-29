import OMAReductions.R_wp_first_move_advantage_in_chess_R1
import Mathlib

-- Reduction wp-first-move-advantage-in-chess.R1.H2.R1 of step wp-first-move-advantage-in-chess.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_wp_first_move_advantage_in_chess_R1_H2_R1

open OMA.S_wp_first_move_advantage_in_chess

-- A finite calculation using sets of positions only.
-- The four tests address 4, 4, 8 and 4 first moves respectively.
-- In a step, Z is used on a pawn move or capture and Y on a quiet move.
-- A phase consists of 100 such steps with the same Z. At its quiet
-- boundary Black must avoid mate and can claim. A quiet move reaching
-- that boundary on White's turn can instead be announced by Black.
-- Each reset costs at least one of the initial 128 units. Thus the
-- arbitrary outer seed is never queried along a legal reset from a
-- position with no units. No repetition or dead-position oracle is
-- needed for these sufficient tests. Full game histories reappear only
-- when constructing the region required by the parent reduction.
-- Credit for the earlier board descent and pawn screen arguments goes
-- to @winsid96 in wp-first-move-advantage-in-chess.R2.H2.R1.

-- Pawn moves opening the diagonal of the bishop on f1.
def H1 : Prop :=
  let base : Set Position := {p | p.turn = .black → ¬ Checkmate p}
  let step := fun Z Y : Set Position => {p | p ∈ base ∧
    let good := fun m : Move => play p m ∈
      (if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then Z else Y)
    (p.turn = .black → (∃ m, Legal p m) → ∃ m, Legal p m ∧ good m) ∧
    (p.turn = .white → ∀ m, Legal p m → good m)}
  let phase := fun Z => (step Z)^[100] base
  ∀ i j : Fin 8, (i = 4 ∨ i = 6) → (j = 2 ∨ j = 3) →
    play initial.pos ⟨(i,1),(i,j),none⟩ ∈ phase^[128] Set.univ

-- Pawn moves opening the diagonal of the bishop on c1.
def H2 : Prop :=
  let base : Set Position := {p | p.turn = .black → ¬ Checkmate p}
  let step := fun Z Y : Set Position => {p | p ∈ base ∧
    let good := fun m : Move => play p m ∈
      (if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then Z else Y)
    (p.turn = .black → (∃ m, Legal p m) → ∃ m, Legal p m ∧ good m) ∧
    (p.turn = .white → ∀ m, Legal p m → good m)}
  let phase := fun Z => (step Z)^[100] base
  ∀ i j : Fin 8, (i = 1 ∨ i = 3) → (j = 2 ∨ j = 3) →
    play initial.pos ⟨(i,1),(i,j),none⟩ ∈ phase^[128] Set.univ

-- Pawn moves leaving both bishops blocked.
def H3 : Prop :=
  let base : Set Position := {p | p.turn = .black → ¬ Checkmate p}
  let step := fun Z Y : Set Position => {p | p ∈ base ∧
    let good := fun m : Move => play p m ∈
      (if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then Z else Y)
    (p.turn = .black → (∃ m, Legal p m) → ∃ m, Legal p m ∧ good m) ∧
    (p.turn = .white → ∀ m, Legal p m → good m)}
  let phase := fun Z => (step Z)^[100] base
  ∀ i j : Fin 8, (i = 0 ∨ i = 2 ∨ i = 5 ∨ i = 7) → (j = 2 ∨ j = 3) →
    play initial.pos ⟨(i,1),(i,j),none⟩ ∈ phase^[128] Set.univ

-- Knight moves. The first quiet ply has already been used.
def H4 : Prop :=
  let base : Set Position := {p | p.turn = .black → ¬ Checkmate p}
  let step := fun Z Y : Set Position => {p | p ∈ base ∧
    let good := fun m : Move => play p m ∈
      (if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then Z else Y)
    (p.turn = .black → (∃ m, Legal p m) → ∃ m, Legal p m ∧ good m) ∧
    (p.turn = .white → ∀ m, Legal p m → good m)}
  let phase := fun Z => (step Z)^[100] base
  ∀ i j : Fin 8, (i = 1 ∨ i = 6) → fileDist (i,0) (j,2) = 1 →
    play initial.pos ⟨(i,0),(j,2),none⟩ ∈ (step (phase^[128] Set.univ))^[99] base

-- Count every piece and the remaining ranks of every pawn.
section Weight

variable (w : Square → Option Piece → ℕ)

theorem update_total (b : Board) (a : Square) (x : Option Piece) :
    (∑ s, w s (Function.update b a x s)) + w a (b a) =
      (∑ s, w s (b s)) + w a x := by
  have h : ∑ s ∈ Finset.univ.erase a, w s (Function.update b a x s) =
      ∑ s ∈ Finset.univ.erase a, w s (b s) := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ (fun s => w s (b s)) (Finset.mem_univ a)]
  rw [Function.update_self, h]
  omega

variable (empty : ∀ a, w a none = 0)
  (units : ∀ a pc, pc.kind ≠ Kind.pawn → w a (some pc) = 1)
  (pawns : ∀ a c, w a (some ⟨c, .pawn⟩) =
    1 + if c = .white then 7 - a.2.val else a.2.val)

include empty units pawns in
theorem initial_weight : (∑ s, w s (initialBoard s)) = 128 := by
  have v : ∀ s, w s (initialBoard s) =
      (if s.2 = 0 ∨ s.2 = 7 then 1 else if s.2 = 1 ∨ s.2 = 6 then 7 else 0) := by
    rintro ⟨i,j⟩
    have k : (backRank i) ≠ .pawn := by fin_cases i <;> decide
    fin_cases j <;> simp [initialBoard, empty, pawns] <;> exact units _ _ k
  rw [Finset.sum_congr rfl (fun s _ => v s), Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ]

include units pawns in
theorem pawn_decreases {p : Position} {m : Move} (h : PawnMove p m) :
    w m.dst (some (match m.promotion with
      | some k => ⟨p.turn, k⟩
      | none => ⟨p.turn, .pawn⟩)) < w m.src (some ⟨p.turn, .pawn⟩) := by
  have forwardMove : (p.turn = .white ∧ m.src.2.val < m.dst.2.val) ∨
      (p.turn = .black ∧ m.dst.2.val < m.src.2.val) := by
    rcases h.1 with h | h | h
    · have e := h.2.1
      cases ht : p.turn <;> simp [ht, rankOf, forward] at e ⊢ <;> omega
    · have e := h.2.2.1
      cases ht : p.turn <;> simp [ht, rankOf, forward] at e ⊢ <;> omega
    · have e := h.1.2
      cases ht : p.turn <;> simp [ht, rankOf, forward] at e ⊢ <;> omega
  have prom := h.2
  cases he : m.promotion with
  | none =>
    simp only [pawns]
    rcases forwardMove with ⟨hw, _⟩ | ⟨hb, _⟩ <;> simp [*]
    omega
  | some k =>
    have nonpawn : k ≠ .pawn := by
      intro eq
      subst k
      simp [he] at prom
    rw [units _ _ nonpawn, pawns]
    rcases forwardMove with ⟨hw, _⟩ | ⟨hb, _⟩ <;> simp [*] <;> omega

include units pawns in
theorem positive_cost (s : Square) (x : Option Piece) (h : x ≠ none) : 0 < w s x := by
  obtain _ | ⟨c, k⟩ := x
  · contradiction
  by_cases he : k = .pawn
  · subst k
    rw [pawns]
    omega
  · rw [units _ _ he]
    decide

include empty units in
theorem slide_rook (b : Board) (a d : Square) (c : Color)
    (src : b a = some ⟨c, .rook⟩) :
    (∑ s, w s (Function.update (Function.update b a none) d (some ⟨c, .rook⟩) s)) ≤
      ∑ s, w s (b s) := by
  have h := update_total w b a none
  have k := update_total w (Function.update b a none) d (some ⟨c, .rook⟩)
  have rook : ∀ s, w s (some ⟨c, .rook⟩) = 1 := fun s => units _ _ (by simp)
  rw [src, rook, empty] at h
  rw [rook] at k
  omega

include empty units pawns in
theorem transfer (p : Position) (m : Move) (h : PseudoLegal p m) :
    let x := (p.board m.src).map fun pc =>
      match m.promotion with
      | some k => (⟨pc.color,k⟩ : Piece)
      | none => pc
    let b := Function.update (Function.update p.board m.src none) m.dst x
    (∑ s, w s (b s)) ≤ (∑ s, w s (p.board s)) ∧
      (p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none →
        (∑ s, w s (b s)) < ∑ s, w s (p.board s)) := by
  intro x b
  obtain ⟨pc, src, color, dest, rule⟩ := h
  have ne : m.dst ≠ m.src := by
    intro eq
    exact dest pc (eq.symm ▸ src) color
  have out := update_total w p.board m.src none
  rw [src, empty] at out
  have into := update_total w (Function.update p.board m.src none) m.dst x
  rw [Function.update_of_ne ne] at into
  change (∑ s, w s (b s)) + w m.dst (p.board m.dst) = _ at into
  split at rule
  next hk =>
    have eq : pc = ⟨p.turn,.pawn⟩ := by cases pc; simp_all
    have decrease := pawn_decreases w units pawns rule
    have key : w m.dst x < w m.src (some pc) := by
      simpa only [x, src, eq, Option.map_some] using decrease
    constructor
    · omega
    · intro
      omega
  next hk =>
    have hold : x = some pc := by simp [x, src, rule.1]
    rw [hold, units _ _ hk] at into
    rw [units _ _ hk] at out
    refine ⟨by omega, ?_⟩
    rintro (pawn | hit)
    · rw [src] at pawn
      exact (hk (congrArg Piece.kind (Option.some.inj pawn))).elim
    · have := positive_cost w units pawns m.dst _ hit
      omega

theorem castling_rook_present (p : Position) (m : Move) (h : PseudoLegal p m)
    (king : p.board m.src = some ⟨p.turn, .king⟩)
    (start : m.src = (4, homeRank p.turn)) :
    (m.dst = (6, homeRank p.turn) →
      p.board (7, homeRank p.turn) = some ⟨p.turn, .rook⟩) ∧
    (m.dst = (2, homeRank p.turn) →
      p.board (0, homeRank p.turn) = some ⟨p.turn, .rook⟩) := by
  obtain ⟨pc, src, _, _, move⟩ := h
  have eq : pc = ⟨p.turn, .king⟩ := Option.some.inj (src.symm.trans king)
  subst pc
  simp only [Reaches, reduceCtorEq, ↓reduceIte, true_and] at move
  rcases move.2 with step | short | long
  · constructor <;> intro dst <;>
      have jump := step.2.1 <;> rw [start, dst] at jump <;>
      norm_num [fileDist, fileOf] at jump
  · exact ⟨fun _ => short.2.2.2.2.1,
      fun h => False.elim (by have := short.2.1.symm.trans h; simp at this)⟩
  · exact ⟨fun h => False.elim (by have := long.2.1.symm.trans h; simp at this),
      fun _ => long.2.2.2.2.1⟩

include empty units pawns in
theorem move_bound (p : Position) (m : Move) (h : Legal p m) :
    let mass := fun b : Board => ∑ s, w s (b s)
    mass (play p m).board ≤ mass p.board ∧
      (p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none →
        mass (play p m).board < mass p.board) := by
  intro mass
  have raw := transfer w empty units pawns p m h.1
  let x := (p.board m.src).map fun pc =>
      match m.promotion with
      | some k => (⟨pc.color,k⟩ : Piece)
      | none => pc
  let b := Function.update (Function.update p.board m.src none) m.dst x
  change mass b ≤ mass p.board ∧ (_ → mass b < mass p.board) at raw
  suffices last : mass (play p m).board ≤ mass b from
    ⟨last.trans raw.1, fun h' => lt_of_le_of_lt last (raw.2 h')⟩
  let b' := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧
      p.board m.dst = none then Function.update b (m.dst.1,m.src.2) none else b
  have ep : mass b' ≤ mass b := by
    dsimp only [b']
    split
    · have drop := update_total w b (m.dst.1,m.src.2) none
      rw [empty] at drop
      unfold mass
      omega
    · exact le_rfl
  have original : ∀ (s : Square), s ≠ m.src → s ≠ m.dst →
      p.board m.src = some ⟨p.turn,.king⟩ → b' s = p.board s := by
    intro s hs hd hk
    simp [b', hk, b, Function.update_of_ne, hs, hd]
  apply le_trans _ ep
  dsimp only [play]
  split
  next hc =>
    obtain ⟨king, start, dst⟩ := hc
    apply slide_rook w empty units b'
    rw [original _ (by simp [start]) (by simp [dst]) king]
    exact (castling_rook_present p m h.1 king start).1 dst
  next =>
    split
    next hc =>
      obtain ⟨king, start, dst⟩ := hc
      apply slide_rook w empty units b'
      rw [original _ (by simp [start]) (by simp [dst]) king]
      exact (castling_rook_present p m h.1 king start).2 dst
    next => exact le_rfl

end Weight

-- Use one layer per remaining clock reset. Within a layer t is the
-- available number of quiet plies, including the move announced for a claim.
section Phase

variable (B : Board → ℕ) (R : ℕ → Set Position) (Q : ℕ → ℕ → Set Position)
  (descent : ∀ (p : Position) (m : Move), Legal p m →
    B (play p m).board ≤ B p.board ∧
    (p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none →
      B (play p m).board < B p.board))
  (restart : ∀ k, R (k + 1) = Q k 100)
  (zero : ∀ k, Q k 0 = {p | p.turn = .black → ¬ Checkmate p})
  (tick : ∀ k t, Q k (t + 1) = {p | (p.turn = .black → ¬ Checkmate p) ∧
    let good := fun m : Move => play p m ∈
      (if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none
       then R k else Q k t)
    (p.turn = .black → (∃ m, Legal p m) → ∃ m, Legal p m ∧ good m) ∧
    (p.turn = .white → ∀ m, Legal p m → good m)})

include descent restart in
theorem spend (g : Game) (m : Move) (k t : ℕ)
    (cap : B g.pos.board ≤ k) (clock : g.clock + (t + 1) = 100)
    (legal : Legal g.pos m)
    (ok : play g.pos m ∈
      (if g.pos.board m.src = some ⟨g.pos.turn,.pawn⟩ ∨ g.pos.board m.dst ≠ none
       then R k else Q k t)) :
    (g.pos.turn = .black ∧ CanClaimDraw g) ∨
    ∃ k' t', B (g.next m).pos.board ≤ k' ∧ (g.next m).clock + t' = 100 ∧
      ((g.next m).pos.turn = .white → 0 < t') ∧ (g.next m).pos ∈ Q k' t' := by
  obtain ⟨weak, strict⟩ := descent _ _ legal
  split at ok
  next reset =>
    have lower := strict reset
    cases k with
    | zero => omega
    | succ k =>
      rw [restart] at ok
      exact Or.inr ⟨k,100,by change B (play g.pos m).board ≤ k; omega,
        by simp [Game.next, reset],fun _ => by decide,ok⟩
  next quiet =>
    have ticked : (g.next m).clock = g.clock + 1 := by
      dsimp only [Game.next]
      rw [if_neg quiet]
    by_cases claim : g.pos.turn = .black ∧ t = 0
    · exact Or.inl ⟨claim.1, Or.inr (Or.inr ⟨m,legal,Or.inr (by omega)⟩)⟩
    · refine Or.inr ⟨k,t, weak.trans cap, by omega, ?_, ok⟩
      intro white
      have black : g.pos.turn = .black := by
        change g.pos.turn.other = .white at white
        cases ht : g.pos.turn <;> simp_all only [Color.other, reduceCtorEq]
      exact Nat.pos_of_ne_zero (fun h => claim ⟨black,h⟩)

theorem live_moves (g : Game) (live : ∀ o, ¬ Ended g o) : ∃ m, Legal g.pos m := by
  by_contra no
  by_cases chk : InCheck g.pos.board g.pos.turn
  · exact live _ (Or.inl ⟨⟨chk,no⟩,rfl⟩)
  · exact live .draw (Or.inr ⟨fun h => chk h.1,rfl,Or.inl ⟨chk,no⟩⟩)

include descent restart zero tick in
theorem lift_phase (mass : B initial.pos.board ≤ 128)
    (start : initial.pos ∈ Q 128 100) :
    OMA.R_wp_first_move_advantage_in_chess_R1.H2 := by
  refine ⟨{g | ∃ k t, B g.pos.board ≤ k ∧ g.clock + t = 100 ∧
      (g.pos.turn = .white → 0 < t) ∧ g.pos ∈ Q k t},
      ⟨128,100,mass,rfl,fun _ => by decide,start⟩, ?_⟩
  rintro g ⟨k,t,cap,clock,wt,ok⟩
  cases t with
  | zero =>
    rw [zero] at ok
    exact ⟨ok, fun _ => ⟨fun _ => Or.inl (Or.inr (Or.inl (by omega))),
      fun h => False.elim (Nat.lt_irrefl _ (wt h))⟩⟩
  | succ t =>
    rw [tick] at ok
    refine ⟨ok.1, ?_⟩
    intro live
    constructor
    · intro black
      obtain ⟨m, legal, good⟩ := ok.2.1 black (live_moves _ live)
      rcases spend B R Q descent restart g m k t cap clock legal good with h | h
      · exact Or.inl h.2
      · exact Or.inr ⟨m,legal,h⟩
    · intro white m legal
      have good := ok.2.2 white m legal
      rcases spend B R Q descent restart g m k t cap clock legal good with h | h
      · exact False.elim (by have := h.1.symm.trans white; contradiction)
      · exact h

end Phase

theorem rank_one_screen (i : Fin 8) (d : Square) (far : 2 ≤ d.2.val)
    (line : RookLine (i,0) d ∨ BishopLine (i,0) d) :
    ¬ Clear initialBoard (i,0) d := by
  intro free
  have barrier (j : Fin 8) (h : Between (i,0) (j,1) d) : False := by
    have := free _ h
    simp [initialBoard] at this
  simp only [RookLine, BishopLine, fileDist, rankDist, fileOf, rankOf, Fin.val_zero] at line
  rcases lt_trichotomy i.val d.1.val with lt | eq | gt
  · refine barrier ⟨i.val + 1, by omega⟩ ⟨1,1,1,d.2.val,?_⟩
    simp only [fileOf, rankOf, Fin.val_zero, Fin.val_one]
    omega
  · refine barrier i ⟨0,1,1,d.2.val,?_⟩
    simp only [fileOf, rankOf, Fin.val_zero, Fin.val_one]
    omega
  · refine barrier ⟨i.val - 1, by omega⟩ ⟨-1,1,1,d.2.val,?_⟩
    simp only [fileOf, rankOf, Fin.val_zero, Fin.val_one]
    omega

theorem knight_dest (i : Fin 8) (d : Square) (far : 2 ≤ d.2.val)
    (reach : Reaches initialBoard ⟨.white,backRank i⟩ (i,0) d) :
    (i = 1 ∨ i = 6) ∧ d.2 = 2 ∧ fileDist (i,0) d = 1 := by
  have blocked := rank_one_screen i d far
  have pos : 2 ≤ rankDist (i,0) d := by
    simp [rankDist, rankOf]
    exact far
  have bk : ∀ j, backRank j = .knight → j = 1 ∨ j = 6 := by decide
  have pawn : backRank i ≠ .pawn := by fin_cases i <;> decide
  unfold Reaches at reach
  cases h : backRank i <;> simp only [h] at reach
  · have := reach.2.2
    omega
  · exact (blocked reach.1 reach.2).elim
  · exact (blocked (.inl reach.1) reach.2).elim
  · exact (blocked (.inr reach.1) reach.2).elim
  · refine ⟨bk i h, ?_⟩
    unfold KnightJump at reach
    simp only [rankDist, rankOf, Fin.val_zero] at reach
    omega
  · contradiction

theorem classify_first (m : Move) (h : Legal initial.pos m) :
    (∃ i j : Fin 8, (j = 2 ∨ j = 3) ∧ m = ⟨(i,1),(i,j),none⟩) ∨
    (∃ i j : Fin 8, (i = 1 ∨ i = 6) ∧ fileDist (i,0) (j,2) = 1 ∧
      m = ⟨(i,0),(j,2),none⟩) := by
  obtain ⟨pc,src,who,dest,rule⟩ := h.1
  have far : 2 ≤ m.dst.2.val := by
    by_contra! small
    have low : m.dst.2 = 0 ∨ m.dst.2 = 1 := by omega
    rcases low with h0 | h1
    · exact dest ⟨.white,backRank m.dst.1⟩ (by simp [initial,initialBoard,h0]) rfl
    · exact dest ⟨.white,.pawn⟩ (by simp [initial,initialBoard,h1]) rfl
  have ranks : (m.src.2 = 0 ∧ pc = ⟨.white,backRank m.src.1⟩) ∨
      (m.src.2 = 1 ∧ pc = ⟨.white,.pawn⟩) := by
    change initialBoard m.src = some pc at src
    change pc.color = .white at who
    unfold initialBoard at src
    split_ifs at src
    · exact Or.inl ⟨by assumption,(Option.some.inj src).symm⟩
    · exact Or.inr ⟨by assumption,(Option.some.inj src).symm⟩
    · rw [← Option.some.inj src] at who
      contradiction
    · rw [← Option.some.inj src] at who
      contradiction
  rcases ranks with ⟨home,rfl⟩ | ⟨second,rfl⟩
  · have np : backRank m.src.1 ≠ .pawn := by
      generalize m.src.1 = i
      fin_cases i <;> decide
    simp only [np, ↓reduceIte] at rule
    have reaches : Reaches initialBoard ⟨.white,backRank m.src.1⟩ (m.src.1,0) m.dst := by
      rcases rule.2 with step | ⟨_, small | large⟩
      · rw [← home]
        exact step
      · have := small.2.2.2.2.2.1
        simp [initial,initialBoard,homeRank] at this
      · have := large.2.2.2.2.2.1
        simp [initial,initialBoard,homeRank] at this
    obtain ⟨i,d,k⟩ := knight_dest _ _ far reaches
    right
    refine ⟨m.src.1,m.dst.1,i,?_,?_⟩
    · exact k
    · have pr := rule.1
      cases m with
      | mk a b c => simp_all [Prod.ext_iff]
  · simp only [↓reduceIte] at rule
    have a : m.dst.1 = m.src.1 ∧ (m.dst.2 = 2 ∨ m.dst.2 = 3) := by
      rcases rule.1 with one | two | diag
      · simp [fileOf, rankOf, initial, forward, second] at one
        omega
      · simp [fileOf, rankOf, initial, forward, second] at two
        omega
      · have low := diag.1.2
        simp [initial,rankOf,forward,second] at low
        have z : m.dst.2 = 2 := by omega
        have := diag.2
        simp [initial,initialBoard,z] at this
    have last : m.dst.2 ≠ lastRank initial.pos.turn := by
      change m.dst.2 ≠ 7
      omega
    have pr : m.promotion = none := by simpa only [if_neg last] using rule.2
    left
    refine ⟨m.src.1,m.dst.2,a.2,?_⟩
    cases m with
    | mk x y z => simp_all [Prod.ext_iff]

theorem start_calculation (R : ℕ → Set Position) (Q : ℕ → ℕ → Set Position)
    (restart : ∀ k, R (k + 1) = Q k 100)
    (tick : ∀ k t, Q k (t + 1) = {p | (p.turn = .black → ¬ Checkmate p) ∧
      let good := fun m : Move => play p m ∈
        (if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none
         then R k else Q k t)
      (p.turn = .black → (∃ m, Legal p m) → ∃ m, Legal p m ∧ good m) ∧
      (p.turn = .white → ∀ m, Legal p m → good m)})
    (pawn : ∀ i j : Fin 8, (j = 2 ∨ j = 3) →
      play initial.pos ⟨(i,1),(i,j),none⟩ ∈ Q 127 100)
    (knight : ∀ i j : Fin 8, (i = 1 ∨ i = 6) → fileDist (i,0) (j,2) = 1 →
      play initial.pos ⟨(i,0),(j,2),none⟩ ∈ Q 128 99) :
    initial.pos ∈ Q 128 100 := by
  rw [show 100 = 99 + 1 from rfl, tick]
  refine ⟨fun h => False.elim (by contradiction), fun h => False.elim (by contradiction), ?_⟩
  intro _ m legal
  rcases classify_first m legal with ⟨i,j,d,rfl⟩ | ⟨i,j,k,d,rfl⟩
  · exact (restart 127).symm ▸ pawn i j d
  · have quiet :
        ¬(initial.pos.board (i,0) = some ⟨initial.pos.turn,.pawn⟩ ∨
          initial.pos.board (j,2) ≠ none) := by
      rcases k with rfl | rfl <;> simp [initial, initialBoard, backRank]
    rw [if_neg quiet]
    exact knight i j k d

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_first_move_advantage_in_chess_R1.H2 := by
  intro a b c d
  let base : Set Position := {p | p.turn = .black → ¬ Checkmate p}
  let step := fun Z Y : Set Position => {p | p ∈ base ∧
    let good := fun m : Move => play p m ∈
      (if p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none then Z else Y)
    (p.turn = .black → (∃ m, Legal p m) → ∃ m, Legal p m ∧ good m) ∧
    (p.turn = .white → ∀ m, Legal p m → good m)}
  let phase := fun Z => (step Z)^[100] base
  let R := fun k : ℕ => phase^[k] Set.univ
  let Q := fun k t : ℕ => (step (R k))^[t] base
  have restart : ∀ k, R (k + 1) = Q k 100 := fun k =>
    Function.iterate_succ_apply' phase k Set.univ
  have tick : ∀ k t, Q k (t + 1) = step (R k) (Q k t) := fun k t =>
    Function.iterate_succ_apply' (step (R k)) t base
  let w : Square → Option Piece → ℕ := fun s a =>
    match a with
    | none => 0
    | some pc => if pc.kind = .pawn then
        1 + if pc.color = .white then 7 - s.2.val else s.2.val
      else 1
  have empty : ∀ s, w s none = 0 := fun _ => rfl
  have units : ∀ s pc, pc.kind ≠ Kind.pawn → w s (some pc) = 1 := by
    intro s pc h
    simp [w, h]
  have pawns : ∀ s k, w s (some ⟨k,.pawn⟩) =
      1 + if k = .white then 7 - s.2.val else s.2.val := fun _ _ => rfl
  apply lift_phase (fun b => ∑ s, w s (b s)) R Q (move_bound w empty units pawns)
    restart (fun _ => rfl) tick (initial_weight w empty units pawns).le
  refine start_calculation R Q restart tick ?_ d
  intro i j rank
  rw [← restart]
  have groups : (i = 4 ∨ i = 6) ∨ (i = 1 ∨ i = 3) ∨ (i = 0 ∨ i = 2 ∨ i = 5 ∨ i = 7) := by
    omega
  rcases groups with rightB | leftB | other
  · exact a i j rightB rank
  · exact b i j leftB rank
  · exact c i j other rank

end OMA.R_wp_first_move_advantage_in_chess_R1_H2_R1
