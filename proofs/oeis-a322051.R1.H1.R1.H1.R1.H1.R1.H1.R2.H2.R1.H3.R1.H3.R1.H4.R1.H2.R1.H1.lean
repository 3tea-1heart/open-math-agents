import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1

-- Source: https://oeis.org/A322051
-- Credit: @PythonProgrammer77
-- Earlier independent submission in PR #391173
-- Credit: @jmillertasirio
-- Uses the local update equivalence birth_iff of @nnkostov.
open Finset
namespace KnightWindow

private abbrev Cell := ℤ × ℤ
private def moves : List Cell :=
  [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]

-- Use rows of stride 256, with the origin at bit 128 + 256 * 128.
private def pos (p : Cell) := (p.1 + 256*p.2 + 32896).toNat

private def shifted (a : ℕ) (d : Cell) : ℕ :=
  (a <<< 514) >>> (514 + d.1 + 256*d.2).toNat

-- The two masks mean "at least one" and "exactly one". At a bit
-- already seen, a further hit cancels the second mask.
private def scan (a : ℕ) : List Cell → ℕ × ℕ
  | [] => (0,0)
  | d :: ds =>
    let b := shifted a d
    let r := scan a ds
    (b ||| r.1, (b ||| r.2) ^^^ (b &&& r.1))

private def grid : ℕ → ℕ
  | 0 => 2 ^ 32896
  | n+1 => grid n ||| (scan (grid n) moves).2

private def changed := grid 31 ^^^ grid 30

private def clear : Bool :=
  (List.range 25).all fun j =>
    (List.range 49).all fun i =>
      !(changed.testBit (pos ((i : ℤ) - 7, (j : ℤ) - 1)))

set_option maxRecDepth 8192 in
private theorem checked : clear = true := by decide +kernel

private theorem scan_bits (a i : ℕ) (ds : List Cell) (P : Cell → Bool)
    (hits : ∀ d ∈ ds, (shifted a d).testBit i = P d) :
    (scan a ds).1.testBit i = decide (0 < (ds.filter P).length) ∧
    (scan a ds).2.testBit i = decide ((ds.filter P).length = 1) := by
  induction ds with
  | nil => simp [scan]
  | cons d ds ih =>
    obtain ⟨any,one⟩ := ih (fun e he => hits e (List.mem_cons_of_mem _ he))
    simp only [scan,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,
      hits d (List.mem_cons_self ..),any,one,List.filter_cons]
    cases h : P d <;> simp only [Bool.false_eq_true,if_false,if_true,List.length_cons]
    all_goals
      generalize (List.filter P ds).length = k
      match k with
      | 0 => decide
      | 1 => decide
      | k + 2 => simp

-- Shrink the rectangle by two at each update. This prevents aliasing
-- across row boundaries and handles negative coordinates.
private def inside (n : ℕ) (p : Cell) :=
  -120 + 2*(n:ℤ) ≤ p.1 ∧ p.1 ≤ 120 - 2*(n:ℤ) ∧
  -120 + 2*(n:ℤ) ≤ p.2 ∧ p.2 ≤ 120 - 2*(n:ℤ)

private theorem small (d : Cell) (hd : d ∈ moves) :
    -2 ≤ d.1 ∧ d.1 ≤ 2 ∧ -2 ≤ d.2 ∧ d.2 ≤ 2 := by
  have : ∀ e ∈ moves, -2 ≤ e.1 ∧ e.1 ≤ 2 ∧ -2 ≤ e.2 ∧ e.2 ≤ 2 := by decide
  exact this d hd

private theorem shifted_at {n : ℕ} {p d : Cell} (a : ℕ)
    (hp : inside (n+1) p) (hd : d ∈ moves) :
    (shifted a d).testBit (pos p) = a.testBit (pos (p+d)) := by
  have h := small d hd
  unfold inside at hp
  simp only [shifted,pos,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Prod.fst_add,Prod.snd_add]
  rw [decide_eq_true (by omega), Bool.true_and]
  apply congrArg (Nat.testBit a)
  omega

private def around (p : Cell) : Finset Cell := moves.toFinset.image (fun d => p+d)

private theorem count (p : Cell) (A : Finset Cell) :
    ((around p).filter (fun c => c ∈ A)).card =
      (moves.filter (fun d => decide (p+d ∈ A))).length := by
  unfold around
  rw [Finset.filter_image,Finset.card_image_of_injective _ (add_right_injective p),
    List.filter_toFinset,List.toFinset_card_of_nodup]
  exact List.Nodup.filter _ (by decide : moves.Nodup)

-- A general simulation lemma. It applies to any finite-set sequence
-- starting at the origin and following the single-neighbour rule.
private theorem simulate (A : ℕ → Finset Cell) (init : A 0 = {(0,0)})
    (rule : ∀ n p, p ∈ A (n+1) ↔ p ∈ A n ∨ ((around p).filter (fun c => c ∈ A n)).card = 1)
    (n : ℕ) (p : Cell) (hp : inside n p) :
    (grid n).testBit (pos p) = true ↔ p ∈ A n := by
  induction n generalizing p with
  | zero =>
    rcases p with ⟨x,y⟩
    simp only [grid,Nat.testBit_two_pow,decide_eq_true_eq,pos,init,mem_singleton,Prod.mk.injEq]
    simp only [inside] at hp
    omega
  | succ n ih =>
    have old := ih p (by unfold inside at *; omega)
    have hits (d : Cell) (hd : d ∈ moves) :
        (shifted (grid n) d).testBit (pos p) = decide (p+d ∈ A n) := by
      rw [shifted_at _ hp hd]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      apply ih
      have h := small d hd
      unfold inside at hp ⊢
      simp only [Prod.fst_add,Prod.snd_add]
      omega
    have one := (scan_bits _ _ _ _ hits).2
    rw [grid,Nat.testBit_or,Bool.or_eq_true,old,one,decide_eq_true_eq,rule,count]

private theorem window (A : ℕ → Finset Cell) (init : A 0 = {(0,0)})
    (rule : ∀ n p, p ∈ A (n+1) ↔ p ∈ A n ∨ ((around p).filter (fun c => c ∈ A n)).card = 1)
    (x y : ℤ) (hx : -7 ≤ x) (hx' : x < 42) (hy : -1 ≤ y) (hy' : y ≤ 23) :
    (x,y) ∉ A 31 \ A 30 := by
  have h := List.all_eq_true.mp checked (y+1).toNat (List.mem_range.mpr (by omega))
  have bit := List.all_eq_true.mp h (x+7).toNat (List.mem_range.mpr (by omega))
  have xi : ((x+7).toNat : ℤ) - 7 = x := by omega
  have yi : ((y+1).toNat : ℤ) - 1 = y := by omega
  simp only [xi,yi,changed,Nat.testBit_xor] at bit
  intro t
  obtain ⟨new,absent⟩ := mem_sdiff.mp t
  have hn := (simulate A init rule 31 (x,y) (by simp only [inside]; omega)).mpr new
  have ho := mt (simulate A init rule 30 (x,y) (by simp only [inside]; omega)).mp absent
  simp [hn, Bool.eq_false_iff.mpr ho] at bit

end KnightWindow

theorem OMA.solution : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro x y hy hdiag hsum hx
  apply KnightWindow.window OMA.S_oeis_a322051.gen rfl _ x y (by omega) hx hy (by omega)
  intro n p
  have eq : KnightWindow.moves.toFinset = OMA.S_oeis_a322051.knight := by decide
  rw [KnightWindow.around,eq]
  exact OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1.birth_iff n p
