import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2
-- Credit: @czm111111

-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386346
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383769
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/54b1cb7fbeb5f6c202db5044e3f2b3fe48ef49d3/proofs/oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H1.lean
-- The parity and unique-parent argument adapts KnightBits.born_parity and
-- KnightMismatch.parent_new in the single-tip proof by @nnkostov.

/-!
# From a final occupied strip to a history on the entrance columns

Put s = 2^m. Measure depth by 2(x-4s) - |y-2s|. The two tests below
only concern snapshots. Seven levels allow a detour two levels beyond
the five needed for the knight update. H2 uses only the earlier board.

The tip (4s,2s) is reached at time 2s, and (12s,2s) at time 6s.
A nonbacktracking path of occupied sites going out from either tip in
the corresponding right half-plane is necessarily a path of successive
births. This follows from parity and uniqueness of the earlier neighbour.
The length of a common path therefore synchronizes both clocks. Inside
the strip, propagate agreement by induction in a shrinking vertical range.

The two snapshot properties are hypotheses, not claims proved here.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1

open Finset OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1 (mem_nbrs knight_mem mem_nbrs' gen_mono gen_ny off_lines one_nbr)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2 (speed jump)
open OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1 (birth_iff step_agree shift_nbr)

/-- Equality of the final occupied sets restricted to seven levels. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ x y : ℤ, 0 < y → y < 4 * (2:ℤ)^m →
    0 ≤ 2*(x - 4*(2:ℤ)^m) - |y - 2*(2:ℤ)^m| →
    2*(x - 4*(2:ℤ)^m) - |y - 2*(2:ℤ)^m| ≤ 6 →
    ((x,y) ∈ gen (3*2^m) ↔ (x + 8*(2:ℤ)^m,y) ∈ gen (7*2^m))

/-- Each occupied site in the first five levels can be reached from
the tip by a nonbacktracking path in the final seven-level strip. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ x y : ℤ, 0 < y → y < 4 * (2:ℤ)^m →
    0 ≤ 2*(x - 4*(2:ℤ)^m) - |y - 2*(2:ℤ)^m| →
    2*(x - 4*(2:ℤ)^m) - |y - 2*(2:ℤ)^m| ≤ 4 →
    (x,y) ∈ gen (3*2^m) →
    ∃ (n : ℕ) (p : ℕ → ℤ × ℤ), p 0 = (4*(2:ℤ)^m,2*(2:ℤ)^m) ∧ p n = (x,y) ∧
      (∀ i ≤ n, p i ∈ gen (3*2^m) ∧ 0 < (p i).2 ∧ (p i).2 < 4*(2:ℤ)^m ∧
        0 ≤ 2*((p i).1 - 4*(2:ℤ)^m) - |(p i).2 - 2*(2:ℤ)^m| ∧
        2*((p i).1 - 4*(2:ℤ)^m) - |(p i).2 - 2*(2:ℤ)^m| ≤ 6) ∧
      (∀ i < n, p (i+1) ∈ nbrs (p i)) ∧
      ∀ i, i+2 ≤ n → p (i+2) ≠ p i

lemma persists {a b : ℕ} (h : a ≤ b) : gen a ⊆ gen b := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih (gen_mono _)

private lemma reverse {p q : ℤ × ℤ} (h : p ∈ nbrs q) : q ∈ nbrs p := by
  rw [mem_nbrs] at h ⊢
  rw [← neg_sub p q]
  rcases (knight_mem _).mp h with h|h|h|h|h|h|h|h <;> rw [h] <;> decide

private lemma only {p q r : ℤ × ℤ} {t : ℕ}
    (hp : p ∈ gen (t+1) \ gen t) (hq : q ∈ nbrs p) (hr : r ∈ nbrs p)
    (aq : q ∈ gen t) (ar : r ∈ gen t) : q = r := by
  obtain ⟨z, hz⟩ := card_eq_one.mp (one_nbr hp)
  have a := mem_filter.mpr (And.intro hq aq)
  have b := mem_filter.mpr (And.intro hr ar)
  rw [hz, mem_singleton] at a b
  exact a.trans b.symm

/-- Once an occupied neighbour exists, a site which is ever hit must
already be hit by the following instant. -/
private lemma by_next {p q : ℤ × ℤ} {t u : ℕ} (hp : p ∈ gen t)
    (edge : p ∈ nbrs q) (hq : q ∈ gen u) : q ∈ gen (t+1) := by
  induction u with
  | zero => exact persists (by omega : 0 ≤ t+1) hq
  | succ u ih =>
    by_cases old : q ∈ gen u
    · exact ih old
    by_cases le : u ≤ t
    · exact persists (by omega : u+1 ≤ t+1) hq
    have born : q ∈ gen (u+1) \ gen u := mem_sdiff.mpr ⟨hq, old⟩
    rw [birth_iff]
    refine Or.inr (card_eq_one.mpr ⟨p, ?_⟩)
    ext r
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hr, ar⟩
      exact only born hr edge (persists (by omega : t ≤ u) ar) (persists (by omega : t ≤ u) hp)
    · rintro rfl
      exact ⟨edge, hp⟩

private lemma parity {p : ℤ × ℤ} {t : ℕ} (hp : p ∈ gen (t+1) \ gen t) :
    (p.1 + p.2) % 2 = ((t:ℤ)+1) % 2 := by
  induction t generalizing p with
  | zero =>
    obtain ⟨q, hq⟩ := card_eq_one.mp (one_nbr hp)
    have h : q ∈ (nbrs p).filter (fun a => a ∈ gen 0) := by rw [hq]; simp
    obtain ⟨hn, ha⟩ := mem_filter.mp h
    simp only [gen, mem_singleton] at ha
    subst q
    rw [mem_nbrs'] at hn
    dsimp at hn
    omega
  | succ t ih =>
    obtain ⟨q, hq⟩ := card_eq_one.mp (one_nbr hp)
    have h : q ∈ (nbrs p).filter (fun a => a ∈ gen (t+1)) := by rw [hq]; simp
    obtain ⟨hn, ha⟩ := mem_filter.mp h
    have hb : q ∉ gen t := fun hqt =>
      (mem_sdiff.mp hp).2 (by_next hqt hn (mem_sdiff.mp hp).1)
    have he := ih (mem_sdiff.mpr ⟨ha,hb⟩)
    rw [mem_nbrs'] at hn
    rcases hn with h|h|h|h|h|h|h|h <;> omega

/-- In an occupied path to the right of the tip, every step is one tick.
The previous vertex is already the unique parent, so a step cannot
go backwards in time without immediately retracing an edge. -/
lemma path_birth {n A U : ℕ} (p : ℕ → ℤ × ℤ)
    (start : p 0 ∈ gen A) (pos : 0 < A)
    (right : ∀ i ≤ n, 2*(A:ℤ) ≤ (p i).1)
    (live : ∀ i ≤ n, p i ∈ gen U)
    (edge : ∀ i < n, p (i+1) ∈ nbrs (p i))
    (turn : ∀ i, i+2 ≤ n → p (i+2) ≠ p i) :
    ∀ i ≤ n, p i ∈ gen (A+i) \ gen (A+i-1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero =>
      refine mem_sdiff.mpr ⟨start, ?_⟩
      intro old
      have := (speed _ _ old).1
      have := right 0 hi
      omega
    | succ i =>
      have prev := ih i (by omega) (by omega)
      have ne := edge i hi
      have now : p i ∈ gen (A+i-1+1) \ gen (A+i-1) := by
        rwa [show A+i-1+1 = A+i by omega]
      have early : p (i+1) ∉ gen (A+i-1) := by
        intro h
        cases i with
        | zero =>
          have := right (0+1) hi
          have := (speed _ _ h).1
          omega
        | succ i =>
          have old := (mem_sdiff.mp (ih i (by omega) (by omega))).1
          have old' : p i ∈ gen (A+(i+1)-1) := by
            rwa [show A+(i+1)-1 = A+i by omega]
          exact turn i hi (only now ne (reverse (edge i (by omega))) h old')
      have late : p (i+1) ∉ gen (A+i) := by
        intro h
        have h' : p (i+1) ∈ gen (A+i-1+1) \ gen (A+i-1) := by
          rw [show A+i-1+1 = A+i by omega]
          exact mem_sdiff.mpr ⟨h,early⟩
        have ha := parity now
        have hb := parity h'
        rw [mem_nbrs'] at ne
        rcases ne with h|h|h|h|h|h|h|h <;> omega
      rw [← Nat.add_assoc, Nat.add_sub_cancel]
      exact mem_sdiff.mpr ⟨by_next (mem_sdiff.mp prev).1 (reverse ne) (live (i+1) hi), late⟩

private lemma on_path {n A U : ℕ} (p : ℕ → ℤ × ℤ)
    (start : p 0 ∈ gen A) (pos : 0 < A)
    (right : ∀ i ≤ n, 2*(A:ℤ) ≤ (p i).1)
    (live : ∀ i ≤ n, p i ∈ gen U)
    (edge : ∀ i < n, p (i+1) ∈ nbrs (p i))
    (turn : ∀ i, i+2 ≤ n → p (i+2) ≠ p i) (u : ℕ) :
    p n ∈ gen (A+u) ↔ n ≤ u := by
  obtain ⟨h, h'⟩ := mem_sdiff.mp (path_birth p start pos right live edge turn n le_rfl)
  constructor
  · intro hu
    by_contra! hlt
    exact h' (persists (by omega : A+u ≤ A+n-1) hu)
  · intro hle
    exact persists (by omega : A+n ≤ A+u) h

/-- The fastest column advances by a dyadic number of steps using XOR. -/
private lemma tips (m : ℕ) :
    (4*(2:ℤ)^m, 2*(2:ℤ)^m) ∈ gen (2*2^m) ∧
    (12*(2:ℤ)^m, 2*(2:ℤ)^m) ∈ gen (6*2^m) := by
  have h : 0 < (2:ℤ)^m := by positivity
  have a := jump (m+1) 0 (2*(2:ℤ)^m)
  simp only [zero_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, mul_zero, gen,
    mem_singleton, Prod.mk.injEq, true_and, pow_succ] at a
  have first : (4*(2:ℤ)^m,2*(2:ℤ)^m) ∈ gen (2*2^m) := by
    rw [show 4*(2:ℤ)^m = 2*((2:ℤ)^m*2) by ring, mul_comm (2:ℕ) (2^m), a]
    omega
  refine ⟨first, ?_⟩
  have b := jump (m+2) (2*2^m) (2*(2:ℤ)^m)
  rw [show (2:ℕ)*2^m+2^(m+2) = 6*2^m by rw [pow_succ,pow_succ]; ring] at b
  push_cast at b
  rw [show 2*(6*(2:ℤ)^m) = 12*2^m by ring,
      show 2*(2*(2:ℤ)^m) = 4*2^m by ring,
      show 2*(2:ℤ)^m - 2^(m+2) = -(2*2^m) by rw [pow_succ,pow_succ]; ring,
      gen_ny] at b
  apply b.mpr
  intro e
  have bad := (speed _ _ (e.mpr first)).2.1
  dsimp only at bad
  push_cast at bad
  rw [pow_succ, pow_succ] at bad
  omega

private lemma strip (snapshot : H1) (connect : H2)
    (m : ℕ) (hm : 4 ≤ m) (u : ℕ) (hu : u ≤ 2^m)
    (x y : ℤ) (hy : 0 < y) (hhi : y < 4*(2:ℤ)^m)
    (hl : 0 ≤ 2*(x - 4*(2:ℤ)^m) - |y - 2*(2:ℤ)^m|)
    (hr : 2*(x - 4*(2:ℤ)^m) - |y - 2*(2:ℤ)^m| ≤ 4) :
    (x,y) ∈ gen (2*2^m+u) ↔ (x + 8*(2:ℤ)^m,y) ∈ gen (6*2^m+u) := by
  have terminal := snapshot m hm x y hy hhi hl (by omega)
  by_cases hit : (x,y) ∈ gen (3*2^m)
  · obtain ⟨n,p,h0,hn,inside,edge,turn⟩ := connect m hm x y hy hhi hl hr hit
    let v : ℤ × ℤ := (8*(2:ℤ)^m,0)
    have hi (i : ℕ) (le : i ≤ n) : 4*(2:ℤ)^m ≤ (p i).1 := by
      have := (inside i le).2.2.2.1
      have := abs_nonneg ((p i).2 - 2*(2:ℤ)^m)
      omega
    have fst := on_path (n := n) (A := 2*2^m) (U := 3*2^m) p
      (by rw [h0]; exact (tips m).1) (by positivity)
      (fun i le => by push_cast; have := hi i le; omega)
      (fun i le => (inside i le).1) edge turn u
    have snd := on_path (n := n) (A := 6*2^m) (U := 7*2^m) (fun i => p i + v)
      (by rw [h0]; simp only [v,Prod.mk_add_mk,add_zero]
          rw [show 4*(2:ℤ)^m+8*2^m = 12*2^m by ring]
          exact (tips m).2)
      (by positivity)
      (fun i le => by simp only [v,Prod.fst_add]; push_cast; have := hi i le; omega)
      (fun i le => by
        obtain ⟨mem,lo,up,l,r⟩ := inside i le
        change ((p i).1 + 8*(2:ℤ)^m,(p i).2 + 0) ∈ gen (7*2^m)
        rw [add_zero]
        exact
          (snapshot m hm (p i).1 (p i).2 lo up l r).mp mem)
      (fun i lt => (shift_nbr _ _ _).mpr (edge i lt))
      (fun i le h => turn i le (add_right_cancel h)) u
    simpa only [hn,v,Prod.mk_add_mk,add_zero] using fst.trans snd.symm
  · have miss := mt terminal.mpr hit
    exact iff_of_false (fun h => hit (persists (by omega : 2*2^m+u ≤ 3*2^m) h))
      (fun h => miss (persists (by omega : 6*2^m+u ≤ 7*2^m) h))

private lemma axis (t : ℕ) (x : ℤ) (hx : 0 < x) : (x,0) ∉ gen t := by
  induction t with
  | zero => simp [gen, hx.ne']
  | succ t ih =>
    intro h
    exact (off_lines (mem_sdiff.mpr ⟨h,ih⟩)).1 rfl

private lemma fold_y (t : ℕ) (x y : ℤ) :
    (x,y) ∈ gen t ↔ (x,|y|) ∈ gen t := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy, gen_ny]

private lemma bounds {x y a b : ℤ} (e : (a,b) ∈ nbrs (x,y)) (hy : 0 ≤ y) (z : ℤ) :
    |b| ≤ y + 2 ∧ 2*(x-a) + |(|b|-z)| ≤ |y-z| + 5 := by
  have h : |(|b|-z)| - |y-z| ≤ |(|b|-y)| := by
    simpa only [sub_sub_sub_cancel_right] using abs_sub_abs_le_abs_sub (|b|-z) (y-z)
  have h' : |(|b|-y)| ≤ |b-y| := by
    have h₁ := abs_sub_abs_le_abs_sub b y
    have h₂ := abs_sub_abs_le_abs_sub y b
    rw [abs_of_nonneg hy] at h₁ h₂
    rw [abs_sub_comm y b] at h₂
    exact abs_le.mpr ⟨by omega, h₁⟩
  have h'' := le_abs_self (|b|-y)
  rw [mem_nbrs'] at e
  dsimp only at e
  rcases e with e|e|e|e|e|e|e|e <;>
    (rw [e.2] at h'; norm_num at h'; omega)

/-- The upper bound on y moves down two each tick, so no information
is required from the next collision above the upper edge. -/
private lemma cone (snap : H1) (paths : H2) (m : ℕ) (hm : 4 ≤ m)
    (u : ℕ) (hu : u ≤ 2^m) (x y : ℤ) (hy : 0 ≤ y)
    (bound : 2*y + 4*(u:ℤ) ≤ 7*(2:ℤ)^m)
    (lower : 0 ≤ 2*(x - 4*(2:ℤ)^m) - |y - 2*(2:ℤ)^m|) :
    (x,y) ∈ gen (2*2^m+u) ↔ (x + 8*(2:ℤ)^m,y) ∈ gen (6*2^m+u) := by
  have hs : 0 < (2:ℤ)^m := by positivity
  have ha := abs_nonneg (y - 2*(2:ℤ)^m)
  induction u generalizing x y with
  | zero =>
    by_cases h : 2*(x - 4*(2:ℤ)^m) - |y - 2*(2:ℤ)^m| ≤ 4
    · by_cases hz : y = 0
      · subst y
        exact iff_of_false (axis _ _ (by omega)) (axis _ _ (by omega))
      exact strip snap paths m hm 0 hu x y (by omega) (by omega) lower h
    constructor
    · intro hq
      have lim := (speed _ _ hq).1
      dsimp at lim
      exfalso
      omega
    · intro hq
      have lim := (speed _ _ hq).1
      dsimp at lim
      exfalso
      omega
  | succ u ih =>
    by_cases hz : y = 0
    · subst y
      exact iff_of_false (axis _ _ (by omega)) (axis _ _ (by omega))
    by_cases h : 2*(x - 4*(2:ℤ)^m) - |y - 2*(2:ℤ)^m| ≤ 4
    · exact strip snap paths m hm (u+1) hu x y (by omega) (by omega) lower h
    have adv := step_agree (a := 2*2^m+u) (b := 6*2^m+u)
      (p := (x,y)) (v := (8*(2:ℤ)^m,0))
      (by simpa only [Prod.mk_add_mk,add_zero] using ih (by omega) x y hy (by omega) lower ha)
      (by
        rintro ⟨a,b⟩ e
        obtain ⟨hb,hd⟩ := bounds e hy (2*(2:ℤ)^m)
        simp only [Prod.mk_add_mk,add_zero]
        rw [fold_y _ a b, fold_y _ (a + 8*(2:ℤ)^m) b]
        exact ih (by omega) a |b| (abs_nonneg _) (by omega) (by omega) (abs_nonneg _))
    simpa only [Prod.mk_add_mk,add_zero,Nat.add_assoc] using adv

theorem main : H1 → H2 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro snap paths m hm x y left _right hy top
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j hj
  rw [mem_range] at hj
  have le : (j:ℤ) ≤ (2:ℤ)^m := by exact_mod_cast (show j ≤ 2^m by omega)
  have ha : |y - 2*(2:ℤ)^m| ≤ 2*(2:ℤ)^m := abs_le.mpr ⟨by omega,by omega⟩
  exact cone snap paths m hm j (by omega) x y hy (by omega) (by omega)

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
