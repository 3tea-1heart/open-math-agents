import OMAReductions.R_extremal_square_free_four_letters_R2

-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370332
-- The separation argument below adapts doublingTwo_proved by @yaosio,
-- based on the left_end lemma of @nlhoahiep in PR 359333.

/- At scale B count the insertions at gaps 0 through B avoiding all
squares of half-length at most 2B. On passing to B+1 at most one old
choice can disappear. Therefore only a drop from exactly two choices
requires a replacement, and only the single new gap needs testing.
H1 and H2 ask for that replacement according to the half-length of
the square responsible for the loss. Both cases remain open. -/

namespace OMA.R_extremal_square_free_four_letters_R2_H1_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2
  (exI samePeriod separated sf_iff fresh4)

/-- The lost choice completes a square of odd half-length. -/
def H1 : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∀ w : List (Fin 4), SquareFree w → w[0]? ≠ w[2]? →
    5*(B+1)-1 ≤ w.length →
  let hit (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i, 1 ≤ l ∧ i + 2*l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?
  let safe (b : ℕ) (p : ℕ × Fin 4) : Prop :=
    p.1 ≤ b ∧ ∀ l, l ≤ 2*b → ¬hit p l
  ∀ p q, p ≠ q → safe B p → safe B q →
    (∀ r, safe B r → r = p ∨ r = q) → hit p (2*B+1) →
    ∃ c : Fin 4, safe (B+1) (B+1, c)

/-- The lost choice completes a square of even half-length. -/
def H2 : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∀ w : List (Fin 4), SquareFree w → w[0]? ≠ w[2]? →
    5*(B+1)-1 ≤ w.length →
  let hit (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i, 1 ≤ l ∧ i + 2*l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?
  let safe (b : ℕ) (p : ℕ × Fin 4) : Prop :=
    p.1 ≤ b ∧ ∀ l, l ≤ 2*b → ¬hit p l
  ∀ p q, p ≠ q → safe B p → safe B q →
    (∀ r, safe B r → r = p ∨ r = q) → hit p (2*B+2) →
    ∃ c : Fin 4, safe (B+1) (B+1, c)

/-- The two new half-lengths are too close to block distinct old pairs. -/
lemma unique_loss (w : List (Fin 4)) (hw : SquareFree w) (B : ℕ)
    (hb : 1 ≤ B) (hn : B ≤ w.length) :
  let hit (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i, 1 ≤ l ∧ i + 2*l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?
  ∀ p q : ℕ × Fin 4, p.1 ≤ B → q.1 ≤ B → ∀ l m,
    2*B < l → l ≤ 2*B+2 → 2*B < m → m ≤ 2*B+2 → hit p l → hit q m → p = q := by
  intro hit p q hp hq l m hl hL hm hM hpl hqm
  have h := (sf_iff w).mp hw
  obtain ⟨i, _, hi, e⟩ := hpl
  obtain ⟨j, _, hj, f⟩ := hqm
  obtain ⟨ip, lp, rp, cp⟩ := exI w h p.1 p.2 (by omega) i l (by omega) hi e
  obtain ⟨jq, lq, rq, cq⟩ := exI w h q.1 q.2 (by omega) j m (by omega) hj f
  rcases lt_trichotomy l m with lt | eq | gt
  · have := separated w h B _ _ i j l m hl lt hp hq ip jq hi hj rp rq
    omega
  · subst m
    have := samePeriod w h B _ _ i j l hl hp hq ip jq hi hj rp lq rq
    have := samePeriod w h B _ _ j i l hl hq hp jq ip hj hi rq lp rp
    have gaps : p.1 = q.1 := by omega
    rw [gaps, ← cq] at cp
    exact Prod.ext gaps (Option.some.inj cp)
  · have := separated w h B _ _ j i m l hm gt hq hp jq ip hj hi rq rp
    omega

theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R2.H1 := by
  intro odd even n hn w hw distinct long
  let hit (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i, 1 ≤ l ∧ i + 2*l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?
  let safe (b : ℕ) (p : ℕ × Fin 4) : Prop :=
    p.1 ≤ b ∧ ∀ l, l ≤ 2*b → ¬hit p l
  have supply (B : ℕ) (hb : 1 ≤ B) (len : 5*B-1 ≤ w.length) :
      ∃ p q, p ≠ q ∧ safe B p ∧ safe B q := by
    induction B, hb using Nat.le_induction with
    | base =>
      -- At the left edge a two-letter square would repeat the
      -- first letter, and a four-letter one would force w[0] = w[2].
      let a := w[0]?.getD 0
      have prepend (x : Fin 4) (hx : x ≠ a) : safe 1 (0, x) := by
        refine ⟨Nat.zero_le 1, fun l hl h => ?_⟩
        obtain ⟨i, lo, hi, eq⟩ := h
        simp only [List.take_zero, List.drop_zero, List.nil_append] at eq
        cases i with
        | zero =>
          rcases (show l = 1 ∨ l = 2 by omega) with rfl | rfl
          · have e : some x = w[0]? := eq 0 (by decide)
            apply hx
            unfold a
            rw [← e]
            rfl
          · exact distinct (eq 1 (by decide))
        | succ i =>
          apply (sf_iff w).mp hw i l lo (by omega)
          intro j hj hj'
          have e := eq (j-i) (by omega)
          rw [show i+1+(j-i) = j+1 by omega, show i+1+l+(j-i) = j+l+1 by omega] at e
          exact e
      obtain ⟨x, hx, _, _⟩ := fresh4 a a a
      obtain ⟨y, hy, diff, _⟩ := fresh4 a x x
      exact ⟨(0,x), (0,y), fun e => diff (congrArg Prod.snd e.symm), prepend x hx, prepend y hy⟩
    | succ B hb ih =>
      have lost (p) (hp : safe B p) (bad : ¬safe (B+1) p) :
          ∃ l, 2*B < l ∧ l ≤ 2*B+2 ∧ hit p l := by
        by_contra none
        apply bad
        refine ⟨Nat.le.step hp.1, fun l hl e => ?_⟩
        by_cases small : l ≤ 2*B
        · exact hp.2 l small e
        · exact none ⟨l, by omega, by omega, e⟩
      have replace (p q) (ne : p ≠ q) (hp : safe B p) (hq : safe B q)
          (bad : ¬safe (B+1) p) : ∃ u v, u ≠ v ∧ safe (B+1) u ∧ safe (B+1) v := by
        obtain ⟨l, hl, hL, pl⟩ := lost p hp bad
        have keep (r) (hr : safe B r) (nr : p ≠ r) : safe (B+1) r := by
          by_contra fail
          obtain ⟨m, hm, hM, rm⟩ := lost r hr fail
          exact nr (unique_loss w hw B hb (by omega) p r hp.1 hr.1 l m hl hL hm hM pl rm)
        have survivor := keep q hq ne
        by_cases only : ∀ r, safe B r → r = p ∨ r = q
        · have fresh : ∃ c : Fin 4, safe (B+1) (B+1,c) := by
            rcases (show l = 2*B+1 ∨ l = 2*B+2 by omega) with rfl | rfl
            · exact odd B hb w hw distinct len p q ne hp hq only pl
            · exact even B hb w hw distinct len p q ne hp hq only pl
          obtain ⟨c, hc⟩ := fresh
          refine ⟨q, (B+1,c), ?_, survivor, hc⟩
          intro eq
          have := hq.1
          rw [eq] at this
          exact Nat.not_succ_le_self B this
        · push Not at only
          obtain ⟨r, hr, rp, rq⟩ := only
          exact ⟨r, q, rq, keep r hr (Ne.symm rp), survivor⟩
      obtain ⟨p, q, ne, hp, hq⟩ := ih (by omega)
      by_cases first : safe (B+1) p
      · by_cases second : safe (B+1) q
        · exact ⟨p, q, ne, first, second⟩
        · exact replace q p (Ne.symm ne) hq hp second
      · exact replace p q ne hp hq first
  obtain ⟨p, q, ne, hp, hq⟩ := supply n hn long
  exact ⟨p, q, ne, hp.1, hq.1,
    fun i l lo hi fit eq => hp.2 l hi ⟨i, lo, fit, eq⟩,
    fun i l lo hi fit eq => hq.2 l hi ⟨i, lo, fit, eq⟩⟩

end OMA.R_extremal_square_free_four_letters_R2_H1_R1
