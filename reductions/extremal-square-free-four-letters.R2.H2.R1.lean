import OMAReductions.R_extremal_square_free_four_letters_R2

-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370332
-- Related: https://github.com/lefttosolve2/open-math-agents/pull/386187
-- The gap and separation arguments adapt @yaosio's samePeriod and
-- separated, which build on @nlhoahiep's left_end in PR 359333.

/- Consider a first failing scale B with a palindromic opening.
At gaps 0 through B, at most one insertion can complete any square
with half-length in (3B/2, 2B]. This uses separation with the weaker
condition that each half-length exceeds the largest gap.

The same two pairs must therefore work from b = floor((3B+2)/4)
through B-1, and one of them fails at B. The two remaining questions
ask for just one pair in the last B-b gaps that avoids squares up to
half-length floor(3B/2). The two cases distinguish the half-length of
the lost pair's square. Both questions are open. -/

namespace OMA.R_extremal_square_free_four_letters_R2_H2_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (exI sf_iff fresh4 ins_get)

/-- An old insertion completes a square of half-length 2B-1. -/
def H1 : Prop :=
  ∀ B : ℕ, 3 ≤ B → ∀ w : List (Fin 4), SquareFree w → w[0]? = w[2]? →
    5*B-1 ≤ w.length →
  let b := (3*B+2)/4
  let hit (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i, 1 ≤ l ∧ i + 2*l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?
  let safe (b : ℕ) (p : ℕ × Fin 4) : Prop :=
    p.1 ≤ b ∧ ∀ l, l ≤ 2*b → ¬hit p l
  let clear (r : ℕ × Fin 4) : Prop := ∀ l, l ≤ 3*B/2 → ¬hit r l
  ∀ p q : ℕ × Fin 4, p ≠ q → p.1 ≤ b → q.1 ≤ b → safe (B-1) p → safe (B-1) q →
    (∀ r : ℕ × Fin 4, r.1 ≤ b → clear r → r = p ∨ r = q) → hit p (2*B-1) →
    ∃ r : ℕ × Fin 4, b < r.1 ∧ r.1 ≤ B ∧ clear r

/-- An old insertion completes a square of half-length 2B. -/
def H2 : Prop :=
  ∀ B : ℕ, 3 ≤ B → ∀ w : List (Fin 4), SquareFree w → w[0]? = w[2]? →
    5*B-1 ≤ w.length →
  let b := (3*B+2)/4
  let hit (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i, 1 ≤ l ∧ i + 2*l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?
  let safe (b : ℕ) (p : ℕ × Fin 4) : Prop :=
    p.1 ≤ b ∧ ∀ l, l ≤ 2*b → ¬hit p l
  let clear (r : ℕ × Fin 4) : Prop := ∀ l, l ≤ 3*B/2 → ¬hit r l
  ∀ p q : ℕ × Fin 4, p ≠ q → p.1 ≤ b → q.1 ≤ b → safe (B-1) p → safe (B-1) q →
    (∀ r : ℕ × Fin 4, r.1 ≤ b → clear r → r = p ∨ r = q) → hit p (2*B) →
    ∃ r : ℕ × Fin 4, b < r.1 ∧ r.1 ≤ B ∧ clear r

lemma same_gap (w : List (Fin 4))
    (h : ∀ i l : ℕ, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?)
    (B b b' i i' l : Nat) (hB : B < l) (hb' : b' ≤ B)
    (hi : i ≤ b) (hi' : i' ≤ b')
    (hn : i+2*l ≤ w.length+1) (hn' : i'+2*l ≤ w.length+1)
    (hR : ∀ j, b ≤ j → j+1 < i+l → w[j]? = w[j+l]?)
    (hL' : ∀ j, i' ≤ j → j<b' → w[j]? = w[j+l-1]?)
    (hR' : ∀ j, b' ≤ j → j+1 < i'+l → w[j]? = w[j+l]?) :
    ¬ b < b' := by
  intro hlt
  rcases Nat.lt_or_ge i' b' with h1 | h1
  · have e1 := hL' (b'-1) (by omega) (by omega)
    have e2 := hR (b'-1) (by omega) (by omega)
    refine h (b'-1+l-1) 1 (by omega) (by omega) (fun j hj1 hj2 => ?_)
    have hj : j=b'-1+l-1 := by omega
    subst j
    rw [← e1,e2]
    congr 1
    omega
  · refine h (b'-1) l (by omega) (by omega) (fun j hj1 hj2 => ?_)
    rcases Nat.lt_or_ge j b' with h2 | h2
    · exact hR j (by omega) (by omega)
    · exact hR' j h2 (by omega)

lemma far_apart (w : List (Fin 4))
    (h : ∀ i l : ℕ, 1 ≤ l → i+2*l ≤ w.length → ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?)
    (B b b' i i' l l' : Nat)
    (hB : B < l) (hlt : l<l') (hb : b≤B) (hb' : b'≤B)
    (hn' : i'+2*l' ≤ w.length+1)
    (hR : ∀ j, b≤j → j + 1 < i + l → w[j]? = w[j+l]?)
    (hR' : ∀ j, b'≤j → j + 1 < i' + l' → w[j]? = w[j+l']?) :
    2*l ≤ l'+B := by
  apply Classical.byContradiction
  intro hbad
  refine h (B+l) (l'-l) (by omega) (by omega) (fun j hj1 hj2 => ?_)
  have e1 := hR (j-l) (by omega) (by omega)
  have e2 := hR' (j-l) (by omega) (by omega)
  rw [show j-l+l=j by omega] at e1
  rw [show j-l+l'=j+(l'-l) by omega] at e2
  rw [← e1,e2]

/-- At gaps at most G, a whole interval (T,U] can block at most one pair
if 2(T+1) > U+G. -/
lemma unique_pair (w : List (Fin 4)) (hw : SquareFree w) (G T U : ℕ)
    (hg : G ≤ w.length) (hu : U+G < 2*(T+1)) :
  let hit (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i, 1 ≤ l ∧ i + 2*l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?
  ∀ p q : ℕ × Fin 4, p.1 ≤ G → q.1 ≤ G → ∀ l m,
    T < l → l ≤ U → T < m → m ≤ U → hit p l → hit q m → p = q := by
  intro hit p q hp hq l m hl hL hm hM hpl hqm
  have h := (sf_iff w).mp hw
  -- A nonempty interval satisfying the bound starts strictly after G.
  have gl : G < l := by omega
  have gm : G < m := by omega
  obtain ⟨i, _, hi, e⟩ := hpl
  obtain ⟨j, _, hj, f⟩ := hqm
  obtain ⟨ip, lp, rp, cp⟩ := exI w h p.1 p.2 (by omega) i l (by omega) hi e
  obtain ⟨jq, lq, rq, cq⟩ := exI w h q.1 q.2 (by omega) j m (by omega) hj f
  rcases lt_trichotomy l m with lt | eq | gt
  · have := far_apart w h G _ _ i j l m gl lt hp hq hj rp rq
    omega
  · subst m
    have := same_gap w h G _ _ i j l gl hq ip jq hi hj rp lq rq
    have := same_gap w h G _ _ j i l gl hp jq ip hj hi rq lp rp
    have gaps : p.1 = q.1 := by omega
    rw [gaps, ← cq] at cp
    exact Prod.ext gaps (Option.some.inj cp)
  · have := far_apart w h G _ _ j i m l gm gt hq hp hi rq rp
    omega

theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R2.H2 := by
  intro odd even n hn w hw pal long
  let hit (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i, 1 ≤ l ∧ i + 2*l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?
  let safe (b : ℕ) (p : ℕ × Fin 4) : Prop :=
    p.1 ≤ b ∧ ∀ l, l ≤ 2*b → ¬hit p l
  -- Either letter absent from the initial palindrome works in both
  -- of the first two gaps at scale one.
  let a := w[0]?.getD 0
  let c := w[1]?.getD 0
  have seed (d : ℕ) (hd : d ≤ 1) (x : Fin 4) (ha : x ≠ a) (hc : x ≠ c) :
      safe 1 (d,x) := by
    refine ⟨hd, fun l hl bad => ?_⟩
    obtain ⟨i, lo, hi, e⟩ := bad
    change ∀ t, t < l → (w.take d ++ x :: w.drop d)[i+t]? =
      (w.take d ++ x :: w.drop d)[i+l+t]? at e
    have dw : d ≤ w.length := by omega
    by_cases late : d < i
    · refine (sf_iff w).mp hw (i-1) l lo (by omega) (fun j hj hj' => ?_)
      have z := e (j+1-i) (by omega)
      rw [ins_get w d x dw, ins_get w d x dw, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)] at z
      rwa [show i+(j+1-i)-1 = j by omega, show i+l+(j+1-i)-1 = j+l by omega] at z
    have z : some x = w[d+l-1]? := by
      by_cases inside : d < i+l
      · have v := e (d-i) (by omega)
        rw [show i+(d-i) = d by omega, show i+l+(d-i) = d+l by omega,
          ins_get w d x dw, ins_get w d x dw, if_neg (by omega), if_pos rfl,
          if_neg (by omega), if_neg (by omega)] at v
        exact v
      · have v := e 0 lo
        rw [show i+0 = 0 by omega, show i+l+0 = d by omega,
          ins_get w d x dw, ins_get w d x dw, if_pos (by omega), if_neg (by omega),
          if_pos rfl] at v
        exact (ha (by unfold a; rw [v]; rfl)).elim
    have z' : some x = w[0]? ∨ some x = w[1]? := by
      have : d+l-1 = 0 ∨ d+l-1 = 1 ∨ d+l-1 = 2 := by omega
      rcases this with h | h | h <;> rw [h] at z
      · exact Or.inl z
      · exact Or.inr z
      · exact Or.inl (z.trans pal.symm)
    rcases z' with z' | z'
    · apply ha
      unfold a
      rw [← z']
      rfl
    · apply hc
      unfold c
      rw [← z']
      rfl
  obtain ⟨x, xa, xc, _⟩ := fresh4 a c c
  obtain ⟨y, ya, yc, yx⟩ := fresh4 a c x
  have supply (B : ℕ) (hb : 1 ≤ B) (len : 5*B-1 ≤ w.length) :
      ∃ p q, p ≠ q ∧ safe B p ∧ safe B q := by
    induction B using Nat.strong_induction_on with
    | h B ih =>
      by_cases small : B = 1
      · subst B
        exact ⟨(0,y), (0,x), fun h => yx (congrArg Prod.snd h),
          seed 0 (by decide) y ya yc, seed 0 (by decide) x xa xc⟩
      by_contra fail
      -- At least one pair from the previous scale is lost.
      obtain ⟨p, q, ne, hp, hq, lost⟩ : ∃ p q, p ≠ q ∧ safe (B-1) p ∧
          safe (B-1) q ∧ ¬safe B p := by
        obtain ⟨u, v, uv, su, sv⟩ := ih (B-1) (by omega) (by omega) (by omega)
        by_cases h : safe B u
        · exact ⟨v, u, Ne.symm uv, sv, su, fun h' => fail ⟨u, v, uv, h, h'⟩⟩
        · exact ⟨u, v, uv, su, sv, h⟩
      obtain ⟨l, blo, bhi, pl⟩ : ∃ l, 2*(B-1) < l ∧ l ≤ 2*B ∧ hit p l := by
        by_contra none
        apply lost
        refine ⟨hp.1.trans (Nat.sub_le _ _), fun l hl z => ?_⟩
        have : 2*(B-1) < l := by
          by_contra h
          exact hp.2 l (by omega) z
        exact none ⟨l, this, hl, z⟩
      -- At scale two only the original gaps are needed. Thereafter
      -- separation applies to every gap, including all newly added ones.
      let G := if B = 2 then 1 else B
      let T := if B = 2 then 2 else 3*B/2
      have bounds : B-1 ≤ G ∧ G ≤ B ∧ 2*B+G < 2*(T+1) ∧ T ≤ 2*(B-1) := by
        unfold G T
        split <;> omega
      have keep (r : ℕ × Fin 4) (rg : r.1 ≤ G) (ok : ∀ m, m ≤ T → ¬hit r m)
          (rp : r ≠ p) : safe B r := by
        refine ⟨by omega, fun m hm z => ?_⟩
        by_cases low : m ≤ T
        · exact ok m low z
        · exact rp (unique_pair w hw G T (2*B) (by omega) (by omega)
            r p rg (hp.1.trans bounds.1) m l (by omega) hm (by omega) bhi z pl)
      have sq := keep q (hq.1.trans bounds.1)
        (fun m hm => hq.2 m (by omega)) (Ne.symm ne)
      have only (r : ℕ × Fin 4) (rg : r.1 ≤ G) (ok : ∀ m, m ≤ T → ¬hit r m) :
          r = p ∨ r = q := by
        by_cases rp : r = p
        · exact Or.inl rp
        · exact Or.inr (Classical.byContradiction fun rq => fail ⟨r, q, rq, keep r rg ok rp, sq⟩)
      by_cases two : B = 2
      · have allSeeds (r : ℕ × Fin 4) (s : safe 1 r) : r = p ∨ r = q :=
          only r (s.1.trans (by simp [G, two])) (fun m hm => s.2 m (by simpa [T, two] using hm))
        have u := allSeeds (0,x) (seed 0 (by decide) x xa xc)
        have v := allSeeds (0,y) (seed 0 (by decide) y ya yc)
        have z := allSeeds (1,x) (seed 1 le_rfl x xa xc)
        have diff : (0,y) ≠ ((0,x) : ℕ × Fin 4) := fun h => yx (congrArg Prod.snd h)
        have du : ((1,x) : ℕ × Fin 4) ≠ (0,x) := by simp
        have dv : ((1,x) : ℕ × Fin 4) ≠ (0,y) := by simp
        rcases u with u | u <;> rcases v with v | v <;> rcases z with z | z <;>
          first | exact diff (v.trans u.symm) | exact du (z.trans u.symm) | exact dv (z.trans v.symm)
      have big : 3 ≤ B := by omega
      have gg : G = B := if_neg two
      have tt : T = 3*B/2 := if_neg two
      let b := (3*B+2)/4
      have step : 1 ≤ b ∧ b < B ∧ T ≤ 2*b := by unfold b; omega
      obtain ⟨u, v, uv, su, sv⟩ := ih b step.2.1 step.1 (by omega)
      have old (r : ℕ × Fin 4) (s : safe b r) : r = p ∨ r = q :=
        only r (s.1.trans (by omega)) (fun m hm => s.2 m (by omega))
      have inOld : p.1 ≤ b ∧ q.1 ≤ b := by
        rcases old u su with e | e <;> rcases old v sv with f | f
        · exact (uv (e.trans f.symm)).elim
        · exact ⟨e ▸ su.1, f ▸ sv.1⟩
        · exact ⟨f ▸ sv.1, e ▸ su.1⟩
        · exact (uv (e.trans f.symm)).elim
      have cap (r : ℕ × Fin 4) (hr : r.1 ≤ b) (ok : ∀ m, m ≤ 3*B/2 → ¬hit r m) :
          r = p ∨ r = q := only r (by omega) (by rwa [tt])
      obtain ⟨r, lo, hi, ok⟩ : ∃ r : ℕ × Fin 4, b < r.1 ∧ r.1 ≤ B ∧
          ∀ m, m ≤ 3*B/2 → ¬hit r m := by
        rcases (show l = 2*B-1 ∨ l = 2*B by omega) with e | e <;> subst l
        · exact odd B big w hw pal len p q ne inOld.1 inOld.2 hp hq cap pl
        · exact even B big w hw pal len p q ne inOld.1 inOld.2 hp hq cap pl
      rcases only r (by omega) (by rwa [tt]) with e | e <;> subst r <;> omega
  obtain ⟨p, q, ne, hp, hq⟩ := supply n hn long
  exact ⟨p, q, ne, hp.1, hq.1,
    fun i l lo hi fit eq => hp.2 l hi ⟨i, lo, fit, eq⟩,
    fun i l lo hi fit eq => hq.2 l hi ⟨i, lo, fit, eq⟩⟩

end OMA.R_extremal_square_free_four_letters_R2_H2_R1
