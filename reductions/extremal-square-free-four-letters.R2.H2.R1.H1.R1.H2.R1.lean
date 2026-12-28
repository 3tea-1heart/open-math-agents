import OMAReductions.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1

-- Reduction extremal-square-free-four-letters.R2.H2.R1.H1.R1.H2.R1 of step extremal-square-free-four-letters.R2.H2.R1.H1.R1.H2
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388825
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387149
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387317
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386302
-- The separation argument builds on @yaosio and @nlhoahiep.
-- Adapt the prefix lemmas to two windows with different cutoffs.

namespace OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H2_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff exI)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1 (same_gap)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1 (initial size through)
open Classical

-- One fixed prefix supplies the initial choices at scale 10.
def H1 : Prop :=
  ∀ w : List (Fin 4), w.length = 12 → SquareFree w → w[0]? = w[2]? → w[0]? = w[4]? →
    ∃ S : Finset (ℕ × Fin 4), 5 ≤ S.card ∧ ∀ p ∈ S, p.1 ≤ 4 ∧
      SquareFree (w.take p.1 ++ p.2 :: w.drop p.1)

-- On R letters exactly four choices remain through G, all through J.
-- A choice p on the longer prefix y shows the start of a square that
-- could finish in the final two letters. Seek six choices through H on y.
def H2 : Prop :=
  ∀ (B : ℕ) (y : List (Fin 4)), 11 ≤ B →
    let G := 2*B/5
    let H := 6*B/11
    let J := 2*(max 10 ((B+G+1)/2))/5
    let R := B+G-2
    let good := fun (u : List (Fin 4)) (p : ℕ × Fin 4) =>
      SquareFree (u.take p.1 ++ p.2 :: u.drop p.1)
    y.length = max (B-1) (2*H)+H-1 → SquareFree y → y[0]? = y[2]? → y[0]? = y[4]? →
    ∀ S : Finset (ℕ × Fin 4), S.card = 4 → (∀ r ∈ S, r.1 ≤ J) →
    (∀ r, r ∈ S ↔ r.1 ≤ G ∧ good (y.take R) r) →
    ∀ p : ℕ × Fin 4, p.1 ≤ H → good y p →
    let z := y.take p.1 ++ p.2 :: y.drop p.1
    ∀ i l : ℕ, i ≤ p.1 → i+2*l ∈ Finset.Icc (2*B-2) (2*B-1) →
      (∀ j, i ≤ j → j+l ≤ y.length → z[j]? = z[j+l]?) →
      ∃ T : Finset (ℕ × Fin 4), 6 ≤ T.card ∧
        ∀ r ∈ T, r.1 ≤ H ∧ good y r

lemma prefixFree (w : List (Fin 4)) (hw : SquareFree w) (n : ℕ) :
    SquareFree (w.take n) := by
  apply (sf_iff _).mpr
  intro i l hl hi e
  rw [List.length_take] at hi
  apply (sf_iff _).mp hw i l hl (by omega)
  intro j lo up
  have h := e j lo up
  rwa [List.getElem?_take,if_pos (by omega),List.getElem?_take,if_pos (by omega)] at h

-- A pair valid on n letters rules out every completion ending in that prefix.
lemma past (w : List (Fin 4)) (p : ℕ × Fin 4) (n : ℕ)
    (hn : n ≤ w.length) (hp : p.1 ≤ n)
    (ok : SquareFree ((w.take n).take p.1 ++ p.2 :: (w.take n).drop p.1))
    (i l : ℕ) (hl : 1 ≤ l)
    (e : ∀ j, i ≤ j → j < i+l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[j]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[j+l]?) : n+1 < i+2*l := by
  have ln : (w.take n).length = n := by simp [hn]
  have z := size (w.take n) p.1 p.2 (by omega)
  by_contra h
  apply (sf_iff _).mp ok i l hl (by omega)
  intro j lo up
  have same := initial w n p.1 p.2 hn hp
  rw [same j (by omega),same (j+l) (by omega)]
  exact e j lo up

lemma restrictPair (w : List (Fin 4)) (p : ℕ × Fin 4) (n : ℕ)
    (hn : n ≤ w.length) (hp : p.1 ≤ n)
    (ok : SquareFree (w.take p.1 ++ p.2 :: w.drop p.1)) :
    SquareFree ((w.take n).take p.1 ++ p.2 :: (w.take n).drop p.1) := by
  have ln : (w.take n).length = n := by simp [hn]
  have z := size (w.take n) p.1 p.2 (by omega)
  apply (sf_iff _).mpr
  intro i l hl hi e
  apply (sf_iff _).mp ok i l hl (by rw [size _ _ _ (by omega)]; omega)
  intro j lo up
  have h := e j lo up
  have same := initial w n p.1 p.2 hn hp
  rwa [same j (by omega),same (j+l) (by omega)] at h

lemma failure (w : List (Fin 4)) (p : ℕ × Fin 4) (hp : p.1 ≤ w.length)
    (bad : ¬SquareFree (w.take p.1 ++ p.2 :: w.drop p.1)) :
    ∃ i l, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧
      ∀ j, i ≤ j → j < i+l →
        (w.take p.1 ++ p.2 :: w.drop p.1)[j]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[j+l]? := by
  simp only [sf_iff,size w p.1 p.2 hp] at bad
  push Not at bad
  exact bad

-- If the shorter hit extends past U+G, comparing the two right
-- matches creates a square of half-length k-l in the original word.
lemma separate (w : List (Fin 4)) (hw : SquareFree w) (G U i j l k : ℕ)
    (gl : G < l) (lt : l < k) (km : k ≤ U) (late : U+G < i+2*l)
    (endk : j+2*k ≤ w.length+1)
    (r : ∀ s, G ≤ s → s+1 < i+l → w[s]? = w[s+l]?)
    (t : ∀ s, G ≤ s → s+1 < j+k → w[s]? = w[s+k]?) : False := by
  apply (sf_iff _).mp hw (G+l) (k-l) (by omega) (by omega)
  intro u lo up
  have a := r (u-l) (by omega) (by omega)
  have b := t (u-l) (by omega) (by omega)
  rw [show u-l+l = u by omega] at a
  rw [show u-l+k = u+(k-l) by omega] at b
  exact a.symm.trans b

-- Choose U large enough for both the word and the gap bound.
-- Beyond U+G, at most one distinct insertion can acquire a square.
set_option maxHeartbeats 850000 in
lemma survive (w : List (Fin 4)) (hw : SquareFree w) (G U : ℕ)
    (gu : 2*G ≤ U) (len : w.length ≤ 2*U) (gw : G ≤ w.length)
    (S : Finset (ℕ × Fin 4))
    (pos : ∀ p ∈ S, p.1 ≤ G)
    (late : ∀ p ∈ S, ∀ i l, 1 ≤ l → i+2*l ≤ w.length+1 →
      (∀ j, i ≤ j → j < i+l →
        (w.take p.1 ++ p.2 :: w.drop p.1)[j]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[j+l]?) → U+G < i+2*l) :
    ∃ T : Finset (ℕ × Fin 4), S.card ≤ T.card + 1 ∧ ∀ p ∈ T, p.1 ≤ G ∧
      SquareFree (w.take p.1 ++ p.2 :: w.drop p.1) := by
  let D := S.filter fun p => ¬SquareFree (w.take p.1 ++ p.2 :: w.drop p.1)
  have small : D.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨mp,np⟩ := Finset.mem_filter.mp hp
    obtain ⟨mq,nq⟩ := Finset.mem_filter.mp hq
    have pg := pos p mp
    have qg := pos q mq
    obtain ⟨i,l,hl,ei,a⟩ := failure w p (by omega) np
    obtain ⟨j,k,hk,ej,b⟩ := failure w q (by omega) nq
    have li := late p mp i l hl ei a
    have lj := late q mq j k hk ej b
    have ip := (through hw (by omega : p.1 ≤ w.length) i l hl ei a).1
    have jq := (through hw (by omega : q.1 ≤ w.length) j k hk ej b).1
    have sf := (sf_iff _).mp hw
    obtain ⟨_,pl,pr,pc⟩ := exI w sf p.1 p.2 (by omega) i l (by omega) ei
      (fun t ht => by rw [show i+l+t = i+t+l by omega]; exact a (i+t) (by omega) (by omega))
    obtain ⟨_,ql,qr,qc⟩ := exI w sf q.1 q.2 (by omega) j k (by omega) ej
      (fun t ht => by rw [show j+k+t = j+t+k by omega]; exact b (j+t) (by omega) (by omega))
    rcases lt_trichotomy l k with h | h | h
    · exact (separate w hw G U i j l k (by omega) h (by omega) li ej
        (fun s hs => pr s (by omega)) (fun s hs => qr s (by omega))).elim
    · subst k
      have pq := same_gap w sf G p.1 q.1 i j l (by omega) qg ip jq ei ej pr ql qr
      have qp := same_gap w sf G q.1 p.1 j i l (by omega) pg jq ip ej ei qr pl pr
      have g : p.1 = q.1 := by omega
      rw [g] at pc
      exact Prod.ext g (Option.some.inj (pc.trans qc.symm))
    · exact (separate w hw G U j i k l (by omega) h (by omega) lj ei
        (fun s hs => qr s (by omega)) (fun s hs => pr s (by omega))).elim
  have sub : D ⊆ S := Finset.filter_subset _ _
  refine ⟨S \ D,by rw [Finset.card_sdiff_of_subset sub]; omega,?_⟩
  intro p hp
  obtain ⟨mp,np⟩ := Finset.mem_sdiff.mp hp
  exact ⟨pos p mp,by by_contra h; exact np (Finset.mem_filter.mpr ⟨mp,h⟩)⟩

lemma extendPairs (w : List (Fin 4)) (hw : SquareFree w) (G U n : ℕ)
    (gu : 2*G ≤ U) (len : w.length ≤ 2*U) (cut : n+1 = U+G)
    (gn : G ≤ n) (nw : n ≤ w.length) (S : Finset (ℕ × Fin 4))
    (ok : ∀ p ∈ S, p.1 ≤ G ∧
      SquareFree ((w.take n).take p.1 ++ p.2 :: (w.take n).drop p.1)) :
    ∃ T : Finset (ℕ × Fin 4), S.card ≤ T.card + 1 ∧ ∀ p ∈ T, p.1 ≤ G ∧
      SquareFree (w.take p.1 ++ p.2 :: w.drop p.1) := by
  apply survive w hw G U gu len (by omega) S (fun p hp => (ok p hp).1)
  intro p hp i l hl _ e
  obtain ⟨g,s⟩ := ok p hp
  rw [← cut]
  exact past w p n nw (by omega) s i l hl e

-- At scale 10 we get the narrow conclusion. This matters when the
-- smaller induction scale is clamped to 10 and its wide bound is too big.
set_option maxHeartbeats 2600000 in
lemma many (base : H1) (step : H2) (B : ℕ) (w : List (Fin 4))
    (lo : 10 ≤ B) (len : w.length = 2*B-2) (hw : SquareFree w)
    (pal : w[0]? = w[2]?) (eq : w[0]? = w[4]?) :
    ∃ (S : Finset (ℕ × Fin 4)) (L : ℕ),
      ((4 ≤ S.card ∧ L = 2*B/5) ∨ (11 ≤ B ∧ 5 ≤ S.card ∧ L = 6*B/11)) ∧
      ∀ p ∈ S, p.1 ≤ L ∧ SquareFree (w.take p.1 ++ p.2 :: w.drop p.1) := by
  induction B using Nat.strong_induction_on generalizing w with
  | h B ih =>
    let G := 2*B/5
    let H := 6*B/11
    let R := B+G-2
    let good := fun (u : List (Fin 4)) (p : ℕ × Fin 4) =>
      SquareFree (u.take p.1 ++ p.2 :: u.drop p.1)
    have letters (t : ℕ) (ht : 5 ≤ t) :
        (w.take t)[0]? = (w.take t)[2]? ∧ (w.take t)[0]? = (w.take t)[4]? := by
      have get (j : ℕ) (hj : j < t) : (w.take t)[j]? = w[j]? := by
        rw [List.getElem?_take,if_pos hj]
      rw [get 0 (by omega),get 2 (by omega),get 4 (by omega)]
      exact ⟨pal,eq⟩
    by_contra fail
    have few (S : Finset (ℕ × Fin 4))
        (ok : ∀ p ∈ S, p.1 ≤ G ∧ good (w.take R) p) : S.card ≤ 4 := by
      obtain ⟨T,k,t⟩ := extendPairs w hw G (B-1) R (by omega) (by omega)
        (by omega) (by omega) (by omega) S ok
      by_contra h
      exact fail ⟨T,G,Or.inl ⟨by omega,rfl⟩,t⟩
    by_cases z : B = 10
    · subst B
      obtain ⟨a,d⟩ := letters 12 (by decide)
      obtain ⟨S,k,s⟩ := base (w.take 12) (by rw [List.length_take]; omega)
        (prefixFree w hw 12) a d
      have := few S s
      omega
    have hb : 11 ≤ B := by omega
    have prior (b : ℕ) (lb : 10 ≤ b) (ub : b < B) :
        ∃ (S : Finset (ℕ × Fin 4)) (L : ℕ),
          ((4 ≤ S.card ∧ L = 2*b/5) ∨ (11 ≤ b ∧ 5 ≤ S.card ∧ L = 6*b/11)) ∧
          ∀ p ∈ S, p.1 ≤ L ∧ good (w.take (2*b-2)) p := by
      obtain ⟨a,d⟩ := letters (2*b-2) (by omega)
      exact ih b ub _ lb (by rw [List.length_take]; omega) (prefixFree w hw _) a d
    have clip (p : ℕ × Fin 4) (s t : ℕ) (g : p.1 ≤ s) (h : s ≤ t) (u : t ≤ w.length)
        (v : good (w.take t) p) : good (w.take s) p := by
      have hst : good ((w.take t).take s) p :=
        restrictPair (w.take t) p s (by rw [List.length_take]; omega) g v
      rwa [List.take_take,Nat.min_eq_left h] at hst
    -- The smaller scale fits within G in either alternative. Five
    -- choices would suffice already, so its four choices exhaust G.
    let b := max 10 ((B+G+1)/2)
    obtain ⟨S,L,k,s⟩ := prior b (by omega) (by omega)
    have lim : L ≤ G := by rcases k with h | h <;> omega
    have ok (r : ℕ × Fin 4) (hr : r ∈ S) : r.1 ≤ G ∧ good (w.take R) r := by
      obtain ⟨g,v⟩ := s r hr
      exact ⟨by omega,clip r R _ (by omega) (by omega) (by omega) v⟩
    have small := few S ok
    have sk : S.card = 4 ∧ L = 2*b/5 := by rcases k with h | h <;> omega
    let U := max (B-1) (2*H)
    let n := U+H-1
    let y := w.take n
    have yn : y.length = n := by rw [show y = w.take n from rfl,List.length_take]; omega
    have allPairs (r : ℕ × Fin 4) : r ∈ S ↔ r.1 ≤ G ∧ good (y.take R) r := by
      unfold y
      rw [List.take_take,Nat.min_eq_left (by omega : R ≤ n)]
      refine ⟨ok r,?_⟩
      intro v
      by_contra fresh
      have le := few (insert r S) (by
        intro q hq
        rcases Finset.mem_insert.mp hq with e | mem
        · subst q
          exact v
        exact ok q mem)
      rw [Finset.card_insert_of_notMem fresh] at le
      omega
    -- The immediately preceding scale supplies a choice lost in the
    -- last two letters, hence a partial repeat already visible in y.
    obtain ⟨A,M,m,t⟩ := prior (B-1) (by omega) (by omega)
    have wide : M ≤ H := by rcases m with h | h <;> omega
    have lost : ∃ p ∈ A, ¬good w p := by
      by_contra none
      push Not at none
      rcases m with h | h
      · refine fail ⟨A,G,Or.inl ⟨h.1,rfl⟩,?_⟩
        intro p hp
        have := (t p hp).1
        exact ⟨by omega,none p hp⟩
      · refine fail ⟨A,H,Or.inr ⟨hb,h.2.1,rfl⟩,?_⟩
        intro p hp
        exact ⟨(t p hp).1.trans wide,none p hp⟩
    obtain ⟨p,hp,bad⟩ := lost
    obtain ⟨pm,val⟩ := t p hp
    have ph := pm.trans wide
    have py : good y p := clip p n _ (by omega) (by omega) (by omega) val
    obtain ⟨i,l,hl,hi,e⟩ := failure w p (by omega) bad
    have endlo := past w p (2*(B-1)-2) (by omega) (by omega) val i l hl e
    have ends : i+2*l ∈ Finset.Icc (2*B-2) (2*B-1) :=
      Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have ip := (through hw (by omega : p.1 ≤ w.length) i l hl hi e).1
    have repeatPart (j : ℕ) (a : i ≤ j) (b : j+l ≤ y.length) :
        (y.take p.1 ++ p.2 :: y.drop p.1)[j]? =
          (y.take p.1 ++ p.2 :: y.drop p.1)[j+l]? := by
      have same := initial w n p.1 p.2 (by omega) (by omega)
      unfold y
      rw [same j (by omega),same (j+l) (by omega)]
      exact e j a (by omega)
    obtain ⟨a,d⟩ := letters n (by omega)
    obtain ⟨T,sz,v⟩ := step B y hb yn (prefixFree w hw n) a d S sk.1
      (fun r hr => le_trans (s r hr).1 (le_of_eq sk.2)) allPairs p ph py i l ip ends repeatPart
    obtain ⟨V,j,u⟩ := extendPairs w hw H U n (by omega) (by omega)
      (by omega) (by omega) (by omega) T v
    exact fail ⟨V,H,Or.inr ⟨hb,by omega,rfl⟩,u⟩

theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1.H2 := by
  intro base step B w h len hw pal _ eq
  obtain ⟨S,L,m,s⟩ := many base step B w h len hw pal eq
  exact ⟨S,L,m.imp_right (fun v => v.2),s⟩

end OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H2_R1
