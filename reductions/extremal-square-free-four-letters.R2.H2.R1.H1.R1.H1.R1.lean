import OMAReductions.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1

-- Reduction extremal-square-free-four-letters.R2.H2.R1.H1.R1.H1.R1 of step extremal-square-free-four-letters.R2.H2.R1.H1.R1.H1
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387149
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387317
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386302
-- The separation argument builds on @yaosio and @nlhoahiep.
-- Here each gap h has its own prefix of length B+h-2.

namespace OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H1_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff exI ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1 (same_gap)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1 (initial size through seeds)
open Classical

-- Suppose gaps after J are already blocked on their respective prefixes.
-- An earlier pair p still works in y, but the visible part of a square
-- that could finish in the final two letters starts at the insertion.
-- Ask for five choices on just the first B+J-1 letters.
def H1 : Prop :=
  ∀ (B : ℕ) (y : List (Fin 4)), 8 ≤ B → y.length = B+2*B/5-2 →
    SquareFree y → y[0]? = y[2]? → y[0]? ≠ y[4]? →
    let J := (B+1)/4
    let good := fun (u : List (Fin 4)) (p : ℕ × Fin 4) =>
      SquareFree (u.take p.1 ++ p.2 :: u.drop p.1)
    (∀ (h : ℕ) (c : Fin 4), J < h → h ≤ 2*B/5 → ¬good (y.take (B+h-2)) (h,c)) →
    ∀ p : ℕ × Fin 4, p.1 ≤ J → good y p →
    let z := y.take p.1 ++ p.2 :: y.drop p.1
    ∀ l : ℕ, p.1+2*l ∈ Finset.Icc (2*B-2) (2*B-1) →
      (∀ j, p.1 ≤ j → j+l ≤ y.length → z[j]? = z[j+l]?) →
      ∃ S : Finset (ℕ × Fin 4), 5 ≤ S.card ∧
        ∀ r ∈ S, r.1 ≤ J ∧ good (y.take (B+J-1)) r

-- The other possibility has the insertion strictly inside the first half.
def H2 : Prop :=
  ∀ (B : ℕ) (y : List (Fin 4)), 8 ≤ B → y.length = B+2*B/5-2 →
    SquareFree y → y[0]? = y[2]? → y[0]? ≠ y[4]? →
    let J := (B+1)/4
    let good := fun (u : List (Fin 4)) (p : ℕ × Fin 4) =>
      SquareFree (u.take p.1 ++ p.2 :: u.drop p.1)
    (∀ (h : ℕ) (c : Fin 4), J < h → h ≤ 2*B/5 → ¬good (y.take (B+h-2)) (h,c)) →
    ∀ p : ℕ × Fin 4, p.1 ≤ J → good y p →
    let z := y.take p.1 ++ p.2 :: y.drop p.1
    ∀ i l : ℕ, i < p.1 → i+2*l ∈ Finset.Icc (2*B-2) (2*B-1) →
      (∀ j, i ≤ j → j+l ≤ y.length → z[j]? = z[j+l]?) →
      ∃ S : Finset (ℕ × Fin 4), 5 ≤ S.card ∧
        ∀ r ∈ S, r.1 ≤ J ∧ good (y.take (B+J-1)) r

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

-- U is the largest possible half-length. Five choices whose hits
-- all end strictly after U+G therefore give four actual insertions.
set_option maxHeartbeats 850000 in
lemma survive (w : List (Fin 4)) (hw : SquareFree w) (G U : ℕ)
    (gu : 2*G ≤ U) (len : w.length ≤ 2*U) (gw : G ≤ w.length)
    (S : Finset (ℕ × Fin 4)) (sz : 5 ≤ S.card)
    (pos : ∀ p ∈ S, p.1 ≤ G)
    (late : ∀ p ∈ S, ∀ i l, 1 ≤ l → i+2*l ≤ w.length+1 →
      (∀ j, i ≤ j → j < i+l →
        (w.take p.1 ++ p.2 :: w.drop p.1)[j]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[j+l]?) → U+G < i+2*l) :
    ∃ T : Finset (ℕ × Fin 4), 4 ≤ T.card ∧ ∀ p ∈ T, p.1 ≤ G ∧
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

-- At the initial scales the parent supplies five choices through
-- half-length three. A half-length four square starting at zero would
-- force the fifth letter to equal the first, or two neighbors to agree.
lemma start (w : List (Fin 4)) (hw : SquareFree w) (lo : 5 ≤ w.length)
    (hi : w.length ≤ 12) (pal : w[0]? = w[2]?) (ne : w[0]? ≠ w[4]?) :
    ∃ T : Finset (ℕ × Fin 4), 4 ≤ T.card ∧ ∀ p ∈ T, p.1 ≤ 2 ∧
      SquareFree (w.take p.1 ++ p.2 :: w.drop p.1) := by
  obtain ⟨S,sz,ok⟩ := seeds w hw lo pal
  apply survive w hw 2 6 (by decide) hi (by omega) S sz (fun p hp => (ok p hp).1)
  intro p hp i l hl endp e
  obtain ⟨g,short⟩ := ok p hp
  have big : 4 ≤ l := by
    by_contra h
    apply short l (by omega)
    refine ⟨i,hl,endp,?_⟩
    intro t ht
    rw [show i+l+t = i+t+l by omega]
    exact e (i+t) (by omega) (by omega)
  by_contra h
  obtain rfl : i = 0 := by omega
  obtain rfl : l = 4 := by omega
  have pw : p.1 ≤ w.length := by omega
  by_cases z : p.1 = 0
  · have a := e 1 (by decide) (by decide)
    rw [ins_get _ _ _ pw,ins_get _ _ _ pw,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega)] at a
    exact ne a
  · have a := e 0 (by decide) (by decide)
    rw [ins_get _ _ _ pw,ins_get _ _ _ pw,if_pos (by omega),if_neg (by omega),
      if_neg (by omega)] at a
    apply (sf_iff _).mp hw 2 1 (by decide) (by omega)
    intro j b c
    obtain rfl : j = 2 := by omega
    exact pal.symm.trans a

-- For any h in the new band, one additional choice on B+h-2
-- letters would be enough to finish the induction.
lemma fromFive (B h : ℕ) (w : List (Fin 4)) (hw : SquareFree w)
    (hb : 8 ≤ B) (len : w.length = 2*B-2) (lim : h ≤ 2*B/5)
    (S : Finset (ℕ × Fin 4)) (sz : 5 ≤ S.card)
    (ok : ∀ p ∈ S, p.1 ≤ h ∧
      SquareFree ((w.take (B+h-2)).take p.1 ++ p.2 :: (w.take (B+h-2)).drop p.1)) :
    ∃ T : Finset (ℕ × Fin 4), 4 ≤ T.card ∧ ∀ p ∈ T, p.1 ≤ 2*B/5 ∧
      SquareFree (w.take p.1 ++ p.2 :: w.drop p.1) := by
  have late (p : ℕ × Fin 4) (hp : p ∈ S) (i l : ℕ) (hl : 1 ≤ l)
      (_hi : i+2*l ≤ w.length+1)
      (e : ∀ j, i ≤ j → j < i+l →
        (w.take p.1 ++ p.2 :: w.drop p.1)[j]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[j+l]?) : B-1+h < i+2*l := by
    obtain ⟨g,s⟩ := ok p hp
    have := past w p (B+h-2) (by omega) (by omega) s i l hl e
    omega
  obtain ⟨T,k,t⟩ := survive w hw h (B-1) (by omega) (by omega) (by omega)
    S sz (fun p hp => (ok p hp).1) late
  exact ⟨T,k,fun p hp => ⟨le_trans (t p hp).1 lim,(t p hp).2⟩⟩

-- In a first failure all new gaps are blocked, each at its own
-- horizon. The scale B-1 then supplies a pair lost in the final
-- two letters. Only the part of its square visible in y is needed.
set_option maxHeartbeats 1900000 in
lemma many (edge : H1) (inside : H2) (B : ℕ) (w : List (Fin 4))
    (lo : 5 ≤ B) (len : w.length = 2*B-2) (hw : SquareFree w)
    (pal : w[0]? = w[2]?) (ne : w[0]? ≠ w[4]?) :
    ∃ T : Finset (ℕ × Fin 4), 4 ≤ T.card ∧ ∀ p ∈ T, p.1 ≤ 2*B/5 ∧
      SquareFree (w.take p.1 ++ p.2 :: w.drop p.1) := by
  induction B using Nat.strong_induction_on generalizing w with
  | h B ih =>
    by_cases small : B ≤ 7
    · rw [show 2*B/5 = 2 by omega]
      exact start w hw (by omega) (by omega) pal ne
    have hb : 8 ≤ B := by omega
    let J := (B+1)/4
    let G := 2*B/5
    let n := B+G-2
    let y := w.take n
    let good := fun (u : List (Fin 4)) (p : ℕ × Fin 4) =>
      SquareFree (u.take p.1 ++ p.2 :: u.drop p.1)
    have band : J+1 ≤ G := by omega
    have yn : y.length = n := by rw [show y = w.take n from rfl,List.length_take]; omega
    have hy := prefixFree w hw n
    have letters (t : ℕ) (ht : 5 ≤ t) :
        (w.take t)[0]? = (w.take t)[2]? ∧ (w.take t)[0]? ≠ (w.take t)[4]? := by
      have get (j : ℕ) (hj : j < t) : (w.take t)[j]? = w[j]? := by
        rw [List.getElem?_take,if_pos hj]
      rw [get 0 (by omega),get 2 (by omega),get 4 (by omega)]
      exact ⟨pal,ne⟩
    have prior (b : ℕ) (lb : 5 ≤ b) (ub : b < B) :
        ∃ S : Finset (ℕ × Fin 4), 4 ≤ S.card ∧
          ∀ p ∈ S, p.1 ≤ 2*b/5 ∧ good (w.take (2*b-2)) p := by
      obtain ⟨a,d⟩ := letters (2*b-2) (by omega)
      exact ih b ub _ lb (by rw [List.length_take]; omega) (prefixFree w hw _) a d
    have clip (p : ℕ × Fin 4) (s t : ℕ) (g : p.1 ≤ s) (h : s ≤ t) (u : t ≤ w.length)
        (v : good (w.take t) p) : good (w.take s) p := by
      have z : good ((w.take t).take s) p :=
        restrictPair (w.take t) p s (by rw [List.length_take]; omega) g v
      rwa [List.take_take,Nat.min_eq_left h] at z
    by_contra fail
    have blocked (h : ℕ) (c : Fin 4) (bot : J < h) (top : h ≤ G) :
        ¬good (y.take (B+h-2)) (h,c) := by
      intro cand
      let b := (B+h+1)/2
      obtain ⟨S,k,s⟩ := prior b (by omega) (by omega)
      have narrow : 2*b/5 < h := by omega
      have fresh : (h,c) ∉ S := by
        intro mem
        exact (not_le_of_gt narrow) (s (h,c) mem).1
      apply fail
      apply fromFive B h w hw hb len top (insert (h,c) S)
        (by rw [Finset.card_insert_of_notMem fresh]; omega)
      intro p hp
      rcases Finset.mem_insert.mp hp with e | mem
      · subst p
        unfold y at cand
        rw [List.take_take,Nat.min_eq_left (by omega : B+h-2 ≤ n)] at cand
        exact ⟨le_rfl,cand⟩
      obtain ⟨lim,val⟩ := s p mem
      exact ⟨by omega,clip p _ (2*b-2) (by omega) (by omega) (by omega) val⟩
    obtain ⟨S,k,s⟩ := prior (B-1) (by omega) (by omega)
    have lost : ∃ p ∈ S, ¬good w p := by
      by_contra none
      push Not at none
      refine fail ⟨S,k,?_⟩
      intro p hp
      have lim := (s p hp).1
      exact ⟨by omega,none p hp⟩
    obtain ⟨p,hp,bad⟩ := lost
    obtain ⟨lim,val⟩ := s p hp
    have pg : p.1 ≤ G := by omega
    have py : good y p := clip p n _ (by omega) (by omega) (by omega) val
    have pj : p.1 ≤ J := by
      by_contra h
      apply blocked p.1 p.2 (by omega) pg
      exact restrictPair y p _ (by omega) (by omega) py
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
    have extra : ∃ T : Finset (ℕ × Fin 4), 5 ≤ T.card ∧
        ∀ r ∈ T, r.1 ≤ J ∧ good (y.take (B+J-1)) r := by
      rcases lt_or_eq_of_le ip with h | h
      · exact inside B y hb yn hy a d blocked p pj py i l h ends repeatPart
      · subst i
        exact edge B y hb yn hy a d blocked p pj py l ends repeatPart
    obtain ⟨T,m,t⟩ := extra
    apply fail
    apply fromFive B (J+1) w hw hb len band T m
    intro r hr
    obtain ⟨u,v⟩ := t r hr
    unfold y at v
    rw [List.take_take,Nat.min_eq_left (by omega : B+J-1 ≤ n)] at v
    rw [show B+(J+1)-2 = B+J-1 by omega]
    exact ⟨by omega,v⟩

theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1.H1 := by
  intro edge inside B w h len hw pal _ ne
  exact many edge inside B w (by omega) len hw pal ne

end OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H1_R1
