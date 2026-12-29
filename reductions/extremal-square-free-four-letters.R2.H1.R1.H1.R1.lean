import OMAReductions.R_extremal_square_free_four_letters_R2_H1_R1

-- Reduction extremal-square-free-four-letters.R2.H1.R1.H1.R1 of step extremal-square-free-four-letters.R2.H1.R1.H1
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386187
-- The overlap calculation refines separated by @yaosio in PR 370332,
-- based on left_end by @nlhoahiep in PR 359333.

namespace OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get exI fresh4)

-- Only ordinary square-free extensions of a word of length 3B remain.
-- If gap B is available, it suffices to find two earlier choices.
def H1 : Prop :=
  ∀ (B : ℕ) (x : List (Fin 4)), 2 ≤ B → x.length = 3*B → SquareFree x →
    x[0]? ≠ x[2]? → (∀ c, c ∈ x) →
    let good := fun p : ℕ × Fin 4 => SquareFree (x.take p.1 ++ p.2 :: x.drop p.1)
    (∃ c, good (B,c)) →
    ∃ r s : ℕ × Fin 4, r ≠ s ∧ r.1 < B ∧ s.1 < B ∧ good r ∧ good s

-- If gap B is blocked, one earlier extension has a suffix repeated
-- at the insertion point. Find two other earlier choices in this case.
def H2 : Prop :=
  ∀ (B : ℕ) (x : List (Fin 4)), 2 ≤ B → x.length = 3*B → SquareFree x →
    x[0]? ≠ x[2]? → (∀ c, c ∈ x) →
    let good := fun p : ℕ × Fin 4 => SquareFree (x.take p.1 ++ p.2 :: x.drop p.1)
    (∀ c, ¬good (B,c)) →
    ∀ p : ℕ × Fin 4, p.1 < B → good p →
    (let z := x.take p.1 ++ p.2 :: x.drop p.1
     ∀ j, p.1 ≤ j → j < B → z[j]? = z[j+(2*B+1)]?) →
    ∃ r s : ℕ × Fin 4, r ≠ s ∧ r ≠ p ∧ s ≠ p ∧ r.1 < B ∧ s.1 < B ∧ good r ∧ good s

lemma size (w : List (Fin 4)) (g : ℕ) (c : Fin 4) (hg : g ≤ w.length) :
    (w.take g ++ c :: w.drop g).length = w.length + 1 := by
  simp only [List.length_append,List.length_take,List.length_cons,List.length_drop]
  omega

lemma initial (w : List (Fin 4)) (n g : ℕ) (c : Fin 4) (hn : n ≤ w.length) (hg : g ≤ n)
    (j : ℕ) (hj : j ≤ n) :
    ((w.take n).take g ++ c :: (w.take n).drop g)[j]? = (w.take g ++ c :: w.drop g)[j]? := by
  rw [ins_get _ _ _ (by simp; omega),ins_get _ _ _ (by omega)]
  split
  · rw [List.getElem?_take,if_pos (by omega)]
  · split
    · rfl
    · rw [List.getElem?_take,if_pos (by omega)]

-- Every new square contains the inserted position.
lemma through {w : List (Fin 4)} (hw : SquareFree w) {g : ℕ} {c : Fin 4}
    (hg : g ≤ w.length) (i l : ℕ) (hl : 1 ≤ l) (hi : i+2*l ≤ w.length+1)
    (e : ∀ j, i ≤ j → j < i+l →
      (w.take g ++ c :: w.drop g)[j]? = (w.take g ++ c :: w.drop g)[j+l]?) :
    i ≤ g ∧ g < i+2*l := by
  have sf := (sf_iff w).mp hw
  constructor
  · by_contra bad
    apply sf (i-1) l hl (by omega)
    intro j lo up
    have h := e (j+1) (by omega) (by omega)
    rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),show j+1-1 = j by omega,
      show j+1+l-1 = j+l by omega] at h
    exact h
  · by_contra bad
    apply sf i l hl (by omega)
    intro j lo up
    have h := e j lo up
    rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_pos (by omega),if_pos (by omega)] at h
    exact h

-- Two shifts on the same interval would produce a square of period
-- 2B+1-l. Retaining the start index i bounds the far end of the square.
lemma endpoint (w : List (Fin 4)) (hw : SquareFree w) (B : ℕ)
    (len : 4*B+1 ≤ w.length)
    (copy : ∀ j, B ≤ j → j < 2*B → w[j]? = w[j+(2*B+1)]?)
    (g i l : ℕ) (c : Fin 4) (hg : g ≤ B) (hl : 1 ≤ l) (limit : l ≤ 2*B)
    (hi : i+2*l ≤ w.length+1)
    (e : ∀ t, t < l → (w.take g ++ c :: w.drop g)[i+t]? =
      (w.take g ++ c :: w.drop g)[i+l+t]?) :
    i+2*l ≤ 3*B+1 := by
  have cross : i ≤ g ∧ g < i+2*l := by
    apply through (c:=c) hw (by omega) i l hl hi
    intro j lo up
    have h := e (j-i) (by omega)
    rwa [show i+(j-i) = j by omega,show i+l+(j-i) = j+l by omega] at h
  by_contra late
  have sf := (sf_iff w).mp hw
  obtain ⟨_,_,right,_⟩ := exI w sf g c (by omega) i l (by omega) hi e
  apply sf (B+l) (2*B+1-l) (by omega) (by omega)
  intro j lo up
  have h := right (j-l) (by omega) (by omega)
  have h' := copy (j-l) (by omega) (by omega)
  rw [show j-l+l = j by omega] at h
  rw [show j-l+(2*B+1) = j+(2*B+1-l) by omega] at h'
  exact h.symm.trans h'

-- An odd hit supplies a common repeated interval. At every old gap,
-- testing the prefix for square-freeness now gives exactly the old test.
set_option maxHeartbeats 600000 in
lemma prefix_test (w : List (Fin 4)) (hw : SquareFree w) (B : ℕ)
    (hb : 1 ≤ B) (len : 4*B+1 ≤ w.length) :
  let hit (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i, 1 ≤ l ∧ i + 2*l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?
  let x := w.take (3*B)
  ∀ p : ℕ × Fin 4, p.1 ≤ B → hit p (2*B+1) →
    (∀ r : ℕ × Fin 4, r.1 ≤ B →
      (SquareFree (x.take r.1 ++ r.2 :: x.drop r.1) ↔ ∀ l, l ≤ 2*B → ¬hit r l)) ∧
    (let z := x.take p.1 ++ p.2 :: x.drop p.1
     ∀ j, p.1 ≤ j → j < B → z[j]? = z[j+(2*B+1)]?) := by
  intro hit x p hp hh
  obtain ⟨k,_,hk,eq⟩ := hh
  obtain ⟨kp,_,right,_⟩ := exI w ((sf_iff w).mp hw) p.1 p.2 (by omega)
    k (2*B+1) (by omega) hk eq
  have copy (j : ℕ) (lo : B ≤ j) (up : j < 2*B) : w[j]? = w[j+(2*B+1)]? :=
    right j (by omega) (by omega)
  have nx : x.length = 3*B := by simp only [x,List.length_take]; omega
  constructor
  · intro r hr
    have sz := size x r.1 r.2 (by omega)
    have same := initial w (3*B) r.1 r.2 (by omega) (by omega)
    constructor
    · intro good l limit bad
      obtain ⟨i,hl,hi,e⟩ := bad
      have bound := endpoint w hw B len copy r.1 i l r.2 hr hl limit hi e
      apply (sf_iff _).mp good i l hl (by omega)
      intro j lo up
      have h := e (j-i) (by omega)
      rw [show i+(j-i) = j by omega,show i+l+(j-i) = j+l by omega] at h
      unfold x
      rw [same j (by omega),same (j+l) (by omega)]
      exact h
    · intro safe
      apply (sf_iff _).mpr
      intro i l hl hi e
      apply safe l (by omega)
      refine ⟨i,hl,by omega,?_⟩
      intro t ht
      rw [← same (i+t) (by omega),← same (i+l+t) (by omega),
        show i+l+t = i+t+l by omega]
      exact e (i+t) (by omega) (by omega)
  · intro z j lo up
    have same := initial w (3*B) p.1 p.2 (by omega) (by omega)
    unfold z x
    rw [same j (by omega),same (j+(2*B+1)) (by omega)]
    have h := eq (j-k) (by omega)
    rwa [show k+(j-k) = j by omega,show k+(2*B+1)+(j-k) = j+(2*B+1) by omega] at h

lemma unused {x : List (Fin 4)} (hx : SquareFree x) {c : Fin 4} (hc : c ∉ x)
    (g : ℕ) (hg : g ≤ x.length) : SquareFree (x.take g ++ c :: x.drop g) := by
  apply (sf_iff _).mpr
  intro i l hl hi e
  rw [size x g c hg] at hi
  obtain ⟨lo,up⟩ := through hx hg i l hl hi e
  have miss (j : ℕ) (hj : j < x.length) : x[j]? ≠ some c := by
    intro h
    rw [List.getElem?_eq_getElem hj] at h
    exact hc ((Option.some.inj h) ▸ List.getElem_mem hj)
  by_cases h : g < i+l
  · have eq := e g lo h
    rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_neg (by omega),if_pos rfl,
      if_neg (by omega),if_neg (by omega)] at eq
    exact miss (g+l-1) (by omega) eq.symm
  · have eq := e (g-l) (by omega) (by omega)
    rw [show g-l+l = g by omega,ins_get _ _ _ hg,ins_get _ _ _ hg,
      if_pos (by omega),if_neg (by omega),if_pos rfl] at eq
    exact miss (g-l) (by omega) eq

lemma three_letters {x : List (Fin 4)} (hx : SquareFree x) (nx : x.length = 3)
    (ne : x[0]? ≠ x[2]?) (c : Fin 4) (hc : c ≠ x[0]?.getD 0) :
    SquareFree (x.take 0 ++ c :: x.drop 0) := by
  apply (sf_iff _).mpr
  intro i l hl hi e
  rw [size x 0 c (by omega)] at hi
  have h := (through hx (by omega : 0 ≤ x.length) i l hl hi e).1
  obtain rfl : i = 0 := by omega
  simp only [List.take_zero,List.drop_zero,List.nil_append] at e
  rcases (show l = 1 ∨ l = 2 by omega) with rfl | rfl
  · have eq : some c = x[0]? := e 0 (by decide) (by decide)
    apply hc
    rw [← eq]
    rfl
  · exact ne (e 1 (by decide) (by decide))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R2_H1_R1.H1 := by
  intro available blocked B hb w hw ne len hit safe p q _ hp _ only odd
  let x := w.take (3*B)
  let good := fun r : ℕ × Fin 4 => SquareFree (x.take r.1 ++ r.2 :: x.drop r.1)
  have nx : x.length = 3*B := by simp only [x,List.length_take]; omega
  have get (j : ℕ) (hj : j < 3*B) : x[j]? = w[j]? := by
    rw [show x = w.take (3*B) from rfl,List.getElem?_take,if_pos hj]
  have ne' : x[0]? ≠ x[2]? := by
    rw [get 0 (by omega),get 2 (by omega)]
    exact ne
  have hx : SquareFree x := by
    apply (sf_iff _).mpr
    intro i l hl hi e
    apply (sf_iff _).mp hw i l hl (by omega)
    intro j lo up
    rw [← get j (by omega),← get (j+l) (by omega)]
    exact e j lo up
  have pb : p.1 ≤ B := hp.1
  obtain ⟨test,tail⟩ := prefix_test w hw B hb (by omega) p pb odd
  have gp : good p := (test p pb).mpr hp.2
  have restrict (r : ℕ × Fin 4) (hr : r.1 ≤ B) (gr : good r) : r = p ∨ r = q :=
    only r ⟨hr,(test r hr).mp gr⟩
  have three (r s t : ℕ × Fin 4) (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t)
      (br : r.1 ≤ B) (bs : s.1 ≤ B) (bt : t.1 ≤ B)
      (gr : good r) (gs : good s) (gt : good t) : False := by
    have ar := restrict r br gr
    have as' := restrict s bs gs
    have at' := restrict t bt gt
    rcases ar with rfl | rfl <;> rcases as' with h | h <;> rcases at' with k | k <;>
      first | exact rs h.symm | exact rt k.symm | exact st (h.trans k.symm)
  exfalso
  by_cases small : B = 1
  · let a := x[0]?.getD 0
    obtain ⟨u,hu,_,_⟩ := fresh4 a a a
    obtain ⟨v,hv,vu,_⟩ := fresh4 a u u
    obtain ⟨z,hz,zu,zv⟩ := fresh4 a u v
    exact three (0,z) (0,v) (0,u) (fun h => zv (congrArg Prod.snd h))
      (fun h => zu (congrArg Prod.snd h)) (fun h => vu (congrArg Prod.snd h))
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (three_letters hx (by omega) ne' z hz) (three_letters hx (by omega) ne' v hv)
      (three_letters hx (by omega) ne' u hu)
  have all : ∀ c, c ∈ x := by
    intro c
    by_contra hc
    exact three (0,c) (1,c) (2,c) (by simp) (by simp) (by simp)
      (Nat.zero_le _) hb (show 2 ≤ B by omega)
      (unused hx hc 0 (by omega)) (unused hx hc 1 (by omega)) (unused hx hc 2 (by omega))
  by_cases last : ∃ c, good (B,c)
  · obtain ⟨r,s,rs,br,bs,gr,gs⟩ := available B x (by omega) nx hx ne' all last
    obtain ⟨c,gc⟩ := last
    apply three r s (B,c) rs _ _ br.le bs.le le_rfl gr gs gc
    · intro e
      rw [e] at br
      exact Nat.lt_irrefl B br
    · intro e
      rw [e] at bs
      exact Nat.lt_irrefl B bs
  · have no (c : Fin 4) : ¬good (B,c) := fun h => last ⟨c,h⟩
    have lt : p.1 < B := by
      by_contra hn
      apply no p.2
      rwa [← show p.1 = B by omega,Prod.mk.eta]
    obtain ⟨r,s,rs,rp,sp,br,bs,gr,gs⟩ :=
      blocked B x (by omega) nx hx ne' all no p lt gp tail
    exact three r s p rs rp sp br.le bs.le pb gr gs gp

end OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1
