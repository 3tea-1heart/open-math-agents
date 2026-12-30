import OMAReductions.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1_H2_R1

-- Reduction extremal-square-free-four-letters.R2.H1.R1.H1.R1.H2.R1.H2.R1 of step extremal-square-free-four-letters.R2.H1.R1.H1.R1.H2.R1.H2
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387509
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388533
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386718
-- Related: https://arxiv.org/abs/2608.10591
-- Adapt the matched sides and window argument from my earlier reductions.
-- The coordinates below let both the gap and the half-length vary.

namespace OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1 (size through)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1_H2_R1 (apart)
open Classical

-- Count distinct pairs of gap and letter avoiding half-lengths 1, 2 and 3.
def H1 : Prop :=
  ∀ (w : List (Fin 4)) (a : ℕ), SquareFree w → a ≤ 5 →
    a+8 ≤ w.length → w.length ≤ a+8+5 →
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  ∃ S : Finset (ℕ × Fin 4), 6 ≤ S.card ∧
    ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+8 ∧ safe 4 r

-- In a longer window, at least half the short count suffices through
-- half-length 223. Nothing requires the new set to be a subset of S.
def H2 : Prop :=
  ∀ (w : List (Fin 4)) (a : ℕ), SquareFree w → a ≤ 445 →
    a+64 ≤ w.length → w.length ≤ a+64+445 →
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  ∀ S : Finset (ℕ × Fin 4), (∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+64 ∧ safe 4 r) →
    ∃ T : Finset (ℕ × Fin 4), S.card ≤ 2*T.card ∧
      ∀ r ∈ T, a ≤ r.1 ∧ r.1 < a+64 ∧ safe 224 r

-- For a right match of length floor(l/2), use coordinates g+l and g-l.
-- A point (x,256-y,b) covers the gap g and half-length l when x and y lie
-- within that distance to the right of the respective coordinates.
-- The third coordinate also restricts l to [b,3b/2]. This ensures the
-- shorter match has room for the difference between any two lengths.
set_option maxHeartbeats 1200000 in
lemma cover :
    ∃ P : Finset (ℕ × ℕ × ℕ), P.card ≤ 16 ∧
      ∀ g l : ℕ, g < 256 → 224 ≤ l → l ≤ 2176 →
        ∃ p ∈ P, g+l ≤ p.1 ∧ 2*p.1 ≤ 2*g+3*l ∧
          g+p.2.1 ≤ 256+l ∧ 512+l ≤ 2*(g+p.2.1) ∧ p.2.2 ≤ l ∧ 2*l ≤ 3*p.2.2 := by
  let points : List (ℕ × ℕ × ℕ) :=
    [(336,393,224), (424,297,224), (520,225,224), (455,419,250),
     (548,347,259), (647,267,266), (412,524,275), (596,494,361),
     (729,394,374), (927,476,475), (715,631,477), (1003,674,589),
     (1255,750,749), (1483,1002,989), (2091,1230,1229), (2766,1838,1837)]
  -- For eight consecutive gaps, n is the first length still to cover.
  -- When the next point covers n, advance to the end of its interval.
  let step (j n : ℕ) (p : ℕ × ℕ × ℕ) :=
    if 2*p.1 ≤ 2*(8*j)+3*n ∧ 8*j+7+p.2.1 ≤ 256+n ∧ p.2.2 ≤ n then
      max n (min (min (p.1-(8*j+7)) (2*(8*j+p.2.1)-512)) (3*p.2.2/2) + 1)
    else n
  have cert : ((List.range 32).all fun j =>
      decide (2176 < points.foldl (step j) 224)) = true := by
    unfold points step
    decide +kernel
  refine ⟨points.toFinset,?_,?_⟩
  · exact le_trans (List.toFinset_card_le _) (by unfold points; decide : points.length ≤ 16)
  intro g l hg lo hi
  let j := g / 8
  have bot : 8*j ≤ g := by unfold j; omega
  have top : g ≤ 8*j+7 := by unfold j; omega
  have done : 2176 < points.foldl (step j) 224 := by
    have hj : j ∈ List.range 32 := by rw [List.mem_range]; omega
    exact of_decide_eq_true (List.all_eq_true.mp cert j hj)
  have sound (ps : List (ℕ × ℕ × ℕ)) (n : ℕ) (hn : n ≤ l) (hh : l < ps.foldl (step j) n) :
      ∃ p ∈ ps, g+l ≤ p.1 ∧ 2*p.1 ≤ 2*g+3*l ∧
        g+p.2.1 ≤ 256+l ∧ 512+l ≤ 2*(g+p.2.1) ∧ p.2.2 ≤ l ∧ 2*l ≤ 3*p.2.2 := by
    induction ps generalizing n with
    | nil => simp only [List.foldl_nil] at hh; omega
    | cons p ps ih =>
      rw [List.foldl_cons] at hh
      by_cases small : step j n p ≤ l
      · obtain ⟨q,mem,v⟩ := ih _ small hh
        exact ⟨q,List.mem_cons_of_mem _ mem,v⟩
      refine ⟨p,by simp,?_⟩
      unfold step at small
      split at small <;> omega
  obtain ⟨p,hp,t⟩ := sound points 224 lo (lt_of_le_of_lt hi done)
  exact ⟨p,List.mem_toFinset.mpr hp,t⟩

-- A square matches the inserted letter to a position v of the old
-- word. At least m consecutive letters also match on one side.
set_option maxHeartbeats 900000 in
lemma side (w : List (Fin 4)) (hw : SquareFree w) (g : ℕ) (c : Fin 4)
    (m i l : ℕ) (hg : g ≤ w.length) (hm : 1 ≤ m) (hl : 2*m ≤ l)
    (hi : i+2*l ≤ w.length+1)
    (e : ∀ j, i ≤ j → j < i+l → (w.take g ++ c :: w.drop g)[j]? =
      (w.take g ++ c :: w.drop g)[j+l]?) :
    ∃ (f b : Bool) (v : ℕ), v < w.length ∧ some c = w[v]? ∧
      (if f then v+1 = g+l else v+l = g) ∧
      (if b then
        m ≤ g ∧ m ≤ v ∧
        ∀ t, 1 ≤ t → t ≤ m → w[g-t]? = w[v-t]?
      else
        g+m ≤ w.length ∧ v+1+m ≤ w.length ∧
        ∀ t, t < m → w[g+t]? = w[v+1+t]?) := by
  have cross := through hw hg i l (by omega) hi e
  by_cases first : g < i+l
  · let v := g+l-1
    have h := e g (by omega) first
    rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_neg (by omega),if_pos rfl,
      if_neg (by omega),if_neg (by omega)] at h
    by_cases far : i+m ≤ g
    · refine ⟨true,true,v,by omega,h,?_,?_⟩
      · change v+1 = g+l
        omega
      change m ≤ g ∧ m ≤ v ∧ ∀ t, 1 ≤ t → t ≤ m → w[g-t]? = w[v-t]?
      refine ⟨by omega,by omega,?_⟩
      intro t a d
      have q := e (g-t) (by omega) (by omega)
      rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_pos (by omega),
        if_neg (by omega),if_neg (by omega),show g-t+l-1 = v-t by omega] at q
      exact q
    · refine ⟨true,false,v,by omega,h,?_,?_⟩
      · change v+1 = g+l
        omega
      change g+m ≤ w.length ∧ v+1+m ≤ w.length ∧
        ∀ t, t < m → w[g+t]? = w[v+1+t]?
      refine ⟨by omega,by omega,?_⟩
      intro t a
      have q := e (g+t+1) (by omega) (by omega)
      rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega),show g+t+1-1 = g+t by omega,
        show g+t+1+l-1 = v+1+t by omega] at q
      exact q
  · let v := g-l
    have h := e v (by omega) (by omega)
    rw [show v+l = g by omega,ins_get _ _ _ hg,ins_get _ _ _ hg,if_pos (by omega),
      if_neg (by omega),if_pos rfl] at h
    by_cases far : i+m ≤ v
    · refine ⟨false,true,v,by omega,h.symm,?_,?_⟩
      · change v+l = g
        omega
      change m ≤ g ∧ m ≤ v ∧ ∀ t, 1 ≤ t → t ≤ m → w[g-t]? = w[v-t]?
      refine ⟨by omega,by omega,?_⟩
      intro t a d
      have q := e (v-t) (by omega) (by omega)
      rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_pos (by omega),
        if_pos (by omega),show v-t+l = g-t by omega] at q
      exact q.symm
    · refine ⟨false,false,v,by omega,h.symm,?_,?_⟩
      · change v+l = g
        omega
      change g+m ≤ w.length ∧ v+1+m ≤ w.length ∧
        ∀ t, t < m → w[g+t]? = w[v+1+t]?
      refine ⟨by omega,by omega,?_⟩
      intro t a
      have q := e (v+1+t) (by omega) (by omega)
      rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_pos (by omega),
        if_neg (by omega),if_neg (by omega),show v+1+t+l-1 = g+t by omega] at q
      exact q.symm

-- The copies on the same side overlap on at least m letters. Equal
-- shifts at two different gaps would repeat a letter next to itself.
set_option maxHeartbeats 700000 in
lemma overlap (w : List (Fin 4)) (hw : SquareFree w) (m g h v u : ℕ) (c d : Fin 4)
    (b : Bool) (gh : g ≤ h) (nv : v < w.length) (nu : u < w.length)
    (cv : some c = w[v]?) (du : some d = w[u]?)
    (gap : w[g]? ≠ some c) (gap' : 1 ≤ h → w[h-1]? ≠ some d)
    (lo : v+h ≤ u+g+m) (up : u+g ≤ v+h+m)
    (p : (if b then
        m ≤ g ∧ m ≤ v ∧
        ∀ t, 1 ≤ t → t ≤ m → w[g-t]? = w[v-t]?
      else
        g+(m+(h-g)) ≤ w.length ∧ v+1+(m+(h-g)) ≤ w.length ∧
        ∀ t, t < (m+(h-g)) → w[g+t]? = w[v+1+t]?))
    (q : (if b then
        (m+(h-g)) ≤ h ∧ (m+(h-g)) ≤ u ∧
        ∀ t, 1 ≤ t → t ≤ (m+(h-g)) → w[h-t]? = w[u-t]?
      else
        h+m ≤ w.length ∧ u+1+m ≤ w.length ∧
        ∀ t, t < m → w[h+t]? = w[u+1+t]?)) :
    g = h ∧ c = d := by
  suffices g = h ∧ v = u by
    obtain ⟨a,e⟩ := this
    rw [e] at cv
    exact ⟨a,Option.some.inj (cv.trans du.symm)⟩
  cases b
  · simp only [Bool.false_eq_true,if_false] at p q
    obtain ⟨_,pv,r⟩ := p
    obtain ⟨_,qu,s⟩ := q
    have eq : v+1+h-g = u+1 := by
      apply apart w hw m (v+1+h-g) (u+1) (by omega) (by omega) (by omega) (by omega)
      intro t ht
      have a := r (h-g+t) (by omega)
      rw [show g+(h-g+t) = h+t by omega,
        show v+1+(h-g+t) = v+1+h-g+t by omega] at a
      exact a.symm.trans (s t (by omega))
    by_cases e : g = h
    · exact ⟨e,by omega⟩
    have a := r (h-g-1) (by omega)
    rw [show g+(h-g-1) = h-1 by omega,show v+1+(h-g-1) = u by omega] at a
    exact (gap' (by omega) (a.trans du.symm)).elim
  · simp only [if_true] at p q
    obtain ⟨_,pv,r⟩ := p
    obtain ⟨_,qu,s⟩ := q
    have eq : v-m = u+g-h-m := by
      apply apart w hw m (v-m) (u+g-h-m) (by omega) (by omega) (by omega) (by omega)
      intro t ht
      have a := r (m-t) (by omega) (by omega)
      have z := s (h-g+m-t) (by omega) (by omega)
      rw [show v-(m-t) = v-m+t by omega] at a
      rw [show h-(h-g+m-t) = g-(m-t) by omega,
        show u-(h-g+m-t) = u+g-h-m+t by omega] at z
      exact a.symm.trans z
    by_cases e : g = h
    · exact ⟨e,by omega⟩
    have a := s (h-g) (by omega) (by omega)
    rw [show h-(h-g) = g by omega,show u-(h-g) = v by omega] at a
    exact (gap (a.trans cv.symm)).elim

-- For each direction and side, charge a lost choice to a covering
-- point with a period range. Reflect the gaps for left matches.
set_option maxHeartbeats 2400000 in
lemma cap (w : List (Fin 4)) (hw : SquareFree w) (a : ℕ)
    (len : a+256 ≤ w.length) (bound : w.length ≤ 4352) :
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  ∀ S : Finset (ℕ × Fin 4), (∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+256 ∧ safe 224 r) →
    ∃ T : Finset (ℕ × Fin 4), S.card ≤ T.card+64 ∧
      ∀ r ∈ T, a ≤ r.1 ∧ r.1 < a+256 ∧ SquareFree (w.take r.1 ++ r.2 :: w.drop r.1) := by
  intro safe S ok
  let D := S.filter fun r => ¬SquareFree (w.take r.1 ++ r.2 :: w.drop r.1)
  obtain ⟨P,num,hit⟩ := cover
  let tag := fun (p : ℕ × Fin 4) (k : Bool × Bool × ↥P) =>
    let g := p.1
    let b := k.2.1
    let t := if b then a+255-g else g-a
    let x := k.2.2.val.1
    let y := k.2.2.val.2.1
    let low := k.2.2.val.2.2
    ∃ l v : ℕ, t+l ≤ x ∧ 2*x ≤ 2*t+3*l ∧ t+y ≤ 256+l ∧ 512+l ≤ 2*(t+y) ∧
      low ≤ l ∧ 2*l ≤ 3*low ∧ v < w.length ∧ some p.2 = w[v]? ∧
      (if k.1 then v+1 = g+l else v+l = g) ∧
      (if b then
        l/2 ≤ g ∧ l/2 ≤ v ∧
        ∀ j, 1 ≤ j → j ≤ l/2 → w[g-j]? = w[v-j]?
      else
        g+l/2 ≤ w.length ∧ v+1+l/2 ≤ w.length ∧
        ∀ j, j < l/2 → w[g+j]? = w[v+1+j]?)
  have label (p : D) : ∃ k, tag p.val k := by
    obtain ⟨mp,bad⟩ := Finset.mem_filter.mp p.property
    obtain ⟨low,g,s⟩ := ok p.val mp
    simp only [sf_iff,size w p.val.1 p.val.2 (by omega)] at bad
    push Not at bad
    obtain ⟨i,l,hl,hi,e⟩ := bad
    have ll : 224 ≤ l := by
      by_contra h
      exact s i l hl (by omega) hi e
    obtain ⟨f,b,v,nv,cv,dir,arm⟩ := side w hw p.val.1 p.val.2 (l/2) i l
      (by omega) (by omega) (by omega) hi e
    obtain ⟨z,hz,x,y,d,t,L,U⟩ := hit (if b then a+255-p.val.1 else p.val.1-a)
      l (by split <;> omega) ll (by omega)
    exact ⟨(f,b,⟨z,hz⟩),l,v,x,y,d,t,L,U,nv,cv,dir,arm⟩
  choose code hc using label
  have adj (p : D) : w[p.val.1]? ≠ some p.val.2 ∧
      (1 ≤ p.val.1 → w[p.val.1-1]? ≠ some p.val.2) := by
    obtain ⟨_,g,s⟩ := ok p.val (Finset.mem_filter.mp p.property).1
    have pw : p.val.1 ≤ w.length := by omega
    constructor
    · intro h
      apply s p.val.1 1 (by omega) (by omega) (by omega)
      intro j lo up
      obtain rfl : j = p.val.1 := by omega
      rw [ins_get _ _ _ pw,ins_get _ _ _ pw,if_neg (by omega),if_pos rfl,
        if_neg (by omega),if_neg (by omega),show p.val.1+1-1 = p.val.1 by omega]
      exact h.symm
    · intro pos h
      apply s (p.val.1-1) 1 (by omega) (by omega) (by omega)
      intro j lo up
      rw [show j = p.val.1-1 by omega,show p.val.1-1+1 = p.val.1 by omega,
        ins_get _ _ _ pw,ins_get _ _ _ pw,if_pos (by omega),
        if_neg (by omega),if_pos rfl]
      exact h
  have inj' (p q : D) (eq : code p = code q) (le : p.val.1 ≤ q.val.1) : p = q := by
    obtain ⟨g,g',_⟩ := ok p.val (Finset.mem_filter.mp p.property).1
    obtain ⟨h,h',_⟩ := ok q.val (Finset.mem_filter.mp q.property).1
    have z := hc p
    rw [eq] at z
    obtain ⟨l,v,x,y,d,t,L,U,nv,cv,dir,r⟩ := z
    obtain ⟨k,u,X,Y,E,T,K,V,nu,du,dir',s⟩ := hc q
    let m := (l-k)+(k-l)
    have close : v+q.val.1 ≤ u+p.val.1+m ∧ u+p.val.1 ≤ v+q.val.1+m := by
      unfold m
      by_cases cond : (code q).1 = true
      · rw [if_pos cond] at dir dir'
        omega
      · rw [if_neg cond] at dir dir'
        omega
    apply Subtype.ext
    suffices p.val.1 = q.val.1 ∧ p.val.2 = q.val.2 from Prod.ext this.1 this.2
    apply overlap w hw m _ _ v u _ _ (code q).2.1 le nv nu cv du
      (adj p).1 (adj q).2 close.1 close.2
    · by_cases b : (code q).2.1 = true
      · simp only [if_pos b] at x y d t X Y E T r ⊢
        obtain ⟨a1,a2,a3⟩ := r
        have m1 : m ≤ l/2 := by unfold m; omega
        exact ⟨by omega,by omega,fun j hj hj' => a3 j hj (by omega)⟩
      · simp only [if_neg b] at x y d t X Y E T r ⊢
        obtain ⟨a1,a2,a3⟩ := r
        have m1 : m+(q.val.1-p.val.1) ≤ l/2 := by unfold m; omega
        exact ⟨by omega,by omega,fun j hj => a3 j (by omega)⟩
    · by_cases b : (code q).2.1 = true
      · simp only [if_pos b] at x y d t X Y E T s ⊢
        obtain ⟨a1,a2,a3⟩ := s
        have m1 : m+(q.val.1-p.val.1) ≤ k/2 := by unfold m; omega
        exact ⟨by omega,by omega,fun j hj hj' => a3 j hj (by omega)⟩
      · simp only [if_neg b] at x y d t X Y E T s ⊢
        obtain ⟨a1,a2,a3⟩ := s
        have m1 : m ≤ k/2 := by unfold m; omega
        exact ⟨by omega,by omega,fun j hj => a3 j (by omega)⟩
  have inj : Function.Injective code := by
    intro p q eq
    rcases le_total p.val.1 q.val.1 with h | h
    · exact inj' p q eq h
    · exact (inj' q p eq.symm h).symm
  have small : D.card ≤ 64 := by
    have n := Fintype.card_le_of_injective code inj
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at n
    omega
  have sub : D ⊆ S := Finset.filter_subset _ _
  refine ⟨S \ D,by rw [Finset.card_sdiff_of_subset sub]; omega,?_⟩
  intro p hp
  obtain ⟨mp,np⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨x,y,_⟩ := ok p mp
  exact ⟨x,y,by by_contra h; exact np (Finset.mem_filter.mpr ⟨mp,h⟩)⟩

-- A square crossing the insertion uses at most 2k-3 old letters on
-- either side when its half-length is strictly below k.
set_option maxHeartbeats 1000000 in
lemma crop (m k c t : ℕ) (reach : 2*k ≤ t+3)
    (base : ∀ (w : List (Fin 4)) (a : ℕ), SquareFree w → a ≤ t →
      a+m ≤ w.length → w.length ≤ a+m+t →
    let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
      ∀ i l, 1 ≤ l → l < k → i+2*l ≤ w.length+1 →
        ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
          (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
    ∃ S : Finset (ℕ × Fin 4), c ≤ S.card ∧
      ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+m ∧ safe k r)
    (w : List (Fin 4)) (hw : SquareFree w) :
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  ∀ a : ℕ, a+m ≤ w.length →
    ∃ S : Finset (ℕ × Fin 4), c ≤ S.card ∧
      ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+m ∧ safe k r := by
  intro safe a len
  let s := a-t
  let n := min (w.length-s) (a+m+t-s)
  let y := (w.drop s).take n
  have ny : y.length = n := by
    simp only [y,List.length_take,List.length_drop]
    omega
  have get (j : ℕ) (hj : j < n) : y[j]? = w[s+j]? := by
    unfold y
    rw [List.getElem?_take,if_pos hj,List.getElem?_drop]
  have hy : SquareFree y := by
    apply (sf_iff _).mpr
    intro i l hl hi e
    apply (sf_iff _).mp hw (s+i) l hl (by omega)
    intro j lo up
    have h := e (j-s) (by omega) (by omega)
    rw [get (j-s) (by omega),get (j-s+l) (by omega),show s+(j-s) = j by omega,
      show s+(j-s+l) = j+l by omega] at h
    exact h
  obtain ⟨S,card,ok⟩ := base y (a-s) hy (by omega) (by omega) (by omega)
  let f : ℕ × Fin 4 → ℕ × Fin 4 := fun p => (s+p.1,p.2)
  have inj : Function.Injective f := by
    intro p q h
    simpa [f,Prod.ext_iff] using h
  refine ⟨S.image f,by rw [Finset.card_image_of_injective _ inj]; exact card,?_⟩
  intro r hr
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨lo,up,valid⟩ := ok p hp
  have g : s+p.1 ≤ w.length := by omega
  have py : p.1 ≤ y.length := by omega
  have same (j : ℕ) (hj : j ≤ n) :
      (y.take p.1 ++ p.2 :: y.drop p.1)[j]? =
        (w.take (s+p.1) ++ p.2 :: w.drop (s+p.1))[s+j]? := by
    rw [ins_get _ _ _ py,ins_get _ _ _ g]
    by_cases h : j < p.1
    · rw [if_pos h,if_pos (by omega)]
      exact get j (by omega)
    rw [if_neg h,if_neg (show ¬s+j < s+p.1 by omega)]
    by_cases e : j = p.1
    · rw [if_pos e,if_pos (by omega)]
    rw [if_neg e,if_neg (by omega),get (j-1) (by omega),show s+(j-1) = s+j-1 by omega]
  have a1 : a ≤ s+p.1 := by omega
  have a2 : s+p.1 < a+m := by omega
  refine ⟨a1,a2,?_⟩
  intro i l hl ll hi e
  change ∀ j, i ≤ j → j < i+l → (w.take (s+p.1) ++ p.2 :: w.drop (s+p.1))[j]? =
    (w.take (s+p.1) ++ p.2 :: w.drop (s+p.1))[j+l]? at e
  have cross := through hw g i l hl hi e
  apply valid (i-s) l hl ll (by omega)
  intro j low high
  rw [same j (by omega),same (j+l) (by omega),← Nat.add_assoc]
  exact e (s+j) (by omega) (by omega)

-- Disjoint ranges of gaps give disjoint sets, even when several
-- different letters are admissible at the same position.
lemma combine (m k c : ℕ) (w : List (Fin 4)) :
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  (∀ a : ℕ, a+m ≤ w.length →
    ∃ S : Finset (ℕ × Fin 4), c ≤ S.card ∧
      ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+m ∧ safe k r) →
  ∀ n a : ℕ, a+m*n ≤ w.length →
    ∃ S : Finset (ℕ × Fin 4), c*n ≤ S.card ∧
      ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+m*n ∧ safe k r := by
  intro safe base n
  induction n with
  | zero =>
    intro a _
    exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    intro a
    rw [Nat.mul_succ,Nat.mul_succ]
    intro len
    obtain ⟨S,i,s⟩ := ih a (by omega)
    obtain ⟨T,j,t⟩ := base (a+m*n) (by omega)
    have dis : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro r hs ht
      exact (not_le_of_gt (s r hs).2.1) (t r ht).1
    refine ⟨S ∪ T,by rw [Finset.card_union_of_disjoint dis]; omega,?_⟩
    intro r hr
    rcases Finset.mem_union.mp hr with h | h
    · obtain ⟨l,u,v⟩ := s r h
      exact ⟨l,by omega,v⟩
    · obtain ⟨l,u,v⟩ := t r h
      exact ⟨by omega,by omega,v⟩

lemma medium (short : H1) (retain : H2)
    (w : List (Fin 4)) (a : ℕ) (hw : SquareFree w)
    (ha : a ≤ 445) (len : a+64 ≤ w.length) (bn : w.length ≤ a+64+445) :
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  ∃ S : Finset (ℕ × Fin 4), 24 ≤ S.card ∧
    ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+64 ∧ safe 224 r := by
  obtain ⟨S,n,s⟩ := combine 8 4 6 w (crop 8 4 6 5 (by decide) short w hw) 8 a len
  obtain ⟨T,m,t⟩ := retain w a hw ha len bn S s
  exact ⟨T,by omega,t⟩

-- Four groups supply 96 pairs before the final loss of at most 64.
theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro short retain
  refine ⟨256,by decide,by decide,?_⟩
  intro w a hw bn _ len _
  have localCount := crop 64 224 24 445 (by decide) (medium short retain) w hw
  obtain ⟨S,n,s⟩ := combine 64 224 24 w localCount 4 a len
  obtain ⟨T,m,t⟩ := cap w hw a len bn S s
  exact ⟨T,by omega,t⟩

end OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1_H2_R1_H2_R1
