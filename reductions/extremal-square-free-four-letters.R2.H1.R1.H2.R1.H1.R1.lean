import OMAReductions.R_extremal_square_free_four_letters_R2_H1_R1_H2_R1

-- Reduction extremal-square-free-four-letters.R2.H1.R1.H2.R1.H1.R1 of step extremal-square-free-four-letters.R2.H1.R1.H2.R1.H1
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386718
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387509
-- Related: https://arxiv.org/abs/2608.10591
-- The packing argument adapts my earlier equal-width proof. It uses
-- the position of the insertion in the square as in Hng and Rathke.

namespace OMA.R_extremal_square_free_four_letters_R2_H1_R1_H2_R1_H1_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H2_R1 (size through)
open Classical

-- A finite initial segment. The three choices need not be in distinct gaps.
def H1 : Prop :=
  ∀ (m : ℕ) (x : List (Fin 4)), 3 ≤ m → m < 48 → x.length = 3*m-2 →
    SquareFree x → x[0]? ≠ x[2]? →
    ∃ S : Finset (ℕ × Fin 4), 3 ≤ S.card ∧
      ∀ r ∈ S, r.1 < m ∧ SquareFree (x.take r.1 ++ r.2 :: x.drop r.1)

-- Only a single extension per block is needed. Its context is bounded
-- by 3072 letters on each side, even for arbitrarily long source words.
def H2 : Prop :=
  ∀ (x : List (Fin 4)) (a : ℕ), SquareFree x → a ≤ 3072 →
    a+16 ≤ x.length → x.length ≤ a+16+3072 →
    ∃ (g : ℕ) (c : Fin 4), a ≤ g ∧ g < a+16 ∧ SquareFree (x.take g ++ c :: x.drop g)

-- Equal blocks of length m in a square-free word either coincide or
-- start more than m positions apart.
lemma apart (w : List (Fin 4)) (hw : SquareFree w) (m u v : ℕ)
    (hu : u+m ≤ w.length) (hv : v+m ≤ w.length)
    (uv : u ≤ v+m) (vu : v ≤ u+m)
    (same : ∀ t, t < m → w[u+t]? = w[v+t]?) : u = v := by
  have sf := (sf_iff w).mp hw
  rcases lt_trichotomy u v with h | h | h
  · exfalso
    apply sf u (v-u) (by omega) (by omega)
    intro j a b
    have e := same (j-u) (by omega)
    rwa [show u+(j-u) = j by omega,show v+(j-u) = j+(v-u) by omega] at e
  · exact h
  · exfalso
    apply sf v (u-v) (by omega) (by omega)
    intro j a b
    have e := (same (j-v) (by omega)).symm
    rwa [show v+(j-v) = j by omega,show u+(j-v) = j+(u-v) by omega] at e

-- A square matches the inserted letter to a position v of the old
-- word. At least m consecutive letters also match on one side.
set_option maxHeartbeats 900000 in
lemma witness (w : List (Fin 4)) (hw : SquareFree w) (g : ℕ) (c : Fin 4)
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
lemma agree (w : List (Fin 4)) (hw : SquareFree w) (k m g h v u : ℕ) (c d : Fin 4)
    (b : Bool) (gh : g ≤ h) (near : h < g+k) (nv : v < w.length) (nu : u < w.length)
    (cv : some c = w[v]?) (du : some d = w[u]?)
    (gap : w[g]? ≠ some c) (gap' : 1 ≤ h → w[h-1]? ≠ some d)
    (lo : v+h ≤ u+g+m) (up : u+g ≤ v+h+m)
    (p : (if b then
        (k+m) ≤ g ∧ (k+m) ≤ v ∧
        ∀ t, 1 ≤ t → t ≤ (k+m) → w[g-t]? = w[v-t]?
      else
        g+(k+m) ≤ w.length ∧ v+1+(k+m) ≤ w.length ∧
        ∀ t, t < (k+m) → w[g+t]? = w[v+1+t]?))
    (q : (if b then
        (k+m) ≤ h ∧ (k+m) ≤ u ∧
        ∀ t, 1 ≤ t → t ≤ (k+m) → w[h-t]? = w[u-t]?
      else
        h+(k+m) ≤ w.length ∧ u+1+(k+m) ≤ w.length ∧
        ∀ t, t < (k+m) → w[h+t]? = w[u+1+t]?)) :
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

-- Use three ranges beginning at 4m, 5m and floor(13m/2).
-- At each lower endpoint half of the length covers m plus the
-- entire range width. The two directions and two sides give 12 losses.
set_option maxHeartbeats 1400000 in
lemma losses (w : List (Fin 4)) (hw : SquareFree w) (a m : ℕ)
    (hm : 1 ≤ m) (len : a+m ≤ w.length) :
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < 4*k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  ∀ S : Finset (ℕ × Fin 4), (∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+m ∧ safe m r) →
    ∃ T : Finset (ℕ × Fin 4), S.card ≤ T.card+12 ∧
      ∀ r ∈ T, a ≤ r.1 ∧ r.1 < a+m ∧ safe (2*m) r := by
  intro safe S ok
  let D := S.filter fun r => ¬safe (2*m) r
  let start (t : Fin 3) := if t.val = 0 then 4*m else if t.val = 1 then 5*m else 6*m+m/2
  let span (t : Fin 3) := if t.val = 0 then m else if t.val = 1 then m+m/2 else m+(m+1)/2
  have bins (l : ℕ) (lo : 4*m ≤ l) (hi : l < 8*m) :
      ∃ t, start t ≤ l ∧ l < start t + span t ∧ 2*(m+span t) ≤ l := by
    by_cases a : l < 5*m
    · exact ⟨0,by norm_num [start,span]; omega⟩
    by_cases b : l < 6*m+m/2
    · exact ⟨1,by norm_num [start,span]; omega⟩
    refine ⟨2,?_⟩
    change 6*m+m/2 ≤ l ∧ l < 6*m+m/2+(m+(m+1)/2) ∧ 2*(m+(m+(m+1)/2)) ≤ l
    omega
  let tag := fun (p : ℕ × Fin 4) (k : Bool × Bool × Fin 3) =>
    let g := p.1
    let b := k.2.1
    ∃ (l v : ℕ), start k.2.2 ≤ l ∧ l < start k.2.2+span k.2.2 ∧
      v < w.length ∧ some p.2 = w[v]? ∧
      (if k.1 then v+1 = g+l else v+l = g) ∧
      (if b then
        (m+span k.2.2) ≤ g ∧ (m+span k.2.2) ≤ v ∧
        ∀ t, 1 ≤ t → t ≤ (m+span k.2.2) → w[g-t]? = w[v-t]?
      else
        g+(m+span k.2.2) ≤ w.length ∧ v+1+(m+span k.2.2) ≤ w.length ∧
        ∀ t, t < (m+span k.2.2) → w[g+t]? = w[v+1+t]?)
  have label (p : D) : ∃ k, tag p.val k := by
    obtain ⟨mp,bad⟩ := Finset.mem_filter.mp p.property
    obtain ⟨_,g,s⟩ := ok p.val mp
    unfold safe at bad
    push Not at bad
    obtain ⟨i,l,hl,lt,hi,e⟩ := bad
    have low : 4*m ≤ l := by
      by_contra h
      exact s i l hl (by omega) hi e
    obtain ⟨t,x,y,d⟩ := bins l low (by omega)
    obtain ⟨f,b,v,nv,cv,dir,side⟩ := witness w hw p.val.1 p.val.2 (m+span t) i l
      (by omega) (by omega) d hi e
    exact ⟨(f,b,t),l,v,x,y,nv,cv,dir,side⟩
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
    obtain ⟨g,_,_⟩ := ok p.val (Finset.mem_filter.mp p.property).1
    obtain ⟨_,h,_⟩ := ok q.val (Finset.mem_filter.mp q.property).1
    have z := hc p
    rw [eq] at z
    obtain ⟨l,v,lv,uv,nv,cv,dir,r⟩ := z
    obtain ⟨k,u,lu,uu,nu,du,dir',s⟩ := hc q
    have close : v+q.val.1 ≤ u+p.val.1+span (code q).2.2 ∧
        u+p.val.1 ≤ v+q.val.1+span (code q).2.2 := by
      by_cases cond : (code q).1 = true
      · rw [if_pos cond] at dir dir'
        omega
      · rw [if_neg cond] at dir dir'
        omega
    have pair := agree w hw m (span (code q).2.2) p.val.1 q.val.1 v u p.val.2 q.val.2 (code q).2.1
      le (by omega) nv nu cv du (adj p).1 (adj q).2 close.1 close.2 r s
    exact Subtype.ext (Prod.ext pair.1 pair.2)
  have inj : Function.Injective code := by
    intro p q eq
    rcases le_total p.val.1 q.val.1 with h | h
    · exact inj' p q eq h
    · exact (inj' q p eq.symm h).symm
  have small : D.card ≤ 12 := by simpa using Fintype.card_le_of_injective code inj
  have sub : D ⊆ S := Finset.filter_subset _ _
  refine ⟨S \ D,by rw [Finset.card_sdiff_of_subset sub]; omega,?_⟩
  intro p hp
  obtain ⟨mp,np⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨x,y,_⟩ := ok p mp
  exact ⟨x,y,by by_contra h; exact np (Finset.mem_filter.mpr ⟨mp,h⟩)⟩

-- A square of half-length below 1536 at a chosen gap stays inside
-- the local window, including when the window hits a word boundary.
set_option maxHeartbeats 900000 in
lemma one (w : List (Fin 4)) (hw : SquareFree w) (base : H2) :
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < 4*k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  ∀ a : ℕ, a+16 ≤ w.length →
    ∃ r : ℕ × Fin 4, a ≤ r.1 ∧ r.1 < a+16 ∧ safe 384 r := by
  intro safe a len
  let s := a-3072
  let n := min (w.length-s) (a+16+3072-s)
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
  obtain ⟨b,c,lo,up,valid⟩ := base y (a-s) hy (by omega) (by omega) (by omega)
  have g : s+b ≤ w.length := by omega
  have t : b ≤ y.length := by omega
  have same (j : ℕ) (hj : j ≤ n) :
      (y.take b ++ c :: y.drop b)[j]? =
        (w.take (s+b) ++ c :: w.drop (s+b))[s+j]? := by
    rw [ins_get _ _ _ t,ins_get _ _ _ g]
    by_cases h : j < b
    · rw [if_pos h,if_pos (by omega)]
      exact get j (by omega)
    rw [if_neg h,if_neg (show ¬s+j < s+b by omega)]
    by_cases e : j = b
    · rw [if_pos e,if_pos (by omega)]
    rw [if_neg e,if_neg (by omega),get (j-1) (by omega),show s+(j-1) = s+j-1 by omega]
  have a1 : a ≤ s+b := by omega
  have a2 : s+b < a+16 := by omega
  refine ⟨(s+b,c),a1,a2,?_⟩
  intro i l hl ll hi e
  change ∀ j, i ≤ j → j < i+l → (w.take (s+b) ++ c :: w.drop (s+b))[j]? =
    (w.take (s+b) ++ c :: w.drop (s+b))[j+l]? at e
  have cross := through hw g i l hl hi e
  have sz := size y b c t
  apply (sf_iff _).mp valid (i-s) l hl (by omega)
  intro j low high
  rw [same j (by omega),same (j+l) (by omega),← Nat.add_assoc]
  exact e (s+j) (by omega) (by omega)

-- Use disjoint groups of 16 gaps to obtain one distinct pair per group.
lemma chunks (w : List (Fin 4)) (hw : SquareFree w) (base : H2) :
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < 4*k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  ∀ n a : ℕ, a+16*n ≤ w.length →
    ∃ S : Finset (ℕ × Fin 4), n ≤ S.card ∧
      ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+16*n ∧ safe 384 r := by
  intro safe n
  induction n with
  | zero =>
    intro a _
    exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    intro a len
    obtain ⟨S,k,s⟩ := ih a (by omega)
    obtain ⟨p,lo,up,v⟩ := one w hw base (a+16*n) (by omega)
    have fresh : p ∉ S := by
      intro h
      have := (s p h).2.1
      omega
    refine ⟨insert p S,by rw [Finset.card_insert_of_notMem fresh]; omega,?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with h | h
    · subst r
      exact ⟨by omega,by omega,v⟩
    · obtain ⟨l,u,t⟩ := s r h
      exact ⟨l,by omega,t⟩

-- At width 384 the 24 groups supply 24 pairs. Each half of the
-- next block can lose 12, leaving 24 in the union at twice the cutoff.
set_option maxHeartbeats 700000 in
lemma grow (w : List (Fin 4)) (hw : SquareFree w) (base : H2) :
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < 4*k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  ∀ k a : ℕ, a+384*2^k ≤ w.length →
    ∃ S : Finset (ℕ × Fin 4), 24 ≤ S.card ∧
      ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+384*2^k ∧ safe (384*2^k) r := by
  intro safe k
  induction k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact chunks w hw base 24
  | succ k ih =>
    intro a
    let d := 384*2^k
    rw [show 384*2^(k+1) = 2*d by unfold d; rw [pow_succ]; ring]
    intro len
    have pos : 1 ≤ d := Nat.mul_pos (by decide : 0 < (384:ℕ)) (pow_pos (by decide : 0 < (2:ℕ)) k)
    obtain ⟨P,kp,p⟩ := ih a (by omega)
    obtain ⟨Q,kq,q⟩ := ih (a+d) (by omega)
    obtain ⟨U,ku,u⟩ := losses w hw a d pos (by omega) P p
    obtain ⟨V,kv,v⟩ := losses w hw (a+d) d pos (by omega) Q q
    have dis : Disjoint U V := by
      apply Finset.disjoint_left.mpr
      intro r hu hv
      exact (not_le_of_gt (u r hu).2.1) (v r hv).1
    refine ⟨U ∪ V,by rw [Finset.card_union_of_disjoint dis]; omega,?_⟩
    intro r hr
    rcases Finset.mem_union.mp hr with h | h
    · obtain ⟨l,t,s⟩ := u r h
      exact ⟨l,by omega,s⟩
    · obtain ⟨l,t,s⟩ := v r h
      exact ⟨by omega,by omega,s⟩

lemma three (short : H1) (blocks : H2) (B : ℕ) (x : List (Fin 4))
    (hb : 3 ≤ B) (nx : x.length = 3*B-2) (hx : SquareFree x) (ne : x[0]? ≠ x[2]?) :
    ∃ S : Finset (ℕ × Fin 4), 3 ≤ S.card ∧
      ∀ r ∈ S, r.1 < B ∧ SquareFree (x.take r.1 ++ r.2 :: x.drop r.1) := by
  by_cases small : B < 48
  · exact short B x hb small nx hx ne
  by_cases mid : B < 384
  · obtain ⟨S,sz,ok⟩ := chunks x hx blocks 3 0 (by omega)
    refine ⟨S,sz,?_⟩
    intro r hr
    obtain ⟨_,g,s⟩ := ok r hr
    refine ⟨by omega,(sf_iff _).mpr ?_⟩
    intro i l hl hi
    rw [size x r.1 r.2 (by omega)] at hi
    exact s i l hl (by omega) hi
  -- Choose the largest dyadic multiple of 384 at most B.
  let k := Nat.log 2 (B/384)
  have lo : 384*2^k ≤ B := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < (384:ℕ))).mp
      (Nat.pow_log_le_self 2 (by omega : B/384 ≠ 0))
  have high : B < 2*(384*2^k) := by
    have h : B/384 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    have z := (Nat.div_lt_iff_lt_mul (by decide : 0 < (384:ℕ))).mp h
    rwa [show 2^(k+1)*384 = 2*(384*2^k) by rw [pow_succ]; ring] at z
  obtain ⟨S,sz,ok⟩ := grow x hx blocks k 0 (by omega)
  refine ⟨S,by omega,?_⟩
  intro r hr
  obtain ⟨_,g,s⟩ := ok r hr
  refine ⟨by omega,(sf_iff _).mpr ?_⟩
  intro i l hl hi
  rw [size x r.1 r.2 (by omega)] at hi
  exact s i l hl (by omega) hi

theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R2_H1_R1_H2_R1.H1 := by
  intro short blocks B x hb nx hx ne _ good _
  obtain ⟨S,sz,ok⟩ := three short blocks B x hb nx hx ne
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have two : 1 < (S.erase t).card := by
    rw [Finset.card_erase_of_mem ht]
    omega
  obtain ⟨r,hr,s,hs,rs⟩ := Finset.one_lt_card.mp two
  obtain ⟨rt,mr⟩ := Finset.mem_erase.mp hr
  obtain ⟨st,ms⟩ := Finset.mem_erase.mp hs
  exact ⟨r,s,t,rs,rt,st,(ok r mr).1,(ok s ms).1,(ok t ht).1,
    (ok r mr).2,(ok s ms).2,(ok t ht).2⟩

end OMA.R_extremal_square_free_four_letters_R2_H1_R1_H2_R1_H1_R1
