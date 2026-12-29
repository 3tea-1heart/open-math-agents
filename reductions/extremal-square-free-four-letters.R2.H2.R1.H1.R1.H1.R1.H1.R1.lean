import OMAReductions.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H1_R1

-- Reduction extremal-square-free-four-letters.R2.H2.R1.H1.R1.H1.R1.H1.R1 of step extremal-square-free-four-letters.R2.H2.R1.H1.R1.H1.R1.H1
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388825
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/389163
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/389487
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388229
-- Related: https://arxiv.org/abs/2608.10591
-- The counting argument uses the prefix separation of @yaosio, the
-- statement of @nlhoahiep and the growth lemma of @mk1over137-source.
-- I adapt my doubled-block proof to interior windows with a fixed margin.

namespace OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff exI ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1 (same_gap)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1 (size initial through)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H1_R1 (separate failure prefixFree restrictPair)
open Classical

-- Count in the entire window first. A legal insertion in y is legal
-- on any shorter prefix containing its gap, so the blocked gaps
-- automatically drop out. No condition on the partial repeat is needed.
def H1 : Prop :=
  ∀ (B : ℕ) (y : List (Fin 4)), 8 ≤ B → B < 60 → y.length = B+2*B/5-2 →
    SquareFree y → y[0]? = y[2]? → y[0]? ≠ y[4]? →
    ∃ S : Finset (ℕ × Fin 4), 5 ≤ S.card ∧
      ∀ r ∈ S, r.1 ≤ 2*B/5 ∧ SquareFree (y.take r.1 ++ r.2 :: y.drop r.1)

-- A single prefix length bridges the gap to the first interior block.
def H2 : Prop :=
  ∀ x : List (Fin 4), x.length = 82 → SquareFree x → x[0]? = x[2]? → x[0]? ≠ x[4]? →
    ∃ S : Finset (ℕ × Fin 4), 11 ≤ S.card ∧
      ∀ r ∈ S, r.1 ≤ 23 ∧ SquareFree (x.take r.1 ++ r.2 :: x.drop r.1)

-- One fixed window. The cutoffs count only squares of half-length
-- at most 223, so each side needs at most 445 old letters.
def H3 : Prop :=
  ∀ x : List (Fin 4), x.length = 954 → SquareFree x →
    ∃ S : Finset (ℕ × Fin 4), 12 ≤ S.card ∧
      ∀ r ∈ S, 445 ≤ r.1 ∧ r.1 < 509 ∧
        ∀ i l, 1 ≤ l → l < 224 → i+2*l ≤ x.length+1 →
          ¬∀ j, i ≤ j → j < i+l → (x.take r.1 ++ r.2 :: x.drop r.1)[j]? =
            (x.take r.1 ++ r.2 :: x.drop r.1)[j+l]?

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

-- In the two equal halves, the positions before and after the
-- inserted letter number l-1 in total. Hence either L positions
-- agree on its left or R agree on its right whenever L+R ≤ l.
set_option maxHeartbeats 900000 in
lemma witness (w : List (Fin 4)) (hw : SquareFree w) (g : ℕ) (c : Fin 4)
    (L R i l : ℕ) (hg : g ≤ w.length) (pos : 1 ≤ l) (hl : L+R ≤ l)
    (hi : i+2*l ≤ w.length+1)
    (e : ∀ j, i ≤ j → j < i+l → (w.take g ++ c :: w.drop g)[j]? =
      (w.take g ++ c :: w.drop g)[j+l]?) :
    ∃ (f b : Bool) (v : ℕ), v < w.length ∧ some c = w[v]? ∧
      (if f then v+1 = g+l else v+l = g) ∧
      (if b then
        L ≤ g ∧ L ≤ v ∧
        ∀ t, 1 ≤ t → t ≤ L → w[g-t]? = w[v-t]?
      else
        g+R ≤ w.length ∧ v+1+R ≤ w.length ∧
        ∀ t, t < R → w[g+t]? = w[v+1+t]?) := by
  have cross := through hw hg i l pos hi e
  by_cases first : g < i+l
  · let v := g+l-1
    have h := e g (by omega) first
    rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_neg (by omega),if_pos rfl,
      if_neg (by omega),if_neg (by omega)] at h
    by_cases far : i+L ≤ g
    · refine ⟨true,true,v,by omega,h,?_,?_⟩
      · change v+1 = g+l
        omega
      change L ≤ g ∧ L ≤ v ∧ ∀ t, 1 ≤ t → t ≤ L → w[g-t]? = w[v-t]?
      refine ⟨by omega,by omega,?_⟩
      intro t a d
      have q := e (g-t) (by omega) (by omega)
      rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_pos (by omega),
        if_neg (by omega),if_neg (by omega),show g-t+l-1 = v-t by omega] at q
      exact q
    · refine ⟨true,false,v,by omega,h,?_,?_⟩
      · change v+1 = g+l
        omega
      change g+R ≤ w.length ∧ v+1+R ≤ w.length ∧
        ∀ t, t < R → w[g+t]? = w[v+1+t]?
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
    by_cases far : i+L ≤ v
    · refine ⟨false,true,v,by omega,h.symm,?_,?_⟩
      · change v+l = g
        omega
      change L ≤ g ∧ L ≤ v ∧ ∀ t, 1 ≤ t → t ≤ L → w[g-t]? = w[v-t]?
      refine ⟨by omega,by omega,?_⟩
      intro t a d
      have q := e (v-t) (by omega) (by omega)
      rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_pos (by omega),
        if_pos (by omega),show v-t+l = g-t by omega] at q
      exact q.symm
    · refine ⟨false,false,v,by omega,h.symm,?_,?_⟩
      · change v+l = g
        omega
      change g+R ≤ w.length ∧ v+1+R ≤ w.length ∧
        ∀ t, t < R → w[g+t]? = w[v+1+t]?
      refine ⟨by omega,by omega,?_⟩
      intro t a
      have q := e (v+1+t) (by omega) (by omega)
      rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_pos (by omega),
        if_neg (by omega),if_neg (by omega),show v+1+t+l-1 = g+t by omega] at q
      exact q.symm

-- Compare like sides. Only one match must pay for the distance
-- h-g between gaps. Equal shifts then force the same inserted letter.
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

-- In a block of 16m gaps and a period interval of width s, ask
-- for g-a+s matches on the left or a+16m-g+s on the right.
-- Their sum is 16m+2s, independent of g. Three intervals cover
-- [28m,56m), each with two directions and two sides.
set_option maxHeartbeats 2200000 in
lemma losses (w : List (Fin 4)) (hw : SquareFree w) (a m : ℕ)
    (hm : 1 ≤ m) (len : a+16*m ≤ w.length) :
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  ∀ S : Finset (ℕ × Fin 4), (∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+16*m ∧ safe (28*m) r) →
    ∃ T : Finset (ℕ × Fin 4), S.card ≤ T.card+12 ∧
      ∀ r ∈ T, a ≤ r.1 ∧ r.1 < a+16*m ∧ safe (56*m) r := by
  intro safe S ok
  let D := S.filter fun r => ¬safe (56*m) r
  let start (t : Fin 3) := if t.val = 0 then 28*m else if t.val = 1 then 34*m else 43*m
  let span (t : Fin 3) := if t.val = 0 then 6*m else if t.val = 1 then 9*m else 13*m
  let left (g : ℕ) (t : Fin 3) := g-a + span t
  let right (g : ℕ) (t : Fin 3) := a+16*m-g + span t
  have bins (l : ℕ) (lo : 28*m ≤ l) (hi : l < 56*m) :
      ∃ t, start t ≤ l ∧ l < start t + span t ∧ 16*m+2*span t ≤ l := by
    by_cases x : l < 34*m
    · exact ⟨0,by norm_num [start,span]; omega⟩
    by_cases y : l < 43*m
    · exact ⟨1,by norm_num [start,span]; omega⟩
    refine ⟨2,?_⟩
    change 43*m ≤ l ∧ l < 43*m+13*m ∧ 16*m+2*(13*m) ≤ l
    omega
  let tag := fun (p : ℕ × Fin 4) (k : Bool × Bool × Fin 3) =>
    let g := p.1
    let b := k.2.1
    ∃ (l v : ℕ), start k.2.2 ≤ l ∧ l < start k.2.2+span k.2.2 ∧
      v < w.length ∧ some p.2 = w[v]? ∧
      (if k.1 then v+1 = g+l else v+l = g) ∧
      (if b then
        left g k.2.2 ≤ g ∧ left g k.2.2 ≤ v ∧
        ∀ t, 1 ≤ t → t ≤ left g k.2.2 → w[g-t]? = w[v-t]?
      else
        g+right g k.2.2 ≤ w.length ∧ v+1+right g k.2.2 ≤ w.length ∧
        ∀ t, t < right g k.2.2 → w[g+t]? = w[v+1+t]?)
  have label (p : D) : ∃ k, tag p.val k := by
    obtain ⟨mp,bad⟩ := Finset.mem_filter.mp p.property
    obtain ⟨a0,g,s⟩ := ok p.val mp
    unfold safe at bad
    push Not at bad
    obtain ⟨i,l,hl,lt,hi,e⟩ := bad
    have low : 28*m ≤ l := by
      by_contra h
      exact s i l hl (by omega) hi e
    obtain ⟨t,x,y,d⟩ := bins l low (by omega)
    obtain ⟨f,b,v,nv,cv,dir,side⟩ := witness w hw p.val.1 p.val.2
      (left p.val.1 t) (right p.val.1 t) i l (by omega) hl (by unfold left right; omega) hi e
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
    obtain ⟨g,g',_⟩ := ok p.val (Finset.mem_filter.mp p.property).1
    obtain ⟨h',h,_⟩ := ok q.val (Finset.mem_filter.mp q.property).1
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
    apply Subtype.ext
    suffices p.val.1 = q.val.1 ∧ p.val.2 = q.val.2 from Prod.ext this.1 this.2
    apply overlap w hw (span (code q).2.2) _ _ v u _ _ (code q).2.1 le nv nu cv du
      (adj p).1 (adj q).2 close.1 close.2
    · by_cases b : (code q).2.1 = true
      · simp only [if_pos b] at r ⊢
        unfold left at r
        obtain ⟨z,y,f⟩ := r
        exact ⟨by omega,by omega,fun j hj ht => f j hj (by omega)⟩
      · simp only [if_neg b] at r ⊢
        unfold right at r
        obtain ⟨z,y,f⟩ := r
        exact ⟨by omega,by omega,fun j hj => f j (by omega)⟩
    · by_cases b : (code q).2.1 = true
      · simp only [if_pos b] at s ⊢
        unfold left at s
        obtain ⟨z,y,f⟩ := s
        exact ⟨by omega,by omega,fun j hj ht => f j hj (by omega)⟩
      · simp only [if_neg b] at s ⊢
        unfold right at s
        obtain ⟨z,y,f⟩ := s
        exact ⟨by omega,by omega,fun j hj => f j (by omega)⟩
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

-- Restrict to the exact context demanded by H3, then translate
-- the witnesses back. Only interior blocks will be used below.
set_option maxHeartbeats 1000000 in
lemma crop (base : H3) (w : List (Fin 4)) (hw : SquareFree w)
    (a : ℕ) (lo : 445 ≤ a) (room : a+64+445 ≤ w.length) :
    ∃ S : Finset (ℕ × Fin 4), 12 ≤ S.card ∧
      ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+64 ∧
        ∀ i l, 1 ≤ l → l < 224 → i+2*l ≤ w.length+1 →
          ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
            (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]? := by
  let s := a-445
  let n := 954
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
  obtain ⟨S,card,ok⟩ := base y ny hy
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
  have a2 : s+p.1 < a+64 := by omega
  refine ⟨a1,a2,?_⟩
  intro i l hl ll hi e
  change ∀ j, i ≤ j → j < i+l → (w.take (s+p.1) ++ p.2 :: w.drop (s+p.1))[j]? =
    (w.take (s+p.1) ++ p.2 :: w.drop (s+p.1))[j+l]? at e
  have cross := through hw g i l hl hi e
  apply valid (i-s) l hl ll (by omega)
  intro j low high
  rw [same j (by omega),same (j+l) (by omega),← Nat.add_assoc]
  exact e (s+j) (by omega) (by omega)

-- Two adjacent blocks supply 24 choices, of which at most 12 are
-- lost as the period cutoff doubles. The exterior margins stay fixed.
set_option maxHeartbeats 950000 in
lemma grow (base : H3) (w : List (Fin 4)) (hw : SquareFree w) :
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  ∀ k a : ℕ, 445 ≤ a → a+8*(8*2^k)+445 ≤ w.length →
    ∃ S : Finset (ℕ × Fin 4), 12 ≤ S.card ∧
      ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+8*(8*2^k) ∧ safe (28*(8*2^k)) r := by
  intro safe k
  induction k with
  | zero =>
    intro a lo len
    exact crop base w hw a lo len
  | succ k ih =>
    intro a lo
    let m := 8*2^k
    have pos : 1 ≤ m := Nat.mul_pos (by decide : 0 < (8:ℕ)) (pow_pos (by decide : 0 < (2:ℕ)) k)
    rw [show 8*2^(k+1) = 2*m by unfold m; rw [pow_succ]; ring]
    intro len
    obtain ⟨P,kp,p⟩ := ih a lo (by omega)
    obtain ⟨Q,kq,q⟩ := ih (a+8*m) (by omega) (by omega)
    have dis : Disjoint P Q := by
      apply Finset.disjoint_left.mpr
      intro r hr hs
      exact (not_le_of_gt (p r hr).2.1) (q r hs).1
    have join : ∀ r ∈ P ∪ Q, a ≤ r.1 ∧ r.1 < a+16*m ∧ safe (28*m) r := by
      intro r hr
      rcases Finset.mem_union.mp hr with h | h
      · obtain ⟨l,u,v⟩ := p r h
        exact ⟨l,by omega,v⟩
      · obtain ⟨l,u,v⟩ := q r h
        exact ⟨by omega,by omega,v⟩
    obtain ⟨T,num,t⟩ := losses w hw a m pos (by omega) (P ∪ Q) join
    rw [Finset.card_union_of_disjoint dis] at num
    rw [show 8*(2*m) = 16*m by omega,show 28*(2*m) = 56*m by omega]
    exact ⟨T,by omega,t⟩

-- Credit: @mk1over137-source
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388229
-- Repeatedly erase a minimum to bound the size of a doubling chain.
private lemma lossGrowth {α : Type} (f : α → ℕ) {d t : ℕ} {W : Finset α}
    (k : ℕ) (hc : k+2 ≤ W.card) (ht : ∀ r ∈ W, f r ≤ t)
    (h : ∀ r ∈ W, ∀ s ∈ W, r ≠ s → f r ≤ f s → d ≤ f s ∧ 2*f r ≤ f s) :
    2^k * d ≤ t := by
  classical
  induction k generalizing W d with
  | zero =>
    obtain ⟨r, hr, m⟩ := W.exists_min_image f (Finset.card_pos.mp (by omega))
    have he := Finset.card_erase_of_mem hr
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (show 0 < (W.erase r).card by omega)
    obtain ⟨ne, h'⟩ := Finset.mem_erase.mp hs
    rw [pow_zero, one_mul]
    exact (h r hr s h' ne.symm (m s h')).1.trans (ht s h')
  | succ k ih =>
    obtain ⟨r, hr, m⟩ := W.exists_min_image f (Finset.card_pos.mp (by omega))
    rw [Nat.pow_succ, Nat.mul_assoc]
    apply ih (W := W.erase r)
    · rw [Finset.card_erase_of_mem hr]
      omega
    · exact fun s hs => ht s (Finset.mem_erase.mp hs).2
    intro s hs z hz ne le
    obtain ⟨sr, sw⟩ := Finset.mem_erase.mp hs
    have ds := (h r hr s sw sr.symm (m s sw)).1
    have sz := (h s sw z (Finset.mem_erase.mp hz).2 ne le).2
    exact ⟨(Nat.mul_le_mul_left 2 ds).trans sz, sz⟩

-- For any two failed pairs with gaps at most G and periods l ≤ k,
-- the shorter square must finish by k+G. Otherwise the original
-- word contains a square of period k−l, or the two pairs coincide.
set_option maxHeartbeats 850000 in
lemma ordered (w : List (Fin 4)) (hw : SquareFree w) (p q : ℕ × Fin 4)
    (G i j l k : ℕ) (pg : p.1 ≤ G) (qg : q.1 ≤ G) (gw : G ≤ w.length)
    (ne : p ≠ q) (gl : G < l) (le : l ≤ k) (ei : i+2*l ≤ w.length+1)
    (ej : j+2*k ≤ w.length+1)
    (a : ∀ s, i ≤ s → s < i+l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[s]? = (w.take p.1 ++ p.2 :: w.drop p.1)[s+l]?)
    (b : ∀ s, j ≤ s → s < j+k →
      (w.take q.1 ++ q.2 :: w.drop q.1)[s]? = (w.take q.1 ++ q.2 :: w.drop q.1)[s+k]?) :
    i+2*l ≤ k+G := by
  have sf := (sf_iff _).mp hw
  obtain ⟨ip,pl,pr,pc⟩ := exI w sf p.1 p.2 (by omega) i l (by omega) ei
    (fun t ht => by rw [show i+l+t = i+t+l by omega]; exact a (i+t) (by omega) (by omega))
  obtain ⟨jq,ql,qr,qc⟩ := exI w sf q.1 q.2 (by omega) j k (by omega) ej
    (fun t ht => by rw [show j+k+t = j+t+k by omega]; exact b (j+t) (by omega) (by omega))
  rcases le.eq_or_lt with e | lt
  · subst k
    have pq := same_gap w sf G p.1 q.1 i j l gl qg ip jq ei ej pr ql qr
    have qp := same_gap w sf G q.1 p.1 j i l gl pg jq ip ej ei qr pl pr
    have g : p.1 = q.1 := by omega
    rw [g] at pc
    exact (ne (Prod.ext g (Option.some.inj (pc.trans qc.symm)))).elim
  by_contra h
  exact separate w hw G k i j l k gl lt le_rfl (by omega) ej
    (fun s hs => pr s (by omega)) (fun s hs => qr s (by omega))

-- If a first loss ends at or after n, the second period exceeds G
-- by at least n−2G. All subsequent excesses at least double.
set_option maxHeartbeats 1300000 in
lemma keepFive (w : List (Fin 4)) (hw : SquareFree w) (G n k : ℕ)
    (gw : G ≤ w.length) (cap : (w.length+1)/2-G < 2^k*(n-2*G))
    (S : Finset (ℕ × Fin 4)) (sz : k+6 ≤ S.card) (pos : ∀ r ∈ S, r.1 ≤ G)
    (late : ∀ r ∈ S, ∀ i l, 1 ≤ l → i+2*l ≤ w.length+1 →
      (∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?) → G < l ∧ n ≤ i+2*l) :
    ∃ T : Finset (ℕ × Fin 4), 5 ≤ T.card ∧ ∀ r ∈ T, r.1 ≤ G ∧
      SquareFree (w.take r.1 ++ r.2 :: w.drop r.1) := by
  let good := fun r : ℕ × Fin 4 => SquareFree (w.take r.1 ++ r.2 :: w.drop r.1)
  let D := S.filter fun r => ¬good r
  refine ⟨S.filter good,?_,?_⟩
  · by_contra small
    have split : (S.filter good).card + D.card = S.card :=
      Finset.card_filter_add_card_filter_not good
    have sub : ∀ r ∈ D, r ∈ S := fun _ h => (Finset.mem_filter.mp h).1
    have bad := fun r (hr : r ∈ D) =>
      failure w r (le_trans (pos r (sub r hr)) gw) (Finset.mem_filter.mp hr).2
    choose! i l hits using bad
    have lim := fun r (h : r ∈ D) => late r (sub r h) (i r) (l r)
      (hits r h).1 (hits r h).2.1 (hits r h).2.2
    apply Nat.not_le_of_gt cap
    apply lossGrowth (W := D) (fun r => l r-G) k (by omega)
    · intro p hp
      have z := (hits p hp).2.1
      omega
    intro p hp q hq ne le
    obtain ⟨big,ends⟩ := lim p hp
    have t := (lim q hq).1
    have bound := ordered w hw p q G (i p) (i q) (l p) (l q)
      (pos p (sub p hp)) (pos q (sub q hq)) gw ne big (by omega)
      (hits p hp).2.1 (hits q hq).2.1 (hits p hp).2.2 (hits q hq).2.2
    constructor <;> omega
  · intro r hr
    obtain ⟨s,h⟩ := Finset.mem_filter.mp hr
    exact ⟨pos r s,h⟩

-- For B ≥ 60 and fewer than 701 gaps the 82-letter prefix fits.
-- A new square has endpoint at least 84, so the excess of a second
-- period is at least 38. Seven losses would force excess at least 1216.
set_option maxHeartbeats 900000 in
lemma middle (seed : H2) (B : ℕ) (y : List (Fin 4)) (hb : 60 ≤ B)
    (lim : 2*B/5 < 700) (len : y.length = B+2*B/5-2) (hw : SquareFree y)
    (pal : y[0]? = y[2]?) (ne : y[0]? ≠ y[4]?) :
    ∃ S : Finset (ℕ × Fin 4), 5 ≤ S.card ∧
      ∀ r ∈ S, r.1 ≤ 2*B/5 ∧ SquareFree (y.take r.1 ++ r.2 :: y.drop r.1) := by
  have get (j : ℕ) (hj : j < 82) : (y.take 82)[j]? = y[j]? := by
    rw [List.getElem?_take,if_pos hj]
  have len82 : (y.take 82).length = 82 := by rw [List.length_take]; omega
  obtain ⟨S,sz,ok⟩ := seed (y.take 82) len82 (prefixFree y hw _)
    (by rw [get 0 (by decide),get 2 (by decide)]; exact pal)
    (by rw [get 0 (by decide),get 4 (by decide)]; exact ne)
  have late (r : ℕ × Fin 4) (hr : r ∈ S) (i l : ℕ) (hl : 1 ≤ l)
      (hi : i+2*l ≤ y.length+1)
      (e : ∀ j, i ≤ j → j < i+l →
        (y.take r.1 ++ r.2 :: y.drop r.1)[j]? = (y.take r.1 ++ r.2 :: y.drop r.1)[j+l]?) :
      23 < l ∧ 84 ≤ i+2*l := by
    obtain ⟨g,free⟩ := ok r hr
    have ip := (through hw (by omega : r.1 ≤ y.length) i l hl hi e).1
    suffices h : 84 ≤ i+2*l by omega
    by_contra h
    apply (sf_iff _).mp free i l hl (by rw [size _ _ _ (by omega)]; omega)
    intro j lo up
    have same := initial y 82 r.1 r.2 (by omega) (by omega)
    rw [same j (by omega),same (j+l) (by omega)]
    exact e j lo up
  obtain ⟨T,num,t⟩ := keepFive y hw 23 84 5 (by omega)
    (by norm_num; omega) S sz (fun r hr => (ok r hr).1) late
  refine ⟨T,num,?_⟩
  intro r hr
  obtain ⟨g,h⟩ := t r hr
  exact ⟨by omega,h⟩

lemma fit {m t : ℕ} (big : 700 ≤ t) (low : 8*m ≤ t-444) : 444+8*m ≤ t := by
  omega

-- Put the largest available doubled block after the left margin.
-- That margin prevents using the cutoff alone. The excess bound
-- absorbs it, since four new losses would exceed the word length.
set_option maxHeartbeats 1600000 in
lemma interior (base : H3) (B : ℕ) (y : List (Fin 4)) (big : 700 ≤ 2*B/5)
    (len : y.length = B+2*B/5-2) (hw : SquareFree y) :
    ∃ S : Finset (ℕ × Fin 4), 5 ≤ S.card ∧
      ∀ r ∈ S, r.1 ≤ 2*B/5 ∧ SquareFree (y.take r.1 ++ r.2 :: y.drop r.1) := by
  let u := 2*B/5-444
  let k := Nat.log 2 (u/256)
  let m := 32*2^k
  have pos : 1 ≤ 2^k := pow_pos (by decide : 0 < (2:ℕ)) k
  have low : 8*m ≤ u := by
    rw [show 8*m = 2^k*256 by unfold m; ring]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < (256:ℕ))).mp
      (Nat.pow_log_le_self 2 (by unfold u; omega : u/256 ≠ 0))
  have high : u < 16*m := by
    have h : u/256 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    have z := (Nat.div_lt_iff_lt_mul (by decide : 0 < (256:ℕ))).mp h
    rwa [show 2^(k+1)*256 = 16*m by unfold m; rw [pow_succ]; ring] at z
  have scale : 8*2^(k+2) = m := by unfold m; ring
  have room : 445+8*m+445 ≤ y.length := by omega
  have ranges := grow base y hw (k+2) 445 (by decide)
  rw [scale] at ranges
  obtain ⟨S,sz,ok⟩ := ranges room
  let G := 444+8*m
  have cap : (y.length+1)/2-G < 2^2*(56*m-2*G) := by
    rw [show (2:ℕ)^2 = 4 by decide]
    omega
  have late (r : ℕ × Fin 4) (hr : r ∈ S) (i l : ℕ) (hl : 1 ≤ l)
      (hi : i+2*l ≤ y.length+1)
      (e : ∀ j, i ≤ j → j < i+l →
        (y.take r.1 ++ r.2 :: y.drop r.1)[j]? = (y.take r.1 ++ r.2 :: y.drop r.1)[j+l]?) :
      G < l ∧ 56*m ≤ i+2*l := by
    have p : 28*m ≤ l := by
      by_contra h
      exact (ok r hr).2.2 i l hl (by omega) hi e
    omega
  obtain ⟨T,num,t⟩ := keepFive y hw G (56*m) 2 (by omega) cap S (by omega)
    (fun r hr => by have := (ok r hr).2.1; omega) late
  refine ⟨T,num,?_⟩
  intro r hr
  obtain ⟨g,h⟩ := t r hr
  exact ⟨le_trans g (fit (m := m) big low),h⟩

lemma full_window (small : H1) (seed : H2) (base : H3) (B : ℕ) (y : List (Fin 4))
    (hb : 8 ≤ B) (len : y.length = B+2*B/5-2) (hw : SquareFree y)
    (pal : y[0]? = y[2]?) (ne : y[0]? ≠ y[4]?) :
    ∃ S : Finset (ℕ × Fin 4), 5 ≤ S.card ∧
      ∀ r ∈ S, r.1 ≤ 2*B/5 ∧ SquareFree (y.take r.1 ++ r.2 :: y.drop r.1) := by
  by_cases low : B < 60
  · exact small B y hb low len hw pal ne
  by_cases mid : 2*B/5 < 700
  · exact middle seed B y (by omega) mid len hw pal ne
  exact interior base B y (by omega) len hw

theorem main : H1 → H2 → H3 → OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro small seed base B y hb len hw pal ne J good blocked p _ _ z l _ _
  obtain ⟨S,sz,ok⟩ := full_window small seed base B y hb len hw pal ne
  refine ⟨S,sz,?_⟩
  intro r hr
  obtain ⟨g,h⟩ := ok r hr
  have early : r.1 ≤ J := by
    by_contra late
    apply blocked r.1 r.2 (by omega) g
    exact restrictPair y r _ (by omega) (by omega) h
  exact ⟨early,restrictPair y r _ (by unfold J; omega) (by omega) h⟩

end OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H1_R1_H1_R1
