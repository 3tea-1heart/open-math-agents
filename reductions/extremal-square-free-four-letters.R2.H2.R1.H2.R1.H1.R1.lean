import OMAReductions.R_extremal_square_free_four_letters_R2_H2_R1_H2_R1

-- Reduction extremal-square-free-four-letters.R2.H2.R1.H2.R1.H1.R1 of step extremal-square-free-four-letters.R2.H2.R1.H2.R1.H1
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387317
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387509
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388533
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388696
-- Related: https://arxiv.org/abs/2608.10591
-- Adapt my earlier overlap and cropping arguments. The required
-- lengths of the two matches now depend on the position in the block.

namespace OMA.R_extremal_square_free_four_letters_R2_H2_R1_H2_R1_H1_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1_H2_R1 (size through shorter)
open Classical

-- The finite prefix count does not require an earlier loss.
def H1 : Prop :=
  ∀ (j : ℕ) (x : List (Fin 4)), 3 ≤ j → j < 23 → x.length = 3*j-1 →
    SquareFree x → x[0]? = x[2]? →
    ∃ S : Finset (ℕ × Fin 4), 5 ≤ S.card ∧
      ∀ r ∈ S, r.1 ≤ j ∧ SquareFree (x.take r.1 ++ r.2 :: x.drop r.1)

-- Choose one width from 4, 8, ..., 24. The largest test uses at
-- most 690 letters. It counts pairs, so a gap may contribute twice.
def H2 : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ 6 ∧
    ∀ (w : List (Fin 4)) (a : ℕ), SquareFree w → a ≤ 56*d-3 →
      a+4*d ≤ w.length → w.length ≤ a+4*d+(56*d-3) →
    let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
      ∀ i l, 1 ≤ l → l < k → i+2*l ≤ w.length+1 →
        ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
          (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
    ∃ S : Finset (ℕ × Fin 4), 6 ≤ S.card ∧
      ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+4*d ∧ safe (28*d) r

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

-- Combine two consecutive blocks before charging the losses.
-- Twelve choices in each half give twelve at the next scale.
set_option maxHeartbeats 800000 in
lemma grow (w : List (Fin 4)) (hw : SquareFree w) (d : ℕ) (hd : 1 ≤ d) :
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  (∀ a : ℕ, a+4*d ≤ w.length →
    ∃ S : Finset (ℕ × Fin 4), 6 ≤ S.card ∧
      ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+4*d ∧ safe (28*d) r) →
  ∀ k a : ℕ, a+8*(d*2^k) ≤ w.length →
    ∃ S : Finset (ℕ × Fin 4), 12 ≤ S.card ∧
      ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+8*(d*2^k) ∧ safe (28*(d*2^k)) r := by
  intro safe base k
  induction k with
  | zero =>
    intro a len
    simp only [pow_zero,mul_one] at len ⊢
    have t := combine (4*d) (28*d) 6 w base 2 a (by omega)
    rw [show 4*d*2 = 8*d by omega] at t
    exact t
  | succ k ih =>
    intro a
    let m := d*2^k
    have pos : 1 ≤ m := Nat.mul_pos hd (pow_pos (by decide : 0 < (2:ℕ)) k)
    rw [show d*2^(k+1) = 2*m by unfold m; rw [pow_succ]; ring]
    intro len
    obtain ⟨S,sz,ok⟩ := combine (8*m) (28*m) 12 w ih 2 a (by omega)
    rw [show 8*m*2 = 16*m by omega] at ok
    obtain ⟨T,num,t⟩ := losses w hw a m pos (by omega) S ok
    rw [show 8*(2*m) = 16*m by omega,show 28*(2*m) = 56*m by omega]
    exact ⟨T,by omega,t⟩

-- Use the largest doubled width fitting in the first j+1 gaps.
-- Its half-length cutoff is already larger than half the inserted word.
set_option maxHeartbeats 1000000 in
lemma five (small : H1) (localCount : H2) (j : ℕ) (w : List (Fin 4))
    (hj : 3 ≤ j) (len : w.length = 3*j-1) (hw : SquareFree w) (pal : w[0]? = w[2]?) :
    ∃ S : Finset (ℕ × Fin 4), 5 ≤ S.card ∧
      ∀ r ∈ S, r.1 ≤ j ∧ SquareFree (w.take r.1 ++ r.2 :: w.drop r.1) := by
  by_cases h : j < 23
  · exact small j w hj h len hw pal
  obtain ⟨d,hd,up,base⟩ := localCount
  have init := crop (4*d) (28*d) 6 (56*d-3) (by omega) base w hw
  by_cases mid : j+1 < 8*d
  · obtain ⟨S,sz,ok⟩ := init 0 (by omega)
    refine ⟨S,by omega,?_⟩
    intro r hr
    obtain ⟨_,g,s⟩ := ok r hr
    refine ⟨by omega,(sf_iff _).mpr ?_⟩
    intro i l hl hi
    rw [size w r.1 r.2 (by omega)] at hi
    exact s i l hl (by omega) hi
  let k := Nat.log 2 ((j+1)/(8*d))
  have lower : 8*(d*2^k) ≤ j+1 := by
    rw [← Nat.mul_assoc,Nat.mul_comm]
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 8*d)).mp
    have pos : 1 ≤ (j+1)/(8*d) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 8*d)).mpr
      rw [one_mul]
      omega
    exact Nat.pow_log_le_self 2 (ne_of_gt (show 0 < (j+1)/(8*d) from pos))
  have upper : j+1 < 16*(d*2^k) := by
    have b : (j+1)/(8*d) < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    have t := (Nat.div_lt_iff_lt_mul (by omega : 0 < 8*d)).mp b
    rwa [show 2^(k+1)*(8*d) = 16*(d*2^k) by rw [pow_succ]; ring] at t
  obtain ⟨S,sz,ok⟩ := grow w hw d hd init k 0 (by omega)
  refine ⟨S,by omega,?_⟩
  intro r hr
  obtain ⟨_,g,s⟩ := ok r hr
  refine ⟨by omega,(sf_iff _).mpr ?_⟩
  intro i l hl hi
  rw [size w r.1 r.2 (by omega)] at hi
  exact s i l hl (by omega) hi

theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R2_H2_R1_H2_R1.H1 := by
  intro small localCount m x hm len hw pal _ j _ _ _
  have hj : 3 ≤ j := by unfold j; omega
  obtain ⟨n,s,p⟩ := shorter x hw pal (3*j-1) (by omega) (by unfold j; omega)
  exact five small localCount j _ hj n s p

end OMA.R_extremal_square_free_four_letters_R2_H2_R1_H2_R1_H1_R1
