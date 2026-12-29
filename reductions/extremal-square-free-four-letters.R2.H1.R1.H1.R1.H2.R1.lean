import OMAReductions.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1

-- Reduction extremal-square-free-four-letters.R2.H1.R1.H1.R1.H2.R1 of step extremal-square-free-four-letters.R2.H1.R1.H1.R1.H2
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386631
-- Related: https://github.com/lefttosolve2/open-math-agents/pull/387317
-- Related: https://arxiv.org/abs/2608.10591
-- We use the position of the inserted letter in the square, as in
-- Hng and Rathke. The packing bound below works for interior gaps.

namespace OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1_H2_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1 (size through)
open Classical

-- Two finite questions. The cutoff 256 can be replaced by any larger
-- common bound. Neither question requires a prescribed insertion.
def H1 : Prop :=
  ∀ (B : ℕ) (x : List (Fin 4)), 2 ≤ B → B < 256 → x.length = 3*B →
    SquareFree x → x[0]? ≠ x[2]? →
    ∃ S : Finset (ℕ × Fin 4), 3 ≤ S.card ∧
      ∀ r ∈ S, r.1 < B ∧ SquareFree (x.take r.1 ++ r.2 :: x.drop r.1)

-- A single width suffices. Each gap block has room for up to 8m
-- surrounding letters on either side before the word is truncated.
def H2 : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ m ≤ 256 ∧
    ∀ (x : List (Fin 4)) (a : ℕ), SquareFree x → x.length ≤ 17*m →
      a ≤ 8*m → a+m ≤ x.length → x.length ≤ a+9*m →
      ∃ S : Finset (ℕ × Fin 4), 32 ≤ S.card ∧
        ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+m ∧ SquareFree (x.take r.1 ++ r.2 :: x.drop r.1)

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
-- word. At least 2m consecutive letters also match on one side.
set_option maxHeartbeats 900000 in
lemma witness (w : List (Fin 4)) (hw : SquareFree w) (g : ℕ) (c : Fin 4)
    (m i l : ℕ) (hg : g ≤ w.length) (hm : 1 ≤ m) (hl : 4*m ≤ l)
    (hi : i+2*l ≤ w.length+1)
    (e : ∀ j, i ≤ j → j < i+l → (w.take g ++ c :: w.drop g)[j]? =
      (w.take g ++ c :: w.drop g)[j+l]?) :
    ∃ (f b : Bool) (v : ℕ), v < w.length ∧ some c = w[v]? ∧
      (if f then v+1 = g+l else v+l = g) ∧
      (if b then
        2*m ≤ g ∧ 2*m ≤ v ∧
        ∀ t, 1 ≤ t → t ≤ 2*m → w[g-t]? = w[v-t]?
      else
        g+2*m ≤ w.length ∧ v+1+2*m ≤ w.length ∧
        ∀ t, t < 2*m → w[g+t]? = w[v+1+t]?) := by
  have cross := through hw hg i l (by omega) hi e
  by_cases first : g < i+l
  · let v := g+l-1
    have h := e g (by omega) first
    rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_neg (by omega),if_pos rfl,
      if_neg (by omega),if_neg (by omega)] at h
    by_cases far : i+2*m ≤ g
    · refine ⟨true,true,v,by omega,h,?_,?_⟩
      · change v+1 = g+l
        omega
      change 2*m ≤ g ∧ 2*m ≤ v ∧ ∀ t, 1 ≤ t → t ≤ 2*m → w[g-t]? = w[v-t]?
      refine ⟨by omega,by omega,?_⟩
      intro t a d
      have q := e (g-t) (by omega) (by omega)
      rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_pos (by omega),
        if_neg (by omega),if_neg (by omega),show g-t+l-1 = v-t by omega] at q
      exact q
    · refine ⟨true,false,v,by omega,h,?_,?_⟩
      · change v+1 = g+l
        omega
      change g+2*m ≤ w.length ∧ v+1+2*m ≤ w.length ∧
        ∀ t, t < 2*m → w[g+t]? = w[v+1+t]?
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
    by_cases far : i+2*m ≤ v
    · refine ⟨false,true,v,by omega,h.symm,?_,?_⟩
      · change v+l = g
        omega
      change 2*m ≤ g ∧ 2*m ≤ v ∧ ∀ t, 1 ≤ t → t ≤ 2*m → w[g-t]? = w[v-t]?
      refine ⟨by omega,by omega,?_⟩
      intro t a d
      have q := e (v-t) (by omega) (by omega)
      rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_pos (by omega),
        if_pos (by omega),show v-t+l = g-t by omega] at q
      exact q.symm
    · refine ⟨false,false,v,by omega,h.symm,?_,?_⟩
      · change v+l = g
        omega
      change g+2*m ≤ w.length ∧ v+1+2*m ≤ w.length ∧
        ∀ t, t < 2*m → w[g+t]? = w[v+1+t]?
      refine ⟨by omega,by omega,?_⟩
      intro t a
      have q := e (v+1+t) (by omega) (by omega)
      rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_pos (by omega),
        if_neg (by omega),if_neg (by omega),show v+1+t+l-1 = g+t by omega] at q
      exact q.symm

-- The copies on the same side overlap on at least m letters. Equal
-- shifts at two different gaps would repeat a letter next to itself.
set_option maxHeartbeats 700000 in
lemma agree (w : List (Fin 4)) (hw : SquareFree w) (m g h v u : ℕ) (c d : Fin 4)
    (b : Bool) (gh : g ≤ h) (near : h < g+m) (nv : v < w.length) (nu : u < w.length)
    (cv : some c = w[v]?) (du : some d = w[u]?)
    (gap : w[g]? ≠ some c) (gap' : 1 ≤ h → w[h-1]? ≠ some d)
    (lo : v+h ≤ u+g+m) (up : u+g ≤ v+h+m)
    (p : (if b then
        2*m ≤ g ∧ 2*m ≤ v ∧
        ∀ t, 1 ≤ t → t ≤ 2*m → w[g-t]? = w[v-t]?
      else
        g+2*m ≤ w.length ∧ v+1+2*m ≤ w.length ∧
        ∀ t, t < 2*m → w[g+t]? = w[v+1+t]?))
    (q : (if b then
        2*m ≤ h ∧ 2*m ≤ u ∧
        ∀ t, 1 ≤ t → t ≤ 2*m → w[h-t]? = w[u-t]?
      else
        h+2*m ≤ w.length ∧ u+1+2*m ≤ w.length ∧
        ∀ t, t < 2*m → w[h+t]? = w[u+1+t]?)) :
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

lemma bucket (m l : ℕ) (lo : 4*m ≤ l) (hi : l < 8*m) :
    ∃ t : Fin 4, 4*m+t.val*m ≤ l ∧ l < 4*m+t.val*m+m := by
  by_cases a : l < 5*m
  · exact ⟨0,by norm_num; omega⟩
  by_cases b : l < 6*m
  · exact ⟨1,by norm_num; omega⟩
  by_cases c : l < 7*m
  · exact ⟨2,by norm_num; omega⟩
  exact ⟨3,by norm_num; omega⟩

-- Group losses by the half containing the insertion, the longer
-- matching side and the interval of m possible half-lengths.
set_option maxHeartbeats 1200000 in
lemma losses (w : List (Fin 4)) (hw : SquareFree w) (a m : ℕ)
    (hm : 1 ≤ m) (len : a+m ≤ w.length) :
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < 4*k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  ∀ S : Finset (ℕ × Fin 4), (∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+m ∧ safe m r) →
    ∃ T : Finset (ℕ × Fin 4), S.card ≤ T.card+16 ∧
      ∀ r ∈ T, a ≤ r.1 ∧ r.1 < a+m ∧ safe (2*m) r := by
  intro safe S ok
  let D := S.filter fun r => ¬safe (2*m) r
  let tag := fun (p : ℕ × Fin 4) (k : Bool × Bool × Fin 4) =>
    let g := p.1
    let b := k.2.1
    ∃ (l v : ℕ), 4*m+k.2.2.val*m ≤ l ∧ l < 4*m+k.2.2.val*m+m ∧
      v < w.length ∧ some p.2 = w[v]? ∧
      (if k.1 then v+1 = g+l else v+l = g) ∧
      (if b then
        2*m ≤ g ∧ 2*m ≤ v ∧
        ∀ t, 1 ≤ t → t ≤ 2*m → w[g-t]? = w[v-t]?
      else
        g+2*m ≤ w.length ∧ v+1+2*m ≤ w.length ∧
        ∀ t, t < 2*m → w[g+t]? = w[v+1+t]?)
  have label (p : D) : ∃ k, tag p.val k := by
    obtain ⟨mp,bad⟩ := Finset.mem_filter.mp p.property
    obtain ⟨_,g,s⟩ := ok p.val mp
    unfold safe at bad
    push Not at bad
    obtain ⟨i,l,hl,lt,hi,e⟩ := bad
    have low : 4*m ≤ l := by
      by_contra h
      exact s i l hl (by omega) hi e
    obtain ⟨f,b,v,nv,cv,dir,side⟩ := witness w hw p.val.1 p.val.2 m i l
      (by omega) hm low hi e
    obtain ⟨t,x,y⟩ := bucket m l low (by omega)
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
    have close : v+q.val.1 ≤ u+p.val.1+m ∧ u+p.val.1 ≤ v+q.val.1+m := by
      by_cases cond : (code q).1 = true
      · rw [if_pos cond] at dir dir'
        omega
      · rw [if_neg cond] at dir dir'
        omega
    have pair := agree w hw m p.val.1 q.val.1 v u p.val.2 q.val.2 (code q).2.1
      le (by omega) nv nu cv du (adj p).1 (adj q).2 close.1 close.2 r s
    exact Subtype.ext (Prod.ext pair.1 pair.2)
  have inj : Function.Injective code := by
    intro p q eq
    rcases le_total p.val.1 q.val.1 with h | h
    · exact inj' p q eq h
    · exact (inj' q p eq.symm h).symm
  have small : D.card ≤ 16 := by simpa using Fintype.card_le_of_injective code inj
  have sub : D ⊆ S := Finset.filter_subset _ _
  refine ⟨S \ D,by rw [Finset.card_sdiff_of_subset sub]; omega,?_⟩
  intro p hp
  obtain ⟨mp,np⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨x,y,_⟩ := ok p mp
  exact ⟨x,y,by by_contra h; exact np (Finset.mem_filter.mpr ⟨mp,h⟩)⟩

-- Restrict to the part of the word that a square of half-length
-- less than 4m can reach from the block of m gaps beginning at a.
set_option maxHeartbeats 900000 in
lemma local_block (w : List (Fin 4)) (hw : SquareFree w) (m : ℕ)
    (hm : 1 ≤ m) (base : ∀ (x : List (Fin 4)) (a : ℕ), SquareFree x → x.length ≤ 17*m →
      a ≤ 8*m → a+m ≤ x.length → x.length ≤ a+9*m →
      ∃ S : Finset (ℕ × Fin 4), 32 ≤ S.card ∧
        ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+m ∧ SquareFree (x.take r.1 ++ r.2 :: x.drop r.1)) :
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < 4*k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  ∀ a : ℕ, a+m ≤ w.length →
    ∃ S : Finset (ℕ × Fin 4), 32 ≤ S.card ∧ ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+m ∧ safe m r := by
  intro safe a len
  let s := a-8*m
  let n := min (w.length-s) (a+9*m-s)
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
  obtain ⟨S,k,ok⟩ := base y (a-s) hy (by omega) (by omega) (by omega) (by omega)
  let f : ℕ × Fin 4 → ℕ × Fin 4 := fun p => (s+p.1,p.2)
  have inj : Function.Injective f := by
    intro p q h
    simpa [f,Prod.ext_iff] using h
  refine ⟨S.image f,by rw [Finset.card_image_of_injective _ inj]; exact k,?_⟩
  intro r hr
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨lo,up,valid⟩ := ok p hp
  have g : s+p.1 ≤ w.length := by omega
  have t : p.1 ≤ y.length := by omega
  have same (j : ℕ) (hj : j ≤ n) :
      (y.take p.1 ++ p.2 :: y.drop p.1)[j]? =
        (w.take (s+p.1) ++ p.2 :: w.drop (s+p.1))[s+j]? := by
    rw [ins_get _ _ _ t,ins_get _ _ _ g]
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
  have sz := size y p.1 p.2 t
  apply (sf_iff _).mp valid (i-s) l hl (by omega)
  intro j low high
  rw [same j (by omega),same (j+l) (by omega),← Nat.add_assoc]
  exact e (s+j) (by omega) (by omega)

-- Double both the gap block and the cutoff. Each of its two children
-- retains at least 16 choices, and their gap sets are disjoint.
set_option maxHeartbeats 700000 in
lemma grow (w : List (Fin 4)) (hw : SquareFree w) (m : ℕ)
    (hm : 1 ≤ m) (base : ∀ (x : List (Fin 4)) (a : ℕ), SquareFree x → x.length ≤ 17*m →
      a ≤ 8*m → a+m ≤ x.length → x.length ≤ a+9*m →
      ∃ S : Finset (ℕ × Fin 4), 32 ≤ S.card ∧
        ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+m ∧ SquareFree (x.take r.1 ++ r.2 :: x.drop r.1)) :
  let safe (k : ℕ) (r : ℕ × Fin 4) : Prop :=
    ∀ i l, 1 ≤ l → l < 4*k → i+2*l ≤ w.length+1 →
      ¬∀ j, i ≤ j → j < i+l → (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]?
  ∀ k a : ℕ, a+m*2^k ≤ w.length →
    ∃ S : Finset (ℕ × Fin 4), 32 ≤ S.card ∧
      ∀ r ∈ S, a ≤ r.1 ∧ r.1 < a+m*2^k ∧ safe (m*2^k) r := by
  intro safe k
  induction k with
  | zero =>
    simp only [pow_zero,mul_one]
    exact local_block w hw m hm base
  | succ k ih =>
    intro a
    let d := m*2^k
    rw [show m*2^(k+1) = 2*d by unfold d; rw [pow_succ]; ring]
    intro len
    have pos : 1 ≤ d := Nat.mul_pos hm (pow_pos (by decide : 0 < (2:ℕ)) k)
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

-- Choose the largest dyadic multiple of m at most B. A square too
-- long for this test cannot fit anywhere in a word of length 3B+1.
lemma three (short : H1) (blocks : H2) (B : ℕ) (x : List (Fin 4))
    (hb : 2 ≤ B) (nx : x.length = 3*B) (hx : SquareFree x) (ne : x[0]? ≠ x[2]?) :
    ∃ S : Finset (ℕ × Fin 4), 3 ≤ S.card ∧
      ∀ r ∈ S, r.1 < B ∧ SquareFree (x.take r.1 ++ r.2 :: x.drop r.1) := by
  by_cases small : B < 256
  · exact short B x hb small nx hx ne
  obtain ⟨m,hm,up,base⟩ := blocks
  let k := Nat.log 2 (B/m)
  have one : 1 ≤ B/m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have lo : m*2^k ≤ B := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hm).mp (Nat.pow_log_le_self 2 (by omega : B/m ≠ 0))
  have high : B < 2*(m*2^k) := by
    have h : B/m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    have z := (Nat.div_lt_iff_lt_mul hm).mp h
    rwa [show 2^(k+1)*m = 2*(m*2^k) by rw [pow_succ]; ring] at z
  obtain ⟨S,sz,ok⟩ := grow x hx m hm base k 0 (by omega)
  refine ⟨S,by omega,?_⟩
  intro r hr
  obtain ⟨_,g,s⟩ := ok r hr
  refine ⟨by omega,(sf_iff _).mpr ?_⟩
  intro i l hl hi
  rw [size x r.1 r.2 (by omega)] at hi
  exact s i l hl (by omega) hi

theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1.H2 := by
  intro short blocks B x hb nx hx ne _ good _ p _ _ _
  obtain ⟨S,sz,ok⟩ := three short blocks B x hb nx hx ne
  have two : 1 < (S.erase p).card := by
    rw [Finset.card_erase_eq_ite]
    split <;> omega
  obtain ⟨r,hr,s,hs,rs⟩ := Finset.one_lt_card.mp two
  obtain ⟨rp,mr⟩ := Finset.mem_erase.mp hr
  obtain ⟨sp,ms⟩ := Finset.mem_erase.mp hs
  exact ⟨r,s,rs,rp,sp,(ok r mr).1,(ok s ms).1,(ok r mr).2,(ok s ms).2⟩

end OMA.R_extremal_square_free_four_letters_R2_H1_R1_H1_R1_H2_R1
