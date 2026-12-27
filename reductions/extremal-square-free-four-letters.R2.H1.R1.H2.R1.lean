import OMAReductions.R_extremal_square_free_four_letters_R2_H1_R1

-- Reduction extremal-square-free-four-letters.R2.H1.R1.H2.R1 of step extremal-square-free-four-letters.R2.H1.R1.H2
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386187
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386631
-- Prefix indexing and the missing-letter argument adapt my odd case.
-- The overlap calculation refines separated by @yaosio in PR 370332,
-- based on left_end by @nlhoahiep in PR 359333.

namespace OMA.R_extremal_square_free_four_letters_R2_H1_R1_H2_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get exI fresh4)

-- Put m = B+1. Count distinct pairs of gap and letter strictly before m.
-- First case: no insertion is possible at m on the short prefix.
def H1 : Prop :=
  ∀ (m : ℕ) (x : List (Fin 4)), 3 ≤ m → x.length = 3*m-2 → SquareFree x →
    x[0]? ≠ x[2]? → (∀ c, c ∈ x) →
    let good := fun p : ℕ × Fin 4 => SquareFree (x.take p.1 ++ p.2 :: x.drop p.1)
    (∀ c, ¬good (m,c)) →
    ∃ r s t : ℕ × Fin 4, r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ r.1 < m ∧ s.1 < m ∧ t.1 < m ∧
      good r ∧ good s ∧ good t

-- Second case: the sole extension at m ends in two equal blocks except
-- for the missing final letter. Only half-lengths at least m matter.
def H2 : Prop :=
  ∀ (m : ℕ) (x : List (Fin 4)), 3 ≤ m → x.length = 3*m-2 → SquareFree x →
    x[0]? ≠ x[2]? → (∀ c, c ∈ x) →
    let good := fun p : ℕ × Fin 4 => SquareFree (x.take p.1 ++ p.2 :: x.drop p.1)
    ∀ c, good (m,c) → (∀ d, good (m,d) → d = c) →
    (let z := x.take m ++ c :: x.drop m
     ∃ l : ℕ, m ≤ l ∧ 2*l ≤ 3*m ∧
       ∀ j, 3*m ≤ j+2*l → j+l+1 < 3*m → z[j]? = z[j+l]?) →
    ∃ r s t : ℕ × Fin 4, r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ r.1 < m ∧ s.1 < m ∧ t.1 < m ∧
      good r ∧ good s ∧ good t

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

-- The long repeat starts by m-1. Keep the rightmost gap d explicit:
-- old obstructions end by 3m-1, new ones by 3m after insertion.
lemma endpoint (w : List (Fin 4)) (hw : SquareFree w) (m : ℕ)
    (len : 4*m ≤ w.length)
    (copy : ∀ j, m-1 ≤ j → j+1 < 2*m → w[j]? = w[j+2*m]?)
    (g d i l : ℕ) (c : Fin 4) (hg : g ≤ d) (lo : m-1 ≤ d) (up : d ≤ m)
    (hl : 1 ≤ l) (limit : l < 2*m) (hi : i+2*l ≤ w.length+1)
    (e : ∀ t, t < l → (w.take g ++ c :: w.drop g)[i+t]? =
      (w.take g ++ c :: w.drop g)[i+l+t]?) :
    i+2*l ≤ d+2*m := by
  have cross : i ≤ g ∧ g < i+2*l := by
    apply through (c:=c) hw (by omega) i l hl hi
    intro j hj hj'
    have h := e (j-i) (by omega)
    rwa [show i+(j-i) = j by omega,show i+l+(j-i) = j+l by omega] at h
  by_contra late
  have sf := (sf_iff w).mp hw
  obtain ⟨_,_,right,_⟩ := exI w sf g c (by omega) i l (by omega) hi e
  apply sf (d+l) (2*m-l) (by omega) (by omega)
  intro j hj hj'
  have h := right (j-l) (by omega) (by omega)
  have h' := copy (j-l) (by omega) (by omega)
  rw [show j-l+l = j by omega] at h
  rw [show j-l+2*m = j+(2*m-l) by omega] at h'
  exact h.symm.trans h'

-- A hit of the same period at the new gap either equates adjacent
-- letters or extends a square one place to the left.
lemma equal_period (w : List (Fin 4)) (hw : SquareFree w) (m : ℕ) (hm : 2 ≤ m)
    (len : 4*m ≤ w.length)
    (copy : ∀ j, m-1 ≤ j → j+1 < 2*m → w[j]? = w[j+2*m]?)
    (c : Fin 4) (i : ℕ) (hi : i+2*(2*m) ≤ w.length+1)
    (e : ∀ t, t < 2*m → (w.take m ++ c :: w.drop m)[i+t]? =
      (w.take m ++ c :: w.drop m)[i+2*m+t]?) : False := by
  have sf := (sf_iff w).mp hw
  obtain ⟨lt,left,right,_⟩ := exI w sf m c (by omega) i (2*m) (by omega) hi e
  have h := copy (m-1) le_rfl (by omega)
  by_cases early : i < m
  · have a := left (m-1) (by omega) (by omega)
    apply sf (m-1+2*m-1) 1 (by omega) (by omega)
    intro j lo up
    rw [show j = m-1+2*m-1 by omega,show m-1+2*m-1+1 = m-1+2*m by omega]
    exact a.symm.trans h
  · apply sf (m-1) (2*m) (by omega) (by omega)
    intro j lo up
    by_cases hj : j = m-1
    · subst j
      exact h
    · exact right j (by omega) (by omega)

-- Two suffix squares ending at the same position cannot have different
-- half-lengths. For the extreme pair m, 3m/2 use the left copy instead.
lemma unequal_lengths (w : List (Fin 4)) (hw : SquareFree w) (m l k : ℕ)
    (hm : 3 ≤ m) (len : 3*m ≤ w.length) (lo : m ≤ l) (lt : l < k) (up : 2*k ≤ 3*m)
    (r : ∀ j, m ≤ j → j+1+l < 3*m → w[j]? = w[j+l]?)
    (s : ∀ j, m ≤ j → j+1+k < 3*m → w[j]? = w[j+k]?)
    (a : ∀ j, 3*m ≤ j+2*k → j < m → w[j]? = w[j+k-1]?) : False := by
  have sf := (sf_iff w).mp hw
  by_cases room : 2*k < 2*m+l
  · apply sf (m+l) (k-l) (by omega) (by omega)
    intro j hj hj'
    have e := r (j-l) (by omega) (by omega)
    have f := s (j-l) (by omega) (by omega)
    rw [show j-l+l = j by omega] at e
    rw [show j-l+k = j+(k-l) by omega] at f
    exact e.symm.trans f
  · have extreme : l = m ∧ 2*k = 3*m := by omega
    apply sf (2*m+1-k) (k-1-m) (by omega) (by omega)
    intro j hj hj'
    have e := a j (by omega) (by omega)
    have f := r (j+(k-1-m)) (by omega) (by omega)
    rw [show j+(k-1-m)+l = j+k-1 by omega] at f
    exact e.trans f.symm

-- A square surviving the cutoff must use the single next position.
-- Record the matching ranges on either side of the insertion and the
-- truncated square already visible in the extended prefix.
set_option maxHeartbeats 600000 in
lemma loss (w : List (Fin 4)) (hw : SquareFree w) (m : ℕ) (hm : 3 ≤ m)
    (len : 4*m ≤ w.length)
    (copy : ∀ j, m-1 ≤ j → j+1 < 2*m → w[j]? = w[j+2*m]?) :
  let hit (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i, 1 ≤ l ∧ i + 2*l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?
  let x := w.take (3*m-2)
  ∀ c : Fin 4, SquareFree (x.take m ++ c :: x.drop m) →
    (∃ l, l ≤ 2*m ∧ hit (m,c) l) →
    ∃ l : ℕ, m ≤ l ∧ 2*l ≤ 3*m ∧ some c = w[m+l-1]? ∧
      (∀ j, m ≤ j → j+1+l < 3*m → w[j]? = w[j+l]?) ∧
      (∀ j, 3*m ≤ j+2*l → j < m → w[j]? = w[j+l-1]?) ∧
      (∀ j, 3*m ≤ j+2*l → j+l+1 < 3*m →
        (x.take m ++ c :: x.drop m)[j]? = (x.take m ++ c :: x.drop m)[j+l]?) := by
  intro hit x c good bad
  obtain ⟨l,limit,i,hl,hi,e⟩ := bad
  change ∀ t, t < l → (w.take m ++ c :: w.drop m)[i+t]? =
    (w.take m ++ c :: w.drop m)[i+l+t]? at e
  have eq (j : ℕ) (lo : i ≤ j) (up : j < i+l) :
      (w.take m ++ c :: w.drop m)[j]? = (w.take m ++ c :: w.drop m)[j+l]? := by
    have h := e (j-i) (by omega)
    rwa [show i+(j-i) = j by omega,show i+l+(j-i) = j+l by omega] at h
  have hg : m ≤ w.length := by omega
  have cross := through hw hg i l hl hi eq
  have strict : l < 2*m := by
    by_contra hn
    obtain rfl : l = 2*m := by omega
    exact equal_period w hw m (by omega) len copy c i hi e
  have bound := endpoint w hw m len copy m m i l c le_rfl (by omega) le_rfl hl strict hi e
  have same := initial w (3*m-2) m c (by omega) (by omega)
  have last : i+2*l = 3*m := by
    have nx : x.length = 3*m-2 := by simp only [x,List.length_take]; omega
    have sz := size x m c (by omega)
    by_contra hn
    apply (sf_iff _).mp good i l hl (by omega)
    intro j lo up
    unfold x
    rw [same j (by omega),same (j+l) (by omega)]
    exact eq j lo up
  refine ⟨l,by omega,by omega,?_,?_,?_,?_⟩
  · have h := eq m (by omega) (by omega)
    rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_neg (by omega),if_pos rfl,
      if_neg (by omega),if_neg (by omega)] at h
    exact h
  · intro j lo up
    have h := eq (j+1) (by omega) (by omega)
    rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),show j+1-1 = j by omega,
      show j+1+l-1 = j+l by omega] at h
    exact h
  · intro j lo up
    have h := eq j (by omega) (by omega)
    by_cases small : l = m
    · omega
    rw [ins_get _ _ _ hg,ins_get _ _ _ hg,if_pos (by omega),
      if_neg (by omega),if_neg (by omega)] at h
    exact h
  · intro j lo up
    unfold x
    rw [same j (by omega),same (j+l) (by omega)]
    exact eq j (by omega) (by omega)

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

lemma four_letters {x : List (Fin 4)} (hx : SquareFree x) (nx : x.length = 4)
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

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R2_H1_R1.H2 := by
  intro empty single B hb w hw ne len hit safe p q _ hp _ only even
  let m := B+1
  have hm : 2 ≤ m := by omega
  have nw : 4*m ≤ w.length := by omega
  let x := w.take (3*m-2)
  let good := fun r : ℕ × Fin 4 => SquareFree (x.take r.1 ++ r.2 :: x.drop r.1)
  have nx : x.length = 3*m-2 := by simp only [x,List.length_take]; omega
  have get (j : ℕ) (hj : j < 3*m-2) : x[j]? = w[j]? := by
    rw [show x = w.take (3*m-2) from rfl,List.getElem?_take,if_pos hj]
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
  have copy (j : ℕ) (lo : m-1 ≤ j) (up : j+1 < 2*m) : w[j]? = w[j+2*m]? := by
    obtain ⟨i,_,hi,e⟩ := even
    obtain ⟨_,_,right,_⟩ := exI w ((sf_iff w).mp hw) p.1 p.2
      (by omega) i (2*B+2) (by omega) hi e
    rw [show 2*m = 2*B+2 by omega]
    exact right j (by omega) (by omega)
  have restrict (r : ℕ × Fin 4) (hr : r.1 < m) (gr : good r) : r = p ∨ r = q := by
    apply only
    refine ⟨by omega,?_⟩
    intro l limit bad
    obtain ⟨i,hl,hi,e⟩ := bad
    have bd := endpoint w hw m nw copy r.1 (m-1) i l r.2 (by omega) le_rfl
      (by omega) hl (by omega) hi e
    have sz := size x r.1 r.2 (by omega)
    apply (sf_iff _).mp gr i l hl (by omega)
    intro j lo up
    have h := e (j-i) (by omega)
    rw [show i+(j-i) = j by omega,show i+l+(j-i) = j+l by omega] at h
    have same := initial w (3*m-2) r.1 r.2 (by omega) (by omega)
    unfold x
    rw [same j (by omega),same (j+l) (by omega)]
    exact h
  have three (r s t : ℕ × Fin 4) (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t)
      (br : r.1 < m) (bs : s.1 < m) (bt : t.1 < m)
      (gr : good r) (gs : good s) (gt : good t) : False := by
    have ar := restrict r br gr
    have as' := restrict s bs gs
    have at' := restrict t bt gt
    rcases ar with rfl | rfl <;> rcases as' with h | h <;> rcases at' with k | k <;>
      first | exact rs h.symm | exact rt k.symm | exact st (h.trans k.symm)
  by_contra none
  by_cases small : B = 1
  · let a := x[0]?.getD 0
    obtain ⟨u,hu,_,_⟩ := fresh4 a a a
    obtain ⟨v,hv,vu,_⟩ := fresh4 a u u
    obtain ⟨z,hz,zu,zv⟩ := fresh4 a u v
    exact three (0,z) (0,v) (0,u) (fun h => zv (congrArg Prod.snd h))
      (fun h => zu (congrArg Prod.snd h)) (fun h => vu (congrArg Prod.snd h))
      (show 0 < m by omega) (show 0 < m by omega) (show 0 < m by omega)
      (four_letters hx (by omega) ne' z hz) (four_letters hx (by omega) ne' v hv)
      (four_letters hx (by omega) ne' u hu)
  have all : ∀ c, c ∈ x := by
    intro c
    by_contra hc
    exact three (0,c) (1,c) (2,c) (by simp) (by simp) (by simp)
      (show 0 < m by omega) (show 1 < m by omega) (show 2 < m by omega)
      (unused hx hc 0 (by omega)) (unused hx hc 1 (by omega)) (unused hx hc 2 (by omega))
  have big : 3 ≤ m := by omega
  have fail (c : Fin 4) : ∃ l, l ≤ 2*m ∧ hit (m,c) l := by
    by_contra hn
    apply none
    refine ⟨c,le_rfl,?_⟩
    intro l hl bad
    exact hn ⟨l,hl,bad⟩
  by_cases someGood : ∃ c, good (m,c)
  · obtain ⟨c,gc⟩ := someGood
    obtain ⟨l,lo,up,ec,r,a,part⟩ := loss w hw m big nw copy c gc (fail c)
    have unique (d : Fin 4) (gd : good (m,d)) : d = c := by
      obtain ⟨k,lo',up',ed,s,b,_⟩ := loss w hw m big nw copy d gd (fail d)
      rcases lt_trichotomy l k with lt | h | gt
      · exact (unequal_lengths w hw m l k big (by omega) lo lt up' r s b).elim
      · subst k
        exact Option.some.inj (ed.trans ec.symm)
      · exact (unequal_lengths w hw m k l big (by omega) lo' gt up s r a).elim
    obtain ⟨u,v,t,uv,ut,vt,bu,bv,bt,gu,gv,gt⟩ :=
      single m x big nx hx ne' all c gc unique ⟨l,lo,up,part⟩
    exact three u v t uv ut vt bu bv bt gu gv gt
  · obtain ⟨u,v,t,uv,ut,vt,bu,bv,bt,gu,gv,gt⟩ :=
      empty m x big nx hx ne' all (fun c gc => someGood ⟨c,gc⟩)
    exact three u v t uv ut vt bu bv bt gu gv gt

end OMA.R_extremal_square_free_four_letters_R2_H1_R1_H2_R1
