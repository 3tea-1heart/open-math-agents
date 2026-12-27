import OMAReductions.R_extremal_square_free_four_letters_R2_H2_R1

-- Reduction extremal-square-free-four-letters.R2.H2.R1.H2.R1 of step extremal-square-free-four-letters.R2.H2.R1.H2
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386302
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387149
-- The short cases and prefix indexing adapt my earlier proofs.
-- The separation argument uses work of @yaosio and @nlhoahiep.

namespace OMA.R_extremal_square_free_four_letters_R2_H2_R1_H2_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get exI fresh4)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1 (same_gap)
open Classical

-- At scale m consider gaps through m on the prefix of length 3m-1.
-- If the last m-j gaps are blocked and an earlier insertion stops
-- working during the final three letters, count choices at scale j.
-- H1 covers a loss on the first or second of those letters.
def H1 : Prop :=
  ∀ (m : ℕ) (x : List (Fin 4)), 4 ≤ m → x.length = 3*m-1 → SquareFree x →
    x[0]? = x[2]? → (∀ c, c ∈ x) →
    let j := (3*m+2)/4
    let good := fun (z : List (Fin 4)) (p : ℕ × Fin 4) =>
      SquareFree (z.take p.1 ++ p.2 :: z.drop p.1)
    (∀ r : ℕ × Fin 4, j < r.1 → r.1 ≤ m → ¬good x r) →
    (∃ p : ℕ × Fin 4, p.1 < m ∧ good (x.take (3*m-4)) p ∧ ¬good (x.take (3*m-2)) p) →
    ∃ S : Finset (ℕ × Fin 4), 5 ≤ S.card ∧
      ∀ r ∈ S, r.1 ≤ j ∧ good (x.take (3*j-1)) r

-- H2 covers a loss on the last letter.
def H2 : Prop :=
  ∀ (m : ℕ) (x : List (Fin 4)), 4 ≤ m → x.length = 3*m-1 → SquareFree x →
    x[0]? = x[2]? → (∀ c, c ∈ x) →
    let j := (3*m+2)/4
    let good := fun (z : List (Fin 4)) (p : ℕ × Fin 4) =>
      SquareFree (z.take p.1 ++ p.2 :: z.drop p.1)
    (∀ r : ℕ × Fin 4, j < r.1 → r.1 ≤ m → ¬good x r) →
    (∃ p : ℕ × Fin 4, p.1 < m ∧ good (x.take (3*m-2)) p ∧ ¬good x p) →
    ∃ S : Finset (ℕ × Fin 4), 5 ≤ S.card ∧
      ∀ r ∈ S, r.1 ≤ j ∧ good (x.take (3*j-1)) r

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

lemma first_two {w : List (Fin 4)} (hw : SquareFree w) (len : 2 ≤ w.length) :
    w[0]? ≠ w[1]? := by
  intro h
  apply (sf_iff _).mp hw 0 1 (by decide) len
  intro j lo up
  obtain rfl : j = 0 := by omega
  exact h

-- Among the six insertions of a letter outside aba in gaps 0, 1, 2,
-- the fifth letter of the word determines the only possible short loss.
set_option maxHeartbeats 600000 in
lemma classify (w : List (Fin 4)) (hw : SquareFree w) (len : 5 ≤ w.length)
    (pal : w[0]? = w[2]?) (d : ℕ) (hd : d ≤ 2) (c : Fin 4)
    (ha : some c ≠ w[0]?) (hb : some c ≠ w[1]?) (l : ℕ) (lim : l ≤ 3)
    (bad : ∃ i, 1 ≤ l ∧ i + 2*l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take d ++ c :: w.drop d)[i+t]? =
        (w.take d ++ c :: w.drop d)[i+l+t]?) :
    (d = 1 ∧ some c = w[3]? ∧ w[4]? = w[1]?) ∨
    (d = 2 ∧ some c = w[3]? ∧ w[4]? = w[0]?) ∨
    (d = 2 ∧ some c = w[4]?) := by
  obtain ⟨i,hl,hi,e⟩ := bad
  have dw : d ≤ w.length := by omega
  have eq (j : ℕ) (lo : i ≤ j) (up : j < i+l) :
      (w.take d ++ c :: w.drop d)[j]? = (w.take d ++ c :: w.drop d)[j+l]? := by
    have h := e (j-i) (by omega)
    rwa [show i+(j-i) = j by omega,show i+l+(j-i) = j+l by omega] at h
  have cross := through hw dw i l hl hi eq
  have off (j : ℕ) (hj : j ≤ 2) (h : some c = w[j]?) : False := by
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
    · exact ha h
    · exact hb h
    · exact ha (h.trans pal.symm)
  have inside : d < i+l := by
    by_contra hn
    have h := eq (d-l) (by omega) (by omega)
    rw [show d-l+l = d by omega,ins_get _ _ _ dw,ins_get _ _ _ dw,if_pos (by omega),
      if_neg (by omega),if_pos rfl] at h
    exact off (d-l) (by omega) h.symm
  have matchAt := eq d (by omega) inside
  rw [ins_get _ _ _ dw,ins_get _ _ _ dw,if_neg (by omega),if_pos rfl,
    if_neg (by omega),if_neg (by omega)] at matchAt
  have far : 2 < d+l-1 := by
    by_contra hn
    exact off (d+l-1) (by omega) matchAt
  rcases show d = 1 ∧ l = 3 ∨ d = 2 ∧ l = 2 ∨ d = 2 ∧ l = 3 by omega with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h := eq 2 (by omega) (by omega)
    rw [ins_get _ _ _ dw,ins_get _ _ _ dw,if_neg (by decide),if_neg (by decide),
      if_neg (by decide),if_neg (by decide)] at h
    exact Or.inl ⟨rfl,matchAt,h.symm⟩
  · have late : i = 2 := by
      by_contra hn
      have h := eq 1 (by omega) (by omega)
      rw [ins_get _ _ _ dw,ins_get _ _ _ dw,if_pos (by decide),
        if_neg (by decide),if_neg (by decide)] at h
      exact first_two hw (by omega) (pal.trans h.symm)
    have h := eq 3 (by omega) (by omega)
    rw [ins_get _ _ _ dw,ins_get _ _ _ dw,if_neg (by decide),if_neg (by decide),
      if_neg (by decide),if_neg (by decide)] at h
    exact Or.inr (Or.inl ⟨rfl,matchAt,h.symm.trans pal.symm⟩)
  · exact Or.inr (Or.inr ⟨rfl,matchAt⟩)

lemma seeds (w : List (Fin 4)) (hw : SquareFree w) (len : 5 ≤ w.length)
    (pal : w[0]? = w[2]?) :
  let hit (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i, 1 ≤ l ∧ i + 2*l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?
  ∃ S : Finset (ℕ × Fin 4), 5 ≤ S.card ∧
    ∀ p ∈ S, p.1 ≤ 2 ∧ ∀ l, l ≤ 3 → ¬hit p l := by
  intro hit
  let a := w[0]?.getD 0
  let b := w[1]?.getD 0
  obtain ⟨x,xa,xb,_⟩ := fresh4 a b b
  obtain ⟨y,ya,yb,yx⟩ := fresh4 a b x
  let S := Finset.range 3 ×ˢ ({x,y} : Finset (Fin 4))
  let D := S.filter fun p => ∃ l, hit p l ∧ l ≤ 3
  have sz : S.card = 6 := by simp [S,Finset.card_product,yx.symm]
  have shape (p : ℕ × Fin 4) (hp : p ∈ D) :
      some p.2 ≠ w[0]? ∧ some p.2 ≠ w[1]? ∧
      ((p.1 = 1 ∧ some p.2 = w[3]? ∧ w[4]? = w[1]?) ∨
       (p.1 = 2 ∧ some p.2 = w[3]? ∧ w[4]? = w[0]?) ∨
       (p.1 = 2 ∧ some p.2 = w[4]?)) := by
    obtain ⟨hs,l,bad,hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨g,c⟩ := Finset.mem_product.mp hs
    have ha : p.2 ≠ a ∧ p.2 ≠ b := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at c
      rcases c with h | h
      · rw [h]; exact ⟨xa,xb⟩
      · rw [h]; exact ⟨ya,yb⟩
    have na : some p.2 ≠ w[0]? := by
      intro h
      apply ha.1
      unfold a
      rw [← h]
      rfl
    have nb : some p.2 ≠ w[1]? := by
      intro h
      apply ha.2
      unfold b
      rw [← h]
      rfl
    exact ⟨na,nb,classify w hw len pal p.1 (by have := Finset.mem_range.mp g; omega) p.2 na nb l hl bad⟩
  have one : D.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨pa,pb,ph⟩ := shape p hp
    obtain ⟨qa,qb,qh⟩ := shape q hq
    have ne := first_two hw (by omega)
    apply Prod.ext <;> grind
  have sub : D ⊆ S := Finset.filter_subset _ _
  refine ⟨S \ D,by rw [Finset.card_sdiff_of_subset sub]; omega,?_⟩
  intro p hp
  obtain ⟨hs,nd⟩ := Finset.mem_sdiff.mp hp
  exact ⟨by have := Finset.mem_range.mp (Finset.mem_product.mp hs).1; omega,
    fun l hl e => nd (Finset.mem_filter.mpr ⟨hs,l,e,hl⟩)⟩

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

lemma shorter (w : List (Fin 4)) (hw : SquareFree w) (pal : w[0]? = w[2]?)
    (n : ℕ) (lo : 3 ≤ n) (up : n ≤ w.length) :
    (w.take n).length = n ∧ SquareFree (w.take n) ∧ (w.take n)[0]? = (w.take n)[2]? := by
  have get (j : ℕ) (hj : j < n) : (w.take n)[j]? = w[j]? := by
    rw [List.getElem?_take,if_pos hj]
  have len : (w.take n).length = n := by simp [up]
  refine ⟨len,?_,by rw [get 0 (by omega),get 2 (by omega),pal]⟩
  apply (sf_iff _).mpr
  intro i l hl hi e
  apply (sf_iff _).mp hw i l hl (by omega)
  intro j a b
  rw [← get j (by omega),← get (j+l) (by omega)]
  exact e j a b

-- The shorter period l need only satisfy i+2l > 3G. Starting the
-- overlap at G+l uses the extra length contributed by its start i.
lemma separate (w : List (Fin 4)) (hw : SquareFree w) (G i j l k : ℕ)
    (gl : G < l) (lt : l < k) (km : k ≤ 2*G) (late : 3*G < i+2*l)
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

-- At most one pair valid on the 3G-1 prefix fails the test through
-- half-length 2G, even when the surrounding word is arbitrarily long.
set_option maxHeartbeats 700000 in
lemma survive (w : List (Fin 4)) (hw : SquareFree w) (G : ℕ)
    (hg : 2 ≤ G) (hn : 3*G-1 ≤ w.length) (S : Finset (ℕ × Fin 4))
    (ok : ∀ r ∈ S, r.1 ≤ G ∧
      SquareFree ((w.take (3*G-1)).take r.1 ++ r.2 :: (w.take (3*G-1)).drop r.1)) :
  let hit (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i, 1 ≤ l ∧ i + 2*l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?
  ∃ T : Finset (ℕ × Fin 4), S.card ≤ T.card+1 ∧
    ∀ p ∈ T, p.1 ≤ G ∧ ∀ l, l ≤ 2*G → ¬hit p l := by
  intro hit
  let D := S.filter fun p => ∃ l, hit p l ∧ l ≤ 2*G
  have late (p : ℕ × Fin 4) (hp : p ∈ S) (i l : ℕ) (hl : 1 ≤ l)
      (e : ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) : 3*G < i+2*l := by
    obtain ⟨g,sf⟩ := ok p hp
    by_contra early
    have len : (w.take (3*G-1)).length = 3*G-1 := by simp [hn]
    have sz := size (w.take (3*G-1)) p.1 p.2 (by omega)
    apply (sf_iff _).mp sf i l hl (by omega)
    intro j lo up
    have same := initial w (3*G-1) p.1 p.2 hn (by omega)
    rw [same j (by omega),same (j+l) (by omega)]
    have h := e (j-i) (by omega)
    rwa [show i+(j-i) = j by omega,show i+l+(j-i) = j+l by omega] at h
  have small : D.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨mp,l,⟨i,hl,ei,a⟩,ul⟩ := Finset.mem_filter.mp hp
    obtain ⟨mq,k,⟨j,hk,ej,b⟩,uk⟩ := Finset.mem_filter.mp hq
    have pg := (ok p mp).1
    have qg := (ok q mq).1
    have li := late p mp i l hl a
    have lj := late q mq j k hk b
    have cross (u : ℕ × Fin 4) (g : u.1 ≤ G) (s d : ℕ) (hd : 1 ≤ d)
        (en : s+2*d ≤ w.length+1)
        (e : ∀ t, t < d → (w.take u.1 ++ u.2 :: w.drop u.1)[s+t]? =
          (w.take u.1 ++ u.2 :: w.drop u.1)[s+d+t]?) : s ≤ u.1 := by
      have eq (v : ℕ) (lo : s ≤ v) (up : v < s+d) :
          (w.take u.1 ++ u.2 :: w.drop u.1)[v]? =
          (w.take u.1 ++ u.2 :: w.drop u.1)[v+d]? := by
        have h := e (v-s) (by omega)
        rwa [show s+(v-s) = v by omega,show s+d+(v-s) = v+d by omega] at h
      exact (through hw (by omega : u.1 ≤ w.length) s d hd en eq).1
    have ip := cross p pg i l hl ei a
    have jq := cross q qg j k hk ej b
    have sf := (sf_iff _).mp hw
    obtain ⟨_,pl,pr,pc⟩ := exI w sf p.1 p.2 (by omega) i l (by omega) ei a
    obtain ⟨_,ql,qr,qc⟩ := exI w sf q.1 q.2 (by omega) j k (by omega) ej b
    rcases lt_trichotomy l k with h | h | h
    · exact (separate w hw G i j l k (by omega) h uk li ej
        (fun s hs => pr s (by omega)) (fun s hs => qr s (by omega))).elim
    · subst k
      have pq := same_gap w sf G p.1 q.1 i j l (by omega) qg ip jq ei ej pr ql qr
      have qp := same_gap w sf G q.1 p.1 j i l (by omega) pg jq ip ej ei qr pl pr
      have g : p.1 = q.1 := by omega
      rw [g] at pc
      exact Prod.ext g (Option.some.inj (pc.trans qc.symm))
    · exact (separate w hw G j i k l (by omega) h ul lj ei
        (fun s hs => qr s (by omega)) (fun s hs => pr s (by omega))).elim
  have sub : D ⊆ S := Finset.filter_subset _ _
  refine ⟨S \ D,by rw [Finset.card_sdiff_of_subset sub]; omega,?_⟩
  intro p hp
  obtain ⟨mp,nd⟩ := Finset.mem_sdiff.mp hp
  exact ⟨(ok p mp).1,fun l hl e => nd (Finset.mem_filter.mpr ⟨mp,l,e,hl⟩)⟩

lemma restore (w : List (Fin 4)) (g : ℕ) (c : Fin 4) (hg : g ≤ w.length) (K : ℕ)
    (len : w.length+1 ≤ 2*K+1)
    (safe : ∀ l, l ≤ K → ¬∃ i, 1 ≤ l ∧ i + 2*l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take g ++ c :: w.drop g)[i+t]? =
        (w.take g ++ c :: w.drop g)[i+l+t]?) :
    SquareFree (w.take g ++ c :: w.drop g) := by
  apply (sf_iff _).mpr
  intro i l hl hi e
  rw [size w g c hg] at hi
  apply safe l (by omega)
  refine ⟨i,hl,hi,?_⟩
  intro t ht
  rw [show i+l+t = i+t+l by omega]
  exact e (i+t) (by omega) (by omega)

-- At the first failure of the four-choice bound, the prefix at scale j
-- still supplies at least three survivors. Thus every gap after j is
-- blocked. Scale m-1 detects a loss in the final three letters.
set_option maxHeartbeats 1100000 in
lemma many (early : H1) (last : H2) (m : ℕ) (x : List (Fin 4)) (hm : 2 ≤ m)
    (nx : x.length = 3*m-1) (hx : SquareFree x) (pal : x[0]? = x[2]?) :
    ∃ S : Finset (ℕ × Fin 4), 4 ≤ S.card ∧ (m = 2 → 5 ≤ S.card) ∧
      ∀ r ∈ S, r.1 ≤ m ∧ SquareFree (x.take r.1 ++ r.2 :: x.drop r.1) := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases base : m = 2
    · subst m
      obtain ⟨S,k,ok⟩ := seeds x hx (by omega) pal
      refine ⟨S,by omega,fun _ => k,?_⟩
      intro r hr
      obtain ⟨g,s⟩ := ok r hr
      exact ⟨g,restore x r.1 r.2 (by omega) 3 (by omega) s⟩
    let j := (3*m+2)/4
    let good := fun (z : List (Fin 4)) (p : ℕ × Fin 4) =>
      SquareFree (z.take p.1 ++ p.2 :: z.drop p.1)
    have cut (u : ℕ) (lo : 2 ≤ u) (up : u < m) :
        ∃ S : Finset (ℕ × Fin 4), 4 ≤ S.card ∧ (u = 2 → 5 ≤ S.card) ∧
          ∀ r ∈ S, r.1 ≤ u ∧ good (x.take (3*u-1)) r := by
      obtain ⟨len,h,p⟩ := shorter x hx pal (3*u-1) (by omega) (by omega)
      exact ih u up _ lo len h p
    have lift_set (S : Finset (ℕ × Fin 4))
        (ok : ∀ r ∈ S, r.1 ≤ j ∧ good (x.take (3*j-1)) r) :
        ∃ T : Finset (ℕ × Fin 4), S.card ≤ T.card+1 ∧ ∀ r ∈ T, r.1 ≤ j ∧ good x r := by
      obtain ⟨T,card,valid⟩ := survive x hx j (by omega) (by omega) S ok
      refine ⟨T,card,?_⟩
      intro r hr
      obtain ⟨g,h⟩ := valid r hr
      exact ⟨g,restore x r.1 r.2 (by omega) (2*j) (by omega) h⟩
    by_contra fail
    have few (S : Finset (ℕ × Fin 4)) (sz : 4 ≤ S.card)
        (ok : ∀ r ∈ S, r.1 ≤ m ∧ good x r) : False :=
      fail ⟨S,sz,fun h => (base h).elim,ok⟩
    have five (S : Finset (ℕ × Fin 4)) (sz : 5 ≤ S.card)
        (ok : ∀ r ∈ S, r.1 ≤ j ∧ good (x.take (3*j-1)) r) : False := by
      obtain ⟨T,k,t⟩ := lift_set S ok
      apply few T (by omega)
      intro r hr
      obtain ⟨g,h⟩ := t r hr
      exact ⟨by omega,h⟩
    obtain ⟨S,k,small,ok⟩ := cut j (by omega) (by omega)
    have big : 4 ≤ m := by
      by_contra h
      exact five S (small (by omega)) ok
    have blocked (p : ℕ × Fin 4) (lo : j < p.1) (up : p.1 ≤ m) : ¬good x p := by
      intro hp
      obtain ⟨T,sz,t⟩ := lift_set S ok
      have np : p ∉ T := fun h => (not_le_of_gt lo) (t p h).1
      apply few (insert p T) (by rw [Finset.card_insert_of_notMem np]; omega)
      intro r hr
      rcases Finset.mem_insert.mp hr with h | h
      · subst r
        exact ⟨up,hp⟩
      · obtain ⟨g,v⟩ := t r h
        exact ⟨by omega,v⟩
    have all : ∀ c, c ∈ x := by
      intro c
      by_contra hc
      exact blocked (m,c) (show j < m by omega) le_rfl (unused hx hc m (by omega))
    obtain ⟨R,sz,_,old⟩ := cut (m-1) (by omega) (by omega)
    have lost : ∃ p ∈ R, ¬good x p := by
      by_contra h
      apply few R sz
      intro p hp
      have g := (old p hp).1
      exact ⟨by omega,by by_contra bad; exact h ⟨p,hp,bad⟩⟩
    obtain ⟨p,hp,bad⟩ := lost
    obtain ⟨g,v⟩ := old p hp
    rw [show 3*(m-1)-1 = 3*m-4 by omega] at v
    by_cases e : good (x.take (3*m-2)) p
    · obtain ⟨U,u,a⟩ := last m x big nx hx pal all blocked ⟨p,by omega,e,bad⟩
      exact five U u a
    · obtain ⟨U,u,a⟩ := early m x big nx hx pal all blocked ⟨p,by omega,v,e⟩
      exact five U u a

-- In fact the two-choice premise is impossible regardless of the
-- half-length of the triggering square.
theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R2_H2_R1.H2 := by
  intro early last B hb w hw pal len b hit safe clear p q _ _ _ _ _ only _
  obtain ⟨n,h,a⟩ := shorter w hw pal (3*b-1) (by omega) (by omega)
  obtain ⟨S,k,_,ok⟩ := many early last b _ (by omega) n h a
  obtain ⟨T,sz,t⟩ := survive w hw b (by omega) (by omega) S ok
  have sub : T ⊆ ({p,q} : Finset (ℕ × Fin 4)) := by
    intro r hr
    obtain ⟨g,s⟩ := t r hr
    have c : clear r := fun l hl => s l (by omega)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using only r g c
  have bound : T.card ≤ 2 :=
    (Finset.card_le_card sub).trans (by
      have h := Finset.card_insert_le p ({q} : Finset (ℕ × Fin 4))
      simpa using h)
  omega

end OMA.R_extremal_square_free_four_letters_R2_H2_R1_H2_R1
