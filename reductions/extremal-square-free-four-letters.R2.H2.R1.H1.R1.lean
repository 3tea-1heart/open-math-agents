import OMAReductions.R_extremal_square_free_four_letters_R2_H2_R1

-- Reduction extremal-square-free-four-letters.R2.H2.R1.H1.R1 of step extremal-square-free-four-letters.R2.H2.R1.H1
-- Credit: @winsid96
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386302
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386631
-- The prefix indexing is adapted from my earlier proof. The argument uses
-- unique_pair, based on the separation results of @yaosio and @nlhoahiep.

namespace OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get fresh4)
open OMA.R_extremal_square_free_four_letters_R2_H2_R1 (unique_pair)
open Classical

-- Both tests use just the first 2B-2 letters of the original word.
-- An opening aba with a different fifth letter uses the smaller window.
def H1 : Prop :=
  ∀ (B : ℕ) (x : List (Fin 4)), 10 ≤ B → x.length = 2*B-2 → SquareFree x →
    x[0]? = x[2]? → (∀ c, c ∈ x) → x[0]? ≠ x[4]? →
    ∃ S : Finset (ℕ × Fin 4), 4 ≤ S.card ∧ ∀ r ∈ S, r.1 ≤ 2*B/5 ∧
      SquareFree (x.take r.1 ++ r.2 :: x.drop r.1)

-- For abaca one may instead find five choices over a wider range.
def H2 : Prop :=
  ∀ (B : ℕ) (x : List (Fin 4)), 10 ≤ B → x.length = 2*B-2 → SquareFree x →
    x[0]? = x[2]? → (∀ c, c ∈ x) → x[0]? = x[4]? →
    ∃ (S : Finset (ℕ × Fin 4)) (G : ℕ),
      ((4 ≤ S.card ∧ G = 2*B/5) ∨ (5 ≤ S.card ∧ G = 6*B/11)) ∧
      ∀ r ∈ S, r.1 ≤ G ∧ SquareFree (x.take r.1 ++ r.2 :: x.drop r.1)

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

-- Each step doubles the distance from the largest gap to the first
-- untested half-length. At most one distinct pair is lost per step.
lemma rounds (w : List (Fin 4)) (hw : SquareFree w) (G : ℕ) (hg : G ≤ w.length) :
  let hit (p : ℕ × Fin 4) (l : ℕ) : Prop :=
    ∃ i, 1 ≤ l ∧ i + 2*l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?
  ∀ (k T : ℕ) (S : Finset (ℕ × Fin 4)), G ≤ T → k+2 ≤ S.card →
    (∀ p ∈ S, p.1 ≤ G ∧ ∀ l, l ≤ T → ¬hit p l) →
    ∃ p q : ℕ × Fin 4, p ≠ q ∧ p.1 ≤ G ∧ q.1 ≤ G ∧
      (∀ l, l < G+(T+1-G)*2^k → ¬hit p l) ∧
      (∀ l, l < G+(T+1-G)*2^k → ¬hit q l) := by
  intro hit k
  induction k with
  | zero =>
    intro T S gt card ok
    obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    obtain ⟨a,b⟩ := ok p hp
    obtain ⟨c,d⟩ := ok q hq
    simp only [pow_zero,mul_one]
    exact ⟨p,q,ne,a,c,fun l hl => b l (by omega),fun l hl => d l (by omega)⟩
  | succ k ih =>
    intro T S gt card ok
    let U := 2*T+1-G
    let D := S.filter fun p => ∃ l, l ≤ U ∧ hit p l
    have small : D.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p hp q hq
      obtain ⟨mp,l,lo,bad⟩ := Finset.mem_filter.mp hp
      obtain ⟨mq,m,mo,bad'⟩ := Finset.mem_filter.mp hq
      obtain ⟨a,b⟩ := ok p mp
      obtain ⟨c,d⟩ := ok q mq
      exact unique_pair w hw G T U hg (by omega) p q a c l m
        (by by_contra h; exact b l (by omega) bad) lo
        (by by_contra h; exact d m (by omega) bad') mo bad bad'
    have left : k+2 ≤ (S \ D).card := by
      have sub : D ⊆ S := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset sub]
      omega
    have eq : G+(T+1-G)*2^(k+1) = G+(U+1-G)*2^k := by
      rw [show U+1-G = (T+1-G)*2 by omega,pow_succ]
      ring
    rw [eq]
    apply ih U (S \ D) (by omega) left
    intro p hp
    obtain ⟨mp,np⟩ := Finset.mem_sdiff.mp hp
    exact ⟨(ok p mp).1,fun l hl e => np (Finset.mem_filter.mpr ⟨mp,l,hl,e⟩)⟩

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

-- Two distinct pairs surviving through 2B-1 contradict uniqueness:
-- each would be clear, and neither can be the pair hit at 2B-1.
set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R2_H2_R1.H1 := by
  intro other back B hb w hw pal len b hit safe clear p q _ _ _ _ _ only odd
  have rule (G T k : ℕ) (S : Finset (ℕ × Fin 4)) (hg : G ≤ b) (gt : G ≤ T)
      (bd : 2*B ≤ G+(T+1-G)*2^k) (card : k+2 ≤ S.card)
      (ok : ∀ r ∈ S, r.1 ≤ G ∧ ∀ l, l ≤ T → ¬hit r l) : False := by
    obtain ⟨r,s,ne,gr,gs,hr,hs⟩ := rounds w hw G (by omega) k T S gt card ok
    have force (u : ℕ × Fin 4) (g : u.1 ≤ G)
        (h : ∀ l, l < G+(T+1-G)*2^k → ¬hit u l) : u = q := by
      have good : clear u := fun l lim => h l (by omega)
      rcases only u (by omega) good with he | he
      · subst u
        exact (h (2*B-1) (by omega) odd).elim
      · exact he
    exact ne ((force r gr hr).trans (force s gs hs).symm)
  exfalso
  by_cases sm : B ≤ 9
  · obtain ⟨S,k,ok⟩ := seeds w hw (by omega) pal
    exact rule 2 3 3 S (by omega) (by decide) (by norm_num; omega) k ok
  have big : 10 ≤ B := by omega
  let x := w.take (2*B-2)
  have nx : x.length = 2*B-2 := by simp only [x,List.length_take]; omega
  have get (j : ℕ) (hj : j < 2*B-2) : x[j]? = w[j]? := by
    rw [show x = w.take (2*B-2) from rfl,List.getElem?_take,if_pos hj]
  have pal' : x[0]? = x[2]? := by
    rw [get 0 (by omega),get 2 (by omega)]
    exact pal
  have hx : SquareFree x := by
    apply (sf_iff _).mpr
    intro i l hl hi e
    apply (sf_iff _).mp hw i l hl (by omega)
    intro j lo up
    rw [← get j (by omega),← get (j+l) (by omega)]
    exact e j lo up
  -- A square of half-length at most T starts at or before G, hence
  -- fits inside the prefix with the new letter when G+2T ≤ 2B-1.
  have from_prefix (S : Finset (ℕ × Fin 4)) (G k : ℕ) (g : G ≤ b)
      (gt : G ≤ (2*B-1-G)/2) (bd : 2*B ≤ G+((2*B-1-G)/2+1-G)*2^k)
      (card : k+2 ≤ S.card)
      (ok : ∀ r ∈ S, r.1 ≤ G ∧ SquareFree (x.take r.1 ++ r.2 :: x.drop r.1)) :
      False := by
    apply rule G ((2*B-1-G)/2) k S g gt bd card
    intro r hr
    obtain ⟨gr,sf⟩ := ok r hr
    refine ⟨gr,?_⟩
    intro l hl h
    obtain ⟨i,lo,hi,e⟩ := h
    have eq (j : ℕ) (low : i ≤ j) (up : j < i+l) :
        (w.take r.1 ++ r.2 :: w.drop r.1)[j]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[j+l]? := by
      have h := e (j-i) (by omega)
      rwa [show i+(j-i) = j by omega,show i+l+(j-i)=j+l by omega] at h
    have cross := through hw (by omega : r.1 ≤ w.length) i l lo hi eq
    have sz := size x r.1 r.2 (by omega)
    apply (sf_iff _).mp sf i l lo (by omega)
    intro j low up
    have same := initial w (2*B-2) r.1 r.2 (by omega) (by omega)
    unfold x
    rw [same j (by omega),same (j+l) (by omega)]
    exact eq j low up
  have four (S : Finset (ℕ × Fin 4)) (card : 4 ≤ S.card)
      (ok : ∀ r ∈ S, r.1 ≤ 2*B/5 ∧ SquareFree (x.take r.1 ++ r.2 :: x.drop r.1)) :
      False :=
    from_prefix S (2*B/5) 2 (by omega) (by omega)
      (by rw [show (2:ℕ)^2=4 by decide]; omega) card ok
  have all : ∀ c, c ∈ x := by
    intro c
    by_contra hc
    apply four (Finset.range 4 ×ˢ ({c} : Finset (Fin 4))) (by simp)
    intro r hr
    obtain ⟨g,h⟩ := Finset.mem_product.mp hr
    have : r.1 < 4 := Finset.mem_range.mp g
    have he : r.2 = c := Finset.mem_singleton.mp h
    rw [he]
    exact ⟨by omega,unused hx hc _ (by omega)⟩
  by_cases eq : x[0]? = x[4]?
  · obtain ⟨S,G,alt,ok⟩ := back B x big nx hx pal' all eq
    rcases alt with ⟨c,rfl⟩ | ⟨c,rfl⟩
    · exact four S c ok
    · exact from_prefix S (6*B/11) 3 (by omega) (by omega)
        (by rw [show (2:ℕ)^3=8 by decide]; omega) c ok
  · obtain ⟨S,c,ok⟩ := other B x big nx hx pal' all eq
    exact four S c ok

end OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1
