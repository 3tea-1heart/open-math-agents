import OMAReductions.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @yi908478-oss
-- Source: https://arxiv.org/abs/1910.06226
/-!
For the prefix pattern in this step, a permutation of the alphabet gives
the first five letters 01020. Use two trees for lengths 17 through 20
and 23 through 32. Each internal node handles all possible next letters.
A leaf either rejects a square already in the prefix or lists seven
different insertions. For each period, a possible square created by an
insertion forces letters of the unread suffix. The forced letters for
two different failing insertions would disagree at a common index.
Thus at most one of the seven insertions can fail.

The finite data give only candidate insertions and prefix splits.
The soundness proof uses sf_iff and ins_get from the R2 reduction.
-/

namespace SqPrefix

/-- Four-valued words, least significant letter first. -/
def digit (w i : ℕ) : ℕ := w / 4^i % 4
def seg (w i m : ℕ) : ℕ := w / 4^i % 4^m
def ins (w : ℕ) (c : ℕ) : ℕ → ℕ
  | 0 => 4*w + c
  | i+1 => 4*ins (w/4) c i + w%4

/-- Find the earliest start whose known comparisons at period k are consistent.
The answer is one beyond the last tested start when every start is ruled out. -/
def earliest (y t k a : ℕ) : ℕ → ℕ
  | 0 => a
  | f+1 =>
    let m := min k (t-(a+k))
    if seg y a m == seg y (a+k) m then a else earliest y t k (a+1) f

structure Tile where
  y : ℕ
  k : ℕ
  lo : ℕ
  hi : ℕ

def tiles (y t g n : ℕ) : ℕ → List Tile
  | 0 => []
  | k+1 =>
    let u := min g (n+1-2*(k+1))
    let l := earliest y t (k+1) 0 (u+1)
    let tail := tiles y t g n k
    if l ≤ u then ⟨y, k+1, max t (u+(k+1)), min (t+(k+1)) (l+2*(k+1))⟩ :: tail
    else tail

def clash (p q : Tile) : Bool :=
  let a := max p.lo q.lo
  let m := min p.hi q.hi - a
  seg p.y (a-p.k) m != seg q.y (a-q.k) m

def separate (p q : List Tile) : Bool := p.all (fun a => q.all (clash a))

abbrev Row := ℕ × List Tile
def mkRow (w t n r : ℕ) : Row :=
  (r, tiles (ins w (r%4) (r/4)) (t+1) (r/4) n ((n+1)/2))

def rows (w t n p : ℕ) : ℕ → List Row
  | 0 => []
  | m+1 => mkRow w t n (p%64) :: rows w t n (p/64) m

def valid (j t : ℕ) : List Row → Bool
  | [] => true
  | r::rs => ((decide (r.1/4 ≤ j) && decide (r.1/4 < t)) &&
    rs.all (fun s => r.1 != s.1 && separate r.2 s.2)) && valid j t rs

inductive Tree where
  | reject (k : ℕ)
  | seven (p : ℕ)
  | fork (a b c d : Tree)

def walk (j n low t w : ℕ) : Tree → Bool
  | .reject k =>
    (decide (0 < k) && decide (2*k ≤ t)) && (seg w (t-2*k) k == seg w (t-k) k)
  | .seven p => valid j t (rows w t n p 7)
  | .fork a b c d =>
    ((((decide (t < low) &&
    walk j n low (t+1) (ins w 0 t) a) &&
    walk j n low (t+1) (ins w 1 t) b) &&
    walk j n low (t+1) (ins w 2 t) c) &&
    walk j n low (t+1) (ins w 3 t) d)

theorem walkFork {j n low t w : ℕ} {a b c d : Tree}
    (h : decide (t < low) = true)
    (ha : walk j n low (t+1) (ins w 0 t) a = true)
    (hb : walk j n low (t+1) (ins w 1 t) b = true)
    (hc : walk j n low (t+1) (ins w 2 t) c = true)
    (hd : walk j n low (t+1) (ins w 3 t) d = true) :
    walk j n low t w (.fork a b c d) = true := by
  rw [walk, h, ha, hb, hc, hd]
  rfl

end SqPrefix

namespace SqPrefix

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R2 (sf_iff ins_get)

private lemma digit_lt (w i : ℕ) : digit w i < 4 :=
  Nat.mod_lt _ (by decide)

private lemma seg_step (w i m : ℕ) :
    seg w i (m+1) = digit w i + 4 * seg w (i+1) m := by
  unfold seg digit
  rw [pow_succ 4 m, Nat.mul_comm (4^m) 4, pow_succ 4 i, ← Nat.div_div_eq_div_mul]
  have a := Nat.mod_mul_right_div_self (w / 4^i) 4 (4^m)
  have b := Nat.mod_mod_of_dvd (w / 4^i) (dvd_mul_right 4 (4^m))
  omega

private lemma seg_eq {w v i j m : ℕ} :
    seg w i m = seg v j m ↔ ∀ q < m, digit w (i+q) = digit v (j+q) := by
  induction m generalizing i j with
  | zero => simp [seg, Nat.mod_one]
  | succ m ih =>
    rw [seg_step, seg_step]
    have a := digit_lt w i
    have b := digit_lt v j
    constructor
    · intro h q hq
      cases q with
      | zero => simp only [Nat.add_zero]; omega
      | succ q =>
        have e : seg w (i+1) m = seg v (j+1) m := by omega
        rw [show i+q.succ=i+1+q by omega, show j+q.succ=j+1+q by omega]
        exact ((ih (i := i+1) (j := j+1)).mp e) q (by omega)
    · intro h
      have d := h 0 (by omega)
      have eq : seg w (i+1) m = seg v (j+1) m := by
        apply (ih (i := i+1) (j := j+1)).mpr
        intro q hq
        rw [show i+1+q=i+(q+1) by omega, show j+1+q=j+(q+1) by omega]
        exact h (q+1) (by omega)
      simp only [Nat.add_zero] at d
      rw [eq, d]

private lemma digit_zero {w c : ℕ} (hc : c < 4) : digit (4*w+c) 0 = c := by
  simp only [digit, pow_zero, Nat.div_one]
  omega

private lemma digit_succ {w c : ℕ} (i : ℕ) (hc : c < 4) :
    digit (4*w+c) (i+1) = digit w i := by
  unfold digit
  rw [pow_succ, Nat.mul_comm (4^i), ← Nat.div_div_eq_div_mul,
      show (4*w+c)/4=w by omega]

private lemma digit_ins {c : ℕ} (w g i : ℕ) (hc : c < 4) :
    digit (ins w c g) i =
      if i < g then digit w i else if i = g then c else digit w (i-1) := by
  induction g generalizing i w with
  | zero =>
    cases i with
    | zero => simpa [ins] using (digit_zero (w := w) hc)
    | succ i => simpa [ins] using digit_succ (w := w) i hc
  | succ g ih =>
    have hw : w%4 < 4 := Nat.mod_lt _ (by decide)
    have shiftDigit (q : ℕ) : digit (w/4) q = digit w (q+1) := by
      unfold digit
      rw [pow_succ, Nat.mul_comm (4^q), Nat.div_div_eq_div_mul]
    cases i with
    | zero =>
      rw [ins, digit_zero hw, if_pos (by omega)]
      simp [digit]
    | succ i =>
      rw [ins, digit_succ i hw, ih]
      by_cases h : i < g
      · rw [if_pos h, if_pos (show i+1 < g+1 by omega)]
        exact shiftDigit i
      rw [if_neg h, if_neg (show ¬i+1 < g+1 by omega)]
      by_cases e : i = g
      · rw [if_pos e, if_pos (show i+1=g+1 by omega)]
      rw [if_neg e, if_neg (show ¬i+1=g+1 by omega), shiftDigit]
      congr 1
      omega

private def Reads (w t : ℕ) (x : List (Fin 4)) : Prop :=
  ∀ i < t, x[i]?.map Fin.val = some (digit w i)

private lemma readEq {a b : Option (Fin 4)} (h : a.map Fin.val = b.map Fin.val) : a = b := by
  cases a <;> cases b <;> simp_all [Fin.ext_iff]

private lemma appendReads {w t : ℕ} {x : List (Fin 4)} (h : Reads w t x)
    {c : Fin 4} (hc : x[t]? = some c) : Reads (ins w c.val t) (t+1) x := by
  intro i hi
  rw [digit_ins w t i c.isLt]
  by_cases e : i < t
  · rw [if_pos e]
    exact h i e
  have it : i=t := by omega
  subst i
  simp [hc]

private lemma insReads {w t g : ℕ} {x : List (Fin 4)} (h : Reads w t x)
    (c : Fin 4) (hg : g ≤ x.length) (next : g ≤ t) :
    Reads (ins w c.val g) (t+1) (x.take g ++ c :: x.drop g) := by
  intro i hi
  rw [ins_get _ _ _ hg, digit_ins w g i c.isLt]
  by_cases ig : i < g
  · rw [if_pos ig, if_pos ig]
    exact h i (by omega)
  rw [if_neg ig, if_neg ig]
  by_cases eq : i = g
  · rw [if_pos eq, if_pos eq]; rfl
  rw [if_neg eq, if_neg eq]
  exact h (i-1) (by omega)

private lemma earliest_le {y t k i : ℕ}
    (matchAt : seg y i (min k (t-(i+k))) = seg y (i+k) (min k (t-(i+k))))
    (a f : ℕ) (ha : a ≤ i) (hf : i < a+f) : earliest y t k a f ≤ i := by
  induction f generalizing a with
  | zero => omega
  | succ f ih =>
    simp only [earliest]
    split
    · exact ha
    · rename_i h
      have ne : a ≠ i := by
        intro eq
        subst a
        exact h (beq_iff_eq.mpr matchAt)
      exact ih (a+1) (by omega) (by omega)

private lemma tile_mem {y t g n k : ℕ} (pos : 1 ≤ k) (m : ℕ) (hm : k ≤ m)
    (u l : ℕ) (hu : u = min g (n+1-2*k)) (hl : l = earliest y t k 0 (u+1))
    (le : l ≤ u) :
    (⟨y,k,max t (u+k),min (t+k) (l+2*k)⟩ : Tile) ∈ tiles y t g n m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hm with eq | lt
    · subst k
      subst l
      subst u
      simp [tiles,le]
    · have tm := ih (by omega)
      simp only [tiles]
      split
      · exact List.mem_cons_of_mem _ tm
      · exact tm

private def Forces (x : List (Fin 4)) (p : Tile) : Prop :=
  p.k ≤ p.lo ∧ ∀ b, p.lo ≤ b → b < p.hi →
    x[b-1]?.map Fin.val = some (digit p.y (b-p.k))

private lemma noClash {p q : Tile} {x : List (Fin 4)} (hp : Forces x p)
    (hq : Forces x q) : clash p q = false := by
  let a := max p.lo q.lo
  let m := min p.hi q.hi - a
  have e : seg p.y (a-p.k) m = seg q.y (a-q.k) m := by
    apply seg_eq.mpr
    intro i hi
    have kp := hp.1
    have kq := hq.1
    have ap : p.lo ≤ a := le_max_left _ _
    have aq : q.lo ≤ a := le_max_right _ _
    have mi : i < min p.hi q.hi - a := hi
    have h := (hp.2 (a+i) (by omega) (by omega)).symm.trans
      (hq.2 (a+i) (by omega) (by omega))
    rw [show a+i-p.k=a-p.k+i by omega, show a+i-q.k=a-q.k+i by omega] at h
    exact Option.some.inj h
  change (seg p.y (a-p.k) m != seg q.y (a-q.k) m) = false
  simp [e]

abbrev Move := ℕ × Fin 4

private def choice (r : Row) : Move := (r.1/4, ⟨r.1%4, Nat.mod_lt _ (by decide)⟩)
private def Good (x : List (Fin 4)) (r : Move) : Prop :=
  SquareFree (x.take r.1 ++ r.2 :: x.drop r.1)

private lemma badTile {x : List (Fin 4)} {w t n : ℕ}
    (hn : x.length ≤ n) (ht : t ≤ x.length) (tr : Reads w t x)
    (sf : SquareFree x) (r : Row) (er : r = mkRow w t n r.1)
    (hg : r.1/4 < t) (bad : ¬Good x (choice r)) :
    ∃ p ∈ r.2, Forces x p := by
  let g := r.1/4
  let c : Fin 4 := ⟨r.1%4, Nat.mod_lt _ (by decide)⟩
  let y := ins w c.val g
  let z := x.take g ++ c :: x.drop g
  have gxt : g < t := hg
  have gx : g ≤ x.length := by omega
  have rz : Reads y (t+1) z := insReads tr c gx gxt.le
  have len : z.length = x.length+1 := by
    simp only [z,List.length_append,List.length_cons,List.length_take,List.length_drop]
    omega
  have err : ¬SquareFree z := bad
  rw [sf_iff] at err
  push Not at err
  obtain ⟨a,k,pos,bound,eq⟩ := err
  have ag : a ≤ g := by
    by_contra h
    apply (sf_iff x).mp sf (a-1) k pos (by omega)
    intro i lo hi
    have e := eq (i+1) (by omega) (by omega)
    unfold z at e
    rw [ins_get _ _ _ gx, ins_get _ _ _ gx, if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show i+1-1=i by omega, show i+1+k-1=i+k by omega] at e
    exact e
  let u := min g (n+1-2*k)
  let l := earliest y (t+1) k 0 (u+1)
  have au : a ≤ u := by unfold u; omega
  have la : l ≤ a := by
    refine earliest_le (i := a) ?_ 0 (u+1) (by omega) (by omega)
    apply seg_eq.mpr
    intro q hq
    have v := rz (a+q) (by omega)
    rw [eq (a+q) (by omega) (by omega),show a+q+k=a+k+q by omega] at v
    exact Option.some.inj (v.symm.trans (rz (a+k+q) (by omega)))
  let p : Tile := ⟨y,k,max (t+1) (u+k),min (t+1+k) (l+2*k)⟩
  have rm : r.2 = tiles y (t+1) g n ((n+1)/2) := congrArg Prod.snd er
  refine ⟨p, ?_, ?_⟩
  · rw [rm]
    exact tile_mem (g := g) (n := n) pos ((n+1)/2) (by omega) u l rfl rfl (la.trans au)
  · unfold Forces
    dsimp only [p]
    refine ⟨by omega, ?_⟩
    intro b hb ub
    have v := rz (b-k) (by omega)
    rw [eq (b-k) (by omega) (by omega), show b-k+k=b by omega] at v
    have v' : z[b]? = x[b-1]? := by
      unfold z
      rw [ins_get _ _ _ gx, if_neg (by omega), if_neg (by omega)]
    rw [v'] at v
    exact v

private lemma sepFalse {x : List (Fin 4)} {p q : List Tile}
    (e : separate p q = true) (a : ∃ r ∈ p, Forces x r) (b : ∃ s ∈ q, Forces x s) : False := by
  obtain ⟨r,hr,fr⟩ := a
  obtain ⟨s,hs,fs⟩ := b
  unfold separate at e
  have c := List.all_eq_true.mp (List.all_eq_true.mp e r hr) s hs
  rw [noClash fr fs] at c
  contradiction

private lemma choice_inj {r s : Row} (h : choice r = choice s) : r.1 = s.1 := by
  have a : r.1/4=s.1/4 := congrArg Prod.fst h
  have b : r.1%4=s.1%4 := congrArg (fun z : Move => z.2.val) h
  omega

private lemma validFacts {j t : ℕ} {rs : List Row} (h : valid j t rs = true) :
    (rs.map choice).Nodup ∧
    (∀ r ∈ rs, r.1/4 ≤ j ∧ r.1/4 < t) ∧
    (∀ r ∈ rs, ∀ s ∈ rs, r ≠ s → separate r.2 s.2 = true ∨ separate s.2 r.2 = true) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨g,d⟩,hsep⟩,hr⟩ := h
    obtain ⟨nod,lim,pair⟩ := ih hr
    refine ⟨List.nodup_cons.mpr ⟨?_,nod⟩, ?_, ?_⟩
    · intro m
      obtain ⟨s,hs,e⟩ := List.mem_map.mp m
      have same := (choice_inj e).symm
      have ne := (hsep s hs).1
      simp [same] at ne
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨g,d⟩
      · exact lim s hs
    · intro a ha b hb ab
      rcases List.mem_cons.mp ha with rfl | haTail
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact (ab rfl).elim
        · exact .inl (hsep b hb).2
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact .inr (hsep a haTail).2
        · exact pair a haTail b hb ab

private lemma rowsLength (w t n p m : ℕ) : (rows w t n p m).length = m := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => simp [rows,ih]

private lemma rowsRow {w t n p m : ℕ} {r : Row} (h : r ∈ rows w t n p m) :
    r = mkRow w t n r.1 := by
  induction m generalizing p with
  | zero => simp [rows] at h
  | succ m ih =>
    rw [rows] at h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact ih h

private def Goal (j : ℕ) (x : List (Fin 4)) : Prop :=
  ∃ T : Finset Move, 6 ≤ T.card ∧ ∀ r ∈ T, r.1 ≤ j ∧ Good x r

private lemma sevenSound {x : List (Fin 4)} {w t n j p : ℕ}
    (hn : x.length ≤ n) (ht : t ≤ x.length) (tr : Reads w t x)
    (sf : SquareFree x) (ok : valid j t (rows w t n p 7) = true) : Goal j x := by
  classical
  let rs := rows w t n p 7
  let S := (rs.map choice).toFinset
  obtain ⟨nod,lim,pair⟩ := validFacts ok
  have size : S.card = 7 := by
    unfold S rs
    rw [List.toFinset_card_of_nodup nod,List.length_map,rowsLength]
  have get (a : Move) (ha : a ∈ S) : ∃ r ∈ rs, choice r = a :=
    List.mem_map.mp (List.mem_toFinset.mp ha)
  have few : (S.filter fun a => ¬Good x a).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,ba⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,bb⟩ := Finset.mem_filter.mp hb
    obtain ⟨r,hr,rfl⟩ := get a ha
    obtain ⟨s,hs,rfl⟩ := get b hb
    by_contra ne
    have pa := badTile hn ht tr sf r (rowsRow hr) (lim r hr).2 ba
    have pb := badTile hn ht tr sf s (rowsRow hs) (lim s hs).2 bb
    rcases pair r hr s hs (fun e => ne (congrArg choice e)) with e | e
    · exact sepFalse e pa pb
    · exact sepFalse e pb pa
  refine ⟨S.filter (Good x), ?_, ?_⟩
  · have h := Finset.card_filter_add_card_filter_not (s := S) (p := Good x)
    omega
  · intro a ha
    obtain ⟨ha,ga⟩ := Finset.mem_filter.mp ha
    obtain ⟨r,hr,rfl⟩ := get a ha
    exact ⟨(lim r hr).1,ga⟩

private lemma walkSound {x : List (Fin 4)} {j n low : ℕ} (hn : x.length ≤ n)
    (hl : low ≤ x.length) (sf : SquareFree x) (D : Tree) (t w : ℕ)
    (ht : t ≤ x.length) (tr : Reads w t x)
    (ok : walk j n low t w D = true) : Goal j x := by
  induction D generalizing t w with
  | seven p =>
    exact sevenSound hn ht tr sf (p := p) ok
  | reject k =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨pos,len⟩,same⟩ := ok
    exfalso
    apply (sf_iff x).mp sf (t-2*k) k pos (by omega)
    intro i lo hi
    have d := (seg_eq.mp same) (i-(t-2*k)) (by omega)
    rw [show t-2*k+(i-(t-2*k))=i by omega, show t-k+(i-(t-2*k))=i+k by omega] at d
    apply readEq
    rw [tr i (by omega), tr (i+k) (by omega),d]
  | fork a b c d ia ib ic id =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨small,aa⟩,bb⟩,cc⟩,dd⟩ := ok
    have lt : t < x.length := by omega
    obtain ⟨v,hv⟩ : ∃ v, x[t]? = some v :=
      ⟨x[t], List.getElem?_eq_getElem lt⟩
    fin_cases v
    · exact ia (t+1) (ins w 0 t) (by omega) (appendReads tr hv) aa
    · exact ib (t+1) (ins w 1 t) (by omega) (appendReads tr hv) bb
    · exact ic (t+1) (ins w 2 t) (by omega) (appendReads tr hv) cc
    · exact id (t+1) (ins w 3 t) (by omega) (appendReads tr hv) dd

private lemma relabel (a b c : Fin 4) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ e : Fin 4 ≃ Fin 4, e a = 0 ∧ e b = 1 ∧ e c = 2 := by
  let f := Equiv.swap a 0
  let g := f.trans (Equiv.swap (f b) 1)
  have fa : f a = 0 := Equiv.swap_apply_left _ _
  have na : (0 : Fin 4) ≠ f b := fun h => ab (f.injective (fa.trans h))
  have ga : g a = 0 := by
    change Equiv.swap (f b) 1 (f a) = 0
    rw [fa,Equiv.swap_apply_of_ne_of_ne na (by decide)]
  have gb : g b = 1 := Equiv.swap_apply_left _ _
  have nc : (0 : Fin 4) ≠ g c := fun h => ac (g.injective (ga.trans h))
  have nd : (1 : Fin 4) ≠ g c := fun h => bc (g.injective (gb.trans h))
  refine ⟨g.trans (Equiv.swap (g c) 2), ?_, ?_, Equiv.swap_apply_left _ _⟩
  · change Equiv.swap (g c) 2 (g a) = 0
    rw [ga,Equiv.swap_apply_of_ne_of_ne nc (by decide)]
  · change Equiv.swap (g c) 2 (g b) = 1
    rw [gb,Equiv.swap_apply_of_ne_of_ne nd (by decide)]

private lemma normalized (x : List (Fin 4)) (len : 5 ≤ x.length) (sf : SquareFree x)
    (h2 : x[0]? = x[2]?) (h4 : x[0]? = x[4]?) :
    ∃ e : Fin 4 ≃ Fin 4, Reads 132 5 (x.map e) := by
  let a := x[0]'(by omega)
  let b := x[1]'(by omega)
  let c := x[3]'(by omega)
  have x0 : x[0]? = some a := List.getElem?_eq_getElem (by omega)
  have x1 : x[1]? = some b := List.getElem?_eq_getElem (by omega)
  have x2 := h2.symm.trans x0
  have x3 : x[3]? = some c := List.getElem?_eq_getElem (by omega)
  have x4 := h4.symm.trans x0
  have ab : a ≠ b := by
    intro e
    apply (sf_iff x).mp sf 0 1 (by decide) (by omega)
    intro i lo hi
    have t : i=0 := by omega
    subst i
    exact x0.trans ((congrArg some e).trans x1.symm)
  have ac : a ≠ c := by
    intro e
    apply (sf_iff x).mp sf 2 1 (by decide) (by omega)
    intro i lo hi
    have t : i=2 := by omega
    subst i
    exact x2.trans ((congrArg some e).trans x3.symm)
  have bc : b ≠ c := by
    intro e
    apply (sf_iff x).mp sf 0 2 (by decide) (by omega)
    intro i lo hi
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
    · exact h2
    · exact x1.trans ((congrArg some e).trans x3.symm)
  obtain ⟨e,ea,eb,ec⟩ := relabel a b c ab ac bc
  refine ⟨e,?_⟩
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.getElem?_map,x0,x1,x2,x3,x4,Option.map_some,ea,eb,ec] <;> rfl

private lemma sfMap (e : Fin 4 ≃ Fin 4) (x : List (Fin 4)) :
    SquareFree (x.map e) ↔ SquareFree x := by
  have m (a b : Option (Fin 4)) : a.map e = b.map e ↔ a=b := by
    cases a <;> cases b <;> simp
  rw [sf_iff,sf_iff]
  simp only [List.length_map,List.getElem?_map,m]

private lemma unmap {x : List (Fin 4)} {g j : ℕ} (le : g ≤ j)
    (e : Fin 4 ≃ Fin 4) (h : Goal g (x.map e)) : Goal j x := by
  obtain ⟨S,sz,ok⟩ := h
  let f : Move → Move := fun r => (r.1, e.symm r.2)
  have inj : Function.Injective f := by
    intro a b h
    have l := congrArg Prod.fst h
    have r := congrArg Prod.snd h
    exact Prod.ext l (e.symm.injective r)
  refine ⟨S.image f, by rw [Finset.card_image_of_injective _ inj]; exact sz, ?_⟩
  intro r hr
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨bound,good⟩ := ok a ha
  refine ⟨bound.trans le, (sfMap e _).mp ?_⟩
  unfold Good at good
  simpa [f,List.map_take,List.map_drop] using good

theorem fromTrees {D E : Tree}
    (small : walk 6 20 17 5 132 D = true) (large : walk 8 32 23 5 132 E = true)
    (j : ℕ) (x : List (Fin 4)) (lo : 6 ≤ j) (hi : j < 12) (len : x.length = 3*j-1)
    (sf : SquareFree x) (h2 : x[0]? = x[2]?) (h4 : x[0]? = x[4]?) :
    ∃ T : Finset (ℕ × Fin 4), 6 ≤ T.card ∧
      ∀ r ∈ T, r.1 ≤ j ∧ SquareFree (x.take r.1 ++ r.2 :: x.drop r.1) := by
  change Goal j x
  obtain ⟨e,tr⟩ := normalized x (by omega) sf h2 h4
  have eq : (x.map e).length = x.length := List.length_map _
  have se := (sfMap e x).mpr sf
  by_cases h : j ≤ 7
  · exact unmap lo e (walkSound (n := 20) (low := 17) (by omega) (by omega) se D 5 132
      (by omega) tr small)
  · exact unmap (g := 8) (by omega) e (walkSound (n := 32) (low := 23) (by omega)
      (by omega) se E 5 132 (by omega) tr large)

end SqPrefix

namespace SqPrefix
open SqPrefix.Tree

private def z6_010201030 : Tree := (fork (reject 1) (fork (seven 1811657027971) (reject 1) (seven 1601203630467) (seven 1601203630467)) (seven 1601203630467) (reject 2))
private theorem z6_010201030_ok : walk 6 20 17 9 50308 z6_010201030 = true := by
  rfl

private def z6_010201031 : Tree := (fork (seven 1883665904003) (reject 1) (seven 1876081537411) (seven 1807362060675))
private theorem z6_010201031_ok : walk 6 20 17 9 115844 z6_010201031 = true := by
  rfl

private def z6_01020103 : Tree := (fork z6_010201030 z6_010201031 (seven 1880443613571) (reject 1))
private theorem z6_01020103_ok : walk 6 20 17 8 50308 z6_01020103 = true := by
  unfold z6_01020103
  exact walkFork rfl z6_010201030_ok z6_010201031_ok rfl rfl

private def z6_0102010 : Tree := (fork (reject 1) (reject 2) (reject 4) z6_01020103)
private theorem z6_0102010_ok : walk 6 20 17 7 1156 z6_0102010 = true := by
  unfold z6_0102010
  exact walkFork rfl rfl rfl rfl z6_01020103_ok

private def z6_01020123 : Tree := (fork (seven 1184523641026) (seven 1184523641026) (seven 1324110078146) (reject 1))
private theorem z6_01020123_ok : walk 6 20 17 8 58500 z6_01020123 = true := by
  rfl

private def z6_0102012 : Tree := (fork (seven 1184523641026) (seven 1601203630274) (reject 1) z6_01020123)
private theorem z6_0102012_ok : walk 6 20 17 7 9348 z6_0102012 = true := by
  unfold z6_0102012
  exact walkFork rfl rfl rfl rfl z6_01020123_ok

private def z6_01020130 : Tree := (fork (reject 1) (seven 1596840501442) (seven 1324177187010) (seven 1184523641026))
private theorem z6_01020130_ok : walk 6 20 17 8 13444 z6_01020130 = true := by
  rfl

private def z6_01020131 : Tree := (fork (fork (reject 1) (seven 1321962594498) (seven 1324178235586) (seven 1184523641026)) (reject 1) (seven 1184523641026) (reject 2))
private theorem z6_01020131_ok : walk 6 20 17 8 29828 z6_01020131 = true := by
  rfl

private def z6_01020132 : Tree := (fork (seven 1324110078146) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z6_01020132_ok : walk 6 20 17 8 46212 z6_01020132 = true := by
  rfl

private def z6_0102013 : Tree := (fork z6_01020130 z6_01020131 z6_01020132 (reject 1))
private theorem z6_0102013_ok : walk 6 20 17 7 13444 z6_0102013 = true := by
  unfold z6_0102013
  exact walkFork rfl z6_01020130_ok z6_01020131_ok z6_01020132_ok rfl

private def z6_010201 : Tree := (fork z6_0102010 (reject 1) z6_0102012 z6_0102013)
private theorem z6_010201_ok : walk 6 20 17 6 1156 z6_010201 = true := by
  unfold z6_010201
  exact walkFork rfl z6_0102010_ok rfl z6_0102012_ok z6_0102013_ok

private def z6_010203010 : Tree := (fork (reject 1) (reject 2) (fork (seven 1461617193346) (seven 1459401547970) (reject 1) (seven 1184523641026)) (seven 1459401547970))
private theorem z6_010203010_ok : walk 6 20 17 9 19588 z6_010203010 = true := by
  rfl

private def z6_01020301 : Tree := (fork z6_010203010 (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z6_01020301_ok : walk 6 20 17 8 19588 z6_01020301 = true := by
  unfold z6_01020301
  exact walkFork rfl z6_010203010_ok rfl rfl rfl

private def z6_010203020 : Tree := (fork (reject 1) (fork (seven 1461616140482) (reject 1) (seven 1461616140482) (seven 1736494047426)) (reject 2) (reject 4))
private theorem z6_010203020_ok : walk 6 20 17 9 35972 z6_010203020 = true := by
  rfl

private def z6_010203021 : Tree := (fork (seven 1459401547970) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z6_010203021_ok : walk 6 20 17 9 101508 z6_010203021 = true := by
  rfl

private def z6_01020302 : Tree := (fork z6_010203020 z6_010203021 (reject 1) (seven 1184523641026))
private theorem z6_01020302_ok : walk 6 20 17 8 35972 z6_01020302 = true := by
  unfold z6_01020302
  exact walkFork rfl z6_010203020_ok z6_010203021_ok rfl rfl

private def z6_0102030 : Tree := (fork (reject 1) z6_01020301 z6_01020302 (reject 2))
private theorem z6_0102030_ok : walk 6 20 17 7 3204 z6_0102030 = true := by
  unfold z6_0102030
  exact walkFork rfl rfl z6_01020301_ok z6_01020302_ok rfl

private def z6_010203102 : Tree := (fork (seven 1324178235586) (seven 1463764672706) (reject 1) (seven 1461617189058))
private theorem z6_010203102_ok : walk 6 20 17 9 138372 z6_010203102 = true := by
  rfl

private def z6_010203103 : Tree := (fork (seven 1459401547970) (reject 3) (seven 1463696515266) (reject 1))
private theorem z6_010203103_ok : walk 6 20 17 9 203908 z6_010203103 = true := by
  rfl

private def z6_01020310 : Tree := (fork (reject 1) (seven 1321962594498) z6_010203102 z6_010203103)
private theorem z6_01020310_ok : walk 6 20 17 8 7300 z6_01020310 = true := by
  unfold z6_01020310
  exact walkFork rfl rfl rfl z6_010203102_ok z6_010203103_ok

private def z6_01020312 : Tree := (fork (seven 1184523641026) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z6_01020312_ok : walk 6 20 17 8 40068 z6_01020312 = true := by
  rfl

private def z6_01020313 : Tree := (fork (seven 1805213524162) (reject 2) (seven 1324110078146) (reject 1))
private theorem z6_01020313_ok : walk 6 20 17 8 56452 z6_01020313 = true := by
  rfl

private def z6_0102031 : Tree := (fork z6_01020310 (reject 1) z6_01020312 z6_01020313)
private theorem z6_0102031_ok : walk 6 20 17 7 7300 z6_0102031 = true := by
  unfold z6_0102031
  exact walkFork rfl z6_01020310_ok rfl z6_01020312_ok z6_01020313_ok

private def z6_010203210 : Tree := (fork (reject 1) (seven 1324110078146) (seven 1463798231234) (seven 1463696515266))
private theorem z6_010203210_ok : walk 6 20 17 9 27780 z6_010203210 = true := by
  rfl

private def z6_010203213 : Tree := (fork (seven 1461549031618) (seven 1324110078146) (seven 1324110078146) (reject 1))
private theorem z6_010203213_ok : walk 6 20 17 9 224388 z6_010203213 = true := by
  rfl

private def z6_01020321 : Tree := (fork z6_010203210 (reject 1) (seven 1324110078146) z6_010203213)
private theorem z6_01020321_ok : walk 6 20 17 8 27780 z6_01020321 = true := by
  unfold z6_01020321
  exact walkFork rfl z6_010203210_ok rfl rfl z6_010203213_ok

private def z6_0102032 : Tree := (fork (seven 1324110078146) z6_01020321 (reject 1) (seven 1461549031618))
private theorem z6_0102032_ok : walk 6 20 17 7 11396 z6_0102032 = true := by
  unfold z6_0102032
  exact walkFork rfl rfl z6_01020321_ok rfl rfl

private def z6_010203 : Tree := (fork z6_0102030 z6_0102031 z6_0102032 (reject 1))
private theorem z6_010203_ok : walk 6 20 17 6 3204 z6_010203 = true := by
  unfold z6_010203
  exact walkFork rfl z6_0102030_ok z6_0102031_ok z6_0102032_ok rfl

private def z6_01020 : Tree := (fork (reject 1) z6_010201 (reject 2) z6_010203)
private theorem z6_01020_ok : walk 6 20 17 5 132 z6_01020 = true := by
  unfold z6_01020
  exact walkFork rfl rfl z6_010201_ok rfl z6_010203_ok

private def z8_01020103010201 : Tree := (fork (fork (reject 1) (reject 2) (reject 4) (reject 8)) (reject 1) (seven 2361412841859) (seven 1811657027971))
private theorem z8_01020103010201_ok : walk 8 32 23 14 75809924 z8_01020103010201 = true := by
  rfl

private def z8_01020103010203 : Tree := (fork (seven 2361412841859) (seven 2364634067331) (seven 1811657027971) (reject 1))
private theorem z8_01020103010203_ok : walk 8 32 23 14 210027652 z8_01020103010203 = true := by
  rfl

private def z8_0102010301020 : Tree := (fork (reject 1) z8_01020103010201 (reject 2) z8_01020103010203)
private theorem z8_0102010301020_ok : walk 8 32 23 13 8701060 z8_0102010301020 = true := by
  unfold z8_0102010301020
  exact walkFork rfl rfl z8_01020103010201_ok rfl z8_01020103010203_ok

private def z8_0102010301023 : Tree := (fork (seven 1811657027971) (seven 2364634067331) (seven 1811657027971) (reject 1))
private theorem z8_0102010301023_ok : walk 8 32 23 13 59032708 z8_0102010301023 = true := by
  rfl

private def z8_010201030102 : Tree := (fork z8_0102010301020 (seven 2361412841859) (reject 1) z8_0102010301023)
private theorem z8_010201030102_ok : walk 8 32 23 12 8701060 z8_010201030102 = true := by
  unfold z8_010201030102
  exact walkFork rfl z8_0102010301020_ok rfl rfl z8_0102010301023_ok

private def z8_01020103010 : Tree := (fork (reject 1) (reject 2) z8_010201030102 (reject 4))
private theorem z8_01020103010_ok : walk 8 32 23 11 312452 z8_01020103010 = true := by
  unfold z8_01020103010
  exact walkFork rfl rfl rfl z8_010201030102_ok rfl

private def z8_0102010301203 : Tree := (fork (seven 1601203630467) (seven 2357117874563) (seven 1601203630467) (reject 1))
private theorem z8_0102010301203_ok : walk 8 32 23 13 52741252 z8_0102010301203 = true := by
  rfl

private def z8_010201030120 : Tree := (fork (reject 1) (seven 1601203630467) (seven 1601203630467) z8_0102010301203)
private theorem z8_010201030120_ok : walk 8 32 23 12 2409604 z8_010201030120 = true := by
  unfold z8_010201030120
  exact walkFork rfl rfl rfl rfl z8_0102010301203_ok

private def z8_010201030121 : Tree := (fork (seven 1811657027971) (reject 1) (reject 2) (seven 1601203630467))
private theorem z8_010201030121_ok : walk 8 32 23 12 6603908 z8_010201030121 = true := by
  rfl

private def z8_010201030123 : Tree := (fork (seven 1811657027971) (seven 1807362060675) (seven 1601203630467) (reject 1))
private theorem z8_010201030123_ok : walk 8 32 23 12 14992516 z8_010201030123 = true := by
  rfl

private def z8_01020103012 : Tree := (fork z8_010201030120 z8_010201030121 (reject 1) z8_010201030123)
private theorem z8_01020103012_ok : walk 8 32 23 11 2409604 z8_01020103012 = true := by
  unfold z8_01020103012
  exact walkFork rfl z8_010201030120_ok z8_010201030121_ok rfl z8_010201030123_ok

private def z8_010201030130 : Tree := (fork (reject 1) (reject 3) (seven 2292761522563) (seven 1601203630467))
private theorem z8_010201030130_ok : walk 8 32 23 12 3458180 z8_010201030130 = true := by
  rfl

private def z8_010201030131 : Tree := (fork (fork (reject 1) (seven 1601203630467) (seven 2292761538947) (seven 1807362060675)) (reject 1) (seven 1601203630467) (reject 2))
private theorem z8_010201030131_ok : walk 8 32 23 12 7652484 z8_010201030131 = true := by
  rfl

private def z8_0102010301320 : Tree := (fork (reject 1) (seven 1811724136835) (seven 1601203630467) (seven 1601203630467))
private theorem z8_0102010301320_ok : walk 8 32 23 13 11846788 z8_0102010301320 = true := by
  rfl

private def z8_010201030132 : Tree := (fork z8_0102010301320 (seven 1601203630467) (reject 1) (seven 1601203630467))
private theorem z8_010201030132_ok : walk 8 32 23 12 11846788 z8_010201030132 = true := by
  unfold z8_010201030132
  exact walkFork rfl z8_0102010301320_ok rfl rfl rfl

private def z8_01020103013 : Tree := (fork z8_010201030130 z8_010201030131 z8_010201030132 (reject 1))
private theorem z8_01020103013_ok : walk 8 32 23 11 3458180 z8_01020103013 = true := by
  unfold z8_01020103013
  exact walkFork rfl z8_010201030130_ok z8_010201030131_ok z8_010201030132_ok rfl

private def z8_0102010301 : Tree := (fork z8_01020103010 (reject 1) z8_01020103012 z8_01020103013)
private theorem z8_0102010301_ok : walk 8 32 23 10 312452 z8_0102010301 = true := by
  unfold z8_0102010301
  exact walkFork rfl z8_01020103010_ok rfl z8_01020103012_ok z8_01020103013_ok

private def z8_0102010302013 : Tree := (fork (seven 1811657027971) (seven 1807362060675) (seven 1601203630467) (reject 1))
private theorem z8_0102010302013_ok : walk 8 32 23 13 55100548 z8_0102010302013 = true := by
  rfl

private def z8_010201030201 : Tree := (fork (seven 1811725185411) (reject 1) (seven 1601203630467) z8_0102010302013)
private theorem z8_010201030201_ok : walk 8 32 23 12 4768900 z8_010201030201 = true := by
  unfold z8_010201030201
  exact walkFork rfl rfl rfl rfl z8_0102010302013_ok

private def z8_010201030203010 : Tree := (fork (reject 1) (reject 2) (seven 1601203630467) (fork (seven 2292693365123) (seven 1601203630467) (seven 1601203630467) (reject 1)))
private theorem z8_010201030203010_ok : walk 8 32 23 15 80266372 z8_010201030203010 = true := by
  rfl

private def z8_01020103020301 : Tree := (fork z8_010201030203010 (reject 1) (seven 1601203630467) (seven 1601203630467))
private theorem z8_01020103020301_ok : walk 8 32 23 14 80266372 z8_01020103020301 = true := by
  unfold z8_01020103020301
  exact walkFork rfl z8_010201030203010_ok rfl rfl rfl

private def z8_0102010302030 : Tree := (fork (reject 1) z8_01020103020301 (reject 4) (reject 2))
private theorem z8_0102010302030_ok : walk 8 32 23 13 13157508 z8_0102010302030 = true := by
  unfold z8_0102010302030
  exact walkFork rfl rfl z8_01020103020301_ok rfl rfl

private def z8_010201030203 : Tree := (fork z8_0102010302030 (seven 1807362060675) (seven 2292760473987) (reject 1))
private theorem z8_010201030203_ok : walk 8 32 23 12 13157508 z8_010201030203 = true := by
  unfold z8_010201030203
  exact walkFork rfl z8_0102010302030_ok rfl rfl rfl

private def z8_01020103020 : Tree := (fork (reject 1) z8_010201030201 (reject 2) z8_010201030203)
private theorem z8_01020103020_ok : walk 8 32 23 11 574596 z8_01020103020 = true := by
  unfold z8_01020103020
  exact walkFork rfl rfl z8_010201030201_ok rfl z8_010201030203_ok

private def z8_010201030210 : Tree := (fork (reject 1) (seven 1601203630467) (seven 1811725201859) (seven 1601203630467))
private theorem z8_010201030210_ok : walk 8 32 23 12 1623172 z8_010201030210 = true := by
  rfl

private def z8_010201030213 : Tree := (fork (seven 1601203630467) (seven 1807362060675) (seven 1601203630467) (reject 1))
private theorem z8_010201030213_ok : walk 8 32 23 12 14206084 z8_010201030213 = true := by
  rfl

private def z8_01020103021 : Tree := (fork z8_010201030210 (reject 1) (seven 1601203630467) z8_010201030213)
private theorem z8_01020103021_ok : walk 8 32 23 11 1623172 z8_01020103021 = true := by
  unfold z8_01020103021
  exact walkFork rfl z8_010201030210_ok rfl rfl z8_010201030213_ok

private def z8_010201030230 : Tree := (fork (reject 1) (fork (seven 1811657027971) (reject 1) (seven 1601203630467) (seven 1601203630467)) (reject 3) (seven 1807362060675))
private theorem z8_010201030230_ok : walk 8 32 23 12 3720324 z8_010201030230 = true := by
  rfl

private def z8_010201030231 : Tree := (fork (seven 1807362060675) (reject 1) (seven 1601203630467) (seven 1601203630467))
private theorem z8_010201030231_ok : walk 8 32 23 12 7914628 z8_010201030231 = true := by
  rfl

private def z8_010201030232 : Tree := (fork (fork (reject 1) (seven 1811724136835) (seven 1601203630467) (seven 1601203630467)) (seven 1601203630467) (reject 1) (reject 2))
private theorem z8_010201030232_ok : walk 8 32 23 12 12108932 z8_010201030232 = true := by
  rfl

private def z8_01020103023 : Tree := (fork z8_010201030230 z8_010201030231 z8_010201030232 (reject 1))
private theorem z8_01020103023_ok : walk 8 32 23 11 3720324 z8_01020103023 = true := by
  unfold z8_01020103023
  exact walkFork rfl z8_010201030230_ok z8_010201030231_ok z8_010201030232_ok rfl

private def z8_0102010302 : Tree := (fork z8_01020103020 z8_01020103021 (reject 1) z8_01020103023)
private theorem z8_0102010302_ok : walk 8 32 23 10 574596 z8_0102010302 = true := by
  unfold z8_0102010302
  exact walkFork rfl z8_01020103020_ok z8_01020103021_ok rfl z8_01020103023_ok

private def z8_010201030 : Tree := (fork (reject 1) z8_0102010301 z8_0102010302 (reject 2))
private theorem z8_010201030_ok : walk 8 32 23 9 50308 z8_010201030 = true := by
  unfold z8_010201030
  exact walkFork rfl rfl z8_0102010301_ok z8_0102010302_ok rfl

private def z8_01020103101302 : Tree := (fork (seven 2364702224771) (seven 1807362060675) (reject 1) (seven 1807362060675))
private theorem z8_01020103101302_ok : walk 8 32 23 14 147965060 z8_01020103101302 = true := by
  rfl

private def z8_0102010310130 : Tree := (fork (reject 1) (seven 1883597730179) z8_01020103101302 (seven 1807362060675))
private theorem z8_0102010310130_ok : walk 8 32 23 13 13747332 z8_0102010310130 = true := by
  unfold z8_0102010310130
  exact walkFork rfl rfl rfl z8_01020103101302_ok rfl

private def z8_010201031013 : Tree := (fork z8_0102010310130 (seven 1807362060675) (seven 1807362060675) (reject 1))
private theorem z8_010201031013_ok : walk 8 32 23 12 13747332 z8_010201031013 = true := by
  unfold z8_010201031013
  exact walkFork rfl z8_0102010310130_ok rfl rfl rfl

private def z8_01020103101 : Tree := (fork (reject 2) (reject 1) (seven 1876081537411) z8_010201031013)
private theorem z8_01020103101_ok : walk 8 32 23 11 1164420 z8_01020103101 = true := by
  unfold z8_01020103101
  exact walkFork rfl rfl rfl rfl z8_010201031013_ok

private def z8_01020103102013 : Tree := (fork (seven 2364702241155) (seven 1883665904003) (seven 1883665904003) (reject 1))
private theorem z8_01020103102013_ok : walk 8 32 23 14 220316804 z8_01020103102013 = true := by
  rfl

private def z8_0102010310201 : Tree := (fork (seven 1883665904003) (reject 1) (seven 2228337029507) z8_01020103102013)
private theorem z8_0102010310201_ok : walk 8 32 23 13 18990212 z8_0102010310201 = true := by
  unfold z8_0102010310201
  exact walkFork rfl rfl rfl rfl z8_01020103102013_ok

private def z8_0102010310203 : Tree := (fork (fork (reject 1) (seven 1883597730179) (seven 1807362060675) (reject 2)) (seven 1876081537411) (seven 1807362060675) (reject 1))
private theorem z8_0102010310203_ok : walk 8 32 23 13 52544644 z8_0102010310203 = true := by
  rfl

private def z8_010201031020 : Tree := (fork (reject 1) z8_0102010310201 (reject 2) z8_0102010310203)
private theorem z8_010201031020_ok : walk 8 32 23 12 2212996 z8_010201031020 = true := by
  unfold z8_010201031020
  exact walkFork rfl rfl z8_0102010310201_ok rfl z8_0102010310203_ok

private def z8_010201031021 : Tree := (fork (seven 1883665904067) (reject 1) (seven 1876081537411) (seven 1807362060675))
private theorem z8_010201031021_ok : walk 8 32 23 12 6407300 z8_010201031021 = true := by
  rfl

private def z8_010201031023 : Tree := (fork (seven 2364634067331) (seven 1883597730179) (seven 2228335964547) (reject 1))
private theorem z8_010201031023_ok : walk 8 32 23 12 14795908 z8_010201031023 = true := by
  rfl

private def z8_01020103102 : Tree := (fork z8_010201031020 z8_010201031021 (reject 1) z8_010201031023)
private theorem z8_01020103102_ok : walk 8 32 23 11 2212996 z8_01020103102 = true := by
  unfold z8_01020103102
  exact walkFork rfl z8_010201031020_ok z8_010201031021_ok rfl z8_010201031023_ok

private def z8_0102010310 : Tree := (fork (reject 1) z8_01020103101 z8_01020103102 (reject 3))
private theorem z8_0102010310_ok : walk 8 32 23 10 115844 z8_0102010310 = true := by
  unfold z8_0102010310
  exact walkFork rfl rfl z8_01020103101_ok z8_01020103102_ok rfl

private def z8_010201031201 : Tree := (fork (seven 1807362060675) (reject 1) (seven 1876081537411) (seven 1807362060675))
private theorem z8_010201031201_ok : walk 8 32 23 12 4834436 z8_010201031201 = true := by
  rfl

private def z8_010201031203 : Tree := (fork (fork (reject 1) (seven 2365707809155) (seven 1876081537411) (reject 2)) (seven 1876081537411) (seven 1876081537411) (reject 1))
private theorem z8_010201031203_ok : walk 8 32 23 12 13223044 z8_010201031203 = true := by
  rfl

private def z8_01020103120 : Tree := (fork (reject 1) z8_010201031201 (seven 1876081537411) z8_010201031203)
private theorem z8_01020103120_ok : walk 8 32 23 11 640132 z8_01020103120 = true := by
  unfold z8_01020103120
  exact walkFork rfl rfl z8_010201031201_ok rfl z8_010201031203_ok

private def z8_01020103121020 : Tree := (fork (reject 1) (fork (seven 1883665904067) (reject 1) (seven 1807362060675) (seven 1807362060675)) (reject 2) (seven 1876081537411))
private theorem z8_01020103121020_ok : walk 8 32 23 14 35243140 z8_01020103121020 = true := by
  rfl

private def z8_0102010312102 : Tree := (fork z8_01020103121020 (seven 1807362060675) (reject 1) (seven 1876081537411))
private theorem z8_0102010312102_ok : walk 8 32 23 13 35243140 z8_0102010312102 = true := by
  unfold z8_0102010312102
  exact walkFork rfl z8_01020103121020_ok rfl rfl rfl

private def z8_0102010312103 : Tree := (fork (seven 1807362060675) (seven 1807362060675) (seven 1876081537411) (reject 1))
private theorem z8_0102010312103_ok : walk 8 32 23 13 52020356 z8_0102010312103 = true := by
  rfl

private def z8_010201031210 : Tree := (fork (reject 1) (seven 1807362060675) z8_0102010312102 z8_0102010312103)
private theorem z8_010201031210_ok : walk 8 32 23 12 1688708 z8_010201031210 = true := by
  unfold z8_010201031210
  exact walkFork rfl rfl rfl z8_0102010312102_ok z8_0102010312103_ok

private def z8_0102010312130 : Tree := (fork (reject 1) (seven 1883597730179) (seven 1876081537411) (seven 1807362060675))
private theorem z8_0102010312130_ok : walk 8 32 23 13 14271620 z8_0102010312130 = true := by
  rfl

private def z8_010201031213 : Tree := (fork z8_0102010312130 (seven 1807362060675) (seven 1807362060675) (reject 1))
private theorem z8_010201031213_ok : walk 8 32 23 12 14271620 z8_010201031213 = true := by
  unfold z8_010201031213
  exact walkFork rfl z8_0102010312130_ok rfl rfl rfl

private def z8_01020103121 : Tree := (fork z8_010201031210 (reject 1) (reject 2) z8_010201031213)
private theorem z8_01020103121_ok : walk 8 32 23 11 1688708 z8_01020103121 = true := by
  unfold z8_01020103121
  exact walkFork rfl z8_010201031210_ok rfl rfl z8_010201031213_ok

private def z8_0102010312301 : Tree := (fork (seven 1883597730179) (reject 1) (seven 1876081537411) (seven 1807362060675))
private theorem z8_0102010312301_ok : walk 8 32 23 13 20563076 z8_0102010312301 = true := by
  rfl

private def z8_010201031230 : Tree := (fork (reject 1) z8_0102010312301 (seven 1876081537411) (seven 1807362060675))
private theorem z8_010201031230_ok : walk 8 32 23 12 3785860 z8_010201031230 = true := by
  unfold z8_010201031230
  exact walkFork rfl rfl z8_0102010312301_ok rfl rfl

private def z8_010201031231 : Tree := (fork (seven 1876081537411) (reject 1) (reject 3) (seven 1807362060675))
private theorem z8_010201031231_ok : walk 8 32 23 12 7980164 z8_010201031231 = true := by
  rfl

private def z8_010201031232 : Tree := (fork (fork (reject 1) (seven 1883664839043) (seven 1807362060675) (seven 1876081537411)) (seven 1807362060675) (reject 1) (reject 2))
private theorem z8_010201031232_ok : walk 8 32 23 12 12174468 z8_010201031232 = true := by
  rfl

private def z8_01020103123 : Tree := (fork z8_010201031230 z8_010201031231 z8_010201031232 (reject 1))
private theorem z8_01020103123_ok : walk 8 32 23 11 3785860 z8_01020103123 = true := by
  unfold z8_01020103123
  exact walkFork rfl z8_010201031230_ok z8_010201031231_ok z8_010201031232_ok rfl

private def z8_0102010312 : Tree := (fork z8_01020103120 z8_01020103121 (reject 1) z8_01020103123)
private theorem z8_0102010312_ok : walk 8 32 23 10 640132 z8_0102010312 = true := by
  unfold z8_0102010312
  exact walkFork rfl z8_01020103120_ok z8_01020103121_ok rfl z8_01020103123_ok

private def z8_010201031301 : Tree := (fork (fork (reject 1) (reject 2) (seven 2365893423558) (seven 1883597730179)) (reject 1) (seven 1876081537411) (seven 1807362060675))
private theorem z8_010201031301_ok : walk 8 32 23 12 5096580 z8_010201031301 = true := by
  rfl

private def z8_0102010313020 : Tree := (fork (reject 1) (fork (seven 1883665887619) (reject 1) (seven 1807362060675) (seven 1807362060675)) (reject 2) (seven 2228337013123))
private theorem z8_0102010313020_ok : walk 8 32 23 13 9290884 z8_0102010313020 = true := by
  rfl

private def z8_010201031302 : Tree := (fork z8_0102010313020 (seven 1883665887619) (reject 1) (seven 1807362060675))
private theorem z8_010201031302_ok : walk 8 32 23 12 9290884 z8_010201031302 = true := by
  unfold z8_010201031302
  exact walkFork rfl z8_0102010313020_ok rfl rfl rfl

private def z8_010201031303 : Tree := (fork (reject 2) (seven 1807362060675) (seven 1807362060675) (reject 1))
private theorem z8_010201031303_ok : walk 8 32 23 12 13485188 z8_010201031303 = true := by
  rfl

private def z8_01020103130 : Tree := (fork (reject 1) z8_010201031301 z8_010201031302 z8_010201031303)
private theorem z8_01020103130_ok : walk 8 32 23 11 902276 z8_01020103130 = true := by
  unfold z8_01020103130
  exact walkFork rfl rfl z8_010201031301_ok z8_010201031302_ok z8_010201031303_ok

private def z8_0102010313201 : Tree := (fork (seven 1883664839043) (reject 1) (seven 1876081537411) (seven 1807362060675))
private theorem z8_0102010313201_ok : walk 8 32 23 13 19776644 z8_0102010313201 = true := by
  rfl

private def z8_0102010313203 : Tree := (fork (seven 1807362060675) (seven 1876081537411) (seven 1807362060675) (reject 1))
private theorem z8_0102010313203_ok : walk 8 32 23 13 53331076 z8_0102010313203 = true := by
  rfl

private def z8_010201031320 : Tree := (fork (reject 1) z8_0102010313201 (seven 1876081537411) z8_0102010313203)
private theorem z8_010201031320_ok : walk 8 32 23 12 2999428 z8_010201031320 = true := by
  unfold z8_010201031320
  exact walkFork rfl rfl z8_0102010313201_ok rfl z8_0102010313203_ok

private def z8_010201031321 : Tree := (fork (seven 1807362060675) (reject 1) (seven 1876081537411) (seven 1807362060675))
private theorem z8_010201031321_ok : walk 8 32 23 12 7193732 z8_010201031321 = true := by
  rfl

private def z8_010201031323 : Tree := (fork (fork (reject 1) (seven 1883597730179) (seven 1807362060675) (seven 1807362060675)) (seven 1807362060675) (reject 2) (reject 1))
private theorem z8_010201031323_ok : walk 8 32 23 12 15582340 z8_010201031323 = true := by
  rfl

private def z8_01020103132 : Tree := (fork z8_010201031320 z8_010201031321 (reject 1) z8_010201031323)
private theorem z8_01020103132_ok : walk 8 32 23 11 2999428 z8_01020103132 = true := by
  unfold z8_01020103132
  exact walkFork rfl z8_010201031320_ok z8_010201031321_ok rfl z8_010201031323_ok

private def z8_0102010313 : Tree := (fork z8_01020103130 (reject 2) z8_01020103132 (reject 1))
private theorem z8_0102010313_ok : walk 8 32 23 10 902276 z8_0102010313 = true := by
  unfold z8_0102010313
  exact walkFork rfl z8_01020103130_ok rfl z8_01020103132_ok rfl

private def z8_010201031 : Tree := (fork z8_0102010310 (reject 1) z8_0102010312 z8_0102010313)
private theorem z8_010201031_ok : walk 8 32 23 9 115844 z8_010201031 = true := by
  unfold z8_010201031
  exact walkFork rfl z8_0102010310_ok rfl z8_0102010312_ok z8_0102010313_ok

private def z8_010201032010 : Tree := (fork (reject 1) (reject 2) (seven 1880443613571) (reject 5))
private theorem z8_010201032010_ok : walk 8 32 23 12 1229956 z8_010201032010 = true := by
  rfl

private def z8_0102010320120 : Tree := (fork (reject 1) (reject 3) (seven 1811724136835) (seven 2228335964547))
private theorem z8_0102010320120_ok : walk 8 32 23 13 9618564 z8_0102010320120 = true := by
  rfl

private def z8_0102010320123 : Tree := (fork (seven 2296048808323) (seven 1880443613571) (seven 1811724136835) (reject 1))
private theorem z8_0102010320123_ok : walk 8 32 23 13 59950212 z8_0102010320123 = true := by
  rfl

private def z8_010201032012 : Tree := (fork z8_0102010320120 (seven 1811724136835) (reject 1) z8_0102010320123)
private theorem z8_010201032012_ok : walk 8 32 23 12 9618564 z8_010201032012 = true := by
  unfold z8_010201032012
  exact walkFork rfl z8_0102010320120_ok rfl rfl z8_0102010320123_ok

private def z8_0102010320130 : Tree := (fork (reject 1) (seven 2227329331587) (seven 1880443613571) (seven 1811724136835))
private theorem z8_0102010320130_ok : walk 8 32 23 13 13812868 z8_0102010320130 = true := by
  rfl

private def z8_0102010320131 : Tree := (fork (seven 1883664839043) (reject 1) (seven 1811724136835) (reject 2))
private theorem z8_0102010320131_ok : walk 8 32 23 13 30590084 z8_0102010320131 = true := by
  rfl

private def z8_010201032013 : Tree := (fork z8_0102010320130 z8_0102010320131 (seven 1880443613571) (reject 1))
private theorem z8_010201032013_ok : walk 8 32 23 12 13812868 z8_010201032013 = true := by
  unfold z8_010201032013
  exact walkFork rfl z8_0102010320130_ok z8_0102010320131_ok rfl rfl

private def z8_01020103201 : Tree := (fork z8_010201032010 (reject 1) z8_010201032012 z8_010201032013)
private theorem z8_01020103201_ok : walk 8 32 23 11 1229956 z8_01020103201 = true := by
  unfold z8_01020103201
  exact walkFork rfl z8_010201032010_ok rfl z8_010201032012_ok z8_010201032013_ok

private def z8_010201032021 : Tree := (fork (seven 1880443613571) (reject 1) (seven 1880443613571) (seven 1811724136835))
private theorem z8_010201032021_ok : walk 8 32 23 12 6472836 z8_010201032021 = true := by
  rfl

private def z8_0102010320230 : Tree := (fork (reject 1) (seven 1883731947907) (seven 1811724136835) (seven 1811724136835))
private theorem z8_0102010320230_ok : walk 8 32 23 13 14861444 z8_0102010320230 = true := by
  rfl

private def z8_010201032023 : Tree := (fork z8_0102010320230 (seven 1883664839043) (seven 1880443613571) (reject 1))
private theorem z8_010201032023_ok : walk 8 32 23 12 14861444 z8_010201032023 = true := by
  unfold z8_010201032023
  exact walkFork rfl z8_0102010320230_ok rfl rfl rfl

private def z8_01020103202 : Tree := (fork (reject 2) z8_010201032021 (reject 1) z8_010201032023)
private theorem z8_01020103202_ok : walk 8 32 23 11 2278532 z8_01020103202 = true := by
  unfold z8_01020103202
  exact walkFork rfl rfl z8_010201032021_ok rfl z8_010201032023_ok

private def z8_01020103203010 : Tree := (fork (reject 1) (reject 2) (seven 1880443613571) (fork (seven 1880443613571) (seven 1880443613571) (seven 2228403073411) (reject 1)))
private theorem z8_01020103203010_ok : walk 8 32 23 14 20104324 z8_01020103203010 = true := by
  rfl

private def z8_01020103203013 : Tree := (fork (seven 2292760473987) (seven 1880443613571) (seven 1880443613571) (reject 1))
private theorem z8_01020103203013_ok : walk 8 32 23 14 221430916 z8_01020103203013 = true := by
  rfl

private def z8_0102010320301 : Tree := (fork z8_01020103203010 (reject 1) (seven 1880443613571) z8_01020103203013)
private theorem z8_0102010320301_ok : walk 8 32 23 13 20104324 z8_0102010320301 = true := by
  unfold z8_0102010320301
  exact walkFork rfl z8_01020103203010_ok rfl rfl z8_01020103203013_ok

private def z8_010201032030 : Tree := (fork (reject 1) z8_0102010320301 (seven 2297124647299) (reject 2))
private theorem z8_010201032030_ok : walk 8 32 23 12 3327108 z8_010201032030 = true := by
  unfold z8_010201032030
  exact walkFork rfl rfl z8_0102010320301_ok rfl rfl

private def z8_0102010320310 : Tree := (fork (reject 1) (seven 2228335964547) (seven 1880443613571) (fork (seven 2297055441283) (reject 3) (seven 2228335964547) (reject 1)))
private theorem z8_0102010320310_ok : walk 8 32 23 13 7521412 z8_0102010320310 = true := by
  rfl

private def z8_0102010320313 : Tree := (fork (fork (reject 1) (seven 2228335964547) (seven 1880443613571) (seven 2224040997251)) (reject 2) (seven 1880443613571) (reject 1))
private theorem z8_0102010320313_ok : walk 8 32 23 13 57853060 z8_0102010320313 = true := by
  rfl

private def z8_010201032031 : Tree := (fork z8_0102010320310 (reject 1) (seven 1880443613571) z8_0102010320313)
private theorem z8_010201032031_ok : walk 8 32 23 12 7521412 z8_010201032031 = true := by
  unfold z8_010201032031
  exact walkFork rfl z8_0102010320310_ok rfl rfl z8_0102010320313_ok

private def z8_01020103203 : Tree := (fork z8_010201032030 z8_010201032031 (reject 3) (reject 1))
private theorem z8_01020103203_ok : walk 8 32 23 11 3327108 z8_01020103203 = true := by
  unfold z8_01020103203
  exact walkFork rfl z8_010201032030_ok z8_010201032031_ok rfl rfl

private def z8_0102010320 : Tree := (fork (reject 1) z8_01020103201 z8_01020103202 z8_01020103203)
private theorem z8_0102010320_ok : walk 8 32 23 10 181380 z8_0102010320 = true := by
  unfold z8_0102010320
  exact walkFork rfl rfl z8_01020103201_ok z8_01020103202_ok z8_01020103203_ok

private def z8_010201032101 : Tree := (fork (reject 2) (reject 1) (seven 1880443613571) (seven 1811724136835))
private theorem z8_010201032101_ok : walk 8 32 23 12 4637828 z8_010201032101 = true := by
  rfl

private def z8_01020103210201 : Tree := (fork (seven 1883734061507) (reject 1) (seven 1880443613571) (seven 1811724136835))
private theorem z8_01020103210201_ok : walk 8 32 23 14 75940996 z8_01020103210201 = true := by
  rfl

private def z8_01020103210203 : Tree := (fork (seven 1811724136835) (seven 1883664839043) (seven 1880443613571) (reject 1))
private theorem z8_01020103210203_ok : walk 8 32 23 14 210158724 z8_01020103210203 = true := by
  rfl

private def z8_0102010321020 : Tree := (fork (reject 1) z8_01020103210201 (reject 2) z8_01020103210203)
private theorem z8_0102010321020_ok : walk 8 32 23 13 8832132 z8_0102010321020 = true := by
  unfold z8_0102010321020
  exact walkFork rfl rfl z8_01020103210201_ok rfl z8_01020103210203_ok

private def z8_0102010321023 : Tree := (fork (seven 2296048808323) (seven 1883664839043) (seven 1811724136835) (reject 1))
private theorem z8_0102010321023_ok : walk 8 32 23 13 59163780 z8_0102010321023 = true := by
  rfl

private def z8_010201032102 : Tree := (fork z8_0102010321020 (seven 1883734061507) (reject 1) z8_0102010321023)
private theorem z8_010201032102_ok : walk 8 32 23 12 8832132 z8_010201032102 = true := by
  unfold z8_010201032102
  exact walkFork rfl z8_0102010321020_ok rfl rfl z8_0102010321023_ok

private def z8_010201032103 : Tree := (fork (fork (reject 1) (seven 1883731947907) (seven 1811724136835) (reject 2)) (seven 1883664839043) (reject 4) (reject 1))
private theorem z8_010201032103_ok : walk 8 32 23 12 13026436 z8_010201032103 = true := by
  rfl

private def z8_01020103210 : Tree := (fork (reject 1) z8_010201032101 z8_010201032102 z8_010201032103)
private theorem z8_01020103210_ok : walk 8 32 23 11 443524 z8_01020103210 = true := by
  unfold z8_01020103210
  exact walkFork rfl rfl z8_010201032101_ok z8_010201032102_ok z8_010201032103_ok

private def z8_0102010321201 : Tree := (fork (seven 1811724136835) (reject 1) (seven 1880443613571) (seven 1811724136835))
private theorem z8_0102010321201_ok : walk 8 32 23 13 19317892 z8_0102010321201 = true := by
  rfl

private def z8_0102010321203 : Tree := (fork (fork (reject 1) (seven 1880443613571) (seven 1811724136835) (reject 2)) (seven 2228335964547) (seven 1880443613571) (reject 1))
private theorem z8_0102010321203_ok : walk 8 32 23 13 52872324 z8_0102010321203 = true := by
  rfl

private def z8_010201032120 : Tree := (fork (reject 1) z8_0102010321201 (seven 1880443613571) z8_0102010321203)
private theorem z8_010201032120_ok : walk 8 32 23 12 2540676 z8_010201032120 = true := by
  unfold z8_010201032120
  exact walkFork rfl rfl z8_0102010321201_ok rfl z8_0102010321203_ok

private def z8_0102010321230 : Tree := (fork (reject 1) (seven 1883731947907) (seven 1811724136835) (seven 1811724136835))
private theorem z8_0102010321230_ok : walk 8 32 23 13 15123588 z8_0102010321230 = true := by
  rfl

private def z8_010201032123 : Tree := (fork z8_0102010321230 (seven 1883664839043) (seven 1880443613571) (reject 1))
private theorem z8_010201032123_ok : walk 8 32 23 12 15123588 z8_010201032123 = true := by
  unfold z8_010201032123
  exact walkFork rfl z8_0102010321230_ok rfl rfl rfl

private def z8_01020103212 : Tree := (fork z8_010201032120 (reject 2) (reject 1) z8_010201032123)
private theorem z8_01020103212_ok : walk 8 32 23 11 2540676 z8_01020103212 = true := by
  unfold z8_01020103212
  exact walkFork rfl z8_010201032120_ok rfl rfl z8_010201032123_ok

private def z8_0102010321301 : Tree := (fork (seven 1883731947907) (reject 1) (seven 1880443613571) (seven 1811724136835))
private theorem z8_0102010321301_ok : walk 8 32 23 13 20366468 z8_0102010321301 = true := by
  rfl

private def z8_010201032130 : Tree := (fork (reject 1) z8_0102010321301 (seven 2297124647299) (seven 1811724136835))
private theorem z8_010201032130_ok : walk 8 32 23 12 3589252 z8_010201032130 = true := by
  unfold z8_010201032130
  exact walkFork rfl rfl z8_0102010321301_ok rfl rfl

private def z8_010201032131 : Tree := (fork (seven 1883664839043) (reject 1) (seven 1880443613571) (reject 2))
private theorem z8_010201032131_ok : walk 8 32 23 12 7783556 z8_010201032131 = true := by
  rfl

private def z8_010201032132 : Tree := (fork (fork (reject 1) (seven 1811724136835) (seven 1811724136835) (seven 2228335964547)) (reject 3) (reject 1) (seven 1811724136835))
private theorem z8_010201032132_ok : walk 8 32 23 12 11977860 z8_010201032132 = true := by
  rfl

private def z8_01020103213 : Tree := (fork z8_010201032130 z8_010201032131 z8_010201032132 (reject 1))
private theorem z8_01020103213_ok : walk 8 32 23 11 3589252 z8_01020103213 = true := by
  unfold z8_01020103213
  exact walkFork rfl z8_010201032130_ok z8_010201032131_ok z8_010201032132_ok rfl

private def z8_0102010321 : Tree := (fork z8_01020103210 (reject 1) z8_01020103212 z8_01020103213)
private theorem z8_0102010321_ok : walk 8 32 23 10 443524 z8_0102010321 = true := by
  unfold z8_0102010321
  exact walkFork rfl z8_01020103210_ok rfl z8_01020103212_ok z8_01020103213_ok

private def z8_0102010323010 : Tree := (fork (reject 1) (reject 2) (seven 1880443613571) (seven 1883731947907))
private theorem z8_0102010323010_ok : walk 8 32 23 13 5162116 z8_0102010323010 = true := by
  rfl

private def z8_0102010323013 : Tree := (fork (seven 1811724136835) (seven 1883664839043) (seven 1811724136835) (reject 1))
private theorem z8_0102010323013_ok : walk 8 32 23 13 55493764 z8_0102010323013 = true := by
  rfl

private def z8_010201032301 : Tree := (fork z8_0102010323010 (reject 1) (seven 1880443613571) z8_0102010323013)
private theorem z8_010201032301_ok : walk 8 32 23 12 5162116 z8_010201032301 = true := by
  unfold z8_010201032301
  exact walkFork rfl z8_0102010323010_ok rfl rfl z8_0102010323013_ok

private def z8_01020103230201 : Tree := (fork (seven 1883734045059) (reject 1) (seven 1880443613571) (seven 1811724136835))
private theorem z8_01020103230201_ok : walk 8 32 23 14 76465284 z8_01020103230201 = true := by
  rfl

private def z8_01020103230203 : Tree := (fork (seven 1811724136835) (seven 1883664839043) (seven 1880443613571) (reject 1))
private theorem z8_01020103230203_ok : walk 8 32 23 14 210683012 z8_01020103230203 = true := by
  rfl

private def z8_0102010323020 : Tree := (fork (reject 1) z8_01020103230201 (reject 2) z8_01020103230203)
private theorem z8_0102010323020_ok : walk 8 32 23 13 9356420 z8_0102010323020 = true := by
  unfold z8_0102010323020
  exact walkFork rfl rfl z8_01020103230201_ok rfl z8_01020103230203_ok

private def z8_0102010323023 : Tree := (fork (reject 3) (seven 1811724136835) (seven 1811724136835) (reject 1))
private theorem z8_0102010323023_ok : walk 8 32 23 13 59688068 z8_0102010323023 = true := by
  rfl

private def z8_010201032302 : Tree := (fork z8_0102010323020 (seven 1811724136835) (reject 1) z8_0102010323023)
private theorem z8_010201032302_ok : walk 8 32 23 12 9356420 z8_010201032302 = true := by
  unfold z8_010201032302
  exact walkFork rfl z8_0102010323020_ok rfl rfl z8_0102010323023_ok

private def z8_010201032303 : Tree := (fork (reject 2) (fork (seven 1883664839043) (reject 1) (seven 1811724136835) (seven 1811724136835)) (seven 2224040997251) (reject 1))
private theorem z8_010201032303_ok : walk 8 32 23 12 13550724 z8_010201032303 = true := by
  rfl

private def z8_01020103230 : Tree := (fork (reject 1) z8_010201032301 z8_010201032302 z8_010201032303)
private theorem z8_01020103230_ok : walk 8 32 23 11 967812 z8_01020103230 = true := by
  unfold z8_01020103230
  exact walkFork rfl rfl z8_010201032301_ok z8_010201032302_ok z8_010201032303_ok

private def z8_0102010323101 : Tree := (fork (reject 2) (reject 1) (seven 1880443613571) (seven 1811724136835))
private theorem z8_0102010323101_ok : walk 8 32 23 13 18793604 z8_0102010323101 = true := by
  rfl

private def z8_0102010323102 : Tree := (fork (fork (reject 1) (seven 1883734061443) (reject 2) (seven 1880443613571)) (seven 1811724136835) (reject 1) (seven 1811724136835))
private theorem z8_0102010323102_ok : walk 8 32 23 13 35570820 z8_0102010323102 = true := by
  rfl

private def z8_0102010323103 : Tree := (fork (seven 2295981699459) (seven 1883664839043) (seven 1883664839043) (reject 1))
private theorem z8_0102010323103_ok : walk 8 32 23 13 52348036 z8_0102010323103 = true := by
  rfl

private def z8_010201032310 : Tree := (fork (reject 1) z8_0102010323101 z8_0102010323102 z8_0102010323103)
private theorem z8_010201032310_ok : walk 8 32 23 12 2016388 z8_010201032310 = true := by
  unfold z8_010201032310
  exact walkFork rfl rfl z8_0102010323101_ok z8_0102010323102_ok z8_0102010323103_ok

private def z8_0102010323120 : Tree := (fork (reject 1) (seven 1883664839043) (seven 1811724136835) (seven 1880443613571))
private theorem z8_0102010323120_ok : walk 8 32 23 13 10404996 z8_0102010323120 = true := by
  rfl

private def z8_0102010323123 : Tree := (fork (fork (reject 1) (seven 1883664839043) (seven 1811724136835) (seven 1811724136835)) (reject 3) (seven 1811724136835) (reject 1))
private theorem z8_0102010323123_ok : walk 8 32 23 13 60736644 z8_0102010323123 = true := by
  rfl

private def z8_010201032312 : Tree := (fork z8_0102010323120 (seven 1811724136835) (reject 1) z8_0102010323123)
private theorem z8_010201032312_ok : walk 8 32 23 12 10404996 z8_010201032312 = true := by
  unfold z8_010201032312
  exact walkFork rfl z8_0102010323120_ok rfl rfl z8_0102010323123_ok

private def z8_010201032313 : Tree := (fork (fork (reject 1) (seven 1883731947907) (seven 1811724136835) (seven 1811724136835)) (reject 2) (seven 1880443613571) (reject 1))
private theorem z8_010201032313_ok : walk 8 32 23 12 14599300 z8_010201032313 = true := by
  rfl

private def z8_01020103231 : Tree := (fork z8_010201032310 (reject 1) z8_010201032312 z8_010201032313)
private theorem z8_01020103231_ok : walk 8 32 23 11 2016388 z8_01020103231 = true := by
  unfold z8_01020103231
  exact walkFork rfl z8_010201032310_ok rfl z8_010201032312_ok z8_010201032313_ok

private def z8_0102010323 : Tree := (fork z8_01020103230 z8_01020103231 (reject 2) (reject 1))
private theorem z8_0102010323_ok : walk 8 32 23 10 967812 z8_0102010323 = true := by
  unfold z8_0102010323
  exact walkFork rfl z8_01020103230_ok z8_01020103231_ok rfl rfl

private def z8_010201032 : Tree := (fork z8_0102010320 z8_0102010321 (reject 1) z8_0102010323)
private theorem z8_010201032_ok : walk 8 32 23 9 181380 z8_010201032 = true := by
  unfold z8_010201032
  exact walkFork rfl z8_0102010320_ok z8_0102010321_ok rfl z8_0102010323_ok

private def z8_01020103 : Tree := (fork z8_010201030 z8_010201031 z8_010201032 (reject 1))
private theorem z8_01020103_ok : walk 8 32 23 8 50308 z8_01020103 = true := by
  unfold z8_01020103
  exact walkFork rfl z8_010201030_ok z8_010201031_ok z8_010201032_ok rfl

private def z8_0102010 : Tree := (fork (reject 1) (reject 2) (reject 4) z8_01020103)
private theorem z8_0102010_ok : walk 8 32 23 7 1156 z8_0102010 = true := by
  unfold z8_0102010
  exact walkFork rfl rfl rfl rfl z8_01020103_ok

private def z8_010201202102 : Tree := (fork (seven 1324178239682) (reject 3) (reject 1) (seven 1184523641026))
private theorem z8_010201202102_ok : walk 8 32 23 12 8791172 z8_010201202102 = true := by
  rfl

private def z8_010201202103 : Tree := (fork (seven 1184523641026) (seven 1184523641026) (seven 1324110078146) (reject 1))
private theorem z8_010201202103_ok : walk 8 32 23 12 12985476 z8_010201202103 = true := by
  rfl

private def z8_01020120210 : Tree := (fork (reject 1) (seven 1321962594498) z8_010201202102 z8_010201202103)
private theorem z8_01020120210_ok : walk 8 32 23 11 402564 z8_01020120210 = true := by
  unfold z8_01020120210
  exact walkFork rfl rfl rfl z8_010201202102_ok z8_010201202103_ok

private def z8_01020120212 : Tree := (fork (seven 1184523641026) (reject 2) (reject 1) (seven 1184523641026))
private theorem z8_01020120212_ok : walk 8 32 23 11 2499716 z8_01020120212 = true := by
  rfl

private def z8_01020120213 : Tree := (fork (seven 1599055093954) (seven 1184523641026) (seven 1324110078146) (reject 1))
private theorem z8_01020120213_ok : walk 8 32 23 11 3548292 z8_01020120213 = true := by
  rfl

private def z8_0102012021 : Tree := (fork z8_01020120210 (reject 1) z8_01020120212 z8_01020120213)
private theorem z8_0102012021_ok : walk 8 32 23 10 402564 z8_0102012021 = true := by
  unfold z8_0102012021
  exact walkFork rfl z8_01020120210_ok rfl z8_01020120212_ok z8_01020120213_ok

private def z8_01020120230 : Tree := (fork (reject 1) (seven 1184523641026) (fork (seven 1324177187010) (seven 1184523641026) (reject 1) (reject 3)) (seven 1184523641026))
private theorem z8_01020120230_ok : walk 8 32 23 11 926852 z8_01020120230 = true := by
  rfl

private def z8_01020120231 : Tree := (fork (seven 1601203626178) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020120231_ok : walk 8 32 23 11 1975428 z8_01020120231 = true := by
  rfl

private def z8_01020120232 : Tree := (fork (seven 1324110078146) (seven 1321962594498) (reject 1) (reject 2))
private theorem z8_01020120232_ok : walk 8 32 23 11 3024004 z8_01020120232 = true := by
  rfl

private def z8_0102012023 : Tree := (fork z8_01020120230 z8_01020120231 z8_01020120232 (reject 1))
private theorem z8_0102012023_ok : walk 8 32 23 10 926852 z8_0102012023 = true := by
  unfold z8_0102012023
  exact walkFork rfl z8_01020120230_ok z8_01020120231_ok z8_01020120232_ok rfl

private def z8_010201202 : Tree := (fork (reject 2) z8_0102012021 (reject 1) z8_0102012023)
private theorem z8_010201202_ok : walk 8 32 23 9 140420 z8_010201202 = true := by
  unfold z8_010201202
  exact walkFork rfl rfl z8_0102012021_ok rfl z8_0102012023_ok

private def z8_01020120301 : Tree := (fork (fork (reject 1) (reject 2) (seven 1324178239874) (seven 1184523641026)) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020120301_ok : walk 8 32 23 11 1254532 z8_01020120301 = true := by
  rfl

private def z8_01020120302 : Tree := (fork (seven 1324177187010) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020120302_ok : walk 8 32 23 11 2303108 z8_01020120302 = true := by
  rfl

private def z8_0102012030 : Tree := (fork (reject 1) z8_01020120301 z8_01020120302 (reject 2))
private theorem z8_0102012030_ok : walk 8 32 23 10 205956 z8_0102012030 = true := by
  unfold z8_0102012030
  exact walkFork rfl rfl z8_01020120301_ok z8_01020120302_ok rfl

private def z8_010201203102 : Tree := (fork (seven 1324178235586) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_010201203102_ok : walk 8 32 23 12 8856708 z8_010201203102 = true := by
  rfl

private def z8_01020120310 : Tree := (fork (reject 1) (seven 1321962594498) z8_010201203102 (seven 1184523641026))
private theorem z8_01020120310_ok : walk 8 32 23 11 468100 z8_01020120310 = true := by
  unfold z8_01020120310
  exact walkFork rfl rfl rfl z8_010201203102_ok rfl

private def z8_01020120312 : Tree := (fork (seven 1184523641026) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020120312_ok : walk 8 32 23 11 2565252 z8_01020120312 = true := by
  rfl

private def z8_01020120313 : Tree := (fork (seven 1873933000898) (reject 2) (seven 1324110078146) (reject 1))
private theorem z8_01020120313_ok : walk 8 32 23 11 3613828 z8_01020120313 = true := by
  rfl

private def z8_0102012031 : Tree := (fork z8_01020120310 (reject 1) z8_01020120312 z8_01020120313)
private theorem z8_0102012031_ok : walk 8 32 23 10 468100 z8_0102012031 = true := by
  unfold z8_0102012031
  exact walkFork rfl z8_01020120310_ok rfl z8_01020120312_ok z8_01020120313_ok

private def z8_0102012032 : Tree := (fork (seven 1324110078146) (seven 1601203630274) (reject 1) (fork (seven 1598987985090) (seven 1184523641026) (reject 2) (reject 1)))
private theorem z8_0102012032_ok : walk 8 32 23 10 730244 z8_0102012032 = true := by
  rfl

private def z8_010201203 : Tree := (fork z8_0102012030 z8_0102012031 z8_0102012032 (reject 1))
private theorem z8_010201203_ok : walk 8 32 23 9 205956 z8_010201203 = true := by
  unfold z8_010201203
  exact walkFork rfl z8_0102012030_ok z8_0102012031_ok z8_0102012032_ok rfl

private def z8_01020120 : Tree := (fork (reject 1) (reject 3) z8_010201202 z8_010201203)
private theorem z8_01020120_ok : walk 8 32 23 8 9348 z8_01020120 = true := by
  unfold z8_01020120
  exact walkFork rfl rfl rfl z8_010201202_ok z8_010201203_ok

private def z8_010201210130 : Tree := (fork (reject 1) (seven 1596840501442) (seven 1601202577602) (seven 1321962594498))
private theorem z8_010201210130_ok : walk 8 32 23 12 3433604 z8_010201210130 = true := by
  rfl

private def z8_01020121013 : Tree := (fork z8_010201210130 (seven 1321962594498) (seven 1321962594498) (reject 1))
private theorem z8_01020121013_ok : walk 8 32 23 11 3433604 z8_01020121013 = true := by
  unfold z8_01020121013
  exact walkFork rfl z8_010201210130_ok rfl rfl rfl

private def z8_0102012101 : Tree := (fork (reject 2) (reject 1) (seven 1321962594498) z8_01020121013)
private theorem z8_0102012101_ok : walk 8 32 23 10 287876 z8_0102012101 = true := by
  unfold z8_0102012101
  exact walkFork rfl rfl rfl rfl z8_01020121013_ok

private def z8_01020121020 : Tree := (fork (reject 1) (seven 1601203630274) (reject 2) (fork (seven 1599055093954) (seven 1184523641026) (seven 1324110078146) (reject 1)))
private theorem z8_01020121020_ok : walk 8 32 23 11 550020 z8_01020121020 = true := by
  rfl

private def z8_010201210231 : Tree := (fork (seven 1601203626178) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_010201210231_ok : walk 8 32 23 12 7890052 z8_010201210231 = true := by
  rfl

private def z8_01020121023 : Tree := (fork (seven 1599055093954) z8_010201210231 (seven 1598987985090) (reject 1))
private theorem z8_01020121023_ok : walk 8 32 23 11 3695748 z8_01020121023 = true := by
  unfold z8_01020121023
  exact walkFork rfl rfl z8_010201210231_ok rfl rfl

private def z8_0102012102 : Tree := (fork z8_01020121020 (seven 1601203630274) (reject 1) z8_01020121023)
private theorem z8_0102012102_ok : walk 8 32 23 10 550020 z8_0102012102 = true := by
  unfold z8_0102012102
  exact walkFork rfl z8_01020121020_ok rfl rfl z8_01020121023_ok

private def z8_01020121030 : Tree := (fork (reject 1) (seven 1599056146818) (fork (seven 1324177187010) (seven 1321962594498) (reject 1) (seven 1184523641026)) (reject 2))
private theorem z8_01020121030_ok : walk 8 32 23 11 812164 z8_01020121030 = true := by
  rfl

private def z8_01020121031 : Tree := (fork (seven 1601203626178) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020121031_ok : walk 8 32 23 11 1860740 z8_01020121031 = true := by
  rfl

private def z8_01020121032 : Tree := (fork (seven 1324110078146) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020121032_ok : walk 8 32 23 11 2909316 z8_01020121032 = true := by
  rfl

private def z8_0102012103 : Tree := (fork z8_01020121030 z8_01020121031 z8_01020121032 (reject 1))
private theorem z8_0102012103_ok : walk 8 32 23 10 812164 z8_0102012103 = true := by
  unfold z8_0102012103
  exact walkFork rfl z8_01020121030_ok z8_01020121031_ok z8_01020121032_ok rfl

private def z8_010201210 : Tree := (fork (reject 1) z8_0102012101 z8_0102012102 z8_0102012103)
private theorem z8_010201210_ok : walk 8 32 23 9 25732 z8_010201210 = true := by
  unfold z8_010201210
  exact walkFork rfl rfl z8_0102012101_ok z8_0102012102_ok z8_0102012103_ok

private def z8_01020121301 : Tree := (fork (fork (reject 1) (reject 2) (seven 1324178239874) (seven 1184523641026)) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020121301_ok : walk 8 32 23 11 1270916 z8_01020121301 = true := by
  rfl

private def z8_010201213023 : Tree := (fork (seven 1184523641026) (seven 1184523641026) (seven 1324110078146) (reject 1))
private theorem z8_010201213023_ok : walk 8 32 23 12 14902404 z8_010201213023 = true := by
  rfl

private def z8_01020121302 : Tree := (fork (seven 1324177187010) (seven 1321962594498) (reject 1) z8_010201213023)
private theorem z8_01020121302_ok : walk 8 32 23 11 2319492 z8_01020121302 = true := by
  unfold z8_01020121302
  exact walkFork rfl rfl rfl rfl z8_010201213023_ok

private def z8_01020121303 : Tree := (fork (reject 2) (seven 1184523641026) (seven 1324110078146) (reject 1))
private theorem z8_01020121303_ok : walk 8 32 23 11 3368068 z8_01020121303 = true := by
  rfl

private def z8_0102012130 : Tree := (fork (reject 1) z8_01020121301 z8_01020121302 z8_01020121303)
private theorem z8_0102012130_ok : walk 8 32 23 10 222340 z8_0102012130 = true := by
  unfold z8_0102012130
  exact walkFork rfl rfl z8_01020121301_ok z8_01020121302_ok z8_01020121303_ok

private def z8_010201213102 : Tree := (fork (seven 1324178235586) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_010201213102_ok : walk 8 32 23 12 8873092 z8_010201213102 = true := by
  rfl

private def z8_010201213103 : Tree := (fork (seven 1184523641026) (seven 1184523641026) (seven 1324110078146) (reject 1))
private theorem z8_010201213103_ok : walk 8 32 23 12 13067396 z8_010201213103 = true := by
  rfl

private def z8_01020121310 : Tree := (fork (reject 1) (seven 1321962594498) z8_010201213102 z8_010201213103)
private theorem z8_01020121310_ok : walk 8 32 23 11 484484 z8_01020121310 = true := by
  unfold z8_01020121310
  exact walkFork rfl rfl rfl z8_010201213102_ok z8_010201213103_ok

private def z8_01020121312 : Tree := (fork (seven 1184523641026) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020121312_ok : walk 8 32 23 11 2581636 z8_01020121312 = true := by
  rfl

private def z8_0102012131 : Tree := (fork z8_01020121310 (reject 1) z8_01020121312 (reject 2))
private theorem z8_0102012131_ok : walk 8 32 23 10 484484 z8_0102012131 = true := by
  unfold z8_0102012131
  exact walkFork rfl z8_01020121310_ok rfl z8_01020121312_ok rfl

private def z8_0102012132 : Tree := (fork (seven 1324110078146) (seven 1601203630274) (reject 1) (fork (seven 1598987985090) (seven 1184523641026) (reject 2) (reject 1)))
private theorem z8_0102012132_ok : walk 8 32 23 10 746628 z8_0102012132 = true := by
  rfl

private def z8_010201213 : Tree := (fork z8_0102012130 z8_0102012131 z8_0102012132 (reject 1))
private theorem z8_010201213_ok : walk 8 32 23 9 222340 z8_010201213 = true := by
  unfold z8_010201213
  exact walkFork rfl z8_0102012130_ok z8_0102012131_ok z8_0102012132_ok rfl

private def z8_01020121 : Tree := (fork z8_010201210 (reject 1) (reject 2) z8_010201213)
private theorem z8_01020121_ok : walk 8 32 23 8 25732 z8_01020121 = true := by
  unfold z8_01020121
  exact walkFork rfl z8_010201210_ok rfl rfl z8_010201213_ok

private def z8_010201230102 : Tree := (fork (fork (reject 1) (seven 1599056146818) (reject 2) (seven 1184523641026)) (seven 1596840501442) (reject 1) (seven 1184523641026))
private theorem z8_010201230102_ok : walk 8 32 23 12 8709252 z8_010201230102 = true := by
  rfl

private def z8_01020123010 : Tree := (fork (reject 1) (reject 2) z8_010201230102 (seven 2011304845506))
private theorem z8_01020123010_ok : walk 8 32 23 11 320644 z8_01020123010 = true := by
  unfold z8_01020123010
  exact walkFork rfl rfl rfl z8_010201230102_ok rfl

private def z8_01020123012 : Tree := (fork (seven 1184523641026) (seven 1596840501442) (reject 1) (reject 4))
private theorem z8_01020123012_ok : walk 8 32 23 11 2417796 z8_01020123012 = true := by
  rfl

private def z8_01020123013 : Tree := (fork (seven 1599055093954) (seven 1184523641026) (seven 1598987985090) (reject 1))
private theorem z8_01020123013_ok : walk 8 32 23 11 3466372 z8_01020123013 = true := by
  rfl

private def z8_0102012301 : Tree := (fork z8_01020123010 (reject 1) z8_01020123012 z8_01020123013)
private theorem z8_0102012301_ok : walk 8 32 23 10 320644 z8_0102012301 = true := by
  unfold z8_0102012301
  exact walkFork rfl z8_01020123010_ok rfl z8_01020123012_ok z8_01020123013_ok

private def z8_01020123020 : Tree := (fork (reject 1) (fork (seven 1880375451842) (reject 1) (seven 1324177187010) (seven 1184523641026)) (reject 2) (seven 2011304845506))
private theorem z8_01020123020_ok : walk 8 32 23 11 582788 z8_01020123020 = true := by
  rfl

private def z8_01020123023 : Tree := (fork (reject 3) (seven 1184523641026) (seven 1324110078146) (reject 1))
private theorem z8_01020123023_ok : walk 8 32 23 11 3728516 z8_01020123023 = true := by
  rfl

private def z8_0102012302 : Tree := (fork z8_01020123020 (seven 1601203630274) (reject 1) z8_01020123023)
private theorem z8_0102012302_ok : walk 8 32 23 10 582788 z8_0102012302 = true := by
  unfold z8_0102012302
  exact walkFork rfl z8_01020123020_ok rfl rfl z8_01020123023_ok

private def z8_01020123031 : Tree := (fork (seven 1601203626178) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020123031_ok : walk 8 32 23 11 1893508 z8_01020123031 = true := by
  rfl

private def z8_01020123032 : Tree := (fork (seven 1324110078146) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020123032_ok : walk 8 32 23 11 2942084 z8_01020123032 = true := by
  rfl

private def z8_0102012303 : Tree := (fork (reject 2) z8_01020123031 z8_01020123032 (reject 1))
private theorem z8_0102012303_ok : walk 8 32 23 10 844932 z8_0102012303 = true := by
  unfold z8_0102012303
  exact walkFork rfl rfl z8_01020123031_ok z8_01020123032_ok rfl

private def z8_010201230 : Tree := (fork (reject 1) z8_0102012301 z8_0102012302 z8_0102012303)
private theorem z8_010201230_ok : walk 8 32 23 9 58500 z8_010201230 = true := by
  unfold z8_010201230
  exact walkFork rfl rfl z8_0102012301_ok z8_0102012302_ok z8_0102012303_ok

private def z8_01020123102 : Tree := (fork (seven 1324178235586) (seven 1321962594498) (reject 1) (seven 1942585368770))
private theorem z8_01020123102_ok : walk 8 32 23 11 2221188 z8_01020123102 = true := by
  rfl

private def z8_01020123103 : Tree := (fork (fork (reject 1) (seven 1184523641026) (seven 1324177187010) (reject 2)) (seven 1321962594498) (seven 1324110078146) (reject 1))
private theorem z8_01020123103_ok : walk 8 32 23 11 3269764 z8_01020123103 = true := by
  rfl

private def z8_0102012310 : Tree := (fork (reject 1) (seven 1321962594498) z8_01020123102 z8_01020123103)
private theorem z8_0102012310_ok : walk 8 32 23 10 124036 z8_0102012310 = true := by
  unfold z8_0102012310
  exact walkFork rfl rfl rfl z8_01020123102_ok z8_01020123103_ok

private def z8_0102012312 : Tree := (fork (seven 1184523641026) (fork (seven 1876081537218) (reject 1) (reject 2) (seven 1184523641026)) (reject 1) (reject 3))
private theorem z8_0102012312_ok : walk 8 32 23 10 648324 z8_0102012312 = true := by
  rfl

private def z8_010201231301 : Tree := (fork (seven 1321962594498) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_010201231301_ok : walk 8 32 23 12 5104772 z8_010201231301 = true := by
  rfl

private def z8_01020123130 : Tree := (fork (reject 1) z8_010201231301 (seven 1324177187010) (seven 1184523641026))
private theorem z8_01020123130_ok : walk 8 32 23 11 910468 z8_01020123130 = true := by
  unfold z8_01020123130
  exact walkFork rfl rfl z8_010201231301_ok rfl rfl

private def z8_01020123132 : Tree := (fork (seven 1324110078146) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020123132_ok : walk 8 32 23 11 3007620 z8_01020123132 = true := by
  rfl

private def z8_0102012313 : Tree := (fork z8_01020123130 (reject 2) z8_01020123132 (reject 1))
private theorem z8_0102012313_ok : walk 8 32 23 10 910468 z8_0102012313 = true := by
  unfold z8_0102012313
  exact walkFork rfl z8_01020123130_ok rfl z8_01020123132_ok rfl

private def z8_010201231 : Tree := (fork z8_0102012310 (reject 1) z8_0102012312 z8_0102012313)
private theorem z8_010201231_ok : walk 8 32 23 9 124036 z8_010201231 = true := by
  unfold z8_010201231
  exact walkFork rfl z8_0102012310_ok rfl z8_0102012312_ok z8_0102012313_ok

private def z8_01020123201 : Tree := (fork (fork (reject 1) (reject 2) (seven 1601237184899) (seven 1184523641026)) (reject 1) (seven 1324110078146) (seven 1324110078146))
private theorem z8_01020123201_ok : walk 8 32 23 11 1238148 z8_01020123201 = true := by
  rfl

private def z8_01020123202 : Tree := (fork (reject 2) (seven 1601135468738) (reject 1) (seven 1184523641026))
private theorem z8_01020123202_ok : walk 8 32 23 11 2286724 z8_01020123202 = true := by
  rfl

private def z8_01020123203 : Tree := (fork (seven 1599055093954) (seven 1324110078146) (seven 1324110078146) (reject 1))
private theorem z8_01020123203_ok : walk 8 32 23 11 3335300 z8_01020123203 = true := by
  rfl

private def z8_0102012320 : Tree := (fork (reject 1) z8_01020123201 z8_01020123202 z8_01020123203)
private theorem z8_0102012320_ok : walk 8 32 23 10 189572 z8_0102012320 = true := by
  unfold z8_0102012320
  exact walkFork rfl rfl z8_01020123201_ok z8_01020123202_ok z8_01020123203_ok

private def z8_010201232102 : Tree := (fork (seven 1324178239682) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_010201232102_ok : walk 8 32 23 12 8840324 z8_010201232102 = true := by
  rfl

private def z8_01020123210 : Tree := (fork (reject 1) (seven 1321962594498) z8_010201232102 (seven 2011304845506))
private theorem z8_01020123210_ok : walk 8 32 23 11 451716 z8_01020123210 = true := by
  unfold z8_01020123210
  exact walkFork rfl rfl rfl z8_010201232102_ok rfl

private def z8_01020123212 : Tree := (fork (seven 1184523641026) (reject 2) (reject 1) (seven 1184523641026))
private theorem z8_01020123212_ok : walk 8 32 23 11 2548868 z8_01020123212 = true := by
  rfl

private def z8_01020123213 : Tree := (fork (seven 1599055093954) (seven 1184523641026) (seven 1324110078146) (reject 1))
private theorem z8_01020123213_ok : walk 8 32 23 11 3597444 z8_01020123213 = true := by
  rfl

private def z8_0102012321 : Tree := (fork z8_01020123210 (reject 1) z8_01020123212 z8_01020123213)
private theorem z8_0102012321_ok : walk 8 32 23 10 451716 z8_0102012321 = true := by
  unfold z8_0102012321
  exact walkFork rfl z8_01020123210_ok rfl z8_01020123212_ok z8_01020123213_ok

private def z8_010201232 : Tree := (fork z8_0102012320 z8_0102012321 (reject 1) (reject 2))
private theorem z8_010201232_ok : walk 8 32 23 9 189572 z8_010201232 = true := by
  unfold z8_010201232
  exact walkFork rfl z8_0102012320_ok z8_0102012321_ok rfl rfl

private def z8_01020123 : Tree := (fork z8_010201230 z8_010201231 z8_010201232 (reject 1))
private theorem z8_01020123_ok : walk 8 32 23 8 58500 z8_01020123 = true := by
  unfold z8_01020123
  exact walkFork rfl z8_010201230_ok z8_010201231_ok z8_010201232_ok rfl

private def z8_0102012 : Tree := (fork z8_01020120 z8_01020121 (reject 1) z8_01020123)
private theorem z8_0102012_ok : walk 8 32 23 7 9348 z8_0102012 = true := by
  unfold z8_0102012
  exact walkFork rfl z8_01020120_ok z8_01020121_ok rfl z8_01020123_ok

private def z8_01020130102 : Tree := (fork (fork (reject 1) (seven 1599056146818) (reject 2) (seven 1184523641026)) (seven 1596840501442) (reject 1) (seven 1667707461826))
private theorem z8_01020130102_ok : walk 8 32 23 11 2176132 z8_01020130102 = true := by
  rfl

private def z8_010201301030 : Tree := (fork (reject 1) (seven 1184523641026) (seven 1599055093954) (reject 2))
private theorem z8_010201301030_ok : walk 8 32 23 12 3224708 z8_010201301030 = true := by
  rfl

private def z8_010201301031 : Tree := (fork (seven 1596840501442) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_010201301031_ok : walk 8 32 23 12 7419012 z8_010201301031 = true := by
  rfl

private def z8_01020130103 : Tree := (fork z8_010201301030 z8_010201301031 (seven 1598987985090) (reject 1))
private theorem z8_01020130103_ok : walk 8 32 23 11 3224708 z8_01020130103 = true := by
  unfold z8_01020130103
  exact walkFork rfl z8_010201301030_ok z8_010201301031_ok rfl rfl

private def z8_0102013010 : Tree := (fork (reject 1) (reject 2) z8_01020130102 z8_01020130103)
private theorem z8_0102013010_ok : walk 8 32 23 10 78980 z8_0102013010 = true := by
  unfold z8_0102013010
  exact walkFork rfl rfl rfl z8_01020130102_ok z8_01020130103_ok

private def z8_01020130121 : Tree := (fork (fork (reject 1) (seven 1596840501442) (seven 1599056146626) (seven 1184523641026)) (reject 1) (reject 2) (seven 1184523641026))
private theorem z8_01020130121_ok : walk 8 32 23 11 1651844 z8_01020130121 = true := by
  rfl

private def z8_01020130123 : Tree := (fork (seven 1184523641026) (seven 1184523641026) (seven 1598987985090) (reject 1))
private theorem z8_01020130123_ok : walk 8 32 23 11 3748996 z8_01020130123 = true := by
  rfl

private def z8_0102013012 : Tree := (fork (seven 1184523641026) z8_01020130121 (reject 1) z8_01020130123)
private theorem z8_0102013012_ok : walk 8 32 23 10 603268 z8_0102013012 = true := by
  unfold z8_0102013012
  exact walkFork rfl rfl z8_01020130121_ok rfl z8_01020130123_ok

private def z8_010201301 : Tree := (fork z8_0102013010 (reject 1) z8_0102013012 (reject 3))
private theorem z8_010201301_ok : walk 8 32 23 9 78980 z8_010201301 = true := by
  unfold z8_010201301
  exact walkFork rfl z8_0102013010_ok rfl z8_0102013012_ok rfl

private def z8_01020130201 : Tree := (fork (fork (reject 1) (reject 2) (seven 1601238233475) (seven 1324177187010)) (reject 1) (seven 1324177187010) (reject 5))
private theorem z8_01020130201_ok : walk 8 32 23 11 1193092 z8_01020130201 = true := by
  rfl

private def z8_010201302032 : Tree := (fork (seven 1601236132034) (seven 1324177187010) (reject 1) (seven 1324177187010))
private theorem z8_010201302032_ok : walk 8 32 23 12 11678852 z8_010201302032 = true := by
  rfl

private def z8_01020130203 : Tree := (fork (seven 1599055093954) (seven 1324177187010) z8_010201302032 (reject 1))
private theorem z8_01020130203_ok : walk 8 32 23 11 3290244 z8_01020130203 = true := by
  unfold z8_01020130203
  exact walkFork rfl rfl rfl z8_010201302032_ok rfl

private def z8_0102013020 : Tree := (fork (reject 1) z8_01020130201 (reject 2) z8_01020130203)
private theorem z8_0102013020_ok : walk 8 32 23 10 144516 z8_0102013020 = true := by
  unfold z8_0102013020
  exact walkFork rfl rfl z8_01020130201_ok rfl z8_01020130203_ok

private def z8_010201302102 : Tree := (fork (fork (reject 1) (seven 1601238233282) (reject 2) (seven 1324177187010)) (reject 3) (reject 1) (seven 1667774570690))
private theorem z8_010201302102_ok : walk 8 32 23 12 8795268 z8_010201302102 = true := by
  rfl

private def z8_010201302103 : Tree := (fork (seven 1599055093954) (seven 1324177187010) (seven 1601236132034) (reject 1))
private theorem z8_010201302103_ok : walk 8 32 23 12 12989572 z8_010201302103 = true := by
  rfl

private def z8_01020130210 : Tree := (fork (reject 1) (seven 1601202577602) z8_010201302102 z8_010201302103)
private theorem z8_01020130210_ok : walk 8 32 23 11 406660 z8_01020130210 = true := by
  unfold z8_01020130210
  exact walkFork rfl rfl rfl z8_010201302102_ok z8_010201302103_ok

private def z8_01020130212 : Tree := (fork (seven 1324177187010) (reject 2) (reject 1) (seven 1667774570690))
private theorem z8_01020130212_ok : walk 8 32 23 11 2503812 z8_01020130212 = true := by
  rfl

private def z8_01020130213 : Tree := (fork (seven 1599055093954) (seven 1324177187010) (seven 1601236132034) (reject 1))
private theorem z8_01020130213_ok : walk 8 32 23 11 3552388 z8_01020130213 = true := by
  rfl

private def z8_0102013021 : Tree := (fork z8_01020130210 (reject 1) z8_01020130212 z8_01020130213)
private theorem z8_0102013021_ok : walk 8 32 23 10 406660 z8_0102013021 = true := by
  unfold z8_0102013021
  exact walkFork rfl z8_01020130210_ok rfl z8_01020130212_ok z8_01020130213_ok

private def z8_01020130230 : Tree := (fork (reject 1) (seven 1599055093954) (reject 3) (fork (reject 2) (seven 1324177187010) (seven 1667774570690) (reject 1)))
private theorem z8_01020130230_ok : walk 8 32 23 11 930948 z8_01020130230 = true := by
  rfl

private def z8_010201302310 : Tree := (fork (reject 1) (seven 1601202577602) (seven 1601238229186) (seven 1324177187010))
private theorem z8_010201302310_ok : walk 8 32 23 12 1979524 z8_010201302310 = true := by
  rfl

private def z8_01020130231 : Tree := (fork z8_010201302310 (reject 1) (seven 1324177187010) (seven 1324177187010))
private theorem z8_01020130231_ok : walk 8 32 23 11 1979524 z8_01020130231 = true := by
  unfold z8_01020130231
  exact walkFork rfl z8_010201302310_ok rfl rfl rfl

private def z8_01020130232 : Tree := (fork (fork (reject 1) (seven 1601236132034) (seven 1324177187010) (seven 1324177187010)) (seven 1601202577602) (reject 1) (reject 2))
private theorem z8_01020130232_ok : walk 8 32 23 11 3028100 z8_01020130232 = true := by
  rfl

private def z8_0102013023 : Tree := (fork z8_01020130230 z8_01020130231 z8_01020130232 (reject 1))
private theorem z8_0102013023_ok : walk 8 32 23 10 930948 z8_0102013023 = true := by
  unfold z8_0102013023
  exact walkFork rfl z8_01020130230_ok z8_01020130231_ok z8_01020130232_ok rfl

private def z8_010201302 : Tree := (fork z8_0102013020 z8_0102013021 (reject 1) z8_0102013023)
private theorem z8_010201302_ok : walk 8 32 23 9 144516 z8_010201302 = true := by
  unfold z8_010201302
  exact walkFork rfl z8_0102013020_ok z8_0102013021_ok rfl z8_0102013023_ok

private def z8_010201303102 : Tree := (fork (seven 1324178235586) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_010201303102_ok : walk 8 32 23 12 8860804 z8_010201303102 = true := by
  rfl

private def z8_01020130310 : Tree := (fork (reject 1) (seven 1321962594498) z8_010201303102 (seven 1184523641026))
private theorem z8_01020130310_ok : walk 8 32 23 11 472196 z8_01020130310 = true := by
  unfold z8_01020130310
  exact walkFork rfl rfl rfl z8_010201303102_ok rfl

private def z8_01020130312 : Tree := (fork (seven 1184523641026) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020130312_ok : walk 8 32 23 11 2569348 z8_01020130312 = true := by
  rfl

private def z8_01020130313 : Tree := (fork (seven 1805213524162) (reject 2) (seven 1324110078146) (reject 1))
private theorem z8_01020130313_ok : walk 8 32 23 11 3617924 z8_01020130313 = true := by
  rfl

private def z8_0102013031 : Tree := (fork z8_01020130310 (reject 1) z8_01020130312 z8_01020130313)
private theorem z8_0102013031_ok : walk 8 32 23 10 472196 z8_0102013031 = true := by
  unfold z8_0102013031
  exact walkFork rfl z8_01020130310_ok rfl z8_01020130312_ok z8_01020130313_ok

private def z8_0102013032 : Tree := (fork (seven 1324110078146) (seven 1601203630274) (reject 1) (fork (seven 1598987985090) (seven 1184523641026) (reject 2) (reject 1)))
private theorem z8_0102013032_ok : walk 8 32 23 10 734340 z8_0102013032 = true := by
  rfl

private def z8_010201303 : Tree := (fork (reject 2) z8_0102013031 z8_0102013032 (reject 1))
private theorem z8_010201303_ok : walk 8 32 23 9 210052 z8_010201303 = true := by
  unfold z8_010201303
  exact walkFork rfl rfl z8_0102013031_ok z8_0102013032_ok rfl

private def z8_01020130 : Tree := (fork (reject 1) z8_010201301 z8_010201302 z8_010201303)
private theorem z8_01020130_ok : walk 8 32 23 8 13444 z8_01020130 = true := by
  unfold z8_01020130
  exact walkFork rfl rfl z8_010201301_ok z8_010201302_ok z8_010201303_ok

private def z8_01020131013 : Tree := (fork (fork (reject 1) (seven 1665559978178) (seven 1669922054338) (seven 1321962594498)) (reject 4) (seven 1321962594498) (reject 1))
private theorem z8_01020131013_ok : walk 8 32 23 11 3437700 z8_01020131013 = true := by
  rfl

private def z8_0102013101 : Tree := (fork (reject 2) (reject 1) (seven 1321962594498) z8_01020131013)
private theorem z8_0102013101_ok : walk 8 32 23 10 291972 z8_0102013101 = true := by
  unfold z8_0102013101
  exact walkFork rfl rfl rfl rfl z8_01020131013_ok

private def z8_010201310201 : Tree := (fork (seven 1807362056386) (reject 1) (seven 1324178235586) (reject 6))
private theorem z8_010201310201_ok : walk 8 32 23 12 4748420 z8_010201310201 = true := by
  rfl

private def z8_010201310203 : Tree := (fork (seven 1667774570690) (seven 1184523641026) (seven 1324110078146) (reject 1))
private theorem z8_010201310203_ok : walk 8 32 23 12 13137028 z8_010201310203 = true := by
  rfl

private def z8_01020131020 : Tree := (fork (reject 1) z8_010201310201 (reject 2) z8_010201310203)
private theorem z8_01020131020_ok : walk 8 32 23 11 554116 z8_01020131020 = true := by
  unfold z8_01020131020
  exact walkFork rfl rfl z8_010201310201_ok rfl z8_010201310203_ok

private def z8_01020131021 : Tree := (fork (fork (reject 1) (seven 1321962594498) (reject 3) (seven 1805146415298)) (reject 1) (seven 1184523641026) (seven 1812729716930))
private theorem z8_01020131021_ok : walk 8 32 23 11 1602692 z8_01020131021 = true := by
  rfl

private def z8_01020131023 : Tree := (fork (seven 1805213524162) (seven 1184523641026) (seven 1667707461826) (reject 1))
private theorem z8_01020131023_ok : walk 8 32 23 11 3699844 z8_01020131023 = true := by
  rfl

private def z8_0102013102 : Tree := (fork z8_01020131020 z8_01020131021 (reject 1) z8_01020131023)
private theorem z8_0102013102_ok : walk 8 32 23 10 554116 z8_0102013102 = true := by
  unfold z8_0102013102
  exact walkFork rfl z8_01020131020_ok z8_01020131021_ok rfl z8_01020131023_ok

private def z8_010201310301 : Tree := (fork (seven 1807362056386) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_010201310301_ok : walk 8 32 23 12 5010564 z8_010201310301 = true := by
  rfl

private def z8_010201310302 : Tree := (fork (seven 1324177187010) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_010201310302_ok : walk 8 32 23 12 9204868 z8_010201310302 = true := by
  rfl

private def z8_01020131030 : Tree := (fork (reject 1) z8_010201310301 z8_010201310302 (reject 2))
private theorem z8_01020131030_ok : walk 8 32 23 11 816260 z8_01020131030 = true := by
  unfold z8_01020131030
  exact walkFork rfl rfl z8_010201310301_ok z8_010201310302_ok rfl

private def z8_01020131031 : Tree := (fork (reject 3) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020131031_ok : walk 8 32 23 11 1864836 z8_01020131031 = true := by
  rfl

private def z8_01020131032 : Tree := (fork (seven 1324110078146) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020131032_ok : walk 8 32 23 11 2913412 z8_01020131032 = true := by
  rfl

private def z8_0102013103 : Tree := (fork z8_01020131030 z8_01020131031 z8_01020131032 (reject 1))
private theorem z8_0102013103_ok : walk 8 32 23 10 816260 z8_0102013103 = true := by
  unfold z8_0102013103
  exact walkFork rfl z8_01020131030_ok z8_01020131031_ok z8_01020131032_ok rfl

private def z8_010201310 : Tree := (fork (reject 1) z8_0102013101 z8_0102013102 z8_0102013103)
private theorem z8_010201310_ok : walk 8 32 23 9 29828 z8_010201310 = true := by
  unfold z8_010201310
  exact walkFork rfl rfl z8_0102013101_ok z8_0102013102_ok z8_0102013103_ok

private def z8_01020131201 : Tree := (fork (fork (reject 1) (reject 2) (seven 1324178239875) (seven 1184523641026)) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020131201_ok : walk 8 32 23 11 1209476 z8_01020131201 = true := by
  rfl

private def z8_01020131202 : Tree := (fork (reject 2) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020131202_ok : walk 8 32 23 11 2258052 z8_01020131202 = true := by
  rfl

private def z8_01020131203 : Tree := (fork (seven 1184523641026) (seven 1184523641026) (seven 1324110078146) (reject 1))
private theorem z8_01020131203_ok : walk 8 32 23 11 3306628 z8_01020131203 = true := by
  rfl

private def z8_0102013120 : Tree := (fork (reject 1) z8_01020131201 z8_01020131202 z8_01020131203)
private theorem z8_0102013120_ok : walk 8 32 23 10 160900 z8_0102013120 = true := by
  unfold z8_0102013120
  exact walkFork rfl rfl z8_01020131201_ok z8_01020131202_ok z8_01020131203_ok

private def z8_010201312102 : Tree := (fork (seven 1324178239682) (seven 1184523641026) (reject 1) (seven 1184523641026))
private theorem z8_010201312102_ok : walk 8 32 23 12 8811652 z8_010201312102 = true := by
  rfl

private def z8_01020131210 : Tree := (fork (reject 1) (seven 1321962594498) z8_010201312102 (seven 1805146415298))
private theorem z8_01020131210_ok : walk 8 32 23 11 423044 z8_01020131210 = true := by
  unfold z8_01020131210
  exact walkFork rfl rfl rfl z8_010201312102_ok rfl

private def z8_01020131213 : Tree := (fork (seven 1805213524162) (seven 1184523641026) (seven 1324110078146) (reject 1))
private theorem z8_01020131213_ok : walk 8 32 23 11 3568772 z8_01020131213 = true := by
  rfl

private def z8_0102013121 : Tree := (fork z8_01020131210 (reject 1) (reject 2) z8_01020131213)
private theorem z8_0102013121_ok : walk 8 32 23 10 423044 z8_0102013121 = true := by
  unfold z8_0102013121
  exact walkFork rfl z8_01020131210_ok rfl rfl z8_01020131213_ok

private def z8_01020131230 : Tree := (fork (reject 1) (seven 1184523641026) (seven 1667774570690) (seven 1184523641026))
private theorem z8_01020131230_ok : walk 8 32 23 11 947332 z8_01020131230 = true := by
  rfl

private def z8_01020131231 : Tree := (fork (fork (reject 1) (seven 1321962594498) (seven 1324178235586) (seven 1184523641026)) (reject 1) (reject 3) (seven 1184523641026))
private theorem z8_01020131231_ok : walk 8 32 23 11 1995908 z8_01020131231 = true := by
  rfl

private def z8_01020131232 : Tree := (fork (seven 1324110078146) (seven 1321962594498) (reject 1) (reject 2))
private theorem z8_01020131232_ok : walk 8 32 23 11 3044484 z8_01020131232 = true := by
  rfl

private def z8_0102013123 : Tree := (fork z8_01020131230 z8_01020131231 z8_01020131232 (reject 1))
private theorem z8_0102013123_ok : walk 8 32 23 10 947332 z8_0102013123 = true := by
  unfold z8_0102013123
  exact walkFork rfl z8_01020131230_ok z8_01020131231_ok z8_01020131232_ok rfl

private def z8_010201312 : Tree := (fork z8_0102013120 z8_0102013121 (reject 1) z8_0102013123)
private theorem z8_010201312_ok : walk 8 32 23 9 160900 z8_010201312 = true := by
  unfold z8_010201312
  exact walkFork rfl z8_0102013120_ok z8_0102013121_ok rfl z8_0102013123_ok

private def z8_01020131 : Tree := (fork z8_010201310 (reject 1) z8_010201312 (reject 2))
private theorem z8_01020131_ok : walk 8 32 23 8 29828 z8_01020131 = true := by
  unfold z8_01020131
  exact walkFork rfl z8_010201310_ok rfl z8_010201312_ok rfl

private def z8_010201320102 : Tree := (fork (fork (reject 1) (seven 1601237184899) (reject 2) (seven 1324110078146)) (seven 1601135468738) (reject 1) (seven 1667707461826))
private theorem z8_010201320102_ok : walk 8 32 23 12 8696964 z8_010201320102 = true := by
  rfl

private def z8_01020132010 : Tree := (fork (reject 1) (reject 2) z8_010201320102 (seven 1805146415298))
private theorem z8_01020132010_ok : walk 8 32 23 11 308356 z8_01020132010 = true := by
  unfold z8_01020132010
  exact walkFork rfl rfl rfl z8_010201320102_ok rfl

private def z8_01020132012 : Tree := (fork (seven 1324110078146) (seven 1601135468738) (reject 1) (seven 1667707461826))
private theorem z8_01020132012_ok : walk 8 32 23 11 2405508 z8_01020132012 = true := by
  rfl

private def z8_0102013201 : Tree := (fork z8_01020132010 (reject 1) z8_01020132012 (reject 4))
private theorem z8_0102013201_ok : walk 8 32 23 10 308356 z8_0102013201 = true := by
  unfold z8_0102013201
  exact walkFork rfl z8_01020132010_ok rfl z8_01020132012_ok rfl

private def z8_0102013202 : Tree := (fork (reject 2) (seven 1601203630274) (reject 1) (fork (seven 1184523641026) (seven 1184523641026) (seven 1324110078146) (reject 1)))
private theorem z8_0102013202_ok : walk 8 32 23 10 570500 z8_0102013202 = true := by
  rfl

private def z8_01020132030 : Tree := (fork (reject 1) (seven 1599056146818) (seven 1324177187010) (reject 2))
private theorem z8_01020132030_ok : walk 8 32 23 11 832644 z8_01020132030 = true := by
  rfl

private def z8_01020132031 : Tree := (fork (seven 1807362056386) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020132031_ok : walk 8 32 23 11 1881220 z8_01020132031 = true := by
  rfl

private def z8_01020132032 : Tree := (fork (reject 3) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020132032_ok : walk 8 32 23 11 2929796 z8_01020132032 = true := by
  rfl

private def z8_0102013203 : Tree := (fork z8_01020132030 z8_01020132031 z8_01020132032 (reject 1))
private theorem z8_0102013203_ok : walk 8 32 23 10 832644 z8_0102013203 = true := by
  unfold z8_0102013203
  exact walkFork rfl z8_01020132030_ok z8_01020132031_ok z8_01020132032_ok rfl

private def z8_010201320 : Tree := (fork (reject 1) z8_0102013201 z8_0102013202 z8_0102013203)
private theorem z8_010201320_ok : walk 8 32 23 9 46212 z8_010201320 = true := by
  unfold z8_010201320
  exact walkFork rfl rfl z8_0102013201_ok z8_0102013202_ok z8_0102013203_ok

private def z8_01020132102 : Tree := (fork (seven 1324178239682) (seven 1321962594498) (reject 1) (seven 1667707461826))
private theorem z8_01020132102_ok : walk 8 32 23 11 2208900 z8_01020132102 = true := by
  rfl

private def z8_01020132103 : Tree := (fork (fork (reject 1) (seven 1184523641026) (seven 1324177187010) (reject 2)) (seven 1321962594498) (seven 1324110078146) (reject 1))
private theorem z8_01020132103_ok : walk 8 32 23 11 3257476 z8_01020132103 = true := by
  rfl

private def z8_0102013210 : Tree := (fork (reject 1) (seven 1321962594498) z8_01020132102 z8_01020132103)
private theorem z8_0102013210_ok : walk 8 32 23 10 111748 z8_0102013210 = true := by
  unfold z8_0102013210
  exact walkFork rfl rfl rfl z8_01020132102_ok z8_01020132103_ok

private def z8_0102013212 : Tree := (fork (seven 1321962594498) (reject 2) (reject 1) (fork (seven 1184523641026) (seven 1184523641026) (seven 1324110078146) (reject 1)))
private theorem z8_0102013212_ok : walk 8 32 23 10 636036 z8_0102013212 = true := by
  rfl

private def z8_01020132130 : Tree := (fork (reject 1) (seven 1596840501442) (seven 1324177187010) (seven 1184523641026))
private theorem z8_01020132130_ok : walk 8 32 23 11 898180 z8_01020132130 = true := by
  rfl

private def z8_01020132131 : Tree := (fork (seven 1601203626178) (reject 1) (seven 1184523641026) (reject 2))
private theorem z8_01020132131_ok : walk 8 32 23 11 1946756 z8_01020132131 = true := by
  rfl

private def z8_0102013213 : Tree := (fork z8_01020132130 z8_01020132131 (reject 3) (reject 1))
private theorem z8_0102013213_ok : walk 8 32 23 10 898180 z8_0102013213 = true := by
  unfold z8_0102013213
  exact walkFork rfl z8_01020132130_ok z8_01020132131_ok rfl rfl

private def z8_010201321 : Tree := (fork z8_0102013210 (reject 1) z8_0102013212 z8_0102013213)
private theorem z8_010201321_ok : walk 8 32 23 9 111748 z8_010201321 = true := by
  unfold z8_010201321
  exact walkFork rfl z8_0102013210_ok rfl z8_0102013212_ok z8_0102013213_ok

private def z8_01020132301 : Tree := (fork (fork (reject 1) (reject 2) (seven 1667775623554) (seven 1184523641026)) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020132301_ok : walk 8 32 23 11 1291396 z8_01020132301 = true := by
  rfl

private def z8_01020132302 : Tree := (fork (seven 1324177187010) (seven 1601203630274) (reject 1) (seven 1184523641026))
private theorem z8_01020132302_ok : walk 8 32 23 11 2339972 z8_01020132302 = true := by
  rfl

private def z8_01020132303 : Tree := (fork (reject 2) (seven 1184523641026) (seven 1324110078146) (reject 1))
private theorem z8_01020132303_ok : walk 8 32 23 11 3388548 z8_01020132303 = true := by
  rfl

private def z8_0102013230 : Tree := (fork (reject 1) z8_01020132301 z8_01020132302 z8_01020132303)
private theorem z8_0102013230_ok : walk 8 32 23 10 242820 z8_0102013230 = true := by
  unfold z8_0102013230
  exact walkFork rfl rfl z8_01020132301_ok z8_01020132302_ok z8_01020132303_ok

private def z8_010201323102 : Tree := (fork (seven 1324178235586) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_010201323102_ok : walk 8 32 23 12 8893572 z8_010201323102 = true := by
  rfl

private def z8_01020132310 : Tree := (fork (reject 1) (seven 1321962594498) z8_010201323102 (seven 1184523641026))
private theorem z8_01020132310_ok : walk 8 32 23 11 504964 z8_01020132310 = true := by
  unfold z8_01020132310
  exact walkFork rfl rfl rfl z8_010201323102_ok rfl

private def z8_01020132312 : Tree := (fork (seven 1184523641026) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020132312_ok : walk 8 32 23 11 2602116 z8_01020132312 = true := by
  rfl

private def z8_01020132313 : Tree := (fork (seven 2011371954370) (reject 2) (seven 1324110078146) (reject 1))
private theorem z8_01020132313_ok : walk 8 32 23 11 3650692 z8_01020132313 = true := by
  rfl

private def z8_0102013231 : Tree := (fork z8_01020132310 (reject 1) z8_01020132312 z8_01020132313)
private theorem z8_0102013231_ok : walk 8 32 23 10 504964 z8_0102013231 = true := by
  unfold z8_0102013231
  exact walkFork rfl z8_01020132310_ok rfl z8_01020132312_ok z8_01020132313_ok

private def z8_010201323 : Tree := (fork z8_0102013230 z8_0102013231 (reject 2) (reject 1))
private theorem z8_010201323_ok : walk 8 32 23 9 242820 z8_010201323 = true := by
  unfold z8_010201323
  exact walkFork rfl z8_0102013230_ok z8_0102013231_ok rfl rfl

private def z8_01020132 : Tree := (fork z8_010201320 z8_010201321 (reject 1) z8_010201323)
private theorem z8_01020132_ok : walk 8 32 23 8 46212 z8_01020132 = true := by
  unfold z8_01020132
  exact walkFork rfl z8_010201320_ok z8_010201321_ok rfl z8_010201323_ok

private def z8_0102013 : Tree := (fork z8_01020130 z8_01020131 z8_01020132 (reject 1))
private theorem z8_0102013_ok : walk 8 32 23 7 13444 z8_0102013 = true := by
  unfold z8_0102013
  exact walkFork rfl z8_01020130_ok z8_01020131_ok z8_01020132_ok rfl

private def z8_010201 : Tree := (fork z8_0102010 (reject 1) z8_0102012 z8_0102013)
private theorem z8_010201_ok : walk 8 32 23 6 1156 z8_010201 = true := by
  unfold z8_010201
  exact walkFork rfl z8_0102010_ok rfl z8_0102012_ok z8_0102013_ok

private def z8_0102030102010 : Tree := (fork (reject 1) (reject 2) (reject 4) (fork (fork (reject 1) (seven 2084387451266) (seven 1461617193346) (reject 2)) (seven 1461617193346) (seven 1461617193346) (reject 1)))
private theorem z8_0102030102010_ok : walk 8 32 23 13 4738180 z8_0102030102010 = true := by
  rfl

private def z8_010203010201 : Tree := (fork z8_0102030102010 (reject 1) (seven 1461617193346) (seven 1805214577026))
private theorem z8_010203010201_ok : walk 8 32 23 12 4738180 z8_010203010201 = true := by
  unfold z8_010203010201
  exact walkFork rfl z8_0102030102010_ok rfl rfl rfl

private def z8_01020301020 : Tree := (fork (reject 1) z8_010203010201 (reject 2) (reject 6))
private theorem z8_01020301020_ok : walk 8 32 23 11 543876 z8_01020301020 = true := by
  unfold z8_01020301020
  exact walkFork rfl rfl z8_010203010201_ok rfl rfl

private def z8_010203010210 : Tree := (fork (reject 1) (seven 1184523641026) (reject 3) (fork (seven 1459401547970) (seven 1459401547970) (seven 2359197196482) (reject 1)))
private theorem z8_010203010210_ok : walk 8 32 23 12 1592452 z8_010203010210 = true := by
  rfl

private def z8_010203010213 : Tree := (fork (seven 1805213524162) (seven 1184523641026) (seven 1459401547970) (reject 1))
private theorem z8_010203010213_ok : walk 8 32 23 12 14175364 z8_010203010213 = true := by
  rfl

private def z8_01020301021 : Tree := (fork z8_010203010210 (reject 1) (seven 1184523641026) z8_010203010213)
private theorem z8_01020301021_ok : walk 8 32 23 11 1592452 z8_01020301021 = true := by
  unfold z8_01020301021
  exact walkFork rfl z8_010203010210_ok rfl rfl z8_010203010213_ok

private def z8_010203010231 : Tree := (fork (seven 1461617189058) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_010203010231_ok : walk 8 32 23 12 7883908 z8_010203010231 = true := by
  rfl

private def z8_01020301023 : Tree := (fork (seven 1461616140482) z8_010203010231 (seven 1461549031618) (reject 1))
private theorem z8_01020301023_ok : walk 8 32 23 11 3689604 z8_01020301023 = true := by
  unfold z8_01020301023
  exact walkFork rfl rfl z8_010203010231_ok rfl rfl

private def z8_0102030102 : Tree := (fork z8_01020301020 z8_01020301021 (reject 1) z8_01020301023)
private theorem z8_0102030102_ok : walk 8 32 23 10 543876 z8_0102030102 = true := by
  unfold z8_0102030102
  exact walkFork rfl z8_01020301020_ok z8_01020301021_ok rfl z8_01020301023_ok

private def z8_0102030103020 : Tree := (fork (reject 1) (seven 2077876838594) (reject 2) (fork (seven 1809508491458) (seven 1459401547970) (seven 1459401547970) (reject 1)))
private theorem z8_0102030103020_ok : walk 8 32 23 13 9194628 z8_0102030103020 = true := by
  rfl

private def z8_010203010302 : Tree := (fork z8_0102030103020 (seven 1459401547970) (reject 1) (seven 1459401547970))
private theorem z8_010203010302_ok : walk 8 32 23 12 9194628 z8_010203010302 = true := by
  unfold z8_010203010302
  exact walkFork rfl z8_0102030103020_ok rfl rfl rfl

private def z8_01020301030 : Tree := (fork (reject 1) (reject 4) z8_010203010302 (reject 2))
private theorem z8_01020301030_ok : walk 8 32 23 11 806020 z8_01020301030 = true := by
  unfold z8_01020301030
  exact walkFork rfl rfl rfl z8_010203010302_ok rfl

private def z8_010203010310 : Tree := (fork (reject 1) (seven 1184523641026) (seven 1809509540034) (reject 3))
private theorem z8_010203010310_ok : walk 8 32 23 12 1854596 z8_010203010310 = true := by
  rfl

private def z8_010203010313 : Tree := (fork (seven 1802998931650) (reject 2) (seven 1184523641026) (reject 1))
private theorem z8_010203010313_ok : walk 8 32 23 12 14437508 z8_010203010313 = true := by
  rfl

private def z8_01020301031 : Tree := (fork z8_010203010310 (reject 1) (seven 1184523641026) z8_010203010313)
private theorem z8_01020301031_ok : walk 8 32 23 11 1854596 z8_01020301031 = true := by
  unfold z8_01020301031
  exact walkFork rfl z8_010203010310_ok rfl rfl z8_010203010313_ok

private def z8_010203010320 : Tree := (fork (reject 1) (seven 2077876838594) (seven 1184523641026) (seven 1461549031618))
private theorem z8_010203010320_ok : walk 8 32 23 12 2903172 z8_010203010320 = true := by
  rfl

private def z8_01020301032 : Tree := (fork z8_010203010320 (seven 1802998931650) (reject 1) (seven 1184523641026))
private theorem z8_01020301032_ok : walk 8 32 23 11 2903172 z8_01020301032 = true := by
  unfold z8_01020301032
  exact walkFork rfl z8_010203010320_ok rfl rfl rfl

private def z8_0102030103 : Tree := (fork z8_01020301030 z8_01020301031 z8_01020301032 (reject 1))
private theorem z8_0102030103_ok : walk 8 32 23 10 806020 z8_0102030103 = true := by
  unfold z8_0102030103
  exact walkFork rfl z8_01020301030_ok z8_01020301031_ok z8_01020301032_ok rfl

private def z8_010203010 : Tree := (fork (reject 1) (reject 2) z8_0102030102 z8_0102030103)
private theorem z8_010203010_ok : walk 8 32 23 9 19588 z8_010203010 = true := by
  unfold z8_010203010
  exact walkFork rfl rfl rfl z8_0102030102_ok z8_0102030103_ok

private def z8_01020301201 : Tree := (fork (fork (reject 1) (reject 2) (seven 1461617193347) (seven 1459401547970)) (reject 1) (reject 3) (seven 1184523641026))
private theorem z8_01020301201_ok : walk 8 32 23 11 1199236 z8_01020301201 = true := by
  rfl

private def z8_01020301202 : Tree := (fork (reject 2) (seven 1459401547970) (reject 1) (seven 1184523641026))
private theorem z8_01020301202_ok : walk 8 32 23 11 2247812 z8_01020301202 = true := by
  rfl

private def z8_01020301203 : Tree := (fork (seven 1184523641026) (seven 1184523641026) (seven 1461549031618) (reject 1))
private theorem z8_01020301203_ok : walk 8 32 23 11 3296388 z8_01020301203 = true := by
  rfl

private def z8_0102030120 : Tree := (fork (reject 1) z8_01020301201 z8_01020301202 z8_01020301203)
private theorem z8_0102030120_ok : walk 8 32 23 10 150660 z8_0102030120 = true := by
  unfold z8_0102030120
  exact walkFork rfl rfl z8_01020301201_ok z8_01020301202_ok z8_01020301203_ok

private def z8_010203012102 : Tree := (fork (fork (reject 1) (seven 1184523641026) (reject 2) (seven 1461617193154)) (seven 1184523641026) (reject 1) (seven 1184523641026))
private theorem z8_010203012102_ok : walk 8 32 23 12 8801412 z8_010203012102 = true := by
  rfl

private def z8_010203012103 : Tree := (fork (seven 1459401547970) (seven 1184523641026) (seven 1461549031618) (reject 1))
private theorem z8_010203012103_ok : walk 8 32 23 12 12995716 z8_010203012103 = true := by
  rfl

private def z8_01020301210 : Tree := (fork (reject 1) (seven 1802998931650) z8_010203012102 z8_010203012103)
private theorem z8_01020301210_ok : walk 8 32 23 11 412804 z8_01020301210 = true := by
  unfold z8_01020301210
  exact walkFork rfl rfl rfl z8_010203012102_ok z8_010203012103_ok

private def z8_01020301213 : Tree := (fork (seven 1736494047426) (seven 1184523641026) (seven 1736426938562) (reject 1))
private theorem z8_01020301213_ok : walk 8 32 23 11 3558532 z8_01020301213 = true := by
  rfl

private def z8_0102030121 : Tree := (fork z8_01020301210 (reject 1) (reject 2) z8_01020301213)
private theorem z8_0102030121_ok : walk 8 32 23 10 412804 z8_0102030121 = true := by
  unfold z8_0102030121
  exact walkFork rfl z8_01020301210_ok rfl rfl z8_01020301213_ok

private def z8_01020301230 : Tree := (fork (reject 1) (seven 1184523641026) (seven 1461616140482) (seven 1184523641026))
private theorem z8_01020301230_ok : walk 8 32 23 11 937092 z8_01020301230 = true := by
  rfl

private def z8_010203012310 : Tree := (fork (reject 1) (seven 1184523641026) (seven 1461617189058) (seven 1459401547970))
private theorem z8_010203012310_ok : walk 8 32 23 12 1985668 z8_010203012310 = true := by
  rfl

private def z8_01020301231 : Tree := (fork z8_010203012310 (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020301231_ok : walk 8 32 23 11 1985668 z8_01020301231 = true := by
  unfold z8_01020301231
  exact walkFork rfl z8_010203012310_ok rfl rfl rfl

private def z8_01020301232 : Tree := (fork (seven 1461549031618) (seven 1802998931650) (reject 1) (reject 2))
private theorem z8_01020301232_ok : walk 8 32 23 11 3034244 z8_01020301232 = true := by
  rfl

private def z8_0102030123 : Tree := (fork z8_01020301230 z8_01020301231 z8_01020301232 (reject 1))
private theorem z8_0102030123_ok : walk 8 32 23 10 937092 z8_0102030123 = true := by
  unfold z8_0102030123
  exact walkFork rfl z8_01020301230_ok z8_01020301231_ok z8_01020301232_ok rfl

private def z8_010203012 : Tree := (fork z8_0102030120 z8_0102030121 (reject 1) z8_0102030123)
private theorem z8_010203012_ok : walk 8 32 23 9 150660 z8_010203012 = true := by
  unfold z8_010203012
  exact walkFork rfl z8_0102030120_ok z8_0102030121_ok rfl z8_0102030123_ok

private def z8_010203013020 : Tree := (fork (reject 1) (seven 2077876838594) (reject 2) (fork (seven 1736494047426) (seven 1805213524162) (seven 1736494047426) (reject 1)))
private theorem z8_010203013020_ok : walk 8 32 23 12 2313348 z8_010203013020 = true := by
  rfl

private def z8_010203013021 : Tree := (fork (seven 2364634067138) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_010203013021_ok : walk 8 32 23 12 6507652 z8_010203013021 = true := by
  rfl

private def z8_010203013023 : Tree := (fork (seven 1184523641026) (seven 1184523641026) (seven 1736426938562) (reject 1))
private theorem z8_010203013023_ok : walk 8 32 23 12 14896260 z8_010203013023 = true := by
  rfl

private def z8_01020301302 : Tree := (fork z8_010203013020 z8_010203013021 (reject 1) z8_010203013023)
private theorem z8_01020301302_ok : walk 8 32 23 11 2313348 z8_01020301302 = true := by
  unfold z8_01020301302
  exact walkFork rfl z8_010203013020_ok z8_010203013021_ok rfl z8_010203013023_ok

private def z8_01020301303 : Tree := (fork (reject 2) (seven 1184523641026) (seven 1736426938562) (reject 1))
private theorem z8_01020301303_ok : walk 8 32 23 11 3361924 z8_01020301303 = true := by
  rfl

private def z8_0102030130 : Tree := (fork (reject 1) (reject 3) z8_01020301302 z8_01020301303)
private theorem z8_0102030130_ok : walk 8 32 23 10 216196 z8_0102030130 = true := by
  unfold z8_0102030130
  exact walkFork rfl rfl rfl z8_01020301302_ok z8_01020301303_ok

private def z8_0102030131020 : Tree := (fork (reject 1) (seven 1184523641026) (reject 2) (fork (seven 1736495096002) (seven 1184523641026) (seven 1184523641026) (reject 1)))
private theorem z8_0102030131020_ok : walk 8 32 23 13 8866948 z8_0102030131020 = true := by
  rfl

private def z8_010203013102 : Tree := (fork z8_0102030131020 (seven 1802998931650) (reject 1) (seven 1184523641026))
private theorem z8_010203013102_ok : walk 8 32 23 12 8866948 z8_010203013102 = true := by
  unfold z8_010203013102
  exact walkFork rfl z8_0102030131020_ok rfl rfl rfl

private def z8_010203013103 : Tree := (fork (seven 1802998931650) (seven 1184523641026) (seven 1736426938562) (reject 1))
private theorem z8_010203013103_ok : walk 8 32 23 12 13061252 z8_010203013103 = true := by
  rfl

private def z8_01020301310 : Tree := (fork (reject 1) (seven 1802998931650) z8_010203013102 z8_010203013103)
private theorem z8_01020301310_ok : walk 8 32 23 11 478340 z8_01020301310 = true := by
  unfold z8_01020301310
  exact walkFork rfl rfl rfl z8_010203013102_ok z8_010203013103_ok

private def z8_01020301312 : Tree := (fork (seven 1184523641026) (seven 1802998931650) (reject 1) (seven 1184523641026))
private theorem z8_01020301312_ok : walk 8 32 23 11 2575492 z8_01020301312 = true := by
  rfl

private def z8_0102030131 : Tree := (fork z8_01020301310 (reject 1) z8_01020301312 (reject 2))
private theorem z8_0102030131_ok : walk 8 32 23 10 478340 z8_0102030131 = true := by
  unfold z8_0102030131
  exact walkFork rfl z8_01020301310_ok rfl z8_01020301312_ok rfl

private def z8_010203013201 : Tree := (fork (fork (reject 1) (reject 2) (seven 1184523641026) (seven 1734279454914)) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_010203013201_ok : walk 8 32 23 12 4934788 z8_010203013201 = true := by
  rfl

private def z8_010203013203 : Tree := (fork (seven 1736426938562) (seven 1802998931650) (seven 1184523641026) (reject 1))
private theorem z8_010203013203_ok : walk 8 32 23 12 13323396 z8_010203013203 = true := by
  rfl

private def z8_01020301320 : Tree := (fork (reject 1) z8_010203013201 (seven 1736426938562) z8_010203013203)
private theorem z8_01020301320_ok : walk 8 32 23 11 740484 z8_01020301320 = true := by
  unfold z8_01020301320
  exact walkFork rfl rfl z8_010203013201_ok rfl z8_010203013203_ok

private def z8_010203013210 : Tree := (fork (reject 1) (seven 1184523641026) (seven 1736495100098) (seven 1734279454914))
private theorem z8_010203013210_ok : walk 8 32 23 12 1789060 z8_010203013210 = true := by
  rfl

private def z8_01020301321 : Tree := (fork z8_010203013210 (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020301321_ok : walk 8 32 23 11 1789060 z8_01020301321 = true := by
  unfold z8_01020301321
  exact walkFork rfl z8_010203013210_ok rfl rfl rfl

private def z8_01020301323 : Tree := (fork (seven 1736426938562) (seven 1184523641026) (reject 2) (reject 1))
private theorem z8_01020301323_ok : walk 8 32 23 11 3886212 z8_01020301323 = true := by
  rfl

private def z8_0102030132 : Tree := (fork z8_01020301320 z8_01020301321 (reject 1) z8_01020301323)
private theorem z8_0102030132_ok : walk 8 32 23 10 740484 z8_0102030132 = true := by
  unfold z8_0102030132
  exact walkFork rfl z8_01020301320_ok z8_01020301321_ok rfl z8_01020301323_ok

private def z8_010203013 : Tree := (fork z8_0102030130 z8_0102030131 z8_0102030132 (reject 1))
private theorem z8_010203013_ok : walk 8 32 23 9 216196 z8_010203013 = true := by
  unfold z8_010203013
  exact walkFork rfl z8_0102030130_ok z8_0102030131_ok z8_0102030132_ok rfl

private def z8_01020301 : Tree := (fork z8_010203010 (reject 1) z8_010203012 z8_010203013)
private theorem z8_01020301_ok : walk 8 32 23 8 19588 z8_01020301 = true := by
  unfold z8_01020301
  exact walkFork rfl z8_010203010_ok rfl z8_010203012_ok z8_010203013_ok

private def z8_010203020102030 : Tree := (fork (reject 1) (fork (seven 2015702577539) (reject 1) (seven 2428019437955) (seven 2015702577539)) (reject 8) (reject 2))
private theorem z8_010203020102030_ok : walk 8 32 23 15 210013316 z8_010203020102030 = true := by
  rfl

private def z8_01020302010203 : Tree := (fork z8_010203020102030 (seven 1461616140482) (seven 1461616140482) (reject 1))
private theorem z8_01020302010203_ok : walk 8 32 23 14 210013316 z8_01020302010203 = true := by
  unfold z8_01020302010203
  exact walkFork rfl z8_010203020102030_ok rfl rfl rfl

private def z8_0102030201020 : Tree := (fork (reject 1) (reject 4) (reject 2) z8_01020302010203)
private theorem z8_0102030201020_ok : walk 8 32 23 13 8686724 z8_0102030201020 = true := by
  unfold z8_0102030201020
  exact walkFork rfl rfl rfl rfl z8_01020302010203_ok

private def z8_0102030201021 : Tree := (fork (seven 2015666921666) (reject 1) (seven 1461616140482) (seven 1736494047426))
private theorem z8_0102030201021_ok : walk 8 32 23 13 25463940 z8_0102030201021 = true := by
  rfl

private def z8_010203020102 : Tree := (fork z8_0102030201020 z8_0102030201021 (reject 1) (seven 1461616140482))
private theorem z8_010203020102_ok : walk 8 32 23 12 8686724 z8_010203020102 = true := by
  unfold z8_010203020102
  exact walkFork rfl z8_0102030201020_ok z8_0102030201021_ok rfl rfl

private def z8_010203020103 : Tree := (fork (seven 1740789014722) (seven 2423688814786) (seven 1740822569154) (reject 1))
private theorem z8_010203020103_ok : walk 8 32 23 12 12881028 z8_010203020103 = true := by
  rfl

private def z8_01020302010 : Tree := (fork (reject 1) (reject 2) z8_010203020102 z8_010203020103)
private theorem z8_01020302010_ok : walk 8 32 23 11 298116 z8_01020302010 = true := by
  unfold z8_01020302010
  exact walkFork rfl rfl rfl z8_010203020102_ok z8_010203020103_ok

private def z8_010203020120 : Tree := (fork (reject 1) (reject 3) (seven 1461616140482) (seven 1461616140482))
private theorem z8_010203020120_ok : walk 8 32 23 12 2395268 z8_010203020120 = true := by
  rfl

private def z8_01020302012102 : Tree := (fork (seven 2423688814786) (seven 1461616140482) (reject 1) (seven 1461616140482))
private theorem z8_01020302012102_ok : walk 8 32 23 14 140807300 z8_01020302012102 = true := by
  rfl

private def z8_0102030201210 : Tree := (fork (reject 1) (seven 1461616140482) z8_01020302012102 (seven 1740789014722))
private theorem z8_0102030201210_ok : walk 8 32 23 13 6589572 z8_0102030201210 = true := by
  unfold z8_0102030201210
  exact walkFork rfl rfl rfl z8_01020302012102_ok rfl

private def z8_010203020121 : Tree := (fork z8_0102030201210 (reject 1) (reject 2) (seven 1736494047426))
private theorem z8_010203020121_ok : walk 8 32 23 12 6589572 z8_010203020121 = true := by
  unfold z8_010203020121
  exact walkFork rfl z8_0102030201210_ok rfl rfl rfl

private def z8_01020302012 : Tree := (fork z8_010203020120 z8_010203020121 (reject 1) (seven 1461616140482))
private theorem z8_01020302012_ok : walk 8 32 23 11 2395268 z8_01020302012 = true := by
  unfold z8_01020302012
  exact walkFork rfl z8_010203020120_ok z8_010203020121_ok rfl rfl

private def z8_010203020131 : Tree := (fork (fork (reject 1) (seven 1736494047426) (seven 2423688814786) (seven 2019961888962)) (reject 1) (seven 1736494047426) (reject 2))
private theorem z8_010203020131_ok : walk 8 32 23 12 7638148 z8_010203020131 = true := by
  rfl

private def z8_0102030201321 : Tree := (fork (seven 2011371954370) (reject 1) (seven 1736494047426) (seven 1736494047426))
private theorem z8_0102030201321_ok : walk 8 32 23 13 28609668 z8_0102030201321 = true := by
  rfl

private def z8_010203020132 : Tree := (fork (seven 2019995443394) z8_0102030201321 (reject 1) (seven 1736494047426))
private theorem z8_010203020132_ok : walk 8 32 23 12 11832452 z8_010203020132 = true := by
  unfold z8_010203020132
  exact walkFork rfl rfl z8_0102030201321_ok rfl rfl

private def z8_01020302013 : Tree := (fork (seven 1736494047426) z8_010203020131 z8_010203020132 (reject 1))
private theorem z8_01020302013_ok : walk 8 32 23 11 3443844 z8_01020302013 = true := by
  unfold z8_01020302013
  exact walkFork rfl rfl z8_010203020131_ok z8_010203020132_ok rfl

private def z8_0102030201 : Tree := (fork z8_01020302010 (reject 1) z8_01020302012 z8_01020302013)
private theorem z8_0102030201_ok : walk 8 32 23 10 298116 z8_0102030201 = true := by
  unfold z8_0102030201
  exact walkFork rfl z8_01020302010_ok rfl z8_01020302012_ok z8_01020302013_ok

private def z8_010203020 : Tree := (fork (reject 1) z8_0102030201 (reject 2) (reject 4))
private theorem z8_010203020_ok : walk 8 32 23 9 35972 z8_010203020 = true := by
  unfold z8_010203020
  exact walkFork rfl rfl z8_0102030201_ok rfl rfl

private def z8_01020302101 : Tree := (fork (reject 2) (reject 1) (seven 1184523641026) (seven 1802998931650))
private theorem z8_01020302101_ok : walk 8 32 23 11 1150084 z8_01020302101 = true := by
  rfl

private def z8_01020302102 : Tree := (fork (fork (reject 1) (seven 1802998931650) (reject 2) (seven 1461617193154)) (reject 3) (reject 1) (seven 1461549031618))
private theorem z8_01020302102_ok : walk 8 32 23 11 2198660 z8_01020302102 = true := by
  rfl

private def z8_01020302103 : Tree := (fork (fork (reject 1) (seven 1734279454914) (seven 1740789014722) (reject 2)) (seven 1802998931650) (seven 1740721905858) (reject 1))
private theorem z8_01020302103_ok : walk 8 32 23 11 3247236 z8_01020302103 = true := by
  rfl

private def z8_0102030210 : Tree := (fork (reject 1) z8_01020302101 z8_01020302102 z8_01020302103)
private theorem z8_0102030210_ok : walk 8 32 23 10 101508 z8_0102030210 = true := by
  unfold z8_0102030210
  exact walkFork rfl rfl z8_01020302101_ok z8_01020302102_ok z8_01020302103_ok

private def z8_0102030212 : Tree := (fork (fork (reject 1) (seven 1802998931650) (seven 1184523641026) (seven 1184523641026)) (reject 2) (reject 1) (seven 1461549031618))
private theorem z8_0102030212_ok : walk 8 32 23 10 625796 z8_0102030212 = true := by
  rfl

private def z8_01020302130 : Tree := (fork (reject 1) (seven 1802998931650) (fork (seven 1736494047426) (reject 4) (reject 1) (seven 1184523641026)) (seven 1184523641026))
private theorem z8_01020302130_ok : walk 8 32 23 11 887940 z8_01020302130 = true := by
  rfl

private def z8_01020302131 : Tree := (fork (fork (reject 1) (seven 1184523641026) (seven 2011373002946) (seven 1734279454914)) (reject 1) (seven 1184523641026) (reject 2))
private theorem z8_01020302131_ok : walk 8 32 23 11 1936516 z8_01020302131 = true := by
  rfl

private def z8_010203021320 : Tree := (fork (reject 1) (seven 1184523641026) (seven 1184523641026) (seven 1461549031618))
private theorem z8_010203021320_ok : walk 8 32 23 12 2985092 z8_010203021320 = true := by
  rfl

private def z8_01020302132 : Tree := (fork z8_010203021320 (seven 1802998931650) (reject 1) (seven 1184523641026))
private theorem z8_01020302132_ok : walk 8 32 23 11 2985092 z8_01020302132 = true := by
  unfold z8_01020302132
  exact walkFork rfl z8_010203021320_ok rfl rfl rfl

private def z8_0102030213 : Tree := (fork z8_01020302130 z8_01020302131 z8_01020302132 (reject 1))
private theorem z8_0102030213_ok : walk 8 32 23 10 887940 z8_0102030213 = true := by
  unfold z8_0102030213
  exact walkFork rfl z8_01020302130_ok z8_01020302131_ok z8_01020302132_ok rfl

private def z8_010203021 : Tree := (fork z8_0102030210 (reject 1) z8_0102030212 z8_0102030213)
private theorem z8_010203021_ok : walk 8 32 23 9 101508 z8_010203021 = true := by
  unfold z8_010203021
  exact walkFork rfl z8_0102030210_ok rfl z8_0102030212_ok z8_0102030213_ok

private def z8_01020302301 : Tree := (fork (fork (reject 1) (reject 2) (seven 1461617193346) (seven 1459401547970)) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020302301_ok : walk 8 32 23 11 1281156 z8_01020302301 = true := by
  rfl

private def z8_0102030230 : Tree := (fork (reject 1) z8_01020302301 (reject 3) (seven 1461549031618))
private theorem z8_0102030230_ok : walk 8 32 23 10 232580 z8_0102030230 = true := by
  unfold z8_0102030230
  exact walkFork rfl rfl z8_01020302301_ok rfl rfl

private def z8_010203023102 : Tree := (fork (fork (reject 1) (seven 1184523641026) (reject 2) (seven 1461617189058)) (seven 1802998931650) (reject 1) (seven 1184523641026))
private theorem z8_010203023102_ok : walk 8 32 23 12 8883332 z8_010203023102 = true := by
  rfl

private def z8_010203023103 : Tree := (fork (seven 1459401547970) (seven 1184523641026) (seven 1184523641026) (reject 1))
private theorem z8_010203023103_ok : walk 8 32 23 12 13077636 z8_010203023103 = true := by
  rfl

private def z8_01020302310 : Tree := (fork (reject 1) (seven 1802998931650) z8_010203023102 z8_010203023103)
private theorem z8_01020302310_ok : walk 8 32 23 11 494724 z8_01020302310 = true := by
  unfold z8_01020302310
  exact walkFork rfl rfl rfl z8_010203023102_ok z8_010203023103_ok

private def z8_01020302312 : Tree := (fork (seven 1184523641026) (seven 1459401547970) (reject 1) (seven 1184523641026))
private theorem z8_01020302312_ok : walk 8 32 23 11 2591876 z8_01020302312 = true := by
  rfl

private def z8_01020302313 : Tree := (fork (seven 1736494047426) (reject 2) (seven 1736426938562) (reject 1))
private theorem z8_01020302313_ok : walk 8 32 23 11 3640452 z8_01020302313 = true := by
  rfl

private def z8_0102030231 : Tree := (fork z8_01020302310 (reject 1) z8_01020302312 z8_01020302313)
private theorem z8_0102030231_ok : walk 8 32 23 10 494724 z8_0102030231 = true := by
  unfold z8_0102030231
  exact walkFork rfl z8_01020302310_ok rfl z8_01020302312_ok z8_01020302313_ok

private def z8_010203023201 : Tree := (fork (seven 1459401547970) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_010203023201_ok : walk 8 32 23 12 4951172 z8_010203023201 = true := by
  rfl

private def z8_01020302320 : Tree := (fork (reject 1) z8_010203023201 (seven 1461549031618) (seven 1461549031618))
private theorem z8_01020302320_ok : walk 8 32 23 11 756868 z8_01020302320 = true := by
  unfold z8_01020302320
  exact walkFork rfl rfl z8_010203023201_ok rfl rfl

private def z8_010203023210 : Tree := (fork (reject 1) (seven 1184523641026) (seven 1461617193154) (seven 1459401547970))
private theorem z8_010203023210_ok : walk 8 32 23 12 1805444 z8_010203023210 = true := by
  rfl

private def z8_01020302321 : Tree := (fork z8_010203023210 (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020302321_ok : walk 8 32 23 11 1805444 z8_01020302321 = true := by
  unfold z8_01020302321
  exact walkFork rfl z8_010203023210_ok rfl rfl rfl

private def z8_0102030232 : Tree := (fork z8_01020302320 z8_01020302321 (reject 1) (reject 2))
private theorem z8_0102030232_ok : walk 8 32 23 10 756868 z8_0102030232 = true := by
  unfold z8_0102030232
  exact walkFork rfl z8_01020302320_ok z8_01020302321_ok rfl rfl

private def z8_010203023 : Tree := (fork z8_0102030230 z8_0102030231 z8_0102030232 (reject 1))
private theorem z8_010203023_ok : walk 8 32 23 9 232580 z8_010203023 = true := by
  unfold z8_010203023
  exact walkFork rfl z8_0102030230_ok z8_0102030231_ok z8_0102030232_ok rfl

private def z8_01020302 : Tree := (fork z8_010203020 z8_010203021 (reject 1) z8_010203023)
private theorem z8_01020302_ok : walk 8 32 23 8 35972 z8_01020302 = true := by
  unfold z8_01020302
  exact walkFork rfl z8_010203020_ok z8_010203021_ok rfl z8_010203023_ok

private def z8_0102030 : Tree := (fork (reject 1) z8_01020301 z8_01020302 (reject 2))
private theorem z8_0102030_ok : walk 8 32 23 7 3204 z8_0102030 = true := by
  unfold z8_0102030
  exact walkFork rfl rfl z8_01020301_ok z8_01020302_ok rfl

private def z8_0102031012 : Tree := (fork (seven 1184523641026) (seven 1321962594498) (reject 1) (seven 1461549031618))
private theorem z8_0102031012_ok : walk 8 32 23 10 597124 z8_0102031012 = true := by
  rfl

private def z8_01020310130 : Tree := (fork (reject 1) (seven 1321962594498) (seven 1324177187010) (seven 1184523641026))
private theorem z8_01020310130_ok : walk 8 32 23 11 859268 z8_01020310130 = true := by
  rfl

private def z8_01020310132 : Tree := (fork (seven 1324110078146) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020310132_ok : walk 8 32 23 11 2956420 z8_01020310132 = true := by
  rfl

private def z8_0102031013 : Tree := (fork z8_01020310130 (seven 1321962594498) z8_01020310132 (reject 1))
private theorem z8_0102031013_ok : walk 8 32 23 10 859268 z8_0102031013 = true := by
  unfold z8_0102031013
  exact walkFork rfl z8_01020310130_ok rfl z8_01020310132_ok rfl

private def z8_010203101 : Tree := (fork (reject 2) (reject 1) z8_0102031012 z8_0102031013)
private theorem z8_010203101_ok : walk 8 32 23 9 72836 z8_010203101 = true := by
  unfold z8_010203101
  exact walkFork rfl rfl rfl z8_0102031012_ok z8_0102031013_ok

private def z8_0102031020102 : Tree := (fork (reject 4) (seven 1463764672706) (reject 1) (seven 1461617189058))
private theorem z8_0102031020102_ok : walk 8 32 23 13 34741380 z8_0102031020102 = true := by
  rfl

private def z8_0102031020103 : Tree := (fork (seven 1324178235586) (seven 1463764672706) (seven 1463798227138) (reject 1))
private theorem z8_0102031020103_ok : walk 8 32 23 13 51518596 z8_0102031020103 = true := by
  rfl

private def z8_010203102010 : Tree := (fork (reject 1) (reject 2) z8_0102031020102 z8_0102031020103)
private theorem z8_010203102010_ok : walk 8 32 23 12 1186948 z8_010203102010 = true := by
  unfold z8_010203102010
  exact walkFork rfl rfl rfl z8_0102031020102_ok z8_0102031020103_ok

private def z8_010203102013 : Tree := (fork (seven 1807396659394) (seven 1324178235586) (seven 1324178235586) (reject 1))
private theorem z8_010203102013_ok : walk 8 32 23 12 13769860 z8_010203102013 = true := by
  rfl

private def z8_01020310201 : Tree := (fork z8_010203102010 (reject 1) (seven 1324178235586) z8_010203102013)
private theorem z8_01020310201_ok : walk 8 32 23 11 1186948 z8_01020310201 = true := by
  unfold z8_01020310201
  exact walkFork rfl z8_010203102010_ok rfl rfl z8_010203102013_ok

private def z8_0102031020 : Tree := (fork (reject 1) z8_01020310201 (reject 2) (reject 5))
private theorem z8_0102031020_ok : walk 8 32 23 10 138372 z8_0102031020 = true := by
  unfold z8_0102031020
  exact walkFork rfl rfl z8_01020310201_ok rfl rfl

private def z8_010203102101 : Tree := (fork (reject 2) (reject 1) (seven 1324178235586) (seven 1324178235586))
private theorem z8_010203102101_ok : walk 8 32 23 12 4594820 z8_010203102101 = true := by
  rfl

private def z8_010203102103 : Tree := (fork (seven 2084387446978) (seven 1463764672706) (seven 1672137695426) (reject 1))
private theorem z8_010203102103_ok : walk 8 32 23 12 12983428 z8_010203102103 = true := by
  rfl

private def z8_01020310210 : Tree := (fork (reject 1) z8_010203102101 (reject 3) z8_010203102103)
private theorem z8_01020310210_ok : walk 8 32 23 11 400516 z8_01020310210 = true := by
  unfold z8_01020310210
  exact walkFork rfl rfl z8_010203102101_ok rfl z8_010203102103_ok

private def z8_01020310212 : Tree := (fork (seven 1324178235586) (reject 2) (reject 1) (seven 1461617189058))
private theorem z8_01020310212_ok : walk 8 32 23 11 2497668 z8_01020310212 = true := by
  rfl

private def z8_010203102130 : Tree := (fork (reject 1) (seven 1324178235586) (seven 1463799275714) (seven 1461617189058))
private theorem z8_010203102130_ok : walk 8 32 23 12 3546244 z8_010203102130 = true := by
  rfl

private def z8_01020310213 : Tree := (fork z8_010203102130 (seven 1324178235586) (seven 1669956657346) (reject 1))
private theorem z8_01020310213_ok : walk 8 32 23 11 3546244 z8_01020310213 = true := by
  unfold z8_01020310213
  exact walkFork rfl z8_010203102130_ok rfl rfl rfl

private def z8_0102031021 : Tree := (fork z8_01020310210 (reject 1) z8_01020310212 z8_01020310213)
private theorem z8_0102031021_ok : walk 8 32 23 10 400516 z8_0102031021 = true := by
  unfold z8_0102031021
  exact walkFork rfl z8_01020310210_ok rfl z8_01020310212_ok z8_01020310213_ok

private def z8_010203102301 : Tree := (fork (seven 1809544163714) (reject 1) (seven 1324178235586) (seven 1324178235586))
private theorem z8_010203102301_ok : walk 8 32 23 12 5119108 z8_010203102301 = true := by
  rfl

private def z8_010203102302 : Tree := (fork (fork (reject 1) (seven 1324178235586) (reject 2) (seven 1463799275714)) (seven 1461617189058) (reject 1) (reject 3))
private theorem z8_010203102302_ok : walk 8 32 23 12 9313412 z8_010203102302 = true := by
  rfl

private def z8_01020310230 : Tree := (fork (reject 1) z8_010203102301 z8_010203102302 (seven 1461617189058))
private theorem z8_01020310230_ok : walk 8 32 23 11 924804 z8_01020310230 = true := by
  unfold z8_01020310230
  exact walkFork rfl rfl z8_010203102301_ok z8_010203102302_ok rfl

private def z8_010203102310 : Tree := (fork (reject 1) (seven 1324178235586) (reject 4) (seven 1812730765506))
private theorem z8_010203102310_ok : walk 8 32 23 12 1973380 z8_010203102310 = true := by
  rfl

private def z8_010203102313 : Tree := (fork (seven 1461617189058) (reject 2) (seven 1324178235586) (reject 1))
private theorem z8_010203102313_ok : walk 8 32 23 12 14556292 z8_010203102313 = true := by
  rfl

private def z8_01020310231 : Tree := (fork z8_010203102310 (reject 1) (seven 1324178235586) z8_010203102313)
private theorem z8_01020310231_ok : walk 8 32 23 11 1973380 z8_01020310231 = true := by
  unfold z8_01020310231
  exact walkFork rfl z8_010203102310_ok rfl rfl z8_010203102313_ok

private def z8_010203102320 : Tree := (fork (reject 1) (seven 1324178235586) (seven 1324178235586) (seven 1463798227138))
private theorem z8_010203102320_ok : walk 8 32 23 12 3021956 z8_010203102320 = true := by
  rfl

private def z8_010203102321 : Tree := (fork (seven 2084387446978) (reject 1) (seven 1324178235586) (seven 1324178235586))
private theorem z8_010203102321_ok : walk 8 32 23 12 7216260 z8_010203102321 = true := by
  rfl

private def z8_01020310232 : Tree := (fork z8_010203102320 z8_010203102321 (reject 1) (reject 2))
private theorem z8_01020310232_ok : walk 8 32 23 11 3021956 z8_01020310232 = true := by
  unfold z8_01020310232
  exact walkFork rfl z8_010203102320_ok z8_010203102321_ok rfl rfl

private def z8_0102031023 : Tree := (fork z8_01020310230 z8_01020310231 z8_01020310232 (reject 1))
private theorem z8_0102031023_ok : walk 8 32 23 10 924804 z8_0102031023 = true := by
  unfold z8_0102031023
  exact walkFork rfl z8_01020310230_ok z8_01020310231_ok z8_01020310232_ok rfl

private def z8_010203102 : Tree := (fork z8_0102031020 z8_0102031021 (reject 1) z8_0102031023)
private theorem z8_010203102_ok : walk 8 32 23 9 138372 z8_010203102 = true := by
  unfold z8_010203102
  exact walkFork rfl z8_0102031020_ok z8_0102031021_ok rfl z8_0102031023_ok

private def z8_010203103010 : Tree := (fork (reject 1) (reject 2) (fork (seven 2288398397826) (seven 1321962594498) (reject 1) (seven 1459401547970)) (seven 1321962594498))
private theorem z8_010203103010_ok : walk 8 32 23 12 1252484 z8_010203103010 = true := by
  rfl

private def z8_010203103013 : Tree := (fork (seven 1807361007810) (seven 1321962594498) (seven 1321962594498) (reject 1))
private theorem z8_010203103013_ok : walk 8 32 23 12 13835396 z8_010203103013 = true := by
  rfl

private def z8_01020310301 : Tree := (fork z8_010203103010 (reject 1) (seven 1321962594498) z8_010203103013)
private theorem z8_01020310301_ok : walk 8 32 23 11 1252484 z8_01020310301 = true := by
  unfold z8_01020310301
  exact walkFork rfl z8_010203103010_ok rfl rfl z8_010203103013_ok

private def z8_01020310302 : Tree := (fork (fork (reject 1) (seven 1321962594498) (reject 2) (seven 1463763624130)) (seven 1669923107010) (reject 1) (seven 1459401547970))
private theorem z8_01020310302_ok : walk 8 32 23 11 2301060 z8_01020310302 = true := by
  rfl

private def z8_0102031030 : Tree := (fork (reject 1) z8_01020310301 z8_01020310302 (reject 2))
private theorem z8_0102031030_ok : walk 8 32 23 10 203908 z8_0102031030 = true := by
  unfold z8_0102031030
  exact walkFork rfl rfl z8_01020310301_ok z8_01020310302_ok rfl

private def z8_01020310320 : Tree := (fork (reject 1) (seven 1807362060675) (seven 1463696515266) (fork (seven 1809441382594) (seven 1463696515266) (reject 3) (reject 1)))
private theorem z8_01020310320_ok : walk 8 32 23 11 728196 z8_01020310320 = true := by
  rfl

private def z8_010203103210 : Tree := (fork (reject 1) (seven 1321962594498) (seven 1672137699522) (seven 1321962594498))
private theorem z8_010203103210_ok : walk 8 32 23 12 1776772 z8_010203103210 = true := by
  rfl

private def z8_010203103213 : Tree := (fork (seven 2084386398402) (seven 1321962594498) (seven 1321962594498) (reject 1))
private theorem z8_010203103213_ok : walk 8 32 23 12 14359684 z8_010203103213 = true := by
  rfl

private def z8_01020310321 : Tree := (fork z8_010203103210 (reject 1) (seven 1321962594498) z8_010203103213)
private theorem z8_01020310321_ok : walk 8 32 23 11 1776772 z8_01020310321 = true := by
  unfold z8_01020310321
  exact walkFork rfl z8_010203103210_ok rfl rfl z8_010203103213_ok

private def z8_01020310323 : Tree := (fork (fork (reject 1) (seven 1321962594498) (seven 1463696515266) (seven 1459401547970)) (seven 1669854945474) (reject 2) (reject 1))
private theorem z8_01020310323_ok : walk 8 32 23 11 3873924 z8_01020310323 = true := by
  rfl

private def z8_0102031032 : Tree := (fork z8_01020310320 z8_01020310321 (reject 1) z8_01020310323)
private theorem z8_0102031032_ok : walk 8 32 23 10 728196 z8_0102031032 = true := by
  unfold z8_0102031032
  exact walkFork rfl z8_01020310320_ok z8_01020310321_ok rfl z8_01020310323_ok

private def z8_010203103 : Tree := (fork z8_0102031030 (reject 3) z8_0102031032 (reject 1))
private theorem z8_010203103_ok : walk 8 32 23 9 203908 z8_010203103 = true := by
  unfold z8_010203103
  exact walkFork rfl z8_0102031030_ok rfl z8_0102031032_ok rfl

private def z8_01020310 : Tree := (fork (reject 1) z8_010203101 z8_010203102 z8_010203103)
private theorem z8_01020310_ok : walk 8 32 23 8 7300 z8_01020310 = true := by
  unfold z8_01020310
  exact walkFork rfl rfl z8_010203101_ok z8_010203102_ok z8_010203103_ok

private def z8_010203120102 : Tree := (fork (seven 1324178239875) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_010203120102_ok : walk 8 32 23 12 8690820 z8_010203120102 = true := by
  rfl

private def z8_010203120103 : Tree := (fork (seven 1184523641026) (seven 1321962594498) (seven 1324110078146) (reject 1))
private theorem z8_010203120103_ok : walk 8 32 23 12 12885124 z8_010203120103 = true := by
  rfl

private def z8_01020312010 : Tree := (fork (reject 1) (reject 2) z8_010203120102 z8_010203120103)
private theorem z8_01020312010_ok : walk 8 32 23 11 302212 z8_01020312010 = true := by
  unfold z8_01020312010
  exact walkFork rfl rfl rfl z8_010203120102_ok z8_010203120103_ok

private def z8_01020312012 : Tree := (fork (reject 3) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020312012_ok : walk 8 32 23 11 2399364 z8_01020312012 = true := by
  rfl

private def z8_01020312013 : Tree := (fork (seven 1805213524162) (seven 1184523641026) (seven 1324110078146) (reject 1))
private theorem z8_01020312013_ok : walk 8 32 23 11 3447940 z8_01020312013 = true := by
  rfl

private def z8_0102031201 : Tree := (fork z8_01020312010 (reject 1) z8_01020312012 z8_01020312013)
private theorem z8_0102031201_ok : walk 8 32 23 10 302212 z8_0102031201 = true := by
  unfold z8_0102031201
  exact walkFork rfl z8_01020312010_ok rfl z8_01020312012_ok z8_01020312013_ok

private def z8_0102031202 : Tree := (fork (reject 2) (fork (seven 1463764676802) (reject 1) (seven 1184523641026) (seven 1184523641026)) (reject 1) (seven 1461549031618))
private theorem z8_0102031202_ok : walk 8 32 23 10 564356 z8_0102031202 = true := by
  rfl

private def z8_01020312030 : Tree := (fork (reject 1) (seven 1184523641026) (seven 1324177187010) (reject 2))
private theorem z8_01020312030_ok : walk 8 32 23 11 826500 z8_01020312030 = true := by
  rfl

private def z8_01020312032 : Tree := (fork (seven 1324110078146) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020312032_ok : walk 8 32 23 11 2923652 z8_01020312032 = true := by
  rfl

private def z8_0102031203 : Tree := (fork z8_01020312030 (reject 4) z8_01020312032 (reject 1))
private theorem z8_0102031203_ok : walk 8 32 23 10 826500 z8_0102031203 = true := by
  unfold z8_0102031203
  exact walkFork rfl z8_01020312030_ok rfl z8_01020312032_ok rfl

private def z8_010203120 : Tree := (fork (reject 1) z8_0102031201 z8_0102031202 z8_0102031203)
private theorem z8_010203120_ok : walk 8 32 23 9 40068 z8_010203120 = true := by
  unfold z8_010203120
  exact walkFork rfl rfl z8_0102031201_ok z8_0102031202_ok z8_0102031203_ok

private def z8_01020312102 : Tree := (fork (seven 1324178239682) (seven 1321962594498) (reject 1) (seven 1461549031618))
private theorem z8_01020312102_ok : walk 8 32 23 11 2202756 z8_01020312102 = true := by
  rfl

private def z8_01020312103 : Tree := (fork (fork (reject 1) (seven 1184523641026) (seven 2217530384578) (reject 2)) (seven 1321962594498) (seven 1463696515266) (reject 1))
private theorem z8_01020312103_ok : walk 8 32 23 11 3251332 z8_01020312103 = true := by
  rfl

private def z8_0102031210 : Tree := (fork (reject 1) (seven 1321962594498) z8_01020312102 z8_01020312103)
private theorem z8_0102031210_ok : walk 8 32 23 10 105604 z8_0102031210 = true := by
  unfold z8_0102031210
  exact walkFork rfl rfl rfl z8_01020312102_ok z8_01020312103_ok

private def z8_01020312130 : Tree := (fork (reject 1) (seven 1321962594498) (seven 1324177187010) (seven 1184523641026))
private theorem z8_01020312130_ok : walk 8 32 23 11 892036 z8_01020312130 = true := by
  rfl

private def z8_01020312131 : Tree := (fork (fork (reject 1) (seven 1184523641026) (seven 1324178235586) (seven 1321962594498)) (reject 1) (seven 1184523641026) (reject 2))
private theorem z8_01020312131_ok : walk 8 32 23 11 1940612 z8_01020312131 = true := by
  rfl

private def z8_01020312132 : Tree := (fork (seven 1324110078146) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020312132_ok : walk 8 32 23 11 2989188 z8_01020312132 = true := by
  rfl

private def z8_0102031213 : Tree := (fork z8_01020312130 z8_01020312131 z8_01020312132 (reject 1))
private theorem z8_0102031213_ok : walk 8 32 23 10 892036 z8_0102031213 = true := by
  unfold z8_0102031213
  exact walkFork rfl z8_01020312130_ok z8_01020312131_ok z8_01020312132_ok rfl

private def z8_010203121 : Tree := (fork z8_0102031210 (reject 1) (reject 2) z8_0102031213)
private theorem z8_010203121_ok : walk 8 32 23 9 105604 z8_010203121 = true := by
  unfold z8_010203121
  exact walkFork rfl z8_0102031210_ok rfl rfl z8_0102031213_ok

private def z8_01020312301 : Tree := (fork (fork (reject 1) (reject 2) (seven 1461617193346) (seven 1459401547970)) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020312301_ok : walk 8 32 23 11 1285252 z8_01020312301 = true := by
  rfl

private def z8_01020312302 : Tree := (fork (seven 1324177187010) (seven 1669923107010) (reject 1) (seven 1184523641026))
private theorem z8_01020312302_ok : walk 8 32 23 11 2333828 z8_01020312302 = true := by
  rfl

private def z8_0102031230 : Tree := (fork (reject 1) z8_01020312301 z8_01020312302 (seven 1461549031618))
private theorem z8_0102031230_ok : walk 8 32 23 10 236676 z8_0102031230 = true := by
  unfold z8_0102031230
  exact walkFork rfl rfl z8_01020312301_ok z8_01020312302_ok rfl

private def z8_010203123102 : Tree := (fork (seven 1324178235586) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_010203123102_ok : walk 8 32 23 12 8887428 z8_010203123102 = true := by
  rfl

private def z8_010203123103 : Tree := (fork (seven 1184523641026) (seven 1321962594498) (seven 1184523641026) (reject 1))
private theorem z8_010203123103_ok : walk 8 32 23 12 13081732 z8_010203123103 = true := by
  rfl

private def z8_01020312310 : Tree := (fork (reject 1) (seven 1321962594498) z8_010203123102 z8_010203123103)
private theorem z8_01020312310_ok : walk 8 32 23 11 498820 z8_01020312310 = true := by
  unfold z8_01020312310
  exact walkFork rfl rfl rfl z8_010203123102_ok z8_010203123103_ok

private def z8_01020312313 : Tree := (fork (seven 1461616140482) (reject 2) (seven 1324110078146) (reject 1))
private theorem z8_01020312313_ok : walk 8 32 23 11 3644548 z8_01020312313 = true := by
  rfl

private def z8_0102031231 : Tree := (fork z8_01020312310 (reject 1) (reject 3) z8_01020312313)
private theorem z8_0102031231_ok : walk 8 32 23 10 498820 z8_0102031231 = true := by
  unfold z8_0102031231
  exact walkFork rfl z8_01020312310_ok rfl rfl z8_01020312313_ok

private def z8_01020312320 : Tree := (fork (reject 1) (seven 1807362060675) (seven 1324110078146) (seven 1324110078146))
private theorem z8_01020312320_ok : walk 8 32 23 11 760964 z8_01020312320 = true := by
  rfl

private def z8_01020312321 : Tree := (fork (seven 1463764676802) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020312321_ok : walk 8 32 23 11 1809540 z8_01020312321 = true := by
  rfl

private def z8_0102031232 : Tree := (fork z8_01020312320 z8_01020312321 (reject 1) (reject 2))
private theorem z8_0102031232_ok : walk 8 32 23 10 760964 z8_0102031232 = true := by
  unfold z8_0102031232
  exact walkFork rfl z8_01020312320_ok z8_01020312321_ok rfl rfl

private def z8_010203123 : Tree := (fork z8_0102031230 z8_0102031231 z8_0102031232 (reject 1))
private theorem z8_010203123_ok : walk 8 32 23 9 236676 z8_010203123 = true := by
  unfold z8_010203123
  exact walkFork rfl z8_0102031230_ok z8_0102031231_ok z8_0102031232_ok rfl

private def z8_01020312 : Tree := (fork z8_010203120 z8_010203121 (reject 1) z8_010203123)
private theorem z8_01020312_ok : walk 8 32 23 8 40068 z8_01020312 = true := by
  unfold z8_01020312
  exact walkFork rfl z8_010203120_ok z8_010203121_ok rfl z8_010203123_ok

private def z8_010203130102 : Tree := (fork (seven 1324178239874) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_010203130102_ok : walk 8 32 23 12 8707204 z8_010203130102 = true := by
  rfl

private def z8_010203130103 : Tree := (fork (seven 1184523641026) (seven 1321962594498) (seven 1324110078146) (reject 1))
private theorem z8_010203130103_ok : walk 8 32 23 12 12901508 z8_010203130103 = true := by
  rfl

private def z8_01020313010 : Tree := (fork (reject 1) (reject 2) z8_010203130102 z8_010203130103)
private theorem z8_01020313010_ok : walk 8 32 23 11 318596 z8_01020313010 = true := by
  unfold z8_01020313010
  exact walkFork rfl rfl rfl z8_010203130102_ok z8_010203130103_ok

private def z8_01020313012 : Tree := (fork (seven 1184523641026) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_01020313012_ok : walk 8 32 23 11 2415748 z8_01020313012 = true := by
  rfl

private def z8_01020313013 : Tree := (fork (reject 3) (seven 1184523641026) (seven 1324110078146) (reject 1))
private theorem z8_01020313013_ok : walk 8 32 23 11 3464324 z8_01020313013 = true := by
  rfl

private def z8_0102031301 : Tree := (fork z8_01020313010 (reject 1) z8_01020313012 z8_01020313013)
private theorem z8_0102031301_ok : walk 8 32 23 10 318596 z8_0102031301 = true := by
  unfold z8_0102031301
  exact walkFork rfl z8_01020313010_ok rfl z8_01020313012_ok z8_01020313013_ok

private def z8_01020313020 : Tree := (fork (reject 1) (seven 1807362060675) (reject 2) (seven 1324177187010))
private theorem z8_01020313020_ok : walk 8 32 23 11 580740 z8_01020313020 = true := by
  rfl

private def z8_010203130210 : Tree := (fork (reject 1) (seven 1184523641026) (seven 1669957710018) (seven 1669854945474))
private theorem z8_010203130210_ok : walk 8 32 23 12 1629316 z8_010203130210 = true := by
  rfl

private def z8_01020313021 : Tree := (fork z8_010203130210 (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020313021_ok : walk 8 32 23 11 1629316 z8_01020313021 = true := by
  unfold z8_01020313021
  exact walkFork rfl z8_010203130210_ok rfl rfl rfl

private def z8_01020313023 : Tree := (fork (seven 1184523641026) (seven 1669922054338) (seven 1324110078146) (reject 1))
private theorem z8_01020313023_ok : walk 8 32 23 11 3726468 z8_01020313023 = true := by
  rfl

private def z8_0102031302 : Tree := (fork z8_01020313020 z8_01020313021 (reject 1) z8_01020313023)
private theorem z8_0102031302_ok : walk 8 32 23 10 580740 z8_0102031302 = true := by
  unfold z8_0102031302
  exact walkFork rfl z8_01020313020_ok z8_01020313021_ok rfl z8_01020313023_ok

private def z8_01020313031 : Tree := (fork (fork (reject 1) (seven 1184523641026) (seven 1667775619266) (seven 1665559978178)) (reject 1) (seven 1184523641026) (reject 4))
private theorem z8_01020313031_ok : walk 8 32 23 11 1891460 z8_01020313031 = true := by
  rfl

private def z8_01020313032 : Tree := (fork (seven 1324110078146) (seven 1665559978178) (reject 1) (seven 1184523641026))
private theorem z8_01020313032_ok : walk 8 32 23 11 2940036 z8_01020313032 = true := by
  rfl

private def z8_0102031303 : Tree := (fork (reject 2) z8_01020313031 z8_01020313032 (reject 1))
private theorem z8_0102031303_ok : walk 8 32 23 10 842884 z8_0102031303 = true := by
  unfold z8_0102031303
  exact walkFork rfl rfl z8_01020313031_ok z8_01020313032_ok rfl

private def z8_010203130 : Tree := (fork (reject 1) z8_0102031301 z8_0102031302 z8_0102031303)
private theorem z8_010203130_ok : walk 8 32 23 9 56452 z8_010203130 = true := by
  unfold z8_010203130
  exact walkFork rfl rfl z8_0102031301_ok z8_0102031302_ok z8_0102031303_ok

private def z8_01020313201 : Tree := (fork (fork (reject 1) (reject 2) (seven 1669956661635) (seven 1321962594498)) (reject 1) (seven 1184523641026) (seven 1324110078146))
private theorem z8_01020313201_ok : walk 8 32 23 11 1236100 z8_01020313201 = true := by
  rfl

private def z8_01020313202 : Tree := (fork (reject 2) (seven 1669854945474) (reject 1) (seven 1184523641026))
private theorem z8_01020313202_ok : walk 8 32 23 11 2284676 z8_01020313202 = true := by
  rfl

private def z8_01020313203 : Tree := (fork (fork (reject 1) (seven 1184523641026) (seven 1324110078146) (reject 2)) (seven 1324110078146) (seven 1324110078146) (reject 1))
private theorem z8_01020313203_ok : walk 8 32 23 11 3333252 z8_01020313203 = true := by
  rfl

private def z8_0102031320 : Tree := (fork (reject 1) z8_01020313201 z8_01020313202 z8_01020313203)
private theorem z8_0102031320_ok : walk 8 32 23 10 187524 z8_0102031320 = true := by
  unfold z8_0102031320
  exact walkFork rfl rfl z8_01020313201_ok z8_01020313202_ok z8_01020313203_ok

private def z8_010203132102 : Tree := (fork (seven 1324178239682) (seven 1321962594498) (reject 1) (seven 1184523641026))
private theorem z8_010203132102_ok : walk 8 32 23 12 8838276 z8_010203132102 = true := by
  rfl

private def z8_010203132103 : Tree := (fork (seven 1184523641026) (seven 1321962594498) (seven 1324110078146) (reject 1))
private theorem z8_010203132103_ok : walk 8 32 23 12 13032580 z8_010203132103 = true := by
  rfl

private def z8_01020313210 : Tree := (fork (reject 1) (seven 1321962594498) z8_010203132102 z8_010203132103)
private theorem z8_01020313210_ok : walk 8 32 23 11 449668 z8_01020313210 = true := by
  unfold z8_01020313210
  exact walkFork rfl rfl rfl z8_010203132102_ok z8_010203132103_ok

private def z8_01020313212 : Tree := (fork (seven 1184523641026) (reject 2) (reject 1) (seven 1184523641026))
private theorem z8_01020313212_ok : walk 8 32 23 11 2546820 z8_01020313212 = true := by
  rfl

private def z8_01020313213 : Tree := (fork (seven 2080091431106) (seven 1184523641026) (reject 3) (reject 1))
private theorem z8_01020313213_ok : walk 8 32 23 11 3595396 z8_01020313213 = true := by
  rfl

private def z8_0102031321 : Tree := (fork z8_01020313210 (reject 1) z8_01020313212 z8_01020313213)
private theorem z8_0102031321_ok : walk 8 32 23 10 449668 z8_0102031321 = true := by
  unfold z8_0102031321
  exact walkFork rfl z8_01020313210_ok rfl z8_01020313212_ok z8_01020313213_ok

private def z8_010203132302 : Tree := (fork (seven 1324177187010) (seven 1184523641026) (reject 1) (seven 1184523641026))
private theorem z8_010203132302_ok : walk 8 32 23 12 9362564 z8_010203132302 = true := by
  rfl

private def z8_01020313230 : Tree := (fork (reject 1) (seven 1805214577026) z8_010203132302 (seven 1184523641026))
private theorem z8_01020313230_ok : walk 8 32 23 11 973956 z8_01020313230 = true := by
  unfold z8_01020313230
  exact walkFork rfl rfl rfl z8_010203132302_ok rfl

private def z8_01020313231 : Tree := (fork (seven 1807362056386) (reject 1) (seven 1184523641026) (seven 1184523641026))
private theorem z8_01020313231_ok : walk 8 32 23 11 2022532 z8_01020313231 = true := by
  rfl

private def z8_0102031323 : Tree := (fork z8_01020313230 z8_01020313231 (reject 2) (reject 1))
private theorem z8_0102031323_ok : walk 8 32 23 10 973956 z8_0102031323 = true := by
  unfold z8_0102031323
  exact walkFork rfl z8_01020313230_ok z8_01020313231_ok rfl rfl

private def z8_010203132 : Tree := (fork z8_0102031320 z8_0102031321 (reject 1) z8_0102031323)
private theorem z8_010203132_ok : walk 8 32 23 9 187524 z8_010203132 = true := by
  unfold z8_010203132
  exact walkFork rfl z8_0102031320_ok z8_0102031321_ok rfl z8_0102031323_ok

private def z8_01020313 : Tree := (fork z8_010203130 (reject 2) z8_010203132 (reject 1))
private theorem z8_01020313_ok : walk 8 32 23 8 56452 z8_01020313 = true := by
  unfold z8_01020313
  exact walkFork rfl z8_010203130_ok rfl z8_010203132_ok rfl

private def z8_0102031 : Tree := (fork z8_01020310 (reject 1) z8_01020312 z8_01020313)
private theorem z8_0102031_ok : walk 8 32 23 7 7300 z8_0102031 = true := by
  unfold z8_0102031
  exact walkFork rfl z8_01020310_ok rfl z8_01020312_ok z8_01020313_ok

private def z8_01020320102 : Tree := (fork (fork (reject 1) (seven 2150891282626) (reject 2) (seven 1463798231427)) (seven 1669854945474) (reject 1) (seven 1461549031618))
private theorem z8_01020320102_ok : walk 8 32 23 11 2174084 z8_01020320102 = true := by
  rfl

private def z8_01020320103 : Tree := (fork (fork (reject 1) (seven 1324110078146) (seven 1463797178562) (reject 2)) (seven 1324110078146) (seven 1463696515266) (reject 1))
private theorem z8_01020320103_ok : walk 8 32 23 11 3222660 z8_01020320103 = true := by
  rfl

private def z8_0102032010 : Tree := (fork (reject 1) (reject 2) z8_01020320102 z8_01020320103)
private theorem z8_0102032010_ok : walk 8 32 23 10 76932 z8_0102032010 = true := by
  unfold z8_0102032010
  exact walkFork rfl rfl rfl z8_01020320102_ok z8_01020320103_ok

private def z8_010203201210 : Tree := (fork (reject 1) (seven 1324110078146) (seven 1463798231234) (seven 1463696515266))
private theorem z8_010203201210_ok : walk 8 32 23 12 1649796 z8_010203201210 = true := by
  rfl

private def z8_010203201213 : Tree := (fork (seven 1461549031618) (seven 1324110078146) (seven 1324110078146) (reject 1))
private theorem z8_010203201213_ok : walk 8 32 23 12 14232708 z8_010203201213 = true := by
  rfl

private def z8_01020320121 : Tree := (fork z8_010203201210 (reject 1) (reject 2) z8_010203201213)
private theorem z8_01020320121_ok : walk 8 32 23 11 1649796 z8_01020320121 = true := by
  unfold z8_01020320121
  exact walkFork rfl z8_010203201210_ok rfl rfl z8_010203201213_ok

private def z8_0102032012 : Tree := (fork (seven 1324110078146) z8_01020320121 (reject 1) (seven 1461549031618))
private theorem z8_0102032012_ok : walk 8 32 23 10 601220 z8_0102032012 = true := by
  unfold z8_0102032012
  exact walkFork rfl rfl z8_01020320121_ok rfl rfl

private def z8_010203201302 : Tree := (fork (seven 1738675085506) (seven 1324110078146) (reject 1) (seven 1324110078146))
private theorem z8_010203201302_ok : walk 8 32 23 12 9251972 z8_010203201302 = true := by
  rfl

private def z8_010203201303 : Tree := (fork (reject 2) (seven 1324110078146) (seven 1667707461826) (reject 1))
private theorem z8_010203201303_ok : walk 8 32 23 12 13446276 z8_010203201303 = true := by
  rfl

private def z8_01020320130 : Tree := (fork (reject 1) (seven 1669854945474) z8_010203201302 z8_010203201303)
private theorem z8_01020320130_ok : walk 8 32 23 11 863364 z8_01020320130 = true := by
  unfold z8_01020320130
  exact walkFork rfl rfl rfl z8_010203201302_ok z8_010203201303_ok

private def z8_01020320131 : Tree := (fork (fork (reject 1) (seven 1324110078146) (seven 1738676134082) (seven 1669854945474)) (reject 1) (seven 1324110078146) (reject 2))
private theorem z8_01020320131_ok : walk 8 32 23 11 1911940 z8_01020320131 = true := by
  rfl

private def z8_01020320132 : Tree := (fork (seven 1324110078146) (seven 1669854945474) (reject 1) (fork (seven 1736426938562) (seven 1324110078146) (reject 2) (reject 1)))
private theorem z8_01020320132_ok : walk 8 32 23 11 2960516 z8_01020320132 = true := by
  rfl

private def z8_0102032013 : Tree := (fork z8_01020320130 z8_01020320131 z8_01020320132 (reject 1))
private theorem z8_0102032013_ok : walk 8 32 23 10 863364 z8_0102032013 = true := by
  unfold z8_0102032013
  exact walkFork rfl z8_01020320130_ok z8_01020320131_ok z8_01020320132_ok rfl

private def z8_010203201 : Tree := (fork z8_0102032010 (reject 1) z8_0102032012 z8_0102032013)
private theorem z8_010203201_ok : walk 8 32 23 9 76932 z8_010203201 = true := by
  unfold z8_010203201
  exact walkFork rfl z8_0102032010_ok rfl z8_0102032012_ok z8_0102032013_ok

private def z8_010203202102 : Tree := (fork (fork (reject 1) (seven 1324110078146) (reject 2) (seven 1463798231234)) (reject 3) (reject 1) (seven 1461549031618))
private theorem z8_010203202102_ok : walk 8 32 23 12 8793220 z8_010203202102 = true := by
  rfl

private def z8_010203202103 : Tree := (fork (seven 1740721905858) (seven 1324110078146) (seven 1463696515266) (reject 1))
private theorem z8_010203202103_ok : walk 8 32 23 12 12987524 z8_010203202103 = true := by
  rfl

private def z8_01020320210 : Tree := (fork (reject 1) (seven 2150891282626) z8_010203202102 z8_010203202103)
private theorem z8_01020320210_ok : walk 8 32 23 11 404612 z8_01020320210 = true := by
  unfold z8_01020320210
  exact walkFork rfl rfl rfl z8_010203202102_ok z8_010203202103_ok

private def z8_01020320212 : Tree := (fork (seven 1324110078146) (reject 2) (reject 1) (seven 1461549031618))
private theorem z8_01020320212_ok : walk 8 32 23 11 2501764 z8_01020320212 = true := by
  rfl

private def z8_010203202130 : Tree := (fork (reject 1) (seven 1324110078146) (seven 1463797178562) (seven 1461549031618))
private theorem z8_010203202130_ok : walk 8 32 23 12 3550340 z8_010203202130 = true := by
  rfl

private def z8_01020320213 : Tree := (fork z8_010203202130 (seven 1324110078146) (seven 1324110078146) (reject 1))
private theorem z8_01020320213_ok : walk 8 32 23 11 3550340 z8_01020320213 = true := by
  unfold z8_01020320213
  exact walkFork rfl z8_010203202130_ok rfl rfl rfl

private def z8_0102032021 : Tree := (fork z8_01020320210 (reject 1) z8_01020320212 z8_01020320213)
private theorem z8_0102032021_ok : walk 8 32 23 10 404612 z8_0102032021 = true := by
  unfold z8_0102032021
  exact walkFork rfl z8_01020320210_ok rfl z8_01020320212_ok z8_01020320213_ok

private def z8_010203202301 : Tree := (fork (seven 1461549031618) (reject 1) (seven 1324110078146) (seven 1324110078146))
private theorem z8_010203202301_ok : walk 8 32 23 12 5123204 z8_010203202301 = true := by
  rfl

private def z8_010203202302 : Tree := (fork (fork (reject 1) (seven 1324110078146) (reject 2) (seven 1463797178562)) (seven 1461549031618) (reject 1) (reject 3))
private theorem z8_010203202302_ok : walk 8 32 23 12 9317508 z8_010203202302 = true := by
  rfl

private def z8_01020320230 : Tree := (fork (reject 1) z8_010203202301 z8_010203202302 (seven 1461549031618))
private theorem z8_01020320230_ok : walk 8 32 23 11 928900 z8_01020320230 = true := by
  unfold z8_01020320230
  exact walkFork rfl rfl z8_010203202301_ok z8_010203202302_ok rfl

private def z8_010203202310 : Tree := (fork (reject 1) (seven 1324110078146) (seven 1463798227138) (seven 1463696515266))
private theorem z8_010203202310_ok : walk 8 32 23 12 1977476 z8_010203202310 = true := by
  rfl

private def z8_01020320231 : Tree := (fork z8_010203202310 (reject 1) (seven 1324110078146) (seven 1324110078146))
private theorem z8_01020320231_ok : walk 8 32 23 11 1977476 z8_01020320231 = true := by
  unfold z8_01020320231
  exact walkFork rfl z8_010203202310_ok rfl rfl rfl

private def z8_01020320232 : Tree := (fork (seven 1324110078146) (fork (seven 1463696515266) (reject 1) (seven 1324110078146) (seven 1324110078146)) (reject 1) (reject 2))
private theorem z8_01020320232_ok : walk 8 32 23 11 3026052 z8_01020320232 = true := by
  rfl

private def z8_0102032023 : Tree := (fork z8_01020320230 z8_01020320231 z8_01020320232 (reject 1))
private theorem z8_0102032023_ok : walk 8 32 23 10 928900 z8_0102032023 = true := by
  unfold z8_0102032023
  exact walkFork rfl z8_01020320230_ok z8_01020320231_ok z8_01020320232_ok rfl

private def z8_010203202 : Tree := (fork (reject 2) z8_0102032021 (reject 1) z8_0102032023)
private theorem z8_010203202_ok : walk 8 32 23 9 142468 z8_010203202 = true := by
  unfold z8_010203202
  exact walkFork rfl rfl z8_0102032021_ok rfl z8_0102032023_ok

private def z8_01020320 : Tree := (fork (reject 1) z8_010203201 z8_010203202 (reject 3))
private theorem z8_01020320_ok : walk 8 32 23 8 11396 z8_01020320 = true := by
  unfold z8_01020320
  exact walkFork rfl rfl z8_010203201_ok z8_010203202_ok rfl

private def z8_01020321012 : Tree := (fork (seven 1324110078146) (seven 1324110078146) (reject 1) (seven 1461549031618))
private theorem z8_01020321012_ok : walk 8 32 23 11 2387076 z8_01020321012 = true := by
  rfl

private def z8_010203210130 : Tree := (fork (reject 1) (seven 1324110078146) (seven 1463797178562) (seven 1461549031618))
private theorem z8_010203210130_ok : walk 8 32 23 12 3435652 z8_010203210130 = true := by
  rfl

private def z8_01020321013 : Tree := (fork z8_010203210130 (seven 1324110078146) (seven 1324110078146) (reject 1))
private theorem z8_01020321013_ok : walk 8 32 23 11 3435652 z8_01020321013 = true := by
  unfold z8_01020321013
  exact walkFork rfl z8_010203210130_ok rfl rfl rfl

private def z8_0102032101 : Tree := (fork (reject 2) (reject 1) z8_01020321012 z8_01020321013)
private theorem z8_0102032101_ok : walk 8 32 23 10 289924 z8_0102032101 = true := by
  unfold z8_0102032101
  exact walkFork rfl rfl rfl z8_01020321012_ok z8_01020321013_ok

private def z8_010203210201 : Tree := (fork (seven 2428051943811) (reject 1) (seven 1324110078146) (seven 1324110078146))
private theorem z8_010203210201_ok : walk 8 32 23 12 4746372 z8_010203210201 = true := by
  rfl

private def z8_010203210203 : Tree := (fork (fork (reject 1) (seven 1463798231234) (seven 1463798231234) (reject 2)) (seven 1463798231234) (reject 6) (reject 1))
private theorem z8_010203210203_ok : walk 8 32 23 12 13134980 z8_010203210203 = true := by
  rfl

private def z8_01020321020 : Tree := (fork (reject 1) z8_010203210201 (reject 2) z8_010203210203)
private theorem z8_01020321020_ok : walk 8 32 23 11 552068 z8_01020321020 = true := by
  unfold z8_01020321020
  exact walkFork rfl rfl z8_010203210201_ok rfl z8_010203210203_ok

private def z8_01020321021 : Tree := (fork (reject 3) (reject 1) (seven 1463696515266) (fork (seven 1740822569154) (seven 1324110078146) (seven 1324110078146) (reject 1)))
private theorem z8_01020321021_ok : walk 8 32 23 11 1600644 z8_01020321021 = true := by
  rfl

private def z8_010203210230 : Tree := (fork (reject 1) (seven 1461549031618) (seven 1463797178562) (seven 1461549031618))
private theorem z8_010203210230_ok : walk 8 32 23 12 3697796 z8_010203210230 = true := by
  rfl

private def z8_010203210231 : Tree := (fork (seven 1740857172162) (reject 1) (seven 1324110078146) (seven 1324110078146))
private theorem z8_010203210231_ok : walk 8 32 23 12 7892100 z8_010203210231 = true := by
  rfl

private def z8_01020321023 : Tree := (fork z8_010203210230 z8_010203210231 (seven 1461549031618) (reject 1))
private theorem z8_01020321023_ok : walk 8 32 23 11 3697796 z8_01020321023 = true := by
  unfold z8_01020321023
  exact walkFork rfl z8_010203210230_ok z8_010203210231_ok rfl rfl

private def z8_0102032102 : Tree := (fork z8_01020321020 z8_01020321021 (reject 1) z8_01020321023)
private theorem z8_0102032102_ok : walk 8 32 23 10 552068 z8_0102032102 = true := by
  unfold z8_0102032102
  exact walkFork rfl z8_01020321020_ok z8_01020321021_ok rfl z8_01020321023_ok

private def z8_010203210301 : Tree := (fork (seven 1740857176258) (reject 1) (seven 1463696515266) (seven 1669854945474))
private theorem z8_010203210301_ok : walk 8 32 23 12 5008516 z8_010203210301 = true := by
  rfl

private def z8_010203210302 : Tree := (fork (fork (reject 1) (seven 1463696515266) (reject 2) (seven 1672136646850)) (seven 1463696515266) (reject 1) (seven 1463696515266))
private theorem z8_010203210302_ok : walk 8 32 23 12 9202820 z8_010203210302 = true := by
  rfl

private def z8_01020321030 : Tree := (fork (reject 1) z8_010203210301 z8_010203210302 (reject 2))
private theorem z8_01020321030_ok : walk 8 32 23 11 814212 z8_01020321030 = true := by
  unfold z8_01020321030
  exact walkFork rfl rfl z8_010203210301_ok z8_010203210302_ok rfl

private def z8_010203210310 : Tree := (fork (reject 1) (seven 1463696515266) (seven 1740857172162) (reject 3))
private theorem z8_010203210310_ok : walk 8 32 23 12 1862788 z8_010203210310 = true := by
  rfl

private def z8_010203210313 : Tree := (fork (seven 1740721905858) (reject 2) (seven 1669854945474) (reject 1))
private theorem z8_010203210313_ok : walk 8 32 23 12 14445700 z8_010203210313 = true := by
  rfl

private def z8_01020321031 : Tree := (fork z8_010203210310 (reject 1) (seven 1463696515266) z8_010203210313)
private theorem z8_01020321031_ok : walk 8 32 23 11 1862788 z8_01020321031 = true := by
  unfold z8_01020321031
  exact walkFork rfl z8_010203210310_ok rfl rfl z8_010203210313_ok

private def z8_010203210320 : Tree := (fork (reject 1) (seven 1669854945474) (seven 1463696515266) (seven 1463696515266))
private theorem z8_010203210320_ok : walk 8 32 23 12 2911364 z8_010203210320 = true := by
  rfl

private def z8_010203210323 : Tree := (fork (seven 1740721905858) (seven 1463696515266) (reject 2) (reject 1))
private theorem z8_010203210323_ok : walk 8 32 23 12 15494276 z8_010203210323 = true := by
  rfl

private def z8_01020321032 : Tree := (fork z8_010203210320 (reject 4) (reject 1) z8_010203210323)
private theorem z8_01020321032_ok : walk 8 32 23 11 2911364 z8_01020321032 = true := by
  unfold z8_01020321032
  exact walkFork rfl z8_010203210320_ok rfl rfl z8_010203210323_ok

private def z8_0102032103 : Tree := (fork z8_01020321030 z8_01020321031 z8_01020321032 (reject 1))
private theorem z8_0102032103_ok : walk 8 32 23 10 814212 z8_0102032103 = true := by
  unfold z8_0102032103
  exact walkFork rfl z8_01020321030_ok z8_01020321031_ok z8_01020321032_ok rfl

private def z8_010203210 : Tree := (fork (reject 1) z8_0102032101 z8_0102032102 z8_0102032103)
private theorem z8_010203210_ok : walk 8 32 23 9 27780 z8_010203210 = true := by
  unfold z8_010203210
  exact walkFork rfl rfl z8_0102032101_ok z8_0102032102_ok z8_0102032103_ok

private def z8_01020321201 : Tree := (fork (fork (reject 1) (reject 2) (seven 1463798231427) (seven 1463696515266)) (reject 1) (seven 1324110078146) (seven 1324110078146))
private theorem z8_01020321201_ok : walk 8 32 23 11 1207428 z8_01020321201 = true := by
  rfl

private def z8_01020321202 : Tree := (fork (reject 2) (fork (seven 1463696515266) (reject 1) (seven 1324110078146) (seven 1324110078146)) (reject 1) (seven 1461549031618))
private theorem z8_01020321202_ok : walk 8 32 23 11 2256004 z8_01020321202 = true := by
  rfl

private def z8_01020321203 : Tree := (fork (fork (reject 1) (seven 1324110078146) (seven 1324110078146) (reject 2)) (seven 1324110078146) (seven 1324110078146) (reject 1))
private theorem z8_01020321203_ok : walk 8 32 23 11 3304580 z8_01020321203 = true := by
  rfl

private def z8_0102032120 : Tree := (fork (reject 1) z8_01020321201 z8_01020321202 z8_01020321203)
private theorem z8_0102032120_ok : walk 8 32 23 10 158852 z8_0102032120 = true := by
  unfold z8_0102032120
  exact walkFork rfl rfl z8_01020321201_ok z8_01020321202_ok z8_01020321203_ok

private def z8_010203212302 : Tree := (fork (fork (reject 1) (seven 1324110078146) (reject 2) (seven 1463797178562)) (seven 1461549031618) (reject 1) (seven 1324110078146))
private theorem z8_010203212302_ok : walk 8 32 23 12 9333892 z8_010203212302 = true := by
  rfl

private def z8_01020321230 : Tree := (fork (reject 1) (seven 1669854945474) z8_010203212302 (seven 1461549031618))
private theorem z8_01020321230_ok : walk 8 32 23 11 945284 z8_01020321230 = true := by
  unfold z8_01020321230
  exact walkFork rfl rfl rfl z8_010203212302_ok rfl

private def z8_010203212310 : Tree := (fork (reject 1) (seven 1324110078146) (seven 1463798227138) (seven 1463696515266))
private theorem z8_010203212310_ok : walk 8 32 23 12 1993860 z8_010203212310 = true := by
  rfl

private def z8_01020321231 : Tree := (fork z8_010203212310 (reject 1) (seven 1324110078146) (seven 1324110078146))
private theorem z8_01020321231_ok : walk 8 32 23 11 1993860 z8_01020321231 = true := by
  unfold z8_01020321231
  exact walkFork rfl z8_010203212310_ok rfl rfl rfl

private def z8_01020321232 : Tree := (fork (seven 1324110078146) (seven 1669854945474) (reject 1) (reject 2))
private theorem z8_01020321232_ok : walk 8 32 23 11 3042436 z8_01020321232 = true := by
  rfl

private def z8_0102032123 : Tree := (fork z8_01020321230 z8_01020321231 z8_01020321232 (reject 1))
private theorem z8_0102032123_ok : walk 8 32 23 10 945284 z8_0102032123 = true := by
  unfold z8_0102032123
  exact walkFork rfl z8_01020321230_ok z8_01020321231_ok z8_01020321232_ok rfl

private def z8_010203212 : Tree := (fork z8_0102032120 (reject 2) (reject 1) z8_0102032123)
private theorem z8_010203212_ok : walk 8 32 23 9 158852 z8_010203212 = true := by
  unfold z8_010203212
  exact walkFork rfl z8_0102032120_ok rfl rfl z8_0102032123_ok

private def z8_010203213010 : Tree := (fork (reject 1) (reject 2) (fork (seven 1463798231426) (seven 1324110078146) (reject 1) (seven 1324110078146)) (seven 1463696515266))
private theorem z8_010203213010_ok : walk 8 32 23 12 1272964 z8_010203213010 = true := by
  rfl

private def z8_01020321301 : Tree := (fork z8_010203213010 (reject 1) (seven 1324110078146) (seven 1324110078146))
private theorem z8_01020321301_ok : walk 8 32 23 11 1272964 z8_01020321301 = true := by
  unfold z8_01020321301
  exact walkFork rfl z8_010203213010_ok rfl rfl rfl

private def z8_010203213020 : Tree := (fork (reject 1) (seven 1669854945474) (reject 2) (seven 1463797178562))
private theorem z8_010203213020_ok : walk 8 32 23 12 2321540 z8_010203213020 = true := by
  rfl

private def z8_010203213021 : Tree := (fork (seven 1740857176258) (reject 1) (seven 1324110078146) (seven 1324110078146))
private theorem z8_010203213021_ok : walk 8 32 23 12 6515844 z8_010203213021 = true := by
  rfl

private def z8_01020321302 : Tree := (fork z8_010203213020 z8_010203213021 (reject 1) (seven 1461549031618))
private theorem z8_01020321302_ok : walk 8 32 23 11 2321540 z8_01020321302 = true := by
  unfold z8_01020321302
  exact walkFork rfl z8_010203213020_ok z8_010203213021_ok rfl rfl

private def z8_01020321303 : Tree := (fork (reject 2) (fork (seven 1740857172162) (reject 1) (seven 1324110078146) (seven 1324110078146)) (seven 1461549031618) (reject 1))
private theorem z8_01020321303_ok : walk 8 32 23 11 3370116 z8_01020321303 = true := by
  rfl

private def z8_0102032130 : Tree := (fork (reject 1) z8_01020321301 z8_01020321302 z8_01020321303)
private theorem z8_0102032130_ok : walk 8 32 23 10 224388 z8_0102032130 = true := by
  unfold z8_0102032130
  exact walkFork rfl rfl z8_01020321301_ok z8_01020321302_ok z8_01020321303_ok

private def z8_010203213102 : Tree := (fork (fork (reject 1) (seven 1324110078146) (reject 2) (seven 1463798227138)) (seven 1944732852418) (reject 1) (seven 1461549031618))
private theorem z8_010203213102_ok : walk 8 32 23 12 8875140 z8_010203213102 = true := by
  rfl

private def z8_010203213103 : Tree := (fork (seven 1461549031618) (seven 1324110078146) (seven 1463696515266) (reject 1))
private theorem z8_010203213103_ok : walk 8 32 23 12 13069444 z8_010203213103 = true := by
  rfl

private def z8_01020321310 : Tree := (fork (reject 1) (seven 1669854945474) z8_010203213102 z8_010203213103)
private theorem z8_01020321310_ok : walk 8 32 23 11 486532 z8_01020321310 = true := by
  unfold z8_01020321310
  exact walkFork rfl rfl rfl z8_010203213102_ok z8_010203213103_ok

private def z8_01020321312 : Tree := (fork (seven 1324110078146) (seven 1669854945474) (reject 1) (seven 1461549031618))
private theorem z8_01020321312_ok : walk 8 32 23 11 2583684 z8_01020321312 = true := by
  rfl

private def z8_0102032131 : Tree := (fork z8_01020321310 (reject 1) z8_01020321312 (reject 2))
private theorem z8_0102032131_ok : walk 8 32 23 10 486532 z8_0102032131 = true := by
  unfold z8_0102032131
  exact walkFork rfl z8_01020321310_ok rfl z8_01020321312_ok rfl

private def z8_0102032132 : Tree := (fork (seven 1324110078146) (reject 3) (reject 1) (fork (seven 1736426938562) (seven 1669854945474) (reject 2) (reject 1)))
private theorem z8_0102032132_ok : walk 8 32 23 10 748676 z8_0102032132 = true := by
  rfl

private def z8_010203213 : Tree := (fork z8_0102032130 z8_0102032131 z8_0102032132 (reject 1))
private theorem z8_010203213_ok : walk 8 32 23 9 224388 z8_010203213 = true := by
  unfold z8_010203213
  exact walkFork rfl z8_0102032130_ok z8_0102032131_ok z8_0102032132_ok rfl

private def z8_01020321 : Tree := (fork z8_010203210 (reject 1) z8_010203212 z8_010203213)
private theorem z8_01020321_ok : walk 8 32 23 8 27780 z8_01020321 = true := by
  unfold z8_01020321
  exact walkFork rfl z8_010203210_ok rfl z8_010203212_ok z8_010203213_ok

private def z8_010203230102 : Tree := (fork (fork (reject 1) (seven 1324110078146) (reject 2) (seven 1463798231426)) (seven 1669854945474) (reject 1) (seven 1461549031618))
private theorem z8_010203230102_ok : walk 8 32 23 12 8711300 z8_010203230102 = true := by
  rfl

private def z8_010203230103 : Tree := (fork (seven 1461549031618) (seven 1324110078146) (seven 1463696515266) (reject 1))
private theorem z8_010203230103_ok : walk 8 32 23 12 12905604 z8_010203230103 = true := by
  rfl

private def z8_01020323010 : Tree := (fork (reject 1) (reject 2) z8_010203230102 z8_010203230103)
private theorem z8_01020323010_ok : walk 8 32 23 11 322692 z8_01020323010 = true := by
  unfold z8_01020323010
  exact walkFork rfl rfl rfl z8_010203230102_ok z8_010203230103_ok

private def z8_01020323012 : Tree := (fork (seven 1324110078146) (seven 1669854945474) (reject 1) (seven 1461549031618))
private theorem z8_01020323012_ok : walk 8 32 23 11 2419844 z8_01020323012 = true := by
  rfl

private def z8_01020323013 : Tree := (fork (fork (reject 1) (reject 3) (seven 1463797178562) (seven 1461549031618)) (seven 1324110078146) (seven 1324110078146) (reject 1))
private theorem z8_01020323013_ok : walk 8 32 23 11 3468420 z8_01020323013 = true := by
  rfl

private def z8_0102032301 : Tree := (fork z8_01020323010 (reject 1) z8_01020323012 z8_01020323013)
private theorem z8_0102032301_ok : walk 8 32 23 10 322692 z8_0102032301 = true := by
  unfold z8_0102032301
  exact walkFork rfl z8_01020323010_ok rfl z8_01020323012_ok z8_01020323013_ok

private def z8_010203230201 : Tree := (fork (seven 1740721905858) (reject 1) (seven 1324110078146) (seven 1324110078146))
private theorem z8_010203230201_ok : walk 8 32 23 12 4779140 z8_010203230201 = true := by
  rfl

private def z8_010203230203 : Tree := (fork (seven 1740822569154) (seven 1463797178562) (seven 1463797178562) (reject 1))
private theorem z8_010203230203_ok : walk 8 32 23 12 13167748 z8_010203230203 = true := by
  rfl

private def z8_01020323020 : Tree := (fork (reject 1) z8_010203230201 (reject 2) z8_010203230203)
private theorem z8_01020323020_ok : walk 8 32 23 11 584836 z8_01020323020 = true := by
  unfold z8_01020323020
  exact walkFork rfl rfl z8_010203230201_ok rfl z8_010203230203_ok

private def z8_010203230210 : Tree := (fork (reject 1) (seven 1324110078146) (seven 1463798231234) (seven 1463696515266))
private theorem z8_010203230210_ok : walk 8 32 23 12 1633412 z8_010203230210 = true := by
  rfl

private def z8_010203230213 : Tree := (fork (seven 1461549031618) (seven 1324110078146) (seven 1324110078146) (reject 1))
private theorem z8_010203230213_ok : walk 8 32 23 12 14216324 z8_010203230213 = true := by
  rfl

private def z8_01020323021 : Tree := (fork z8_010203230210 (reject 1) (seven 1324110078146) z8_010203230213)
private theorem z8_01020323021_ok : walk 8 32 23 11 1633412 z8_01020323021 = true := by
  unfold z8_01020323021
  exact walkFork rfl z8_010203230210_ok rfl rfl z8_010203230213_ok

private def z8_0102032302 : Tree := (fork z8_01020323020 z8_01020323021 (reject 1) (seven 1461549031618))
private theorem z8_0102032302_ok : walk 8 32 23 10 584836 z8_0102032302 = true := by
  unfold z8_0102032302
  exact walkFork rfl z8_01020323020_ok z8_01020323021_ok rfl rfl

private def z8_010203230310 : Tree := (fork (reject 1) (seven 1461549031618) (seven 1740823617730) (fork (seven 1461549031618) (reject 3) (seven 1672002429122) (reject 1)))
private theorem z8_010203230310_ok : walk 8 32 23 12 1895556 z8_010203230310 = true := by
  rfl

private def z8_010203230313 : Tree := (fork (seven 1461549031618) (reject 2) (seven 1667707461826) (reject 1))
private theorem z8_010203230313_ok : walk 8 32 23 12 14478468 z8_010203230313 = true := by
  rfl

private def z8_01020323031 : Tree := (fork z8_010203230310 (reject 1) (seven 1461549031618) z8_010203230313)
private theorem z8_01020323031_ok : walk 8 32 23 11 1895556 z8_01020323031 = true := by
  unfold z8_01020323031
  exact walkFork rfl z8_010203230310_ok rfl rfl z8_010203230313_ok

private def z8_01020323032 : Tree := (fork (seven 1461549031618) (fork (seven 1740721905858) (reject 1) (seven 1461549031618) (seven 1667707461826)) (reject 1) (reject 4))
private theorem z8_01020323032_ok : walk 8 32 23 11 2944132 z8_01020323032 = true := by
  rfl

private def z8_0102032303 : Tree := (fork (reject 2) z8_01020323031 z8_01020323032 (reject 1))
private theorem z8_0102032303_ok : walk 8 32 23 10 846980 z8_0102032303 = true := by
  unfold z8_0102032303
  exact walkFork rfl rfl z8_01020323031_ok z8_01020323032_ok rfl

private def z8_010203230 : Tree := (fork (reject 1) z8_0102032301 z8_0102032302 z8_0102032303)
private theorem z8_010203230_ok : walk 8 32 23 9 60548 z8_010203230 = true := by
  unfold z8_010203230
  exact walkFork rfl rfl z8_0102032301_ok z8_0102032302_ok z8_0102032303_ok

private def z8_01020323101 : Tree := (fork (reject 2) (reject 1) (seven 1324110078146) (seven 1324110078146))
private theorem z8_01020323101_ok : walk 8 32 23 11 1174660 z8_01020323101 = true := by
  rfl

private def z8_01020323102 : Tree := (fork (fork (reject 1) (seven 1669854945474) (reject 2) (seven 1463798227138)) (seven 1669854945474) (reject 1) (seven 1461549031618))
private theorem z8_01020323102_ok : walk 8 32 23 11 2223236 z8_01020323102 = true := by
  rfl

private def z8_01020323103 : Tree := (fork (fork (reject 1) (seven 1324110078146) (seven 1463797178562) (reject 2)) (seven 1324110078146) (seven 1463696515266) (reject 1))
private theorem z8_01020323103_ok : walk 8 32 23 11 3271812 z8_01020323103 = true := by
  rfl

private def z8_0102032310 : Tree := (fork (reject 1) z8_01020323101 z8_01020323102 z8_01020323103)
private theorem z8_0102032310_ok : walk 8 32 23 10 126084 z8_0102032310 = true := by
  unfold z8_0102032310
  exact walkFork rfl rfl z8_01020323101_ok z8_01020323102_ok z8_01020323103_ok

private def z8_010203231210 : Tree := (fork (reject 1) (seven 1324110078146) (seven 1463798231234) (seven 1463696515266))
private theorem z8_010203231210_ok : walk 8 32 23 12 1698948 z8_010203231210 = true := by
  rfl

private def z8_010203231213 : Tree := (fork (seven 1461549031618) (seven 1324110078146) (seven 1324110078146) (reject 1))
private theorem z8_010203231213_ok : walk 8 32 23 12 14281860 z8_010203231213 = true := by
  rfl

private def z8_01020323121 : Tree := (fork z8_010203231210 (reject 1) (reject 2) z8_010203231213)
private theorem z8_01020323121_ok : walk 8 32 23 11 1698948 z8_01020323121 = true := by
  unfold z8_01020323121
  exact walkFork rfl z8_010203231210_ok rfl rfl z8_010203231213_ok

private def z8_0102032312 : Tree := (fork (seven 1324110078146) z8_01020323121 (reject 1) (seven 1461549031618))
private theorem z8_0102032312_ok : walk 8 32 23 10 650372 z8_0102032312 = true := by
  unfold z8_0102032312
  exact walkFork rfl rfl z8_01020323121_ok rfl rfl

private def z8_010203231302 : Tree := (fork (seven 1463797178562) (seven 1324110078146) (reject 1) (seven 1324110078146))
private theorem z8_010203231302_ok : walk 8 32 23 12 9301124 z8_010203231302 = true := by
  rfl

private def z8_01020323130 : Tree := (fork (reject 1) (seven 1669854945474) z8_010203231302 (seven 1461549031618))
private theorem z8_01020323130_ok : walk 8 32 23 11 912516 z8_01020323130 = true := by
  unfold z8_01020323130
  exact walkFork rfl rfl rfl z8_010203231302_ok rfl

private def z8_01020323132 : Tree := (fork (seven 1324110078146) (seven 1669854945474) (reject 1) (fork (seven 1736426938562) (reject 4) (reject 2) (reject 1)))
private theorem z8_01020323132_ok : walk 8 32 23 11 3009668 z8_01020323132 = true := by
  rfl

private def z8_0102032313 : Tree := (fork z8_01020323130 (reject 2) z8_01020323132 (reject 1))
private theorem z8_0102032313_ok : walk 8 32 23 10 912516 z8_0102032313 = true := by
  unfold z8_0102032313
  exact walkFork rfl z8_01020323130_ok rfl z8_01020323132_ok rfl

private def z8_010203231 : Tree := (fork z8_0102032310 (reject 1) z8_0102032312 z8_0102032313)
private theorem z8_010203231_ok : walk 8 32 23 9 126084 z8_010203231 = true := by
  unfold z8_010203231
  exact walkFork rfl z8_0102032310_ok rfl z8_0102032312_ok z8_0102032313_ok

private def z8_01020323 : Tree := (fork z8_010203230 z8_010203231 (reject 2) (reject 1))
private theorem z8_01020323_ok : walk 8 32 23 8 60548 z8_01020323 = true := by
  unfold z8_01020323
  exact walkFork rfl z8_010203230_ok z8_010203231_ok rfl rfl

private def z8_0102032 : Tree := (fork z8_01020320 z8_01020321 (reject 1) z8_01020323)
private theorem z8_0102032_ok : walk 8 32 23 7 11396 z8_0102032 = true := by
  unfold z8_0102032
  exact walkFork rfl z8_01020320_ok z8_01020321_ok rfl z8_01020323_ok

private def z8_010203 : Tree := (fork z8_0102030 z8_0102031 z8_0102032 (reject 1))
private theorem z8_010203_ok : walk 8 32 23 6 3204 z8_010203 = true := by
  unfold z8_010203
  exact walkFork rfl z8_0102030_ok z8_0102031_ok z8_0102032_ok rfl

private def z8_01020 : Tree := (fork (reject 1) z8_010201 (reject 2) z8_010203)
private theorem z8_01020_ok : walk 8 32 23 5 132 z8_01020 = true := by
  unfold z8_01020
  exact walkFork rfl rfl z8_010201_ok rfl z8_010203_ok

end SqPrefix

open SqPrefix

theorem OMA.solution : OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  fromTrees z6_01020_ok z8_01020_ok
