import OMAReductions.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @yi908478-oss
-- Source: https://arxiv.org/abs/1910.06226
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/390718
/-!
Use the prefix normalization and the two-shift idea of the upstream
reductions. The local test conflicts two possible failures by comparing
the letters they force in the unread suffix, as in the adjacent H1 case.
Here the test runs only up to a local length n. Its finite trees use
different parameters at different prefixes.

For an insertion that succeeds locally but fails on the whole word take
a square of minimum positive period k and starting index a. Distinct
lost insertions have distinct periods. For a second such witness (b,l)
with k < l, we have
  a + 2*k ≤ g + l  or  a + 3*k + 1 ≤ b + 2*l
where g bounds the gaps. Otherwise the second word has a square of
period l-k. The two lower bounds in enough track the growth of a+2*k
and a+3*k respectively. This bounds the number of further losses.

Only the finite certificates are supplied as data. The checker and its
correctness proof below use sf_iff and ins_get from the R2 reduction.
-/

namespace SqLong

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

/-- A finite bound on the number of newly spoiled insertions. For each loss we
track lower bounds p on the square end and q on the end plus its period. -/
def enough (g N p q : ℕ) : ℕ → Bool
  | 0 => decide (N+1 < p)
  | m+1 => enough g N (min (2*(p-g)) (q+1))
      (min (3*(p-g)) (q+1+(q+2-g)/2)) m

def leafCheck (j N low t w g n m code : ℕ) : Bool :=
  decide (g ≤ j ∧ g < n ∧ 2*g ≤ n+1 ∧ t ≤ n ∧ n ≤ low) &&
  (enough g N (n+2) (n+2+(n+3-g)/2) m &&
    valid g t (rows w t n code ((5+m)+1)))

inductive Tree where
  | reject (k : ℕ)
  | claim (g n m code : ℕ)
  | fork (a b c d : Tree)

def walk (j n low t w : ℕ) : Tree → Bool
  | .reject k =>
    (decide (0 < k) && decide (2*k ≤ t)) && (seg w (t-2*k) k == seg w (t-k) k)
  | .claim g u m p => leafCheck j n low t w g u m p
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

end SqLong

namespace SqLong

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

private def Goal (m j : ℕ) (x : List (Fin 4)) : Prop :=
  ∃ T : Finset Move, m ≤ T.card ∧ ∀ r ∈ T, r.1 ≤ j ∧ Good x r

private lemma localSound {x : List (Fin 4)} {w t n j p m : ℕ}
    (hn : x.length ≤ n) (ht : t ≤ x.length) (tr : Reads w t x)
    (sf : SquareFree x) (ok : valid j t (rows w t n p (m+1)) = true) : Goal m j x := by
  classical
  let rs := rows w t n p (m+1)
  let S := (rs.map choice).toFinset
  obtain ⟨nod,lim,pair⟩ := validFacts ok
  have size : S.card = m+1 := by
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


private def placed (x : List (Fin 4)) (r : Move) : List (Fin 4) :=
  x.take r.1 ++ r.2 :: x.drop r.1

private lemma placed_len (x : List (Fin 4)) (r : Move) (hr : r.1 ≤ x.length) :
    (placed x r).length = x.length+1 := by
  simp only [placed,List.length_append,List.length_cons,List.length_take,List.length_drop]
  omega

private lemma placed_before (x : List (Fin 4)) (r : Move) (hr : r.1 ≤ x.length)
    (i : ℕ) (hi : i < r.1) : (placed x r)[i]? = x[i]? := by
  unfold placed
  rw [ins_get _ _ _ hr, if_pos hi]

private lemma placed_after (x : List (Fin 4)) (r : Move) (hr : r.1 ≤ x.length)
    (i : ℕ) (hi : r.1 < i) : (placed x r)[i]? = x[i-1]? := by
  unfold placed
  rw [ins_get _ _ _ hr, if_neg (by omega), if_neg (by omega)]

private lemma placed_at (x : List (Fin 4)) (r : Move) (hr : r.1 ≤ x.length) :
    (placed x r)[r.1]? = some r.2 := by
  unfold placed
  rw [ins_get _ _ _ hr, if_neg (Nat.lt_irrefl _), if_pos rfl]

private lemma placed_take (x : List (Fin 4)) (r : Move) (n : ℕ) (hr : r.1 ≤ n)
    (hn : n ≤ x.length) (i : ℕ) (hi : i ≤ n) :
    (placed (x.take n) r)[i]? = (placed x r)[i]? := by
  have rx := hr.trans hn
  have rn : r.1 ≤ (x.take n).length := by rw [List.length_take]; omega
  rcases lt_trichotomy i r.1 with h | h | h
  · rw [placed_before _ _ rn i h,placed_before _ _ rx i h,List.getElem?_take,if_pos (by omega)]
  · subst i
    rw [placed_at _ _ rn,placed_at _ _ rx]
  · rw [placed_after _ _ rn i h,placed_after _ _ rx i h,List.getElem?_take,if_pos (by omega)]

private def Tandem (x : List (Fin 4)) (r : Move) (a k : ℕ) : Prop :=
  ∀ i, a ≤ i → i < a+k → (placed x r)[i]? = (placed x r)[i+k]?

/- For any losing move, use a square of minimum period among all squares after
the insertion. Its midpoint must lie strictly beyond the whole gap window. -/
private structure Late (x : List (Fin 4)) (g n : ℕ) (r : Move) (a k : ℕ) : Prop where
  gap : r.1 ≤ g
  inWord : r.1 ≤ x.length
  start : a ≤ r.1
  large : 2 ≤ k
  center : g+1 ≤ a+k
  delayed : n+2 ≤ a+2*k
  ends : a+2*k ≤ x.length+1
  agrees : Tandem x r a k
  shortest : ∀ i l, 1 ≤ l → l < k → i+2*l ≤ x.length+1 → ¬Tandem x r i l

private lemma lateWitness {x : List (Fin 4)} {g n : ℕ} (gn : g < n) (mid : 2*g ≤ n+1)
    (hn : n ≤ x.length) (sf : SquareFree x) (r : Move)
    (hr : r.1 ≤ g) (localOK : Good (x.take n) r) (bad : ¬Good x r) :
    ∃ a k, Late x g n r a k := by
  classical
  have rn : r.1 ≤ n := by omega
  have rx : r.1 ≤ x.length := by omega
  let S (k : ℕ) := 1 ≤ k ∧ ∃ a, a+2*k ≤ x.length+1 ∧ Tandem x r a k
  have ex : ∃ k, S k := by
    have err : ¬SquareFree (placed x r) := bad
    rw [sf_iff] at err
    push Not at err
    obtain ⟨a,k,pos,len,e⟩ := err
    rw [placed_len x r rx] at len
    exact ⟨k,pos,a,len,e⟩
  let k := Nat.find ex
  obtain ⟨pos,a,len,e⟩ : 1 ≤ k ∧ ∃ a, a+2*k ≤ x.length+1 ∧ Tandem x r a k :=
    Nat.find_spec ex
  have start : a ≤ r.1 := by
    by_contra h
    apply (sf_iff x).mp sf (a-1) k pos (by omega)
    intro i lo hi
    have h' := e (i+1) (by omega) (by omega)
    rw [placed_after _ _ rx (i+1) (by omega),
        placed_after _ _ rx (i+1+k) (by omega),
        show i+1-1=i by omega,show i+1+k-1=i+k by omega] at h'
    exact h'
  have delayed : n+2 ≤ a+2*k := by
    by_contra h
    have sz : (x.take n).length = n := by rw [List.length_take, min_eq_left hn]
    have br : r.1 ≤ (x.take n).length := by omega
    apply (sf_iff (placed (x.take n) r)).mp localOK a k pos
      (by rw [placed_len _ _ br,sz]; omega)
    intro i lo hi
    rw [placed_take _ _ _ rn hn i (by omega),placed_take _ _ _ rn hn (i+k) (by omega)]
    exact e i lo hi
  refine ⟨a,k,hr,rx,start,by omega,by omega,delayed,len,e,?_⟩
  intro i l pl lt bd same
  have le : k ≤ l := Nat.find_min' ex (show S l from ⟨pl,i,bd,same⟩)
  omega

private lemma orderedUnique {x : List (Fin 4)} {g n : ℕ} {r s : Move} {a b k : ℕ}
    (u : Late x g n r a k) (v : Late x g n s b k) (rs : r.1 ≤ s.1) : r = s := by
  have au := u.start
  have bv := v.start
  have cu := u.center
  have cv := v.center
  have gs := v.gap
  have pk := v.large
  have eq : (placed x r)[s.1]? = (placed x s)[s.1]? := by
    rw [u.agrees s.1 (by omega) (by omega),v.agrees s.1 (by omega) (by omega),
        placed_after x r u.inWord (s.1+k) (by omega),
        placed_after x s v.inWord (s.1+k) (by omega)]
  rcases Nat.eq_or_lt_of_le rs with e | lt
  · have left : (placed x r)[s.1]? = some r.2 := by
      rw [← e]
      exact placed_at _ _ u.inWord
    exact Prod.ext e (Option.some.inj (left.symm.trans (eq.trans (placed_at _ _ v.inWord))))
  · exfalso
    have sx := v.inWord
    apply v.shortest (s.1-1) 1 (by omega) (by omega) (by omega)
    intro i lo hi
    rw [show i=s.1-1 by omega, show s.1-1+1=s.1 by omega, ← eq,
        placed_before x s sx (s.1-1) (by omega),placed_after x r u.inWord s.1 lt]

/- Compare two distinct periods. On the overlap, transfer the two equalities
to the word of the later insertion. A gap of length l-k in that word is a
forbidden smaller period. This is stronger than comparing in the old word. -/
private lemma separation {x : List (Fin 4)} {g n : ℕ} {r s : Move} {a b k l : ℕ}
    (u : Late x g n r a k) (v : Late x g n s b l) (kl : k < l) :
    a+2*k ≤ g+l ∨ a+3*k+1 ≤ b+2*l := by
  by_contra h
  let d := l-k
  let z := max (g+1) (b+d)
  have dl : k+d=l := by unfold d; omega
  have zp : z ≥ g+1 := le_max_left _ _
  have zb : z ≥ b+d := le_max_right _ _
  have zu : z+d ≤ a+k := by unfold z; omega
  have zv : z+d ≤ b+k+2*d := by
    have cb := v.center
    unfold z
    omega
  have ar := u.start
  have rg := u.gap
  have sg := v.gap
  have ex := u.ends
  have pk := u.large
  apply v.shortest (z-d) d (by omega) (by omega) (by omega)
  intro i lo hi
  have left := u.agrees (i+d) (by omega) (by omega)
  have right := v.agrees i (by omega) (by omega)
  have startEq : (placed x r)[i+d]? = (placed x s)[i+d]? := by
    rw [placed_after x r u.inWord _ (by omega),placed_after x s v.inWord _ (by omega)]
  have stopEq : (placed x r)[i+d+k]? = (placed x s)[i+l]? := by
    rw [show i+d+k=i+l by omega,
        placed_after x r u.inWord _ (by omega),placed_after x s v.inWord _ (by omega)]
  exact right.trans (stopEq.symm.trans (left.symm.trans startEq))

private lemma advance {p q g a b k l : ℕ}
    (low₁ : p ≤ a+2*k) (low₂ : q ≤ a+3*k) (bg : b ≤ g)
    (sep : a+2*k ≤ g+l ∨ a+3*k+1 ≤ b+2*l) :
    min (2*(p-g)) (q+1) ≤ b+2*l ∧
    min (3*(p-g)) (q+1+(q+2-g)/2) ≤ b+3*l := by
  rcases sep with h | h
  · exact ⟨(min_le_left _ _).trans (by omega), (min_le_left _ _).trans (by omega)⟩
  · exact ⟨(min_le_right _ _).trans (by omega), (min_le_right _ _).trans (by omega)⟩

private def Remains (x : List (Fin 4)) (g n p q : ℕ) (r : Move) : Prop :=
  ∃ a k, Late x g n r a k ∧ p ≤ a+2*k ∧ q ≤ a+3*k

private lemma countLate {x : List (Fin 4)} {g n N : ℕ} (upper : x.length ≤ N)
    (m p q : ℕ) (D : Finset Move) (ok : enough g N p q m = true)
    (avail : ∀ r ∈ D, Remains x g n p q r) : D.card ≤ m := by
  classical
  induction m generalizing p q D with
  | zero =>
    have gt : N+1 < p := of_decide_eq_true ok
    by_contra h
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
    obtain ⟨a,k,u,pa,_⟩ := avail r hr
    have top := u.ends
    omega
  | succ m ih =>
    by_cases ne : D.Nonempty
    · let S (k : ℕ) := ∃ r ∈ D, ∃ a, Late x g n r a k ∧ p ≤ a+2*k ∧ q ≤ a+3*k
      have existsK : ∃ k, S k := by
        obtain ⟨r,hr⟩ := ne
        obtain ⟨a,k,h⟩ := avail r hr
        exact ⟨k,r,hr,a,h⟩
      let k := Nat.find existsK
      obtain ⟨r,hr,a,u,pa,qa⟩ :
          ∃ r ∈ D, ∃ a, Late x g n r a k ∧ p ≤ a+2*k ∧ q ≤ a+3*k :=
        Nat.find_spec existsK
      have tail : (D.erase r).card ≤ m := by
        apply ih (min (2*(p-g)) (q+1)) (min (3*(p-g)) (q+1+(q+2-g)/2)) (D.erase r) ok
        intro s hs
        obtain ⟨sr,hs⟩ := Finset.mem_erase.mp hs
        obtain ⟨b,l,v,pb,qb⟩ := avail s hs
        have le : k ≤ l := Nat.find_min' existsK (show S l from ⟨s,hs,b,v,pb,qb⟩)
        have lt : k < l := by
          rcases Nat.eq_or_lt_of_le le with eq | lt
          · subst l
            exfalso
            rcases le_total r.1 s.1 with rs | rs
            · exact sr (orderedUnique u v rs).symm
            · exact sr (orderedUnique v u rs)
          · exact lt
        exact ⟨b,l,v,advance pa qa (v.start.trans v.gap) (separation u v lt)⟩
      rw [Finset.card_erase_of_mem hr] at tail
      omega
    · have e : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp ne
      simp [e]

private lemma transfer {x : List (Fin 4)} {g j n m N : ℕ}
    (sf : SquareFree x) (upper : x.length ≤ N)
    (gj : g ≤ j) (gn : g < n) (mid : 2*g ≤ n+1) (hn : n ≤ x.length)
    (cap : enough g N (n+2) (n+2+(n+3-g)/2) m = true)
    (initial : Goal (5+m) g (x.take n)) : Goal 5 j x := by
  classical
  obtain ⟨S,sz,ok⟩ := initial
  have few : (S.filter fun r => ¬Good x r).card ≤ m := by
    apply countLate (n := n) upper m (n+2) (n+2+(n+3-g)/2) _ cap
    intro r hr
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp hr
    obtain ⟨rg,early⟩ := ok r mem
    obtain ⟨a,k,u⟩ := lateWitness gn mid hn sf r rg early bad
    have ag := u.start.trans rg
    have endBound := u.delayed
    exact ⟨a,k,u,endBound,by omega⟩
  refine ⟨S.filter (Good x), ?_, ?_⟩
  · have sum := Finset.card_filter_add_card_filter_not (s := S) (p := Good x)
    omega
  · intro r hr
    obtain ⟨mem,good⟩ := Finset.mem_filter.mp hr
    exact ⟨(ok r mem).1.trans gj,good⟩

private lemma leafSound {x : List (Fin 4)} {j N low t w g n m code : ℕ}
    (upper : x.length ≤ N) (lower : low ≤ x.length)
    (tr : Reads w t x) (sf : SquareFree x)
    (ok : leafCheck j N low t w g n m code = true) : Goal 5 j x := by
  simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨gj,gn,mid,tn,nl⟩,cap,cert⟩ := ok
  have nx := nl.trans lower
  have sz : (x.take n).length = n := by rw [List.length_take,min_eq_left nx]
  have read : Reads w t (x.take n) := by
    intro i hi
    rw [List.getElem?_take, if_pos (show i<n by omega)]
    exact tr i hi
  have sf' : SquareFree (x.take n) := by
    apply (sf_iff _).mpr
    intro a k pos len e
    apply (sf_iff x).mp sf a k pos (by omega)
    intro i lo hi
    have h := e i lo hi
    rw [List.getElem?_take,if_pos (by omega),
        List.getElem?_take,if_pos (by omega)] at h
    exact h
  exact transfer sf upper gj gn mid nx cap
    (localSound (p := code) (m := 5+m) (n := n) (by omega) (by omega) read sf' cert)

private lemma walkSound {x : List (Fin 4)} {j n low : ℕ} (hn : x.length ≤ n)
    (hl : low ≤ x.length) (sf : SquareFree x) (D : Tree) (t w : ℕ)
    (ht : t ≤ x.length) (tr : Reads w t x)
    (ok : walk j n low t w D = true) : Goal 5 j x := by
  induction D generalizing t w with
  | claim g u m p =>
    exact leafSound (g := g) (n := u) (m := m) (code := p) hn hl tr sf ok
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
    (e : Fin 4 ≃ Fin 4) (h : Goal 5 g (x.map e)) : Goal 5 j x := by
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
    (small : walk 8 38 28 5 132 D = true) (large : walk 12 97 40 5 132 E = true)
    (B : ℕ) (x : List (Fin 4)) (lo : 22 ≤ B) (hi : B < 72)
    (len : x.length = B+2*B/5-2) (sf : SquareFree x)
    (h2 : x[0]? = x[2]?) (h4 : x[0]? = x[4]?) :
    ∃ T : Finset (ℕ × Fin 4), 5 ≤ T.card ∧
      ∀ r ∈ T, r.1 ≤ 2*B/5 ∧ SquareFree (x.take r.1 ++ r.2 :: x.drop r.1) := by
  change Goal 5 (2*B/5) x
  obtain ⟨e,tr⟩ := normalized x (by omega) sf h2 h4
  have eq : (x.map e).length = x.length := List.length_map _
  have se := (sfMap e x).mpr sf
  by_cases h : B ≤ 29
  · exact unmap (g := 8) (by omega) e (walkSound (n := 38) (low := 28)
      (by omega) (by omega) se D 5 132 (by omega) tr small)
  · exact unmap (g := 12) (by omega) e (walkSound (n := 97) (low := 40)
      (by omega) (by omega) se E 5 132 (by omega) tr large)

end SqLong

namespace SqLong
open SqLong.Tree

private def w8_010201030 : Tree := (fork (reject 1) (fork (fork (reject 1) (reject 2) (fork (fork (reject 1) (fork (fork (reject 1) (reject 2) (reject 4) (reject 8)) (reject 1) (claim 8 20 2 151130421878976) (claim 8 17 3 9686095257952448)) (reject 2) (claim 8 20 2 151345238405507)) (claim 8 17 3 9686095257952448) (reject 1) (claim 8 17 3 9686095257952448)) (reject 4)) (reject 1) (claim 8 16 4 621894173966758275) (claim 6 14 3 7420826426826944)) (claim 6 18 2 115950412919171) (reject 2))
private theorem w8_010201030_ok : walk 8 38 28 9 50308 w8_010201030 = true := by
  rfl

private def w8_010201031 : Tree := (fork (fork (reject 1) (claim 6 14 3 7715495543070912) (claim 8 20 2 142621154259331) (reject 3)) (reject 1) (fork (claim 8 20 2 142613569892739) (claim 6 14 3 7715495543070912) (reject 1) (claim 6 14 3 7715495543070912)) (claim 6 18 2 120554617860483))
private theorem w8_010201031_ok : walk 8 38 28 9 115844 w8_010201031 = true := by
  rfl

private def w8_010201032 : Tree := (fork (fork (reject 1) (claim 8 17 3 9127758234677635) (claim 6 14 3 7715774715945152) (claim 8 17 3 9431292163420547)) (claim 8 17 3 9127758234677635) (reject 1) (claim 6 18 2 120558979936643))
private theorem w8_010201032_ok : walk 8 38 28 9 181380 w8_010201032 = true := by
  rfl

private def w8_01020103 : Tree := (fork w8_010201030 w8_010201031 w8_010201032 (reject 1))
private theorem w8_01020103_ok : walk 8 38 28 8 50308 w8_01020103 = true := by
  unfold w8_01020103
  exact walkFork rfl w8_010201030_ok w8_010201031_ok w8_010201032_ok rfl

private def w8_0102010 : Tree := (fork (reject 1) (reject 2) (reject 4) w8_01020103)
private theorem w8_0102010_ok : walk 8 38 28 7 1156 w8_0102010 = true := by
  unfold w8_0102010
  exact walkFork rfl rfl rfl rfl w8_01020103_ok

private def w8_0102013 : Tree := (fork (claim 5 12 3 6558671871697090) (claim 6 12 4 475214508094939330) (claim 6 11 5 30414863355877286082) (reject 1))
private theorem w8_0102013_ok : walk 8 38 28 7 13444 w8_0102013 = true := by
  rfl

private def w8_010201 : Tree := (fork w8_0102010 (reject 1) (claim 5 12 3 6558671871697090) w8_0102013)
private theorem w8_010201_ok : walk 8 38 28 6 1156 w8_010201 = true := by
  unfold w8_010201
  exact walkFork rfl w8_0102010_ok rfl rfl w8_0102013_ok

private def w8_01020301 : Tree := (fork (fork (reject 1) (reject 2) (claim 6 18 2 115810826482050) (claim 6 14 3 7411892894851266)) (reject 1) (claim 6 12 4 456346746760999040) (claim 7 14 4 547861440365355202))
private theorem w8_01020301_ok : walk 8 38 28 8 19588 w8_01020301 = true := by
  rfl

private def w8_01020302 : Tree := (fork (fork (reject 1) (fork (fork (reject 1) (reject 2) (claim 7 26 1 2015702577539) (claim 7 14 4 529547974625734784)) (reject 1) (claim 6 14 3 7130417850757248) (claim 8 17 3 9417954074321090)) (reject 2) (reject 4)) (claim 6 12 4 475504779164672194) (reject 1) (claim 6 11 5 30432305866539020416))
private theorem w8_01020302_ok : walk 8 38 28 8 35972 w8_01020302 = true := by
  rfl

private def w8_0102030 : Tree := (fork (reject 1) w8_01020301 w8_01020302 (reject 2))
private theorem w8_0102030_ok : walk 8 38 28 7 3204 w8_0102030 = true := by
  unfold w8_0102030
  exact walkFork rfl rfl w8_01020301_ok w8_01020302_ok rfl

private def w8_0102031 : Tree := (fork (fork (reject 1) (claim 5 10 4 383726202769649792) (claim 6 14 3 6849082596024514) (claim 6 12 4 475223441626915010)) (reject 1) (claim 5 10 4 383726202769649792) (claim 6 12 4 475214508094939330))
private theorem w8_0102031_ok : walk 8 38 28 7 7300 w8_0102031 = true := by
  rfl

private def w8_0102032 : Tree := (fork (fork (reject 1) (claim 6 12 4 457209045264916674) (claim 6 12 4 456355680292974720) (reject 3)) (claim 6 12 4 457209045264916674) (reject 1) (claim 6 12 4 457209045264916674))
private theorem w8_0102032_ok : walk 8 38 28 7 11396 w8_0102032 = true := by
  rfl

private def w8_010203 : Tree := (fork w8_0102030 w8_0102031 w8_0102032 (reject 1))
private theorem w8_010203_ok : walk 8 38 28 6 3204 w8_010203 = true := by
  unfold w8_010203
  exact walkFork rfl w8_0102030_ok w8_0102031_ok w8_0102032_ok rfl

private def w8_01020 : Tree := (fork (reject 1) w8_010201 (reject 2) w8_010203)
private theorem w8_01020_ok : walk 8 38 28 5 132 w8_01020 = true := by
  unfold w8_01020
  exact walkFork rfl rfl w8_010201_ok rfl w8_010203_ok

private def w12_01020103010201 : Tree := (fork (fork (reject 1) (reject 2) (reject 4) (reject 8)) (reject 1) (fork (claim 12 25 5 59693975173092635011) (claim 12 24 6 3820414411292745167235) (reject 1) (claim 9 23 4 694233238618267840)) (claim 12 28 4 893552921318027651))
private theorem w12_01020103010201_ok : walk 12 97 40 14 75809924 w12_01020103010201 = true := by
  rfl

private def w12_010201030102030 : Tree := (fork (reject 1) (fork (claim 10 33 3 12272911178822019) (reject 1) (claim 10 22 5 50269857936712687808) (claim 9 23 4 694233238618267840)) (fork (claim 12 28 4 893552921318027651) (claim 10 25 4 785466530261135747) (reject 1) (claim 10 22 5 50269857936712687808)) (reject 2))
private theorem w12_010201030102030_ok : walk 12 97 40 15 210027652 w12_010201030102030 = true := by
  rfl

private def w12_010201030102031 : Tree := (fork (claim 10 33 3 12272914400047491) (reject 1) (claim 12 24 6 3820414411292745167235) (claim 9 23 4 694233238618267840))
private theorem w12_010201030102031_ok : walk 12 97 40 15 478463108 w12_010201030102031 = true := by
  rfl

private def w12_01020103010203 : Tree := (fork w12_010201030102030 w12_010201030102031 (claim 10 25 4 785466530261135747) (reject 1))
private theorem w12_01020103010203_ok : walk 12 97 40 14 210027652 w12_01020103010203 = true := by
  unfold w12_01020103010203
  exact walkFork rfl w12_010201030102030_ok w12_010201030102031_ok rfl rfl

private def w12_0102010301020 : Tree := (fork (reject 1) w12_01020103010201 (reject 2) w12_01020103010203)
private theorem w12_0102010301020_ok : walk 12 97 40 13 8701060 w12_0102010301020 = true := by
  unfold w12_0102010301020
  exact walkFork rfl rfl w12_01020103010201_ok rfl w12_01020103010203_ok

private def w12_01020103010210 : Tree := (fork (reject 1) (claim 12 25 5 59585589165117174147) (reject 3) (claim 10 25 4 786592430167978371))
private theorem w12_01020103010210_ok : walk 12 97 40 14 25478276 w12_01020103010210 = true := by
  rfl

private def w12_01020103010212 : Tree := (fork (fork (reject 1) (claim 12 25 5 59585589165117174147) (claim 12 25 5 59675942632641294723) (claim 10 25 4 786592430167978371)) (reject 2) (reject 1) (claim 12 25 5 56126824651296633219))
private theorem w12_01020103010212_ok : walk 12 97 40 14 159696004 w12_01020103010212 = true := by
  rfl

private def w12_01020103010213 : Tree := (fork (fork (reject 1) (claim 12 25 5 59585589165117174147) (claim 10 33 3 11973294260253059) (claim 12 25 5 56126824651296633219)) (claim 10 25 4 786592430167978371) (claim 10 25 4 786592430167978371) (reject 1))
private theorem w12_01020103010213_ok : walk 12 97 40 14 226804868 w12_01020103010213 = true := by
  rfl

private def w12_0102010301021 : Tree := (fork w12_01020103010210 (reject 1) w12_01020103010212 w12_01020103010213)
private theorem w12_0102010301021_ok : walk 12 97 40 13 25478276 w12_0102010301021 = true := by
  unfold w12_0102010301021
  exact walkFork rfl w12_01020103010210_ok rfl w12_01020103010212_ok w12_01020103010213_ok

private def w12_0102010301023 : Tree := (fork (fork (reject 1) (claim 10 22 5 50343076829846073731) (fork (claim 10 25 4 767452131751653763) (claim 12 28 4 876664422715388291) (reject 1) (reject 3)) (claim 10 22 5 50343076829846073731)) (claim 10 22 5 50343076829846073731) (claim 10 22 5 50343076829846073731) (reject 1))
private theorem w12_0102010301023_ok : walk 12 97 40 13 59032708 w12_0102010301023 = true := by
  rfl

private def w12_010201030102 : Tree := (fork w12_0102010301020 w12_0102010301021 (reject 1) w12_0102010301023)
private theorem w12_010201030102_ok : walk 12 97 40 12 8701060 w12_010201030102 = true := by
  unfold w12_010201030102
  exact walkFork rfl w12_0102010301020_ok w12_0102010301021_ok rfl w12_0102010301023_ok

private def w12_01020103010 : Tree := (fork (reject 1) (reject 2) w12_010201030102 (reject 4))
private theorem w12_01020103010_ok : walk 12 97 40 11 312452 w12_01020103010 = true := by
  unfold w12_01020103010
  exact walkFork rfl rfl rfl w12_010201030102_ok rfl

private def w12_010201030120 : Tree := (fork (reject 1) (fork (claim 11 22 6 3518257462323494809987) (reject 1) (reject 3) (claim 11 22 6 3367224745219997856131)) (claim 10 20 6 3217272892027069821315) (claim 9 23 4 694264029306974595))
private theorem w12_010201030120_ok : walk 12 97 40 12 2409604 w12_010201030120 = true := by
  rfl

private def w12_010201030121 : Tree := (fork (fork (reject 1) (claim 10 20 6 3219578735036283515267) (claim 8 18 5 39801227133872529600) (claim 10 20 6 3219578735036283515267)) (reject 1) (reject 2) (claim 10 22 5 46738754358240637315))
private theorem w12_010201030121_ok : walk 12 97 40 12 6603908 w12_010201030121 = true := by
  rfl

private def w12_01020103012 : Tree := (fork w12_010201030120 w12_010201030121 (reject 1) (claim 9 20 5 44432911349026943363))
private theorem w12_01020103012_ok : walk 12 97 40 11 2409604 w12_01020103012 = true := by
  unfold w12_01020103012
  exact walkFork rfl w12_010201030120_ok w12_010201030121_ok rfl rfl

private def w12_010201030130 : Tree := (fork (reject 1) (reject 3) (fork (claim 10 20 6 3143485915732231614851) (claim 8 18 5 39801227133872529600) (reject 1) (claim 9 18 6 2843706326337724375232)) (claim 10 20 6 3143485915732231614851))
private theorem w12_010201030130_ok : walk 12 97 40 12 3458180 w12_010201030130 = true := by
  rfl

private def w12_010201030131 : Tree := (fork (fork (reject 1) (claim 10 22 5 49116936436468969859) (claim 8 18 5 39801227133872529600) (claim 9 20 5 44432911349026943363)) (reject 1) (claim 9 20 5 44432911349026943363) (reject 2))
private theorem w12_010201030131_ok : walk 12 97 40 12 7652484 w12_010201030131 = true := by
  rfl

private def w12_010201030132 : Tree := (fork (claim 9 23 4 693951768004686211) (claim 8 22 4 621894173966758275) (reject 1) (claim 9 20 5 44432911349026943363))
private theorem w12_010201030132_ok : walk 12 97 40 12 11846788 w12_010201030132 = true := by
  rfl

private def w12_01020103013 : Tree := (fork w12_010201030130 w12_010201030131 w12_010201030132 (reject 1))
private theorem w12_01020103013_ok : walk 12 97 40 11 3458180 w12_01020103013 = true := by
  unfold w12_01020103013
  exact walkFork rfl w12_010201030130_ok w12_010201030131_ok w12_010201030132_ok rfl

private def w12_0102010301 : Tree := (fork w12_01020103010 (reject 1) w12_01020103012 w12_01020103013)
private theorem w12_0102010301_ok : walk 12 97 40 10 312452 w12_0102010301 = true := by
  unfold w12_0102010301
  exact walkFork rfl w12_01020103010_ok rfl w12_01020103012_ok w12_01020103013_ok

private def w12_010201030201020 : Tree := (fork (reject 1) (reject 4) (reject 2) (fork (claim 11 26 4 858944693390307715) (fork (claim 12 34 3 14546910672875907) (reject 1) (claim 12 28 4 931002287428235651) (claim 12 28 4 931002287428235651)) (claim 11 23 5 54972460376979693760) (reject 1)))
private theorem w12_010201030201020_ok : walk 12 97 40 15 138986628 w12_010201030201020 = true := by
  rfl

private def w12_010201030201023 : Tree := (fork (claim 12 25 5 58503313481686348163) (claim 12 24 6 3821567046924396949891) (claim 11 23 5 54972491373827879299) (reject 1))
private theorem w12_010201030201023_ok : walk 12 97 40 15 944292996 w12_010201030201023 = true := by
  rfl

private def w12_01020103020102 : Tree := (fork w12_010201030201020 (claim 11 23 5 54972491373827879299) (reject 1) w12_010201030201023)
private theorem w12_01020103020102_ok : walk 12 97 40 14 138986628 w12_01020103020102 = true := by
  unfold w12_01020103020102
  exact walkFork rfl w12_010201030201020_ok rfl rfl w12_010201030201023_ok

private def w12_0102010302010 : Tree := (fork (reject 1) (reject 2) w12_01020103020102 (reject 6))
private theorem w12_0102010302010_ok : walk 12 97 40 13 4768900 w12_0102010302010 = true := by
  unfold w12_0102010302010
  exact walkFork rfl rfl rfl w12_01020103020102_ok rfl

private def w12_0102010302012 : Tree := (fork (claim 10 25 4 786306346691359107) (claim 10 22 5 50323619661627552131) (reject 1) (claim 10 25 4 747994963533132163))
private theorem w12_0102010302012_ok : walk 12 97 40 13 38323332 w12_0102010302012 = true := by
  rfl

private def w12_010201030201 : Tree := (fork w12_0102010302010 (reject 1) w12_0102010302012 (claim 10 22 5 47945719058375930243))
private theorem w12_010201030201_ok : walk 12 97 40 12 4768900 w12_010201030201 = true := by
  unfold w12_010201030201
  exact walkFork rfl w12_0102010302010_ok rfl w12_0102010302012_ok rfl

private def w12_0102010302030 : Tree := (fork (reject 1) (fork (fork (reject 1) (reject 2) (claim 11 23 5 52630619357073666435) (fork (fork (reject 1) (reject 4) (fork (claim 12 28 4 913551319840354691) (claim 11 23 5 52557391603422748864) (reject 1) (claim 11 23 5 52557391603422748864)) (reject 2)) (claim 11 23 5 52630619357073666435) (claim 11 22 6 3368359638852714651840) (reject 1))) (reject 1) (claim 12 25 5 57315488869445824899) (claim 10 25 4 749151649765552515)) (reject 4) (reject 2))
set_option maxRecDepth 4600 in
private theorem w12_0102010302030_ok : walk 12 97 40 13 13157508 w12_0102010302030 = true := by
  rfl

private def w12_0102010302031 : Tree := (fork (fork (reject 1) (claim 10 20 6 3220785699736418808195) (claim 11 22 6 3370738678829253685635) (claim 11 23 5 52666648360251060611)) (reject 1) (claim 11 22 6 3370737552929346843011) (claim 10 20 6 3220785699736418808195))
private theorem w12_0102010302031_ok : walk 12 97 40 13 29934724 w12_0102010302031 = true := by
  rfl

private def w12_010201030203 : Tree := (fork w12_0102010302030 w12_0102010302031 (claim 10 20 6 3220785699736418808195) (reject 1))
private theorem w12_010201030203_ok : walk 12 97 40 12 13157508 w12_010201030203 = true := by
  unfold w12_010201030203
  exact walkFork rfl w12_0102010302030_ok w12_0102010302031_ok rfl rfl

private def w12_01020103020 : Tree := (fork (reject 1) w12_010201030201 (reject 2) w12_010201030203)
private theorem w12_01020103020_ok : walk 12 97 40 11 574596 w12_01020103020 = true := by
  unfold w12_01020103020
  exact walkFork rfl rfl w12_010201030201_ok rfl w12_010201030203_ok

private def w12_010201030210 : Tree := (fork (reject 1) (claim 10 20 6 3216119970522462974339) (fork (fork (reject 1) (claim 11 23 5 54972495771874406851) (reject 2) (claim 10 20 6 3219633059706788671875)) (reject 3) (reject 1) (claim 11 22 6 3440993988591303291267)) (claim 9 20 5 43279989844420096387))
private theorem w12_010201030210_ok : walk 12 97 40 12 1623172 w12_010201030210 = true := by
  rfl

private def w12_010201030212 : Tree := (fork (fork (reject 1) (claim 8 18 5 39801227133872529600) (claim 10 20 6 3219578735036283515267) (claim 8 22 4 621894173966758275)) (reject 2) (reject 1) (claim 10 22 5 46738754358240637315))
private theorem w12_010201030212_ok : walk 12 97 40 12 10011780 w12_010201030212 = true := by
  rfl

private def w12_01020103021 : Tree := (fork w12_010201030210 (reject 1) w12_010201030212 (claim 9 20 5 43279989844420096387))
private theorem w12_01020103021_ok : walk 12 97 40 11 1623172 w12_01020103021 = true := by
  unfold w12_01020103021
  exact walkFork rfl w12_010201030210_ok rfl w12_010201030212_ok rfl

private def w12_010201030230 : Tree := (fork (reject 1) (fork (claim 10 22 5 47946031530131616131) (reject 1) (claim 8 18 5 39801227133872529600) (claim 9 18 6 2769919350042886168768)) (reject 3) (claim 10 20 6 3068546017932786561411))
private theorem w12_010201030230_ok : walk 12 97 40 12 3720324 w12_010201030230 = true := by
  rfl

private def w12_010201030231 : Tree := (fork (fork (reject 1) (claim 8 18 5 39801227133872529600) (claim 10 20 6 3072059107117112258947) (claim 9 20 5 43279989844420096387)) (reject 1) (claim 10 20 6 3072004782446607102339) (claim 10 20 6 2994759041637948354947))
private theorem w12_010201030231_ok : walk 12 97 40 12 7914628 w12_010201030231 = true := by
  rfl

private def w12_01020103023 : Tree := (fork w12_010201030230 w12_010201030231 (claim 9 23 4 675937369495204227) (reject 1))
private theorem w12_01020103023_ok : walk 12 97 40 11 3720324 w12_01020103023 = true := by
  unfold w12_01020103023
  exact walkFork rfl w12_010201030230_ok w12_010201030231_ok rfl rfl

private def w12_0102010302 : Tree := (fork w12_01020103020 w12_01020103021 (reject 1) w12_01020103023)
private theorem w12_0102010302_ok : walk 12 97 40 10 574596 w12_0102010302 = true := by
  unfold w12_0102010302
  exact walkFork rfl w12_01020103020_ok w12_01020103021_ok rfl w12_01020103023_ok

private def w12_010201030 : Tree := (fork (reject 1) w12_0102010301 w12_0102010302 (reject 2))
private theorem w12_010201030_ok : walk 12 97 40 9 50308 w12_010201030 = true := by
  unfold w12_010201030
  exact walkFork rfl rfl w12_0102010301_ok w12_0102010302_ok rfl

private def w12_010201031012 : Tree := (fork (fork (reject 1) (claim 10 22 5 49134955439183393155) (claim 10 22 5 49134955439183393155) (claim 10 25 4 767733671152873859)) (claim 9 20 5 45658176526853370243) (reject 1) (claim 10 20 6 3144711180910058041731))
private theorem w12_010201031012_ok : walk 12 97 40 12 9553028 w12_010201031012 = true := by
  rfl

private def w12_010201031013 : Tree := (fork (fork (reject 1) (claim 10 22 5 49116941040673911171) (claim 10 22 5 49116941040673911171) (claim 11 23 5 53801841339371647363)) (claim 9 20 5 45658176526853370243) (claim 9 20 5 45658176526853370243) (reject 1))
private theorem w12_010201031013_ok : walk 12 97 40 12 13747332 w12_010201031013 = true := by
  rfl

private def w12_01020103101 : Tree := (fork (reject 2) (reject 1) w12_010201031012 w12_010201031013)
private theorem w12_01020103101_ok : walk 12 97 40 11 1164420 w12_01020103101 = true := by
  unfold w12_01020103101
  exact walkFork rfl rfl rfl w12_010201031012_ok w12_010201031013_ok

private def w12_010201031020 : Tree := (fork (reject 1) (fork (fork (reject 1) (reject 2) (claim 10 25 4 749719280227758467) (reject 7)) (reject 1) (fork (claim 11 23 5 55009087935458619779) (claim 11 22 6 3520581627876936036739) (reject 1) (claim 11 23 5 52593742019540332931)) (fork (claim 12 25 5 59621336902765687171) (claim 11 22 6 3368395989268832235907) (claim 11 22 6 3368395989268832235907) (reject 1))) (reject 2) (claim 9 20 5 45585555982862020995))
private theorem w12_010201031020_ok : walk 12 97 40 12 2212996 w12_010201031020 = true := by
  rfl

private def w12_010201031021 : Tree := (fork (claim 9 20 5 45657613576899948931) (reject 1) (claim 9 18 6 2922124709976945226115) (claim 9 18 6 2922124709976945226115))
private theorem w12_010201031021_ok : walk 12 97 40 12 6407300 w12_010201031021 = true := by
  rfl

private def w12_01020103102 : Tree := (fork w12_010201031020 w12_010201031021 (reject 1) (claim 9 20 5 44432634478255174019))
private theorem w12_01020103102_ok : walk 12 97 40 11 2212996 w12_01020103102 = true := by
  unfold w12_01020103102
  exact walkFork rfl w12_010201031020_ok w12_010201031021_ok rfl rfl

private def w12_0102010310 : Tree := (fork (reject 1) w12_01020103101 w12_01020103102 (reject 3))
private theorem w12_0102010310_ok : walk 12 97 40 10 115844 w12_0102010310 = true := by
  unfold w12_0102010310
  exact walkFork rfl rfl w12_01020103101_ok w12_01020103102_ok rfl

private def w12_010201031201 : Tree := (fork (claim 9 20 5 45585555982862020995) (reject 1) (claim 10 20 6 3220822014612619424131) (claim 9 18 6 2919818866967731532163))
private theorem w12_010201031201_ok : walk 12 97 40 12 4834436 w12_010201031201 = true := by
  rfl

private def w12_010201031203 : Tree := (fork (claim 9 20 5 45622169788786438531) (fork (claim 9 20 5 45622169788786438531) (reject 1) (reject 4) (claim 11 22 6 3442128922360557629827)) (fork (claim 10 20 6 3220767993476043010435) (claim 10 20 6 3220822599621524877699) (reject 1) (claim 10 20 6 3070888197877152903555)) (reject 1))
private theorem w12_010201031203_ok : walk 12 97 40 12 13223044 w12_010201031203 = true := by
  rfl

private def w12_01020103120 : Tree := (fork (reject 1) w12_010201031201 (claim 9 23 4 711689295742398851) w12_010201031203)
private theorem w12_01020103120_ok : walk 12 97 40 11 640132 w12_01020103120 = true := by
  unfold w12_01020103120
  exact walkFork rfl rfl w12_010201031201_ok rfl w12_010201031203_ok

private def w12_01020103121 : Tree := (fork (fork (reject 1) (claim 9 20 5 45621584779880984963) (fork (claim 11 23 5 54973049997675508163) (claim 10 20 6 3219668530158059155843) (reject 1) (claim 10 20 6 3219668530158059155843)) (claim 9 20 5 45621584779880984963)) (reject 1) (reject 2) (fork (claim 9 20 5 45621584779880984963) (claim 9 20 5 45621584779880984963) (claim 10 20 6 3219614486962530709891) (reject 1)))
private theorem w12_01020103121_ok : walk 12 97 40 11 1688708 w12_01020103121 = true := by
  rfl

private def w12_01020103123 : Tree := (fork (fork (reject 1) (claim 9 18 6 2919818866967731532163) (claim 10 20 6 2997064607776390279555) (claim 9 18 6 2919818866967731532163)) (claim 8 22 4 621617303194988931) (claim 9 23 4 657646100213952899) (reject 1))
private theorem w12_01020103123_ok : walk 12 97 40 11 3785860 w12_01020103123 = true := by
  rfl

private def w12_0102010312 : Tree := (fork w12_01020103120 w12_01020103121 (reject 1) w12_01020103123)
private theorem w12_0102010312_ok : walk 12 97 40 10 640132 w12_0102010312 = true := by
  unfold w12_0102010312
  exact walkFork rfl w12_01020103120_ok w12_01020103121_ok rfl w12_01020103123_ok

private def w12_0102010313010 : Tree := (fork (reject 1) (reject 2) (fork (claim 11 23 5 55026820514320265670) (claim 11 22 6 3517104826898069614979) (reject 1) (claim 11 22 6 3521788570510534930819)) (fork (claim 10 20 6 3143484226603130314944) (fork (claim 10 22 5 49116941036310782144) (reject 1) (claim 11 23 5 53801841415607316867) (reject 6)) (claim 9 23 4 694237847186338179) (reject 1)))
private theorem w12_0102010313010_ok : walk 12 97 40 13 5096580 w12_0102010313010 = true := by
  rfl

private def w12_0102010313012 : Tree := (fork (claim 9 23 4 694237847186338179) (claim 11 22 6 3517104826898069614979) (reject 1) (claim 11 23 5 53800684653139227011))
private theorem w12_0102010313012_ok : walk 12 97 40 13 38651012 w12_0102010313012 = true := by
  rfl

private def w12_010201031301 : Tree := (fork w12_0102010313010 (reject 1) w12_0102010313012 (claim 9 23 4 694237847186338179))
private theorem w12_010201031301_ok : walk 12 97 40 12 5096580 w12_010201031301 = true := by
  unfold w12_010201031301
  exact walkFork rfl w12_0102010313010_ok rfl w12_0102010313012_ok rfl

private def w12_010201031302 : Tree := (fork (claim 9 23 4 694259913722720643) (claim 10 22 5 49116378090720489859) (reject 1) (claim 10 22 5 49044320496682561923))
private theorem w12_010201031302_ok : walk 12 97 40 12 9290884 w12_010201031302 = true := by
  rfl

private def w12_010201031303 : Tree := (fork (reject 2) (fork (claim 11 22 6 3369530896298625757571) (reject 1) (fork (claim 11 22 6 3446776637107284504963) (claim 11 22 6 3369530896298625757571) (reject 1) (claim 11 23 5 52647785138764935555)) (reject 4)) (fork (claim 9 23 4 694259837418893699) (claim 11 23 5 53801832543278625155) (reject 1) (fork (claim 10 25 4 766317431456821635) (claim 11 22 6 3369530896298625757571) (reject 2) (reject 1))) (reject 1))
private theorem w12_010201031303_ok : walk 12 97 40 12 13485188 w12_010201031303 = true := by
  rfl

private def w12_01020103130 : Tree := (fork (reject 1) w12_010201031301 w12_010201031302 w12_010201031303)
private theorem w12_01020103130_ok : walk 12 97 40 11 902276 w12_01020103130 = true := by
  unfold w12_01020103130
  exact walkFork rfl rfl w12_010201031301_ok w12_010201031302_ok w12_010201031303_ok

private def w12_010201031320 : Tree := (fork (reject 1) (fork (claim 10 22 5 46811120097995551107) (reject 1) (claim 10 20 6 2995911686271783432579) (claim 11 22 6 3367225031299179508099)) (claim 9 20 5 44432634478255174019) (claim 9 20 5 44432634478255174019))
private theorem w12_010201031320_ok : walk 12 97 40 12 2999428 w12_010201031320 = true := by
  rfl

private def w12_010201031321 : Tree := (fork (claim 9 23 4 693674897232916867) (reject 1) (claim 10 25 4 729703694251880835) (claim 9 23 4 693674897232916867))
private theorem w12_010201031321_ok : walk 12 97 40 12 7193732 w12_010201031321 = true := by
  rfl

private def w12_010201031323 : Tree := (fork (fork (reject 1) (fork (claim 8 22 4 621617303194988931) (reject 1) (claim 8 18 5 39783507404479291584) (claim 11 23 5 51458812846906569091)) (claim 8 18 5 39783507404479291584) (claim 10 22 5 46738477487468867971)) (claim 8 18 5 39783507404479291584) (reject 2) (reject 1))
private theorem w12_010201031323_ok : walk 12 97 40 12 15582340 w12_010201031323 = true := by
  rfl

private def w12_01020103132 : Tree := (fork w12_010201031320 w12_010201031321 (reject 1) w12_010201031323)
private theorem w12_01020103132_ok : walk 12 97 40 11 2999428 w12_01020103132 = true := by
  unfold w12_01020103132
  exact walkFork rfl w12_010201031320_ok w12_010201031321_ok rfl w12_010201031323_ok

private def w12_0102010313 : Tree := (fork w12_01020103130 (reject 2) w12_01020103132 (reject 1))
private theorem w12_0102010313_ok : walk 12 97 40 10 902276 w12_0102010313 = true := by
  unfold w12_0102010313
  exact walkFork rfl w12_01020103130_ok rfl w12_01020103132_ok rfl

private def w12_010201031 : Tree := (fork w12_0102010310 (reject 1) w12_0102010312 w12_0102010313)
private theorem w12_010201031_ok : walk 12 97 40 9 115844 w12_010201031 = true := by
  unfold w12_010201031
  exact walkFork rfl w12_0102010310_ok rfl w12_0102010312_ok w12_0102010313_ok

private def w12_010201032010 : Tree := (fork (reject 1) (reject 2) (fork (claim 10 22 5 49134673968568758659) (claim 9 18 6 2916322661677735370944) (reject 1) (claim 8 18 5 38630586179045318848)) (reject 5))
private theorem w12_010201032010_ok : walk 12 97 40 12 1229956 w12_010201032010 = true := by
  rfl

private def w12_010201032012 : Tree := (fork (claim 9 23 4 713118733940060547) (claim 9 18 6 2920953774078190973315) (reject 1) (claim 9 18 6 2920953774078190973315))
private theorem w12_010201032012_ok : walk 12 97 40 12 9618564 w12_010201032012 = true := by
  rfl

private def w12_010201032013 : Tree := (fork (fork (reject 1) (claim 8 18 5 38630586179045318848) (claim 9 18 6 2920952362094672240832) (claim 10 20 6 3144692907031166480771)) (claim 9 18 6 2920953774078190973315) (claim 9 18 6 2920953774078190973315) (reject 1))
private theorem w12_010201032013_ok : walk 12 97 40 12 13812868 w12_010201032013 = true := by
  rfl

private def w12_01020103201 : Tree := (fork w12_010201032010 (reject 1) w12_010201032012 w12_010201032013)
private theorem w12_01020103201_ok : walk 12 97 40 11 1229956 w12_01020103201 = true := by
  unfold w12_01020103201
  exact walkFork rfl w12_010201032010_ok rfl w12_010201032012_ok w12_010201032013_ok

private def w12_010201032021 : Tree := (fork (fork (reject 1) (claim 10 22 5 47981752463961911683) (claim 10 25 4 749714882249404867) (claim 10 22 5 47981752463961911683)) (reject 1) (claim 9 20 5 45639880657729253763) (claim 10 20 6 3070905908746095718787))
private theorem w12_010201032021_ok : walk 12 97 40 12 6472836 w12_010201032021 = true := by
  rfl

private def w12_010201032023 : Tree := (fork (fork (reject 1) (fork (claim 11 23 5 52630619639601983875) (reject 1) (claim 10 22 5 47945723666942947715) (claim 10 20 6 3068526314684348653760)) (claim 11 22 6 3368359656934662238595) (claim 10 22 5 47945723666942947715)) (claim 9 20 5 45639880657729253763) (claim 9 20 5 45639880657729253763) (reject 1))
private theorem w12_010201032023_ok : walk 12 97 40 12 14861444 w12_010201032023 = true := by
  rfl

private def w12_01020103202 : Tree := (fork (reject 2) w12_010201032021 (reject 1) w12_010201032023)
private theorem w12_01020103202_ok : walk 12 97 40 11 2278532 w12_01020103202 = true := by
  unfold w12_01020103202
  exact walkFork rfl rfl w12_010201032021_ok rfl w12_010201032023_ok

private def w12_0102010320301 : Tree := (fork (fork (reject 1) (reject 2) (claim 10 20 6 3146998750109099651459) (claim 10 25 4 768292575381320067)) (reject 1) (claim 10 20 6 3146998750109099651459) (claim 11 22 6 3369512600498221117827))
private theorem w12_0102010320301_ok : walk 12 97 40 13 20104324 w12_0102010320301 = true := by
  rfl

private def w12_0102010320302 : Tree := (fork (fork (reject 1) (fork (claim 11 23 5 52649777943597052291) (reject 1) (claim 10 20 6 3146998727839558951104) (claim 11 23 5 52648634034823131523)) (reject 2) (claim 10 20 6 3146998727839558951104)) (fork (claim 10 22 5 49171855122493108611) (reject 1) (claim 11 22 6 3369585788390212399491) (claim 11 23 5 52630619636313649539)) (reject 1) (claim 11 23 5 52630619636313649539))
private theorem w12_0102010320302_ok : walk 12 97 40 13 36881540 w12_0102010320302 = true := by
  rfl

private def w12_010201032030 : Tree := (fork (reject 1) w12_0102010320301 w12_0102010320302 (reject 2))
private theorem w12_010201032030_ok : walk 12 97 40 12 3327108 w12_010201032030 = true := by
  unfold w12_010201032030
  exact walkFork rfl rfl w12_0102010320301_ok w12_0102010320302_ok rfl

private def w12_010201032031 : Tree := (fork (fork (reject 1) (claim 10 20 6 3070905930805047751043) (claim 10 20 6 3070905930805047751043) (claim 10 22 5 49172418420338880899)) (reject 1) (claim 10 22 5 47982900422820786563) (claim 10 20 6 3144692907099885957507))
private theorem w12_010201032031_ok : walk 12 97 40 12 7521412 w12_010201032031 = true := by
  rfl

private def w12_01020103203 : Tree := (fork w12_010201032030 w12_010201032031 (reject 3) (reject 1))
private theorem w12_01020103203_ok : walk 12 97 40 11 3327108 w12_01020103203 = true := by
  unfold w12_01020103203
  exact walkFork rfl w12_010201032030_ok w12_010201032031_ok rfl rfl

private def w12_0102010320 : Tree := (fork (reject 1) w12_01020103201 w12_01020103202 w12_01020103203)
private theorem w12_0102010320_ok : walk 12 97 40 10 181380 w12_0102010320 = true := by
  unfold w12_0102010320
  exact walkFork rfl rfl w12_01020103201_ok w12_01020103202_ok w12_01020103203_ok

private def w12_01020103210 : Tree := (fork (reject 1) (claim 9 20 5 45567541588714615171) (fork (claim 9 23 4 711992837323665859) (claim 9 20 5 45621866259219771779) (reject 1) (claim 9 18 6 2919800852573584126339)) (fork (claim 10 22 5 49134673968568758659) (fork (claim 10 22 5 50341660730877309315) (reject 1) (claim 11 22 6 3370701247265918185859) (claim 8 18 5 38630586179045318848)) (reject 4) (reject 1)))
private theorem w12_01020103210_ok : walk 12 97 40 11 443524 w12_01020103210 = true := by
  rfl

private def w12_01020103212 : Tree := (fork (fork (reject 1) (claim 10 22 5 50287313998198894979) (claim 10 20 6 3218461565462285939075) (fork (claim 10 20 6 2997100636577771319683) (claim 10 20 6 2997100636577771319683) (claim 9 23 4 712837258963349891) (reject 1))) (reject 2) (reject 1) (fork (claim 10 20 6 3218461565462285939075) (claim 10 20 6 3219614486966892786051) (claim 9 20 5 45621584784243061123) (reject 1)))
private theorem w12_01020103212_ok : walk 12 97 40 11 2540676 w12_01020103212 = true := by
  rfl

private def w12_01020103213 : Tree := (fork (fork (reject 1) (claim 9 20 5 45567541588714615171) (claim 9 18 6 2919800852573584126339) (claim 10 20 6 3144674892632656998787)) (claim 9 23 4 657646104576029059) (claim 8 22 4 603602909047583107) (reject 1))
private theorem w12_01020103213_ok : walk 12 97 40 11 3589252 w12_01020103213 = true := by
  rfl

private def w12_0102010321 : Tree := (fork w12_01020103210 (reject 1) w12_01020103212 w12_01020103213)
private theorem w12_0102010321_ok : walk 12 97 40 10 443524 w12_0102010321 = true := by
  unfold w12_0102010321
  exact walkFork rfl w12_01020103210_ok rfl w12_01020103212_ok w12_01020103213_ok

private def w12_010201032301 : Tree := (fork (claim 9 20 5 43316045312246444419) (reject 1) (claim 9 18 6 2772226899983907713411) (claim 10 20 6 3067374805163260539267))
private theorem w12_010201032301_ok : walk 12 97 40 12 5162116 w12_010201032301 = true := by
  rfl

private def w12_010201032302 : Tree := (fork (fork (reject 1) (claim 10 22 5 47946594552162054531) (reject 2) (claim 10 20 6 3068582051338372542851)) (claim 9 23 4 657927579552739715) (reject 1) (claim 9 20 5 43316023250006077827))
private theorem w12_010201032302_ok : walk 12 97 40 12 9356420 w12_010201032302 = true := by
  rfl

private def w12_010201032303 : Tree := (fork (reject 2) (fork (claim 9 20 5 43261698579500921219) (reject 1) (claim 9 20 5 43261698579500921219) (claim 8 18 5 38630586179045318848)) (fork (claim 11 22 6 3368359678924894794115) (claim 10 25 4 748021562332705155) (reject 1) (reject 4)) (reject 1))
private theorem w12_010201032303_ok : walk 12 97 40 12 13550724 w12_010201032303 = true := by
  rfl

private def w12_01020103230 : Tree := (fork (reject 1) w12_010201032301 w12_010201032302 w12_010201032303)
private theorem w12_01020103230_ok : walk 12 97 40 11 967812 w12_01020103230 = true := by
  unfold w12_01020103230
  exact walkFork rfl rfl w12_010201032301_ok w12_010201032302_ok w12_010201032303_ok

private def w12_010201032310 : Tree := (fork (reject 1) (claim 9 18 6 2772226899983907713411) (claim 9 18 6 2772226899983907713411) (fork (claim 9 18 6 2772226899983907713411) (claim 10 20 6 2994740750373029179779) (claim 10 20 6 2994795097105707594115) (reject 1)))
private theorem w12_010201032310_ok : walk 12 97 40 12 2016388 w12_010201032310 = true := by
  rfl

private def w12_010201032312 : Tree := (fork (claim 9 23 4 675660503085511043) (claim 10 20 6 2994794793568557625731) (reject 1) (claim 9 20 5 43315741775029367171))
private theorem w12_010201032312_ok : walk 12 97 40 12 10404996 w12_010201032312 = true := by
  rfl

private def w12_010201032313 : Tree := (fork (claim 9 20 5 42108777074894074243) (reject 2) (claim 8 18 5 38630586179045318848) (reject 1))
private theorem w12_010201032313_ok : walk 12 97 40 12 14599300 w12_010201032313 = true := by
  rfl

private def w12_01020103231 : Tree := (fork w12_010201032310 (reject 1) w12_010201032312 w12_010201032313)
private theorem w12_01020103231_ok : walk 12 97 40 11 2016388 w12_01020103231 = true := by
  unfold w12_01020103231
  exact walkFork rfl w12_010201032310_ok rfl w12_010201032312_ok w12_010201032313_ok

private def w12_0102010323 : Tree := (fork w12_01020103230 w12_01020103231 (reject 2) (reject 1))
private theorem w12_0102010323_ok : walk 12 97 40 10 967812 w12_0102010323 = true := by
  unfold w12_0102010323
  exact walkFork rfl w12_01020103230_ok w12_01020103231_ok rfl rfl

private def w12_010201032 : Tree := (fork w12_0102010320 w12_0102010321 (reject 1) w12_0102010323)
private theorem w12_010201032_ok : walk 12 97 40 9 181380 w12_010201032 = true := by
  unfold w12_010201032
  exact walkFork rfl w12_0102010320_ok w12_0102010321_ok rfl w12_0102010323_ok

private def w12_01020103 : Tree := (fork w12_010201030 w12_010201031 w12_010201032 (reject 1))
private theorem w12_01020103_ok : walk 12 97 40 8 50308 w12_01020103 = true := by
  unfold w12_01020103
  exact walkFork rfl w12_010201030_ok w12_010201031_ok w12_010201032_ok rfl

private def w12_0102010 : Tree := (fork (reject 1) (reject 2) (reject 4) w12_01020103)
private theorem w12_0102010_ok : walk 12 97 40 7 1156 w12_0102010 = true := by
  unfold w12_0102010
  exact walkFork rfl rfl rfl rfl w12_01020103_ok

private def w12_010201202 : Tree := (fork (reject 2) (claim 8 16 6 2618777684393777193154) (reject 1) (fork (claim 8 16 6 2616471841384563499202) (claim 7 15 6 2321323936205210673346) (claim 7 15 6 2321323936205210673346) (reject 1)))
private theorem w12_010201202_ok : walk 12 97 40 9 140420 w12_010201202 = true := by
  rfl

private def w12_0102012031 : Tree := (fork (fork (reject 1) (claim 8 16 6 2545027862795864793282) (claim 8 16 6 2545027862795864793282) (claim 9 18 6 2696096608696380711106)) (reject 1) (claim 8 16 6 2545027862795864793282) (claim 8 16 6 2545027862795864793282))
private theorem w12_0102012031_ok : walk 12 97 40 10 468100 w12_0102012031 = true := by
  rfl

private def w12_0102012032 : Tree := (fork (claim 8 22 4 566711607298384066) (claim 7 15 6 2318944900764157882496) (reject 1) (claim 7 15 6 2321323936205210673346))
private theorem w12_0102012032_ok : walk 12 97 40 10 730244 w12_0102012032 = true := by
  rfl

private def w12_010201203 : Tree := (fork (claim 7 17 5 33927671065226272962) w12_0102012031 w12_0102012032 (reject 1))
private theorem w12_010201203_ok : walk 12 97 40 9 205956 w12_010201203 = true := by
  unfold w12_010201203
  exact walkFork rfl rfl w12_0102012031_ok w12_0102012032_ok rfl

private def w12_01020120 : Tree := (fork (reject 1) (reject 3) w12_010201202 w12_010201203)
private theorem w12_01020120_ok : walk 12 97 40 8 9348 w12_01020120 = true := by
  unfold w12_01020120
  exact walkFork rfl rfl rfl w12_010201202_ok w12_010201203_ok

private def w12_0102012101 : Tree := (fork (reject 2) (reject 1) (fork (claim 8 16 6 2618777684251975889024) (reject 4) (reject 1) (claim 9 23 4 692249444763852994)) (fork (claim 9 18 6 2922069241328947716290) (claim 9 18 6 2844823500520288968898) (claim 9 20 5 45603270828809281730) (reject 1)))
private theorem w12_0102012101_ok : walk 12 97 40 10 287876 w12_0102012101 = true := by
  rfl

private def w12_0102012102 : Tree := (fork (claim 8 18 5 40918401318652768450) (claim 8 16 6 2618777684393777193154) (reject 1) (claim 8 16 6 2618777684393777193154))
private theorem w12_0102012102_ok : walk 12 97 40 10 550020 w12_0102012102 = true := by
  rfl

private def w12_0102012103 : Tree := (fork (claim 7 17 5 36233514074439966914) (fork (claim 6 15 5 31548635624173482112) (reject 1) (claim 7 17 5 36233514074439966914) (claim 7 15 6 2318944900764157882496)) (claim 8 16 6 2618777684393777193154) (reject 1))
private theorem w12_0102012103_ok : walk 12 97 40 10 812164 w12_0102012103 = true := by
  rfl

private def w12_010201210 : Tree := (fork (reject 1) w12_0102012101 w12_0102012102 w12_0102012103)
private theorem w12_010201210_ok : walk 12 97 40 9 25732 w12_010201210 = true := by
  unfold w12_010201210
  exact walkFork rfl rfl w12_0102012101_ok w12_0102012102_ok w12_0102012103_ok

private def w12_0102012130 : Tree := (fork (reject 1) (claim 7 17 5 36233514074439966914) (claim 8 16 6 2397416755509262573762) (claim 7 17 5 36233514074439966914))
private theorem w12_0102012130_ok : walk 12 97 40 10 222340 w12_0102012130 = true := by
  rfl

private def w12_0102012131 : Tree := (fork (claim 6 21 4 492947431627710658) (reject 1) (fork (claim 6 15 5 31548635624173482112) (fork (fork (reject 1) (claim 8 22 4 584145324081963202) (claim 9 18 6 2693716447355421077632) (claim 11 22 6 3293400020075274854594)) (reject 1) (reject 2) (reject 4)) (reject 1) (claim 6 15 5 31548635624173482112)) (reject 2))
private theorem w12_0102012131_ok : walk 12 97 40 10 484484 w12_0102012131 = true := by
  rfl

private def w12_0102012132 : Tree := (fork (fork (reject 1) (fork (claim 7 17 5 36160321642600870016) (reject 1) (claim 10 20 6 3220695051322684891330) (claim 8 16 6 2397343563077423476864)) (claim 8 16 6 2397343563077423476864) (claim 9 18 6 2772188302100525768898)) (claim 8 22 4 565005025665638594) (reject 1) (claim 8 18 5 37458493173084741826))
private theorem w12_0102012132_ok : walk 12 97 40 10 746628 w12_0102012132 = true := by
  rfl

private def w12_010201213 : Tree := (fork w12_0102012130 w12_0102012131 w12_0102012132 (reject 1))
private theorem w12_010201213_ok : walk 12 97 40 9 222340 w12_010201213 = true := by
  unfold w12_010201213
  exact walkFork rfl w12_0102012130_ok w12_0102012131_ok w12_0102012132_ok rfl

private def w12_01020121 : Tree := (fork w12_010201210 (reject 1) (reject 2) w12_010201213)
private theorem w12_01020121_ok : walk 12 97 40 8 25732 w12_01020121 = true := by
  unfold w12_01020121
  exact walkFork rfl w12_010201210_ok rfl rfl w12_010201213_ok

private def w12_010201230 : Tree := (fork (reject 1) (fork (claim 8 16 6 2542704022980327661762) (reject 1) (claim 8 16 6 2468917046685489455298) (claim 8 16 6 2547315708998755049666)) (claim 8 16 6 2468917046825143001282) (claim 7 17 5 33927671065226272962))
private theorem w12_010201230_ok : walk 12 97 40 9 58500 w12_010201230 = true := by
  rfl

private def w12_010201231 : Tree := (fork (fork (reject 1) (claim 7 15 6 2172597062110927413442) (claim 7 15 6 2172597062110927413442) (claim 8 16 6 2395110912500048879810)) (reject 1) (fork (claim 9 18 6 2917421508783876366530) (claim 8 18 5 37405575877463138498) (reject 1) (reject 3)) (claim 7 17 5 32774749560619425986))
private theorem w12_010201231_ok : walk 12 97 40 9 124036 w12_010201231 = true := by
  rfl

private def w12_010201232 : Tree := (fork (fork (reject 1) (fork (claim 7 15 6 2172523869679088316544) (reject 1) (claim 8 18 5 37423889482721812674) (claim 8 16 6 2395128926898558361794)) (claim 8 16 6 2468915903193396568258) (claim 8 16 6 2472392682105726591170)) (fork (claim 8 16 6 2395128926898558361794) (reject 1) (claim 8 16 6 2395128926898558361794) (claim 8 16 6 2472374667707217109186)) (reject 1) (reject 2))
private theorem w12_010201232_ok : walk 12 97 40 9 189572 w12_010201232 = true := by
  rfl

private def w12_01020123 : Tree := (fork w12_010201230 w12_010201231 w12_010201232 (reject 1))
private theorem w12_01020123_ok : walk 12 97 40 8 58500 w12_01020123 = true := by
  unfold w12_01020123
  exact walkFork rfl w12_010201230_ok w12_010201231_ok w12_010201232_ok rfl

private def w12_0102012 : Tree := (fork w12_01020120 w12_01020121 (reject 1) w12_01020123)
private theorem w12_0102012_ok : walk 12 97 40 7 9348 w12_0102012 = true := by
  unfold w12_0102012
  exact walkFork rfl w12_01020120_ok w12_01020121_ok rfl w12_01020123_ok

private def w12_010201301 : Tree := (fork (fork (reject 1) (reject 2) (fork (claim 8 18 5 40972167712128921986) (claim 8 16 6 2617607047416022315136) (reject 1) (claim 8 16 6 2543783734460909367424)) (claim 8 18 5 39747183800905130178)) (reject 1) (claim 8 18 5 40881527957049073858) (reject 3))
private theorem w12_010201301_ok : walk 12 97 40 9 78980 w12_010201301 = true := by
  rfl

private def w12_010201302 : Tree := (fork (fork (reject 1) (fork (claim 8 16 6 2468880173603193905346) (reject 1) (claim 8 16 6 2616417798188967669888) (reject 5)) (reject 2) (claim 8 16 6 2468880173603193905346)) (claim 8 16 6 2617607047697477165250) (reject 1) (claim 8 16 6 2470087138303329198274))
private theorem w12_010201302_ok : walk 12 97 40 9 144516 w12_010201302 = true := by
  rfl

private def w12_010201303 : Tree := (fork (reject 2) (fork (claim 8 16 6 2543819772195822657730) (reject 1) (claim 7 15 6 2247518945511862984898) (claim 8 16 6 2543874659816281235650)) (fork (claim 9 18 6 2769847292450995724482) (claim 7 15 6 2244005002964712829056) (reject 1) (claim 7 15 6 2247518945511862984898)) (reject 1))
private theorem w12_010201303_ok : walk 12 97 40 9 210052 w12_010201303 = true := by
  rfl

private def w12_01020130 : Tree := (fork (reject 1) w12_010201301 w12_010201302 w12_010201303)
private theorem w12_01020130_ok : walk 12 97 40 8 13444 w12_01020130 = true := by
  unfold w12_01020130
  exact walkFork rfl rfl w12_010201301_ok w12_010201302_ok w12_010201303_ok

private def w12_0102013101 : Tree := (fork (reject 2) (reject 1) (claim 8 16 6 2543820053670799368386) (fork (claim 8 16 6 2543820053528998064256) (reject 4) (claim 9 23 4 709986766343135426) (reject 1)))
private theorem w12_0102013101_ok : walk 12 97 40 10 291972 w12_0102013101 = true := by
  rfl

private def w12_0102013102 : Tree := (fork (fork (reject 1) (fork (claim 7 17 5 35099473523159883970) (reject 1) (claim 7 17 5 35098888443319038080) (reject 6)) (reject 2) (claim 7 15 6 2246364889169454968960)) (claim 8 16 6 2541514210661585674434) (reject 1) (claim 7 15 6 2246366305482232848578))
private theorem w12_0102013102_ok : walk 12 97 40 10 554116 w12_0102013102 = true := by
  rfl

private def w12_010201310 : Tree := (fork (reject 1) w12_0102013101 w12_0102013102 (claim 8 16 6 2543856645417771753666))
private theorem w12_010201310_ok : walk 12 97 40 9 29828 w12_010201310 = true := by
  unfold w12_010201310
  exact walkFork rfl rfl w12_0102013101_ok w12_0102013102_ok rfl

private def w12_010201312 : Tree := (fork (claim 7 17 5 35062859646300348610) (claim 7 17 5 32757016637086654658) (reject 1) (claim 8 16 6 2396282129878141919426))
private theorem w12_010201312_ok : walk 12 97 40 9 160900 w12_010201312 = true := by
  rfl

private def w12_01020131 : Tree := (fork w12_010201310 (reject 1) w12_010201312 (reject 2))
private theorem w12_01020131_ok : walk 12 97 40 8 29828 w12_01020131 = true := by
  unfold w12_01020131
  exact walkFork rfl w12_010201310_ok rfl w12_010201312_ok rfl

private def w12_010201320 : Tree := (fork (reject 1) (fork (fork (reject 1) (reject 2) (claim 8 16 6 2616454126192803209410) (claim 7 15 6 2172579047708055580800)) (reject 1) (claim 7 15 6 2172579346919167123650) (reject 4)) (claim 7 15 6 2170237175906185273538) (claim 7 15 6 2172579047712417931458))
private theorem w12_010201320_ok : walk 12 97 40 9 46212 w12_010201320 = true := by
  rfl

private def w12_010201323 : Tree := (fork (fork (reject 1) (claim 8 16 6 2395129225965721116866) (claim 8 16 6 2395056869304520433858) (claim 7 15 6 2172543018915398967490)) (claim 7 15 6 2172543018915398967490) (reject 2) (reject 1))
private theorem w12_010201323_ok : walk 12 97 40 9 242820 w12_010201323 = true := by
  rfl

private def w12_01020132 : Tree := (fork w12_010201320 (claim 6 15 5 30414863355877286082) (reject 1) w12_010201323)
private theorem w12_01020132_ok : walk 12 97 40 8 46212 w12_01020132 = true := by
  unfold w12_01020132
  exact walkFork rfl w12_010201320_ok rfl rfl w12_010201323_ok

private def w12_0102013 : Tree := (fork w12_01020130 w12_01020131 w12_01020132 (reject 1))
private theorem w12_0102013_ok : walk 12 97 40 7 13444 w12_0102013 = true := by
  unfold w12_0102013
  exact walkFork rfl w12_01020130_ok w12_01020131_ok w12_01020132_ok rfl

private def w12_010201 : Tree := (fork w12_0102010 (reject 1) w12_0102012 w12_0102013)
private theorem w12_010201_ok : walk 12 97 40 6 1156 w12_010201 = true := by
  unfold w12_010201
  exact walkFork rfl w12_0102010_ok rfl w12_0102012_ok w12_0102013_ok

private def w12_0102030102010 : Tree := (fork (reject 1) (reject 2) (reject 4) (fork (claim 9 23 4 712546569067196802) (claim 10 20 6 3218442961098343473280) (claim 12 25 5 59583600898054320514) (reject 1)))
private theorem w12_0102030102010_ok : walk 12 97 40 13 4738180 w12_0102030102010 = true := by
  rfl

private def w12_0102030102013 : Tree := (fork (fork (reject 1) (claim 10 22 5 47982328601545306498) (claim 10 22 5 50325326307684807042) (claim 10 20 6 3220822309279588184450)) (claim 10 20 6 3220822309279588184450) (claim 10 22 5 50324200407777964418) (reject 1))
private theorem w12_0102030102013_ok : walk 12 97 40 13 55069828 w12_0102030102013 = true := by
  rfl

private def w12_010203010201 : Tree := (fork w12_0102030102010 (reject 1) (claim 10 20 6 3070869030775993168258) w12_0102030102013)
private theorem w12_010203010201_ok : walk 12 97 40 12 4738180 w12_010203010201 = true := by
  unfold w12_010203010201
  exact walkFork rfl w12_0102030102010_ok rfl rfl w12_0102030102013_ok

private def w12_01020301020 : Tree := (fork (reject 1) w12_010203010201 (reject 2) (reject 6))
private theorem w12_01020301020_ok : walk 12 97 40 11 543876 w12_01020301020 = true := by
  unfold w12_01020301020
  exact walkFork rfl rfl w12_010203010201_ok rfl rfl

private def w12_01020301021 : Tree := (fork (fork (reject 1) (claim 8 16 6 2622217862621240504448) (reject 3) (claim 10 22 5 46757050089924747458)) (reject 1) (claim 9 18 6 2918664229602146934978) (claim 9 18 6 2918664229602146934978))
private theorem w12_01020301021_ok : walk 12 97 40 11 1592452 w12_01020301021 = true := by
  rfl

private def w12_0102030102 : Tree := (fork w12_01020301020 w12_01020301021 (reject 1) (claim 8 18 5 39747175004812107970))
private theorem w12_0102030102_ok : walk 12 97 40 10 543876 w12_0102030102 = true := by
  unfold w12_0102030102
  exact walkFork rfl w12_01020301020_ok w12_01020301021_ok rfl rfl

private def w12_01020301030 : Tree := (fork (reject 1) (reject 4) (fork (fork (reject 1) (claim 10 20 6 3069698094870661193922) (reject 2) (fork (claim 10 25 4 749420138907590850) (claim 9 18 6 2843652274066862649472) (claim 9 18 6 2843652274066862649472) (reject 1))) (claim 10 22 5 49116936294666887362) (reject 1) (claim 8 18 5 39747174863010803840)) (reject 2))
private theorem w12_01020301030_ok : walk 12 97 40 11 806020 w12_01020301030 = true := by
  rfl

private def w12_01020301032 : Tree := (fork (fork (reject 1) (claim 8 16 6 2622289920215278432384) (claim 8 16 6 2543819200307974910080) (claim 9 20 5 44450081182951694530)) (claim 8 16 6 2622291345324149334210) (reject 1) (claim 8 16 6 2543819200307974910080))
private theorem w12_01020301032_ok : walk 12 97 40 11 2903172 w12_01020301032 = true := by
  rfl

private def w12_0102030103 : Tree := (fork w12_01020301030 (claim 8 16 6 2622291345324149334210) w12_01020301032 (reject 1))
private theorem w12_0102030103_ok : walk 12 97 40 10 806020 w12_0102030103 = true := by
  unfold w12_0102030103
  exact walkFork rfl w12_01020301030_ok rfl w12_01020301032_ok rfl

private def w12_010203010 : Tree := (fork (reject 1) (reject 2) w12_0102030102 w12_0102030103)
private theorem w12_010203010_ok : walk 12 97 40 9 19588 w12_010203010 = true := by
  unfold w12_010203010
  exact walkFork rfl rfl rfl w12_0102030102_ok w12_0102030103_ok

private def w12_010203012 : Tree := (fork (fork (reject 1) (claim 8 16 6 2619985220839958929602) (claim 8 16 6 2617607320236707307714) (claim 7 17 5 35063149917370081474)) (fork (fork (reject 1) (claim 8 16 6 2619913163245921001666) (claim 6 15 5 30432305866539020416) (claim 8 16 6 2619913163245921001666)) (reject 1) (reject 2) (claim 8 18 5 37368992926583775426)) (reject 1) (claim 8 16 6 2396246391352192688322))
private theorem w12_010203012_ok : walk 12 97 40 9 150660 w12_010203012 = true := by
  rfl

private def w12_0102030130 : Tree := (fork (reject 1) (reject 3) (fork (claim 9 20 5 43279145554780381378) (claim 9 18 6 2769901344303030755522) (reject 1) (claim 8 16 6 2396246373618205339776)) (claim 8 18 5 39747192596998152386))
private theorem w12_0102030130_ok : walk 12 97 40 10 216196 w12_0102030130 = true := by
  rfl

private def w12_0102030131 : Tree := (fork (fork (reject 1) (claim 9 18 6 2843689450895822315714) (claim 8 16 6 2546198543612283478210) (claim 8 18 5 39747192596998152386)) (reject 1) (claim 8 16 6 2546198543612283478210) (reject 2))
private theorem w12_0102030131_ok : walk 12 97 40 10 478340 w12_0102030131 = true := by
  rfl

private def w12_0102030132 : Tree := (fork (fork (reject 1) (claim 9 18 6 2696115493908099391682) (claim 8 16 6 2546198543612283478210) (claim 9 20 5 43279145554713272514)) (claim 8 16 6 2546198543612283478210) (reject 1) (claim 8 18 5 37441349587784458434))
private theorem w12_0102030132_ok : walk 12 97 40 10 740484 w12_0102030132 = true := by
  rfl

private def w12_010203013 : Tree := (fork w12_0102030130 w12_0102030131 w12_0102030132 (reject 1))
private theorem w12_010203013_ok : walk 12 97 40 9 216196 w12_010203013 = true := by
  unfold w12_010203013
  exact walkFork rfl w12_0102030130_ok w12_0102030131_ok w12_0102030132_ok rfl

private def w12_01020301 : Tree := (fork w12_010203010 (reject 1) w12_010203012 w12_010203013)
private theorem w12_01020301_ok : walk 12 97 40 8 19588 w12_01020301 = true := by
  unfold w12_01020301
  exact walkFork rfl w12_010203010_ok rfl w12_010203012_ok w12_010203013_ok

private def w12_010203020102 : Tree := (fork (fork (reject 1) (reject 4) (reject 2) (fork (fork (reject 1) (fork (claim 11 26 4 858936101274677635) (reject 1) (claim 12 28 4 896126394889433475) (claim 12 25 5 57352089827010179459)) (reject 8) (reject 2)) (claim 11 23 5 54971910481579368642) (claim 10 25 4 784599765057560770) (reject 1))) (claim 10 22 5 49061481328422969538) (reject 1) (claim 10 25 4 764878924501770434))
private theorem w12_010203020102_ok : walk 12 97 40 12 8686724 w12_010203020102 = true := by
  rfl

private def w12_010203020103 : Tree := (fork (fork (reject 1) (fork (claim 11 23 5 53799268136416731330) (reject 1) (claim 8 22 4 638778134935396546) (claim 8 18 5 40881800635865378944)) (claim 8 22 4 638778134935396546) (reject 2)) (claim 10 20 6 3221901462006465847490) (fork (claim 10 25 4 784600044263989442) (claim 8 18 5 40881800635865378944) (reject 1) (claim 10 20 6 3221901462006465847490)) (reject 1))
private theorem w12_010203020103_ok : walk 12 97 40 12 12881028 w12_010203020103 = true := by
  rfl

private def w12_01020302010 : Tree := (fork (reject 1) (reject 2) w12_010203020102 w12_010203020103)
private theorem w12_01020302010_ok : walk 12 97 40 11 298116 w12_01020302010 = true := by
  unfold w12_01020302010
  exact walkFork rfl rfl rfl w12_010203020102_ok w12_010203020103_ok

private def w12_01020302012 : Tree := (fork (claim 8 22 4 639904034842239170) (fork (fork (reject 1) (claim 11 22 6 3518294049532833194178) (claim 8 22 4 639904034842239170) (claim 10 20 6 3219596744897158996162)) (reject 1) (reject 2) (claim 10 22 5 46756764219116118210)) (reject 1) (fork (claim 10 25 4 784019222918095042) (claim 10 20 6 3219596744897158996162) (claim 8 22 4 639904034842239170) (reject 1)))
private theorem w12_01020302012_ok : walk 12 97 40 11 2395268 w12_01020302012 = true := by
  rfl

private def w12_0102030201301 : Tree := (fork (fork (reject 1) (reject 2) (claim 10 22 5 49152697087941173442) (claim 11 23 5 53800411903387525314)) (reject 1) (fork (claim 11 23 5 52649478315803697346) (claim 11 22 6 3369566630355660464322) (reject 1) (claim 11 22 6 3446812371164319211714)) (reject 3))
private theorem w12_0102030201301_ok : walk 12 97 40 13 20221060 w12_0102030201301 = true := by
  rfl

private def w12_0102030201302 : Tree := (fork (claim 8 18 5 40955001721996193920) (claim 10 20 6 3145809786469384741058) (reject 1) (claim 11 23 5 53764383106368561346))
private theorem w12_0102030201302_ok : walk 12 97 40 13 36998276 w12_0102030201302 = true := by
  rfl

private def w12_010203020130 : Tree := (fork (reject 1) w12_0102030201301 w12_0102030201302 (claim 10 22 5 49062625095393763522))
private theorem w12_010203020130_ok : walk 12 97 40 12 3443844 w12_010203020130 = true := by
  unfold w12_010203020130
  exact walkFork rfl rfl w12_0102030201301_ok w12_0102030201302_ok rfl

private def w12_010203020131 : Tree := (fork (fork (reject 1) (claim 10 20 6 3145809786469384741058) (claim 8 22 4 639921901906190530) (claim 8 18 5 40955001721996193920)) (reject 1) (claim 10 22 5 46756782086180069570) (reject 2))
private theorem w12_010203020131_ok : walk 12 97 40 12 7638148 w12_010203020131 = true := by
  rfl

private def w12_01020302013 : Tree := (fork w12_010203020130 w12_010203020131 (claim 8 22 4 639921901906190530) (reject 1))
private theorem w12_01020302013_ok : walk 12 97 40 11 3443844 w12_01020302013 = true := by
  unfold w12_01020302013
  exact walkFork rfl w12_010203020130_ok w12_010203020131_ok rfl rfl

private def w12_0102030201 : Tree := (fork w12_01020302010 (reject 1) w12_01020302012 w12_01020302013)
private theorem w12_0102030201_ok : walk 12 97 40 10 298116 w12_0102030201 = true := by
  unfold w12_0102030201
  exact walkFork rfl w12_01020302010_ok rfl w12_01020302012_ok w12_01020302013_ok

private def w12_010203020 : Tree := (fork (reject 1) w12_0102030201 (reject 2) (reject 4))
private theorem w12_010203020_ok : walk 12 97 40 9 35972 w12_010203020 = true := by
  unfold w12_010203020
  exact walkFork rfl rfl w12_0102030201_ok rfl rfl

private def w12_0102030210 : Tree := (fork (reject 1) (claim 8 16 6 2616454398732100460738) (fork (fork (reject 1) (claim 8 18 5 40882082110909472962) (reject 2) (claim 9 20 5 45602721212649992386)) (reject 3) (reject 1) (claim 8 16 6 2395092326213691650176)) (claim 8 18 5 37423335464152883394))
private theorem w12_0102030210_ok : walk 12 97 40 10 101508 w12_0102030210 = true := by
  rfl

private def w12_0102030212 : Tree := (fork (claim 8 18 5 40827757440404316354) (reject 2) (reject 1) (claim 6 15 5 30432305866539020416))
private theorem w12_0102030212_ok : walk 12 97 40 10 625796 w12_0102030212 = true := by
  rfl

private def w12_0102030213 : Tree := (fork (claim 8 16 6 2619967505508612202690) (claim 8 16 6 2395093469847585841346) (claim 8 16 6 2395093469847585841346) (reject 1))
private theorem w12_0102030213_ok : walk 12 97 40 10 887940 w12_0102030213 = true := by
  rfl

private def w12_010203021 : Tree := (fork w12_0102030210 (reject 1) w12_0102030212 w12_0102030213)
private theorem w12_010203021_ok : walk 12 97 40 9 101508 w12_010203021 = true := by
  unfold w12_010203021
  exact walkFork rfl w12_0102030210_ok rfl w12_0102030212_ok w12_0102030213_ok

private def w12_010203023 : Tree := (fork (claim 6 21 4 475504779164672194) (fork (claim 8 22 4 529829449669828802) (reject 1) (claim 8 16 6 2468880446142424047810) (claim 7 17 5 33910228412763234498)) (claim 7 17 5 33910228412763234498) (reject 1))
private theorem w12_010203023_ok : walk 12 97 40 9 232580 w12_010203023 = true := by
  rfl

private def w12_01020302 : Tree := (fork w12_010203020 w12_010203021 (reject 1) w12_010203023)
private theorem w12_01020302_ok : walk 12 97 40 8 35972 w12_01020302 = true := by
  unfold w12_01020302
  exact walkFork rfl w12_010203020_ok w12_010203021_ok rfl w12_010203023_ok

private def w12_0102030 : Tree := (fork (reject 1) w12_01020301 w12_01020302 (reject 2))
private theorem w12_0102030_ok : walk 12 97 40 7 3204 w12_0102030 = true := by
  unfold w12_0102030
  exact walkFork rfl rfl w12_01020301_ok w12_01020302_ok rfl

private def w12_010203101 : Tree := (fork (reject 2) (reject 1) (claim 7 15 6 2322458280361354617026) (fork (claim 8 16 6 2543819209245869236418) (claim 8 16 6 2545045595719397564610) (claim 7 15 6 2322458280361354617026) (reject 1)))
private theorem w12_010203101_ok : walk 12 97 40 9 72836 w12_010203101 = true := by
  rfl

private def w12_010203102 : Tree := (fork (fork (reject 1) (claim 8 16 6 2621156451551846097090) (reject 2) (reject 5)) (fork (claim 8 16 6 2621157577591339376834) (reject 1) (claim 7 15 6 2322459133722032365762) (claim 7 15 6 2322459133722032365762)) (reject 1) (claim 7 15 6 2322459133722032365762))
private theorem w12_010203102_ok : walk 12 97 40 9 138372 w12_010203102 = true := by
  rfl

private def w12_010203103 : Tree := (fork (fork (reject 1) (claim 8 18 5 39747175142251061442) (claim 8 16 6 2470033086309493137602) (reject 2)) (reject 3) (fork (claim 8 16 6 2547369475396526170306) (claim 8 16 6 2471258065408137912514) (reject 1) (claim 7 15 6 2244023589109268754560)) (reject 1))
private theorem w12_010203103_ok : walk 12 97 40 9 203908 w12_010203103 = true := by
  rfl

private def w12_01020310 : Tree := (fork (reject 1) w12_010203101 w12_010203102 w12_010203103)
private theorem w12_01020310_ok : walk 12 97 40 8 7300 w12_01020310 = true := by
  unfold w12_01020310
  exact walkFork rfl rfl w12_010203101_ok w12_010203102_ok w12_010203103_ok

private def w12_010203120 : Tree := (fork (reject 1) (fork (claim 6 13 6 1946515225979127345280) (reject 1) (claim 7 15 6 2320061793471745765504) (claim 7 15 6 2096449064773545898112)) (claim 7 15 6 2317810565545908265154) (claim 6 15 5 30414300405923864770))
private theorem w12_010203120_ok : walk 12 97 40 9 40068 w12_010203120 = true := by
  rfl

private def w12_010203121 : Tree := (fork (fork (reject 1) (claim 7 15 6 2320116408555121959106) (claim 8 18 5 37458783583809073346) (claim 8 16 6 2397435060316280742082)) (reject 1) (reject 2) (claim 7 15 6 2320116408555121959106))
private theorem w12_010203121_ok : walk 12 97 40 9 105604 w12_010203121 = true := by
  rfl

private def w12_01020312 : Tree := (fork w12_010203120 w12_010203121 (reject 1) (claim 6 15 5 30414300405923864770))
private theorem w12_01020312_ok : walk 12 97 40 8 40068 w12_01020312 = true := by
  unfold w12_01020312
  exact walkFork rfl w12_010203120_ok w12_010203121_ok rfl rfl

private def w12_0102031301 : Tree := (fork (claim 8 16 6 2543856645417771753666) (reject 1) (claim 8 16 6 2543856645417771753666) (claim 7 15 6 2246364889169454968960))
private theorem w12_0102031301_ok : walk 12 97 40 10 318596 w12_0102031301 = true := by
  rfl

private def w12_0102031302 : Tree := (fork (claim 7 17 5 35099473523158835394) (claim 7 15 6 2246366305482232848578) (reject 1) (claim 8 16 6 2541514210661585674434))
private theorem w12_0102031302_ok : walk 12 97 40 10 580740 w12_0102031302 = true := by
  rfl

private def w12_0102031303 : Tree := (fork (reject 2) (fork (claim 8 16 6 2543820044732905042048) (reject 1) (claim 8 22 4 619914636356772034) (reject 4)) (claim 7 17 5 35062859646300348610) (reject 1))
private theorem w12_0102031303_ok : walk 12 97 40 10 842884 w12_0102031303 = true := by
  rfl

private def w12_010203130 : Tree := (fork (reject 1) w12_0102031301 w12_0102031302 w12_0102031303)
private theorem w12_010203130_ok : walk 12 97 40 9 56452 w12_010203130 = true := by
  unfold w12_010203130
  exact walkFork rfl rfl w12_0102031301_ok w12_0102031302_ok w12_0102031303_ok

private def w12_010203132 : Tree := (fork (fork (reject 1) (claim 7 15 6 2246366305482232848578) (claim 7 15 6 2246366305482232848578) (fork (claim 7 15 6 2246364889169454968960) (claim 8 16 6 2396282714957914333378) (claim 8 16 6 2396246101081122955458) (reject 1))) (claim 8 16 6 2396282129878141919426) (reject 1) (claim 8 16 6 2393940258071909261506))
private theorem w12_010203132_ok : walk 12 97 40 9 187524 w12_010203132 = true := by
  rfl

private def w12_01020313 : Tree := (fork w12_010203130 (reject 2) w12_010203132 (reject 1))
private theorem w12_01020313_ok : walk 12 97 40 8 56452 w12_01020313 = true := by
  unfold w12_01020313
  exact walkFork rfl w12_010203130_ok rfl w12_010203132_ok rfl

private def w12_0102031 : Tree := (fork w12_01020310 (reject 1) w12_01020312 w12_01020313)
private theorem w12_0102031_ok : walk 12 97 40 7 7300 w12_0102031 = true := by
  unfold w12_0102031
  exact walkFork rfl w12_01020310_ok rfl w12_01020312_ok w12_01020313_ok

private def w12_0102032010 : Tree := (fork (reject 1) (reject 2) (fork (fork (reject 1) (claim 9 18 6 2917456983566621368514) (reject 2) (claim 8 18 5 39764921401759003011)) (claim 7 17 5 36197775688077172930) (reject 1) (claim 8 16 6 2544954969712576192706)) (claim 7 17 5 36197775688077172930))
private theorem w12_0102032010_ok : walk 12 97 40 10 76932 w12_0102032010 = true := by
  rfl

private def w12_0102032013 : Tree := (fork (claim 8 18 5 39728892465051885762) (claim 8 16 6 2545027321975730364610) (claim 8 16 6 2545027321975730364610) (reject 1))
private theorem w12_0102032013_ok : walk 12 97 40 10 863364 w12_0102032013 = true := by
  rfl

private def w12_010203201 : Tree := (fork w12_0102032010 (reject 1) (claim 7 17 5 36269833282115100866) w12_0102032013)
private theorem w12_010203201_ok : walk 12 97 40 9 76932 w12_010203201 = true := by
  unfold w12_010203201
  exact walkFork rfl w12_0102032010_ok rfl rfl w12_0102032013_ok

private def w12_0102032021 : Tree := (fork (fork (reject 1) (claim 9 18 6 2916304062062014521538) (claim 8 22 4 603312290051944642) (claim 8 22 4 603312289950228674)) (reject 1) (claim 7 17 5 36270114757091811522) (claim 8 16 6 2471240332486752624834))
private theorem w12_0102032021_ok : walk 12 97 40 10 404612 w12_0102032021 = true := by
  rfl

private def w12_0102032023 : Tree := (fork (fork (reject 1) (claim 9 18 6 2768694080675319144642) (claim 8 16 6 2468861297043552350336) (claim 9 20 5 43260845008302661826)) (claim 8 16 6 2471240332486752624834) (claim 8 16 6 2471240332486752624834) (reject 1))
private theorem w12_0102032023_ok : walk 12 97 40 10 928900 w12_0102032023 = true := by
  rfl

private def w12_010203202 : Tree := (fork (reject 2) w12_0102032021 (reject 1) w12_0102032023)
private theorem w12_010203202_ok : walk 12 97 40 9 142468 w12_010203202 = true := by
  unfold w12_010203202
  exact walkFork rfl rfl w12_0102032021_ok rfl w12_0102032023_ok

private def w12_01020320 : Tree := (fork (reject 1) w12_010203201 w12_010203202 (reject 3))
private theorem w12_01020320_ok : walk 12 97 40 8 11396 w12_01020320 = true := by
  unfold w12_01020320
  exact walkFork rfl rfl w12_010203201_ok w12_010203202_ok rfl

private def w12_0102032102 : Tree := (fork (fork (reject 1) (claim 7 15 6 2320135276314241032386) (reject 2) (fork (claim 7 17 5 36252100358582317184) (claim 8 16 6 2618796284011747242178) (reject 6) (reject 1))) (claim 8 16 6 2545009294383081349314) (reject 1) (claim 7 15 6 2320135276314241032386))
private theorem w12_0102032102_ok : walk 12 97 40 10 552068 w12_0102032102 = true := by
  rfl

private def w12_0102032103 : Tree := (fork (claim 8 16 6 2545009307716807319746) (claim 8 16 6 2622255048525466067138) (claim 8 16 6 2545009307716807319746) (reject 1))
private theorem w12_0102032103_ok : walk 12 97 40 10 814212 w12_0102032103 = true := by
  rfl

private def w12_010203210 : Tree := (fork (reject 1) (claim 7 17 5 36197775688077172930) w12_0102032102 w12_0102032103)
private theorem w12_010203210_ok : walk 12 97 40 9 27780 w12_010203210 = true := by
  unfold w12_010203210
  exact walkFork rfl rfl rfl w12_0102032102_ok w12_0102032103_ok

private def w12_010203212 : Tree := (fork (fork (reject 1) (claim 8 16 6 2620002953903078138050) (claim 8 16 6 2618795989202942845122) (claim 7 17 5 36251818883605618882)) (reject 2) (reject 1) (fork (claim 8 16 6 2397435060318428225730) (claim 8 16 6 2619948910707549692098) (claim 8 16 6 2397435060318428225730) (reject 1)))
private theorem w12_010203212_ok : walk 12 97 40 9 158852 w12_010203212 = true := by
  rfl

private def w12_010203213 : Tree := (fork (fork (reject 1) (claim 8 16 6 2397381017122899779778) (claim 7 15 6 2320135276314241032386) (claim 7 15 6 2320135276314241032386)) (claim 7 17 5 32739011174256632002) (fork (claim 9 18 6 2769883044171084488898) (reject 3) (reject 1) (claim 8 18 5 37405035057328709826)) (reject 1))
private theorem w12_010203213_ok : walk 12 97 40 9 224388 w12_010203213 = true := by
  rfl

private def w12_01020321 : Tree := (fork w12_010203210 (reject 1) w12_010203212 w12_010203213)
private theorem w12_01020321_ok : walk 12 97 40 8 27780 w12_01020321 = true := by
  unfold w12_01020321
  exact walkFork rfl w12_010203210_ok rfl w12_010203212_ok w12_010203213_ok

private def w12_0102032301 : Tree := (fork (claim 6 21 4 457209045264916674) (reject 1) (claim 8 16 6 2468862150408524292290) (fork (claim 6 15 5 29261378896954667136) (claim 7 15 6 2169083691447262654592) (claim 7 17 5 33891932678863478978) (reject 1)))
private theorem w12_0102032301_ok : walk 12 97 40 10 322692 w12_0102032301 = true := by
  rfl

private def w12_01020323020 : Tree := (fork (reject 1) (claim 9 18 6 2916268033264995557570) (reject 2) (fork (claim 8 16 6 2468861297043552350336) (claim 9 18 6 2768694080675319144642) (fork (claim 9 18 6 2768694080675251761280) (claim 10 20 6 3068526873098917273794) (reject 1) (reject 6)) (reject 1)))
private theorem w12_01020323020_ok : walk 12 97 40 11 584836 w12_01020323020 = true := by
  rfl

private def w12_01020323021 : Tree := (fork (claim 9 18 6 2920879719283422945474) (reject 1) (claim 9 18 6 2916268033264995557570) (claim 8 18 5 38575957766305505474))
private theorem w12_01020323021_ok : walk 12 97 40 11 1633412 w12_01020323021 = true := by
  rfl

private def w12_0102032302 : Tree := (fork w12_01020323020 w12_01020323021 (reject 1) (claim 8 18 5 38575957766305505474))
private theorem w12_0102032302_ok : walk 12 97 40 10 584836 w12_0102032302 = true := by
  unfold w12_0102032302
  exact walkFork rfl w12_01020323020_ok w12_01020323021_ok rfl rfl

private def w12_0102032303 : Tree := (fork (reject 2) (fork (claim 9 18 6 2847092756320163225794) (reject 1) (claim 9 20 5 43260840610256150722) (claim 9 18 6 2842481070301735837890)) (fork (claim 8 16 6 2468862150264575504512) (claim 9 23 4 691691032443379906) (reject 1) (reject 4)) (reject 1))
private theorem w12_0102032303_ok : walk 12 97 40 10 846980 w12_0102032303 = true := by
  rfl

private def w12_010203230 : Tree := (fork (reject 1) w12_0102032301 w12_0102032302 w12_0102032303)
private theorem w12_010203230_ok : walk 12 97 40 9 60548 w12_010203230 = true := by
  unfold w12_010203230
  exact walkFork rfl rfl w12_0102032301_ok w12_0102032302_ok w12_0102032303_ok

private def w12_0102032310 : Tree := (fork (reject 1) (claim 7 17 5 33891932678863478978) (fork (claim 8 18 5 37423049595526340802) (claim 6 15 5 29261378896954667136) (reject 1) (claim 8 16 6 2395075174113686085826)) (claim 7 17 5 33891932678863478978))
private theorem w12_0102032310_ok : walk 12 97 40 10 126084 w12_0102032310 = true := by
  rfl

private def w12_0102032312 : Tree := (fork (claim 8 18 5 37422754786721947842) (claim 8 18 5 37422754786721947842) (reject 1) (claim 8 22 4 529266639302844610))
private theorem w12_0102032312_ok : walk 12 97 40 10 650372 w12_0102032312 = true := by
  rfl

private def w12_0102032313 : Tree := (fork (fork (reject 1) (claim 6 15 5 29261378896954667136) (claim 8 18 5 37350697192684019906) (claim 8 18 5 37350697192684019906)) (reject 2) (fork (claim 6 15 5 29261378896954667136) (claim 6 15 5 29261378896954667136) (reject 1) (fork (fork (reject 1) (claim 11 22 6 3293399479255140425922) (claim 9 20 5 42088778669794025666) (claim 8 22 4 583604503947534530)) (reject 4) (reject 2) (reject 1))) (reject 1))
private theorem w12_0102032313_ok : walk 12 97 40 10 912516 w12_0102032313 = true := by
  rfl

private def w12_010203231 : Tree := (fork w12_0102032310 (reject 1) w12_0102032312 w12_0102032313)
private theorem w12_010203231_ok : walk 12 97 40 9 126084 w12_010203231 = true := by
  unfold w12_010203231
  exact walkFork rfl w12_0102032310_ok rfl w12_0102032312_ok w12_0102032313_ok

private def w12_01020323 : Tree := (fork w12_010203230 w12_010203231 (reject 2) (reject 1))
private theorem w12_01020323_ok : walk 12 97 40 8 60548 w12_01020323 = true := by
  unfold w12_01020323
  exact walkFork rfl w12_010203230_ok w12_010203231_ok rfl rfl

private def w12_0102032 : Tree := (fork w12_01020320 w12_01020321 (reject 1) w12_01020323)
private theorem w12_0102032_ok : walk 12 97 40 7 11396 w12_0102032 = true := by
  unfold w12_0102032
  exact walkFork rfl w12_01020320_ok w12_01020321_ok rfl w12_01020323_ok

private def w12_010203 : Tree := (fork w12_0102030 w12_0102031 w12_0102032 (reject 1))
private theorem w12_010203_ok : walk 12 97 40 6 3204 w12_010203 = true := by
  unfold w12_010203
  exact walkFork rfl w12_0102030_ok w12_0102031_ok w12_0102032_ok rfl

private def w12_01020 : Tree := (fork (reject 1) w12_010201 (reject 2) w12_010203)
private theorem w12_01020_ok : walk 12 97 40 5 132 w12_01020 = true := by
  unfold w12_01020
  exact walkFork rfl rfl w12_010201_ok rfl w12_010203_ok

end SqLong

open SqLong

theorem OMA.solution : OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 :=
  fromTrees w8_01020_ok w12_01020_ok
