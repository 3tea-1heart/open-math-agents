import OMAReductions.R_oeis_a280074_R2_H3_R1

-- Step oeis-a280074.R2.H3.R1.H3: hypothesis H3 of reduction oeis-a280074.R2.H3.R1
-- Credit: @Cameron-Lyons
-- H3 := ∀ (p : Fin 4 → ℕ) (f : Fin 4 → Fin 8),     StrictMono p → Function.Injective f →     (∀ i, (p i).Prime ∧ ![11,13,17,19] i ≤ p i ∧ 4 * p i ^ 5 ≤ 15629706728408103441375) →     ∀ co : (List.finRange 4).Pairwise (Function.onFun Nat.Coprime (fun i => p i ^ 5)),     ∀ l : ℕ, l < 1 →     let z := (Nat.chineseRemainderOfList (fun i => p i ^ 5 - (f i).val)       (fun i => p i ^ 5) (List.finRange 4) co).val     let x := z + (∏ i, p i ^ 5) * l     1 ≤ x → x < 15629706728408103441368 →     (∀ i, (x + (f i).val).factorization (p i) = 5) →     (∀ j : Fin 8, 2 ∈ sig (x + j.val) ∧ 5 ∈ sig (x + j.val)) →     ∃ j : ℕ, j < 8 ∧ sig (x+j) ≠ sig x

-- My earlier proof https://lefttosolve.com/r/151331 exceeded the time limit.
-- The covering argument and all numerical thresholds are the same.
-- The large-prime calculation now uses packed Bezout witnesses.

/-!
For a=p^5, b=q^5, a multiple of a and a multiple of b differing by
d in {1,...,7} give a difference of 420 after multiplication by 420/d.
Hence a solution au = 420 mod b with au and a(b-u) both exceeding
420 times the cutoff excludes both orders of that pair.

A rectangle checks many such identities simultaneously. Rows use
160-bit digits. The first row test checks both bounds for every
digit. The second packs all values au-420. The column test projects
the digits in a fixed column, divides by b, and checks multiplication
back with all quotient digits small enough to exclude any carry.
The suggested table only supplies coefficients. All identities and
inequalities used in the proof are checked by the kernel.
-/

namespace FifthGap.Words
open Finset

def digit (w i x : ℕ) : ℕ := x / (2^w)^i % 2^w

lemma zero_digit (w x : ℕ) : digit w 0 x = x%2^w := by
  simp [digit]

lemma next_digit (w i x : ℕ) : digit w (i+1) x = digit w i (x/2^w) := by
  simp only [digit, pow_succ', Nat.div_div_eq_div_mul]

lemma digit_lt (w i x : ℕ) : digit w i x < 2^w := Nat.mod_lt _ (by positivity)

lemma add_digit {w x y : ℕ} (h : ∀ j, digit w j x + digit w j y < 2^w) (i : ℕ) :
    digit w i (x+y) = digit w i x + digit w i y := by
  induction i generalizing x y with
  | zero =>
    simp only [zero_digit]
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by simpa only [zero_digit] using h 0)]
  | succ i ih =>
    have low : x%2^w + y%2^w < 2^w := by simpa only [zero_digit] using h 0
    have carry : (x+y)/2^w = x/2^w + y/2^w := by
      calc
        _ = (x%2^w + y%2^w + 2^w*(x/2^w + y/2^w))/2^w := by
          congr 1
          rw [mul_add, add_add_add_comm, Nat.mod_add_div, Nat.mod_add_div]
        _ = _ := by rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt low, zero_add]
    rw [next_digit,carry,next_digit,next_digit,ih]
    intro j
    simpa only [next_digit] using h (j+1)

lemma scale_digit {w x a : ℕ} (h : ∀ j, a * digit w j x < 2^w) (i : ℕ) :
    digit w i (a*x) = a * digit w i x := by
  induction i generalizing x with
  | zero =>
    simp only [zero_digit]
    have q : a*(x%2^w) < 2^w := by simpa only [zero_digit] using h 0
    rw [← Nat.mod_eq_of_lt q, Nat.mul_mod_mod]
  | succ i ih =>
    have low : a*(x%2^w) < 2^w := by simpa only [zero_digit] using h 0
    have carry : (a*x)/2^w = a*(x/2^w) := by
      calc
        _ = (a*(x%2^w) + 2^w*(a*(x/2^w)))/2^w := by
          rw [mul_left_comm (2^w),← mul_add,Nat.mod_add_div]
        _ = _ := by rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt low, zero_add]
    rw [next_digit,carry,next_digit,ih]
    intro j
    simpa only [next_digit] using h (j+1)

lemma digit_and (x y w i : ℕ) :
    digit w i (x &&& y) = digit w i x &&& digit w i y := by
  have cut : (x &&& y) >>> (w*i) = (x >>> (w*i)) &&& (y >>> (w*i)) := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_shiftRight,Nat.testBit_and]
  unfold digit
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow,cut,Nat.and_mod_two_pow]
  simp only [Nat.shiftRight_eq_div_pow]

def stripe (w n : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul w n)) 1) (Nat.sub (Nat.shiftLeft 1 w) 1)

lemma stripe_eq {w : ℕ} (hw : 0 < w) (n : ℕ) :
    stripe w n = ∑ i ∈ range n, (2^w)^i := by
  change ((1 <<< (w*n))-1)/((1 <<< w)-1) = _
  have b : 1 < (2:ℕ)^w := one_lt_pow₀ (by decide) hw.ne'
  simp only [Nat.shiftLeft_eq,one_mul,pow_mul]
  rw [← geom_sum_mul_of_one_le b.le,Nat.mul_div_cancel _ (by omega)]

def slab (w n v : ℕ) := Nat.mul v (stripe w n)

lemma slab_step {w : ℕ} (hw : 0 < w) (n v : ℕ) :
    slab w (n+1) v = v + 2^w * slab w n v := by
  change v * stripe w (n+1) = v + 2^w * (v * stripe w n)
  rw [stripe_eq hw,stripe_eq hw,sum_range_succ']
  simp only [pow_succ',pow_zero]
  rw [← Finset.mul_sum]
  ring

lemma slab_digit {w v : ℕ} (hw : 0 < w) (hv : v < 2^w) (n i : ℕ) :
    digit w i (slab w n v) = if i < n then v else 0 := by
  induction n generalizing i with
  | zero =>
    change digit w i (v * stripe w 0) = _
    simp [stripe_eq hw,digit]
  | succ n ih =>
    rw [slab_step hw]
    cases i with
    | zero =>
      rw [zero_digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv,if_pos (by omega)]
    | succ i =>
      rw [next_digit,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hv,
        zero_add,ih]
      simp only [Nat.succ_lt_succ_iff]

lemma limited {w n x m : ℕ} (hw : 0 < w) (hm : m < 2^w)
    (test : x &&& slab w n m = x) (i : ℕ) : digit w i x ≤ m := by
  rw [← test,digit_and,slab_digit hw hm]
  exact Nat.and_le_right.trans (by split <;> omega)

end FifthGap.Words

namespace FifthGap
def capN : ℕ := 15629706728408103441375

namespace Words
def unitBound : ℕ := 2^76
def span (a : ℕ) := Nat.add (Nat.div (Nat.mul 420 capN) a) 1

def flatten (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | z::zs => Nat.add z (Nat.shiftLeft (flatten w zs) w)

lemma flatten_at {w : ℕ} {xs : List ℕ} (fits : ∀ x ∈ xs, x < 2^w) {j : ℕ}
    (hj : j < xs.length) : digit w j (flatten w xs) = xs[j] := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    have hx := fits x List.mem_cons_self
    change digit w j (x + (flatten w xs <<< w)) = _
    rw [Nat.shiftLeft_eq]
    cases j with
    | zero => rw [zero_digit,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx,List.getElem_cons_zero]
    | succ j =>
      rw [next_digit,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hx,zero_add,
        List.getElem_cons_succ]
      exact ih (fun y hy => fits y (List.mem_cons_of_mem _ hy)) (by simpa using hj)

def rowValue (n a x : ℕ) :=
  Nat.add (Nat.mul a x) (slab 160 n (Nat.sub (Nat.mul a (span a)) 420))

def rowTest (n bs a x : ℕ) : Bool :=
  let m := slab 160 n (Nat.sub unitBound 1)
  let l := span a
  let z := Nat.add x (slab 160 n (Nat.mul 2 l))
  let y := Nat.sub bs z
  Nat.blt a unitBound && Nat.blt l unitBound && Nat.blt (Nat.mul 420 capN) (Nat.mul a l) &&
    Nat.beq (Nat.land x m) x && Nat.beq (Nat.land y m) y && Nat.beq (Nat.add z y) bs

def Witness (a b e : ℕ) : Prop :=
  ∃ u, 420*capN < a*u ∧ u < b ∧ 420*capN < a*(b-u) ∧ e+420 = a*u

lemma row_sound {n bs a x j : ℕ} (test : rowTest n bs a x = true) (hj : j < n) :
    Witness a (digit 160 j bs) (digit 160 j (rowValue n a x)) := by
  simp only [rowTest,Bool.and_eq_true_iff,Nat.blt_eq,Nat.beq_eq] at test
  let l := span a
  let z := x + slab 160 n (2*l)
  let y := bs-z
  have h : a < unitBound ∧ l < unitBound ∧ 420*capN < a*l ∧
      x &&& slab 160 n (unitBound-1) = x ∧ y &&& slab 160 n (unitBound-1) = y ∧
      z+y=bs := by
    exact ⟨test.1.1.1.1.1,test.1.1.1.1.2,test.1.1.1.2,test.1.1.2,test.1.2,test.2⟩
  obtain ⟨ha,hl,hc,xx,yy,ok⟩ := h
  have dx := limited (by decide) (by decide) xx
  have dy := limited (by decide) (by decide) yy
  have dl (i : ℕ) : digit 160 i (slab 160 n (2*l)) ≤ 2*l := by
    rw [slab_digit (by decide) (by unfold unitBound at hl; omega)]
    split <;> omega
  have dz (i : ℕ) : digit 160 i z = digit 160 i x + digit 160 i (slab 160 n (2*l)) := by
    exact add_digit (by intro k; have := dx k; have := dl k; unfold unitBound at *; omega) i
  have sum : digit 160 j bs = digit 160 j x + 2*l + digit 160 j y := by
    rw [← ok, add_digit (by intro i; rw [dz]; have := dx i; have := dy i; have := dl i
                            unfold unitBound at *; omega), dz,
      slab_digit (by decide) (by unfold unitBound at hl; omega), if_pos hj]
  have au : a*l ≤ unitBound * unitBound := Nat.mul_le_mul ha.le hl.le
  have bound (i : ℕ) : a*digit 160 i x ≤ unitBound * unitBound :=
    Nat.mul_le_mul ha.le ((dx i).trans (Nat.sub_le _ _))
  have sz : a*l-420 < 2^160 := by unfold unitBound at au; omega
  have prod : digit 160 j (rowValue n a x) = a * digit 160 j x + (a*l-420) := by
    change digit 160 j (a*x + slab 160 n (a*l-420)) = _
    have sc := scale_digit (w:=160) (x:=x) (a:=a)
      (by intro k; exact (bound k).trans_lt (by decide))
    rw [add_digit (by intro i; rw [sc,slab_digit (by decide) sz]
                      have := bound i
                      unfold unitBound at au this; split <;> omega),sc,
      slab_digit (by decide) sz, if_pos hj]
  refine ⟨digit 160 j x + l,hc.trans_le (Nat.mul_le_mul_left _ (by omega)),?_,?_,?_⟩
  · have : 0 < l := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at hc; omega)
    omega
  · exact hc.trans_le (Nat.mul_le_mul_left _ (by omega))
  · have : 420 ≤ a*l := by unfold capN at hc; omega
    rw [prod,mul_add];omega

end Words
end FifthGap

namespace FifthGap.Words

lemma digit_inside {w j : ℕ} (hw : 160*(j+1) ≤ w) (i x : ℕ) :
    digit w i (x >>> (160*j)) % 2^160 = digit 160 j (digit w i x) := by
  let a := x / (2^w)^i
  have step : (x >>> (160*j)) / (2^w)^i = a / 2^(160*j) := by
    unfold a
    rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,
      Nat.mul_comm (2^(160*j))]
  have cut (b : ℕ) : b%2^w%2^160 = b%2^160 :=
    Nat.mod_mod_of_dvd b (pow_dvd_pow 2 (by omega))
  have factor : (2:ℕ)^w = 2^(160*j)*2^(w-160*j) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have trim (b : ℕ) : b%2^(w-160*j)%2^160 = b%2^160 :=
    Nat.mod_mod_of_dvd b (pow_dvd_pow 2 (by omega))
  rw [digit,step,cut]
  change a/2^(160*j)%2^160 = (a%2^w)/((2^160)^j)%2^160
  rw [factor, ← pow_mul,Nat.mod_mul_right_div_self,trim]

def probe (w h b v : ℕ) : Bool :=
  let z := Nat.land v (slab w h (Nat.sub (2^160) 1))
  let q := Nat.div z b
  Nat.blt b unitBound && Nat.beq (Nat.land q (slab w h (Nat.sub unitBound 1))) q &&
    Nat.beq (Nat.mul b q) z

lemma probe_sound {w h b v i : ℕ} (hw : 160 ≤ w) (hi : i < h)
    (test : probe w h b v = true) : b ∣ digit w i v % 2^160 := by
  let z := v &&& slab w h (2^160-1)
  let q := z/b
  simp only [probe,Bool.and_eq_true_iff,Nat.blt_eq,Nat.beq_eq] at test
  have e : b<unitBound ∧ q &&& slab w h (unitBound-1) = q ∧ b*q=z :=
    ⟨test.1.1,test.1.2,test.2⟩
  obtain ⟨bsmall,chk,eq⟩ := e
  have big : (2:ℕ)^160 ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  have small := limited (by omega) (lt_of_lt_of_le (by decide) big) chk
  have bound (k : ℕ) : b * digit w k q < 2^w :=
    (Nat.mul_le_mul bsmall.le ((small k).trans (Nat.sub_le _ _))).trans_lt
      (lt_of_lt_of_le (by decide) big)
  have work := congrArg (digit w i) eq
  unfold z at work
  rw [scale_digit bound,digit_and,slab_digit (by omega) (by omega),if_pos hi,
    Nat.and_two_pow_sub_one_eq_mod] at work
  exact ⟨_,work.symm⟩

def columns (w h x : ℕ) : List ℕ → Bool
  | [] => true
  | b::bs => probe w h b x && columns w h (Nat.shiftRight x 160) bs

lemma columns_at {w h x : ℕ} {bs : List ℕ} (test : columns w h x bs = true)
    {j : ℕ} (hj : j < bs.length) :
    probe w h bs[j] (x >>> (160*j)) = true := by
  induction bs generalizing j x with
  | nil => simp at hj
  | cons b bs ih =>
    obtain ⟨now,rest⟩ := Bool.and_eq_true_iff.mp test
    cases j with
    | zero => simpa using now
    | succ j =>
      rw [List.getElem_cons_succ, Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add]
      exact ih rest (by simpa using hj)

lemma columns_sound {h x i : ℕ} {bs : List ℕ}
    (test : columns (160*bs.length) h x bs = true)
    (hi : i < h) {j : ℕ} (hj : j < bs.length) :
    bs[j] ∣ digit 160 j (digit (160*bs.length) i x) := by
  have hp := columns_at test hj
  have e := probe_sound (by omega) hi hp
  rw [digit_inside (by omega)] at e
  exact e

end FifthGap.Words

namespace FifthGap.Words

def board (left right hints : List ℕ) : Bool :=
  let n := right.length
  let w := Nat.mul 160 n
  let bs := flatten 160 right
  let rows := left.zip hints
  let vals := rows.map fun r => rowValue n r.1 r.2
  Nat.beq left.length hints.length && right.all (fun b => Nat.blt b (2^160)) &&
    rows.all (fun r => rowTest n bs r.1 r.2) &&
    vals.all (fun x => Nat.blt x (Nat.shiftLeft 1 w)) &&
    columns w vals.length (flatten w vals) right

lemma board_sound {left right hints : List ℕ}
    (chk : board left right hints = true)
    {a b : ℕ} (pa : a ∈ left) (pb : b ∈ right) :
    ∃ e, Witness a b e ∧ b ∣ e := by
  let n := right.length
  let w := 160*n
  let bs := flatten 160 right
  let rows := left.zip hints
  let vals := rows.map fun r => rowValue n r.1 r.2
  simp only [board,Bool.and_eq_true_iff,Nat.beq_eq,List.all_eq_true,Nat.blt_eq] at chk
  have len : left.length = hints.length := chk.1.1.1.1
  have fit : ∀ b ∈ right, b < 2^160 := chk.1.1.1.2
  have ok : ∀ r ∈ rows, rowTest n bs r.1 r.2 = true := chk.1.1.2
  have size : ∀ x ∈ vals, x < 2^w := by
    have h : ∀ x ∈ vals, x < 1 <<< w := chk.1.2
    simpa only [Nat.shiftLeft_eq, one_mul] using h
  have endok : columns w vals.length (flatten w vals) right = true := chk.2
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp pa
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp pb
  have ir : i < rows.length := by simpa [rows,List.length_zip,len] using (show i<hints.length by omega)
  have iv : i < vals.length := by simpa [vals] using ir
  have r : (rows[i]).1=left[i] := by simp [rows]
  have g := row_sound (ok _ (List.getElem_mem ir)) hj
  have div := columns_sound endok iv hj
  rw [flatten_at size iv] at div
  have rv : vals[i] = rowValue n rows[i].1 rows[i].2 := by simp only [vals,List.getElem_map]
  rw [rv] at div
  change Witness _ (digit 160 j (flatten 160 right)) _ at g
  rw [flatten_at fit hj] at g
  rw [r] at g div
  exact ⟨_,g,div⟩

def Separate (a b : ℕ) : Prop :=
  ∀ x y, x ≤ capN → a ∣ x → b ∣ y → x ≤ y+7 → y ≤ x+7 → x ≠ y → False

lemma factor_gap {d : ℕ} (hd : 0 < d) (sm : d ≤ 7) :
    ∃ m, m ≤ 420 ∧ m*d = 420 := by
  refine ⟨420/d,Nat.div_le_self _ _,?_⟩
  interval_cases d <;> decide

lemma disjoint (a b e : ℕ) (co : Nat.Coprime a b) (w : Witness a b e)
    (mul : b ∣ e) : Separate a b := by
  obtain ⟨u,hu,ub,hv,eq⟩ := w
  have pos : 0 < u := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at hu;omega)
  have eu : a*u ≡ 420 [MOD b] := by
    rw [← eq]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr mul).add_right 420
  rintro _ y hx ⟨k,rfl⟩ hy f g no
  have small (m : ℕ) (hm : m ≤ 420) : k*m < u ∧ k*m < b-u := by
    have lt : a*(k*m) ≤ 420*capN := by
      rw [← mul_assoc,mul_comm 420]
      exact Nat.mul_le_mul hx hm
    exact ⟨Nat.lt_of_mul_lt_mul_left (lt.trans_lt hu),Nat.lt_of_mul_lt_mul_left (lt.trans_lt hv)⟩
  rcases no.lt_or_gt with l|l
  · obtain ⟨m,hm,eqm⟩ := factor_gap (Nat.sub_pos_of_lt l) (by omega : y-a*k ≤ 7)
    have he : a*(k*m+u) ≡ a*0 [MOD b] := by
      rw [mul_add,mul_zero]
      apply (eu.add_left _).trans
      rw [← eqm,← mul_assoc,mul_comm (a*k),← mul_add, Nat.add_sub_of_le l.le]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hy _)
    have hd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime co.symm he)
    have := (small m hm).2
    exact not_lt_of_ge (Nat.le_of_dvd (by omega) hd) (by omega)
  · obtain ⟨m,hm,eqm⟩ := factor_gap (Nat.sub_pos_of_lt l) (by omega : a*k-y ≤ 7)
    have he : a*(k*m) ≡ a*u [MOD b] := by
      apply Nat.ModEq.trans _ eu.symm
      have h : m*y ≡ 0 [MOD b] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hy _)
      have t := h.add_right (m*(a*k-y))
      rw [← mul_add, Nat.add_sub_of_le l.le,zero_add,eqm,mul_comm m,mul_assoc] at t
      exact t
    have eqv : k*m % b = u%b := Nat.ModEq.cancel_left_of_coprime co.symm he
    have := (small m hm).1
    rw [Nat.mod_eq_of_lt (by omega : k*m < b),Nat.mod_eq_of_lt ub] at eqv
    omega

def powers (ps : List ℕ) := ps.map fun p => p^5

def Across (ps qs : List ℕ) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ qs, p.Prime → q.Prime → p < q → Separate (p^5) (q^5)

lemma across_checked {ps qs hints : List ℕ}
    (ok : board (powers ps) (powers qs) hints = true) : Across ps qs := by
  intro p hp q hq a b ab
  obtain ⟨e,w,d⟩ := board_sound ok (List.mem_map.mpr ⟨p,hp,rfl⟩) (List.mem_map.mpr ⟨q,hq,rfl⟩)
  exact disjoint _ _ e (((Nat.coprime_primes a b).mpr ab.ne).pow _ _) w d

end FifthGap.Words

/-!
# Exponent five in the eight-run obstruction for OEIS A280074

The prime signature comparison is with A034173. Credits go to Sudharsan
Rajendiran for the Lean statement, @wzwzwz9394 for the mixed run,
@ddanila for the exponent reduction and @William7743 for the sorted
prime and size lemmas. This proof extends the sixth-power gap method of
@Cameron-Lyons in https://lefttosolve.com/r/151162 to fifth powers.

Two changes are essential. Some large fifth powers have close multiples.
We enumerate them and test the compulsory sixth base in increasing order.
For the seven smaller bases we reconstruct three or four simultaneous
congruences, then require enough further bases on both sides.
-/

namespace FifthGap
open OMA.S_oeis_a280074
open OMA.R_oeis_a280074_R2 OMA.R_oeis_a280074_R2_H3_R1


def tiny : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

def divs : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

def medium : List ℕ :=
  [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def table : List ℕ :=
  [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587] ++
  [593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117] ++
  [1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709] ++
  [1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341] ++
  [2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963] ++
  [2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623] ++
  [3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273] ++
  [4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987] ++
  [4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669] ++
  [5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353] ++
  [6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057] ++
  [7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793] ++
  [7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563] ++
  [8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257] ++
  [9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949] ++
  [9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723] ++
  [10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497] ++
  [11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269] ++
  [12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983] ++
  [13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757] ++
  [13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561] ++
  [14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299] ++
  [15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061] ++
  [16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883] ++
  [16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401, 17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627] ++
  [17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839, 17851, 17863, 17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397] ++
  [18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797, 18803, 18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037, 19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289] ++
  [19301, 19309, 19319, 19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609, 19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801, 19813, 19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047] ++
  [20051, 20063, 20071, 20089, 20101, 20107, 20113, 20117, 20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183, 20201, 20219, 20231, 20233, 20249, 20261, 20269, 20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393, 20399, 20407, 20411, 20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681, 20693, 20707, 20717, 20719, 20731, 20743, 20747, 20749, 20753, 20759, 20771, 20773, 20789, 20807, 20809]

def sieve (p : ℕ) : Bool :=
  divs.all fun d => Nat.beq p d || !(Nat.beq (p%d) 0)

-- A hint is accepted only after an inverse equation has been checked.
def guess (p q : ℕ) : ℕ :=
  let B := q^5
  let lift := fun t : ℕ => (t * (2 + B - (t*p)%B)) % B
  let x := (p%q)^(q-2)%q
  lift (lift (lift x))

def deltas : List ℕ := [1,2,3,4,5,6,7]

def away (z p : ℕ) : Bool := Nat.blt 14 ((z+7)%(p^5))

def reject (rs : List ℕ) (A B r : ℕ) : Bool :=
  Nat.blt capN (A*r) ||
    (List.range (capN/(A*B)+1)).all fun i =>
      let x := A*(r+B*i)
      Nat.blt capN x || rs.all (away x)

def longer (p A B u : ℕ) : Bool :=
  Nat.blt p 401 &&
    let rs := medium.filter (fun r => Nat.blt r p)
    deltas.all fun d =>
      let k := u*d%B
      reject rs A B k && reject rs A B (B-k)

def clear (B L u : ℕ) : Bool := Nat.blt L u && Nat.blt u (B-L)

def short (A B u : ℕ) : Bool :=
  let L := capN/A
  clear B L (u*1%B) && clear B L (u*2%B) && clear B L (u*3%B) &&
    clear B L (u*4%B) && clear B L (u*5%B) && clear B L (u*6%B) &&
    clear B L (u*7%B)

def pairAt (p B u : ℕ) : Bool :=
  let A := p^5
  Nat.beq (A*u%B) 1 && (short A B u || longer p A B u)

-- Use one candidate inverse of a product for the whole row. A single
-- failed test, including any failed inverse equation, rejects the row.
def combine (q p : ℕ) (t : ℕ × (ℕ → Bool)) : ℕ × (ℕ → Bool) :=
  if Nat.blt p q then
    let A := p^5
    let B := q^5
    (A*t.1%B, fun x => pairAt p B (x*t.1%B) && t.2 (x*A%B))
  else t

def fold (q : ℕ) (xs : List ℕ) : ℕ × (ℕ → Bool) :=
  xs.foldr (combine q) (1,fun _ => true)

def firstGroup : List ℕ :=
  [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389] ++
  [397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709] ++
  [719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051] ++
  [1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433] ++
  [1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787] ++
  [1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179] ++
  [2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591] ++
  [2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713]

def fullRow (q : ℕ) : Bool :=
  let t := fold q firstGroup
  t.2 (guess t.1 q)

def band (l h : ℕ) : Bool :=
  firstGroup.all fun q => Nat.blt q l || !(Nat.blt q h) || fullRow q

end FifthGap

namespace FifthGap
open OMA.S_oeis_a280074
open OMA.R_oeis_a280074_R2 OMA.R_oeis_a280074_R2_H3_R1

lemma gap_mem {d : ℕ} (a : 0 < d) (b : d ≤ 7) : d ∈ deltas := by
  interval_cases d <;> decide

lemma pow_large {p : ℕ} (hp : p.Prime) : 7 < p^5 :=
  (by decide : 7 < 2^5).trans_le (Nat.pow_le_pow_left hp.two_le 5)

lemma distinct {x y m : ℕ} (hm : 7 < m) (h1 : x ≤ y+7) (h2 : y ≤ x+7)
    (ne : x ≠ y) (hy : m ∣ y) : ¬ m ∣ x := by
  intro hx
  rcases lt_or_gt_of_ne ne with h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hy hx)
    omega
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hx hy)
    omega

lemma close {x y p : ℕ} (div : p^5 ∣ y) (a : x ≤ y+7) (b : y ≤ x+7) :
    away x p = false := by
  have le : (x+7)%(p^5) ≤ 14 := by
    rw [← Nat.add_sub_of_le b, Nat.add_mod, Nat.mod_eq_zero_of_dvd div, zero_add,
      Nat.mod_mod]
    exact (Nat.mod_le _ _).trans (by omega)
  apply Bool.eq_false_iff.mpr
  intro h
  exact not_lt_of_ge le (Nat.blt_eq.mp h)

lemma reject_sound {rs : List ℕ} {A B k p : ℕ} (ha : 0 < A) (hb : 0 < B)
    (h : reject rs A B (k%B) = true) (hi : A*k ≤ capN)
    (hp : p ∈ rs) (hit : away (A*k) p = false) : False := by
  have lo := (Nat.mul_le_mul_left A (Nat.mod_le k B)).trans hi
  obtain early|check := Bool.or_eq_true_iff.mp h
  · exact not_lt_of_ge lo (Nat.blt_eq.mp early)
  have mem : k/B ∈ List.range (capN/(A*B)+1) := by
    apply List.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos ha hb)).mpr
    rw [Nat.mul_comm (k/B), Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_div_le k B)).trans hi
  have get := Bool.or_eq_true_iff.mp (List.all_eq_true.mp check _ mem)
  rw [Nat.mod_add_div] at get
  have yes := get.resolve_left (fun v => not_lt_of_ge hi (Nat.blt_eq.mp v))
  exact Bool.false_ne_true (hit.symm.trans (List.all_eq_true.mp yes p hp))

lemma lift_choice {A B k y u : ℕ} (hb : 7 < B) (inv : A*u%B = 1)
    (hy : B ∣ y) (h1 : A*k ≤ y+7) (h2 : y ≤ A*k+7) (ne : A*k ≠ y) :
    ∃ d ∈ deltas, k%B = u*d%B ∨ k%B = B-u*d%B := by
  have inv' : A*u ≡ 1 [MOD B] := by
    change A*u%B = 1%B
    rw [inv,Nat.mod_eq_of_lt (show 1<B by omega)]
  have eq : u*(A*k) ≡ k [MOD B] := by
    rw [← Nat.mul_assoc, Nat.mul_comm u A]
    simpa only [one_mul] using inv'.mul_right k
  have z : u*y ≡ 0 [MOD B] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hy _)
  rcases lt_or_gt_of_ne ne with h|h
  · let d := y-A*k
    refine ⟨d,gap_mem (by unfold d; omega) (by unfold d; omega),Or.inr ?_⟩
    have zero : k+u*d ≡ 0 [MOD B] := by
      apply (eq.symm.add_right (u*d)).trans
      rw [← Nat.mul_add, Nat.add_sub_of_le h.le]
      exact z
    have e : (k%B+(u*d)%B)%B = 0 := by
      rw [← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp zero)
    have nz : k%B ≠ 0 := fun t => distinct hb h1 h2 ne hy
      (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero t) _)
    have pk := Nat.mod_lt k (show 0<B by omega)
    have pu := Nat.mod_lt (u*d) (show 0<B by omega)
    by_cases lt : k%B+(u*d)%B < B
    · rw [Nat.mod_eq_of_lt lt] at e
      omega
    rw [Nat.mod_eq_sub_mod (le_of_not_gt lt),
      Nat.mod_eq_of_lt (show k%B+(u*d)%B-B < B by omega)] at e
    omega
  · let d := A*k-y
    refine ⟨d,gap_mem (by unfold d; omega) (by unfold d; omega),Or.inl ?_⟩
    have e := z.symm.add_right (u*d)
    rw [Nat.zero_add, ← Nat.mul_add, Nat.add_sub_of_le h.le] at e
    exact (e.trans eq).symm

lemma clear_at {A B u : ℕ} (h : short A B u = true) {d : ℕ} (hd : d ∈ deltas) :
    capN/A < u*d%B ∧ u*d%B < B-capN/A := by
  simp only [short,clear,Bool.and_eq_true_iff,Nat.blt_eq] at h
  simp only [deltas,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> tauto

set_option maxHeartbeats 0 in
lemma mid {p : ℕ} (hp : p.Prime) (lo : 13 ≤ p) (hi : p < 401) : p ∈ medium := by
  have tab : ∀ i : Fin 401, 13 ≤ i.val → i.val.Prime → i.val ∈ medium := by decide +kernel
  exact tab ⟨p,hi⟩ lo hp

lemma pair_sound {p q r u z y : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (rr : 13 ≤ r) (rp : r<p) (ht : pairAt p (q^5) u = true)
    (hi : z ≤ capN) (hx : p^5 ∣ z) (hy : q^5 ∣ y)
    (h1 : z ≤ y+7) (h2 : y ≤ z+7) (ne : z ≠ y) (hit : away z r = false) : False := by
  obtain ⟨k,rfl⟩ := hx
  obtain ⟨inv,t⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨d,hd,choice⟩ := lift_choice (pow_large hq) (Nat.beq_eq.mp inv) hy h1 h2 ne
  obtain fast|slow := Bool.or_eq_true_iff.mp t
  · have low : k%(q^5) ≤ capN/(p^5) :=
      (Nat.mod_le _ _).trans ((Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr
        (by rwa [Nat.mul_comm]))
    have bound := clear_at fast hd
    omega
  · obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp slow
    have mem : r ∈ medium.filter (fun v => Nat.blt v p) :=
      List.mem_filter.mpr ⟨mid hr rr (rp.trans (Nat.blt_eq.mp size)),Nat.blt_eq.mpr rp⟩
    have get := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all d hd)
    apply reject_sound (pow_pos hp.pos 5) (pow_pos hq.pos 5) _ hi mem hit
    rcases choice with h|h
    · rw [h]; exact get.1
    · rw [h]; exact get.2

lemma fold_get {q p : ℕ} {xs : List ℕ} (h : p ∈ xs) (lt : p<q)
    {x : ℕ} (ok : (fold q xs).2 x = true) : ∃ u, pairAt p (q^5) u = true := by
  induction xs generalizing x with
  | nil => simp at h
  | cons a xs ih =>
    change (combine q a (fold q xs)).2 x = true at ok
    by_cases lo : a<q
    · rw [combine, if_pos (Nat.blt_eq.mpr lo)] at ok
      obtain ⟨w,t⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨_,w⟩
      · exact ih h t
    · rw [combine, if_neg (fun g => lo (Nat.blt_eq.mp g))] at ok
      rcases List.mem_cons.mp h with rfl|h
      · exact (lo lt).elim
      · exact ih h ok

def Holds (lo hi : ℕ) : Prop :=
  ∀ q ∈ firstGroup, lo ≤ q → q < hi → fullRow q = true

lemma of_band {lo hi : ℕ} (h : band lo hi = true) : Holds lo hi := by
  intro q hq a b
  have z := List.all_eq_true.mp h q hq
  simp only [Bool.or_eq_true_iff, Bool.not_eq_true',Nat.blt_eq,
    Nat.blt_eq.mpr b, Bool.true_eq_false, or_false] at z
  exact z.resolve_left (not_lt_of_ge a)

lemma glue {l m h : ℕ} (a : Holds l m) (b : Holds m h) : Holds l h := by
  intro q hq low high
  rcases lt_or_ge q m with h|h
  · exact a q hq low h
  · exact b q hq h high

end FifthGap

namespace FifthGap
open OMA.S_oeis_a280074
open OMA.R_oeis_a280074_R2 OMA.R_oeis_a280074_R2_H3_R1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma prime_table : (List.range' 107 (20810-107)).filter sieve = table := by decide +kernel

lemma mem_table {p : ℕ} (hp : p.Prime) (lo : 107 ≤ p) (hi : p < 20810) :
    p ∈ table := by
  rw [← prime_table]
  apply List.mem_filter.mpr
  refine ⟨List.mem_range'_1.mpr ⟨lo,by omega⟩,List.all_eq_true.mpr ?_⟩
  intro d hd
  have h : ∀ r ∈ divs, 2 ≤ r := by decide +kernel
  have dl := h d hd
  by_cases hdv : d ∣ p
  · rcases (Nat.dvd_prime hp).mp hdv with h1|h2
    · omega
    · exact Bool.or_eq_true_iff.mpr (Or.inl (Nat.beq_eq.mpr h2.symm))
  · have ne := mt Nat.dvd_of_mod_eq_zero hdv
    have hz : Nat.beq (p%d) 0 = false := Bool.eq_false_iff.mpr (fun g => ne (Nat.beq_eq.mp g))
    simp [hz]

lemma mem_tiny {p : ℕ} (hp : p.Prime) (hi : p < 107) : p ∈ tiny := by
  have h : ∀ i : Fin 107, i.val.Prime → i.val ∈ tiny := by decide +kernel
  exact h ⟨p,hi⟩ hp

end FifthGap

namespace FifthGap.Words

-- The proposed coefficients have no logical role until validated by board.
def suggestRow (p : ℕ) (ys : List ℕ) : ℕ :=
  let a := p^5
  let t := ys.foldr (fun b (s : ℕ × (ℕ → ℕ)) =>
    (b*s.1%a, fun u =>
      let c := (420 + b*(a-420*(u*s.1%a)%a))/a
      (c-span a) + (s.2 (b*u%a) <<< 160))) (1, fun _ => 0)
  t.2 (guess t.1 p)

def suggest (ps qs : List ℕ) := ps.map fun p => suggestRow p (powers qs)
end FifthGap.Words

namespace FifthGap
open Words

def Within (xs : List ℕ) : Prop :=
  ∀ p ∈ xs, ∀ q ∈ xs, ∀ r z y : ℕ, p.Prime → q.Prime → r.Prime → p < q →
    13 ≤ r → r < p → z ≤ capN → p^5 ∣ z → q^5 ∣ y →
    z ≤ y+7 → y ≤ z+7 → z ≠ y → away z r = false → False

lemma from_fold {xs : List ℕ}
    (valid : ∀ q ∈ xs, (fold q xs).2 (guess (fold q xs).1 q) = true) : Within xs := by
  intro p hp q hq r z y a b c pq rr rp hz hx hy f g ne hit
  obtain ⟨_,ok⟩ := fold_get hp pq (valid q hq)
  exact pair_sound a b c rr rp ok hz hx hy f g ne hit

lemma from_test {xs : List ℕ}
    (ok : (xs.all fun q => (fold q xs).2 (guess (fold q xs).1 q)) = true) : Within xs :=
  from_fold (List.all_eq_true.mp ok)

lemma start_ok (all : Holds 107 2714) (bounds : firstGroup.all
    (fun p => Nat.ble 107 p && Nat.blt p 2714) = true) : Within firstGroup := by
  apply from_fold
  intro q hq
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp bounds _ hq)
  exact all q hq (Nat.ble_eq.mp ok.1) (Nat.blt_eq.mp ok.2)

lemma combine_checked {xs ys : List ℕ} (x : Within xs) (y : Within ys) (z : Across xs ys)
    (k : ℕ) (lo : xs.all (fun p => Nat.blt p k) = true)
    (hi : ys.all (fun p => Nat.ble k p) = true) : Within (xs++ys) := by
  intro p hp q hq r a b primeP primeQ primeR pq rr rp ha da db f g ne hit
  rcases List.mem_append.mp hp with hp|hp <;> rcases List.mem_append.mp hq with hq|hq
  · exact x p hp q hq r a b primeP primeQ primeR pq rr rp ha da db f g ne hit
  · exact z p hp q hq primeP primeQ pq a b ha da db f g ne
  · have ql := Nat.blt_eq.mp (List.all_eq_true.mp lo q hq)
    have ph := Nat.ble_eq.mp (List.all_eq_true.mp hi p hp)
    omega
  · exact y p hp q hq r a b primeP primeQ primeR pq rr rp ha da db f g ne hit

lemma link_left {xs ys zs : List ℕ} (h : Across xs zs) (j : Across ys zs) : Across (xs++ys) zs := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h p) (j p)

lemma link_right {xs ys zs : List ℕ} (h : Across xs ys) (j : Across xs zs) : Across xs (ys++zs) := by
  intro p hp q hq
  exact (List.mem_append.mp hq).elim (h p hp q) (j p hp q)

lemma map_table {xs : List ℕ} (h : Within xs) (eq : xs = table) : Within table :=
  eq ▸ h

end FifthGap

namespace FifthGap
open OMA.S_oeis_a280074
lemma large_case (all : Within table) {p q r z y : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (lo : 107 ≤ p)
    (pq : p < q) (hi : q < 20810) (rr : 13 ≤ r) (rp : r < p)
    (hz : z ≤ capN) (hx : p^5 ∣ z) (hy : q^5 ∣ y)
    (h1 : z ≤ y+7) (h2 : y ≤ z+7) (ne : z ≠ y) (hit : away z r = false) : False := by
  exact all p (mem_table hp lo (pq.trans hi)) q (mem_table hq (lo.trans pq.le) hi)
    r z y hp hq hr pq rr rp hz hx hy h1 h2 ne hit

end FifthGap

namespace FifthGap

def offsets (m : ℕ) : List ℕ :=
  deltas ++ deltas.map (fun d => m-d)

def finalCheck (a n c z : ℕ) : Bool :=
  let eligible := tiny.filter (fun p => Nat.blt p a)
  Nat.blt (eligible.filter (fun p => !(away z p))).length n ||
    (tiny.all (fun p => !(Nat.blt c p) || away z p) && table.all (away z))

def track (a n c D y : ℕ) : Bool :=
  Nat.blt capN y || (List.range (capN/D+1)).all fun i =>
    let x := y+D*i
    Nat.blt capN x || finalCheck a n c x

def fourth (a c D y : ℕ) : Bool :=
  tiny.all fun r =>
    Nat.blt r 7 || !(Nat.blt r a) ||
      let S := r^5
      let V := D * guess D r
      let U := D*S + 1 - V
      (Nat.beq (U%D) 1 && Nat.beq (U%S) 0 && Nat.beq (V%D) 0 &&
        Nat.beq (V%S) 1 &&
        (offsets S).all (fun w => track r 3 c (D*S) ((U*y+V*w)%(D*S))))

def checkBase (a c D y : ℕ) : Bool :=
  if Nat.blt capN (D*10) then track a 4 c D y else fourth a c D y

def trio (a b c : ℕ) : Bool :=
  let A := a^5
  let B := b^5
  let C := c^5
  let D := A*B*C
  let U := A*C*guess (A*C) b
  let V := A*B*guess (A*B) c
  decide (U%A=0 ∧ U%B=1 ∧ U%C=0 ∧ V%A=0 ∧ V%B=0 ∧ V%C=1) &&
    (offsets B).all fun r => (offsets C).all fun s =>
      checkBase a c D ((U*r+V*s)%D)

def region (lo hi : ℕ) : Bool :=
  tiny.all fun a => Nat.blt a 11 ||
    tiny.all fun b => !(Nat.blt a b) ||
      tiny.all fun c =>
        let t := (128*a+b)*128+c
        !(Nat.blt b c) || Nat.blt t lo || !(Nat.blt t hi) || trio a b c

end FifthGap

namespace FifthGap
open OMA.S_oeis_a280074
open OMA.R_oeis_a280074_R2 OMA.R_oeis_a280074_R2_H3_R1

lemma near_offsets {x y m : ℕ} (hm : 7 < m) (hy : m ∣ y)
    (h1 : x ≤ y+7) (h2 : y ≤ x+7) (ne : x≠y) : x%m ∈ offsets m := by
  have hn : x%m ≠ 0 := fun r => distinct hm h1 h2 ne hy (Nat.dvd_of_mod_eq_zero r)
  have hu := Nat.mod_lt x (by omega : 0 < m)
  have hl := near h1 h2 hy
  apply List.mem_append.mpr
  by_cases h : x%m ≤ 7
  · exact Or.inl (gap_mem (by omega) h)
  · exact Or.inr (List.mem_map.mpr ⟨m-x%m,gap_mem (by omega) (by omega),by omega⟩)

lemma reconstruct {A B C U V z : ℕ}
    (hab : A.Coprime B) (hac : A.Coprime C) (hbc : B.Coprime C) (ha : A ∣ z)
    (h : U%A=0 ∧ U%B=1 ∧ U%C=0 ∧ V%A=0 ∧ V%B=0 ∧ V%C=1) :
    z%(A*B*C) = (U*(z%B)+V*(z%C))%(A*B*C) := by
  obtain ⟨ua,ub,uc,va,vb,vc⟩ := h
  apply (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.mul_left hac hbc)).mp
  refine ⟨(Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨?_,?_⟩,?_⟩
  · change z%A = (U*(z%B)+V*(z%C))%A
    rw [Nat.add_mod, Nat.mul_mod U, Nat.mul_mod V, ua, va, Nat.mod_eq_zero_of_dvd ha]
    simp
  · change z%B = (U*(z%B)+V*(z%C))%B
    rw [Nat.add_mod, Nat.mul_mod U, Nat.mul_mod V, ub, vb]
    simp
  · change z%C = (U*(z%B)+V*(z%C))%C
    rw [Nat.add_mod, Nat.mul_mod U, Nat.mul_mod V, uc, vc]
    simp

lemma add_condition {D S U V z : ℕ} (co : D.Coprime S)
    (d1 : U%D=1) (d2 : U%S=0) (d3 : V%D=0) (d4 : V%S=1) :
    z%(D*S) = (U*(z%D)+V*(z%S))%(D*S) := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
  constructor
  · change z%D = (U*(z%D)+V*(z%S))%D
    rw [Nat.add_mod, Nat.mul_mod U, Nat.mul_mod V, d1,d3]
    simp
  · change z%S = (U*(z%D)+V*(z%S))%S
    rw [Nat.add_mod, Nat.mul_mod U, Nat.mul_mod V, d2,d4]
    simp

lemma track_ok {a n c D y z : ℕ} (t : track a n c D y = true)
    (hz : z ≤ capN) (eq : z%D = y) : finalCheck a n c z = true := by
  subst y
  obtain bad|test := Bool.or_eq_true_iff.mp t
  · exact (not_lt_of_ge ((Nat.mod_le z D).trans hz) (Nat.blt_eq.mp bad)).elim
  have mem : z/D ∈ List.range (capN/D+1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hz))
  have check := Bool.or_eq_true_iff.mp (List.all_eq_true.mp test _ mem)
  rw [Nat.mod_add_div] at check
  exact check.resolve_left (fun h => not_lt_of_ge hz (Nat.blt_eq.mp h))

lemma fourth_ok {a c r D z : ℕ} (h : fourth a c D (z%D) = true)
    (hz : z ≤ capN) (mem : r ∈ tiny) (lo : 7 ≤ r) (lt : r<a)
    (co : D.Coprime (r^5)) (xr : z%(r^5) ∈ offsets (r^5)) :
    finalCheck r 3 c z = true := by
  have get := List.all_eq_true.mp h _ mem
  have t := (Bool.or_eq_true_iff.mp get).resolve_left (by
    rw [Bool.or_eq_true_iff,Nat.blt_eq,Nat.blt_eq.mpr lt]
    simp [not_lt_of_ge lo])
  simp only [Bool.and_eq_true_iff] at t
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,all⟩ := t
  exact track_ok (List.all_eq_true.mp all _ xr) hz
    (add_condition co (Nat.beq_eq.mp h1) (Nat.beq_eq.mp h2)
      (Nat.beq_eq.mp h3) (Nat.beq_eq.mp h4))

lemma split_case {a b c r z : ℕ} (test : trio a b c = true)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hr : r.Prime)
    (lo : 7 ≤ r) (mem : r ∈ tiny) (ra : r<a) (ab : a<b) (bc : b<c)
    (hz : z ≤ capN) (da : a^5 ∣ z)
    (xb : z%(b^5) ∈ offsets (b^5)) (xc : z%(c^5) ∈ offsets (c^5))
    (xr : z%(r^5) ∈ offsets (r^5)) :
    finalCheck a 4 c z = true ∨ finalCheck r 3 c z = true := by
  let D := a^5*b^5*c^5
  have main : checkBase a c D (z%D) = true := by
    obtain ⟨v,t⟩ := Bool.and_eq_true_iff.mp test
    have eq := reconstruct (((Nat.coprime_primes ha hb).mpr ab.ne).pow 5 5)
      (((Nat.coprime_primes ha hc).mpr (ab.trans bc).ne).pow 5 5)
      (((Nat.coprime_primes hb hc).mpr bc.ne).pow 5 5) da (of_decide_eq_true v)
    change checkBase a c (a^5*b^5*c^5) (z%(a^5*b^5*c^5)) = true
    rw [eq]
    exact List.all_eq_true.mp (List.all_eq_true.mp t _ xb) _ xc
  unfold checkBase at main
  split at main
  · exact Or.inl (track_ok main hz rfl)
  · apply Or.inr
    refine fourth_ok main hz mem lo ra ?_ xr
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (((Nat.coprime_primes ha hr).mpr (Ne.symm ra.ne)).pow 5 5)
      (((Nat.coprime_primes hb hr).mpr (Ne.symm (ra.trans ab).ne)).pow 5 5))
      (((Nat.coprime_primes hc hr).mpr (Ne.symm (ra.trans (ab.trans bc)).ne)).pow 5 5)

lemma final_impossible {v : Fin 8 → ℕ} (inc : StrictMono v) (hp : ∀ i, (v i).Prime)
    (top : v 7 < 20810) (size : v 6 < 107) {z : ℕ}
    (hits : ∀ i, away z (v i) = false) (n : Fin 8) (hn : n ≤ 6)
    (check : finalCheck (v n) n.val (v 6) z = true) : False := by
  obtain few|outside := Bool.or_eq_true_iff.mp check
  · let L := (tiny.filter (fun p => Nat.blt p (v n))).filter (fun p => !(away z p))
    let f := fun i : Fin n.val => v ⟨i.val, Nat.lt_trans i.isLt n.isLt⟩
    have inj : Function.Injective f := by
      intro i j he
      exact Fin.ext (congrArg (fun t : Fin 8 => t.val) (inc.injective he))
    have sub : Finset.univ.image f ⊆ L.toFinset := by
      intro p h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      let j : Fin 8 := ⟨i.val,Nat.lt_trans i.isLt n.isLt⟩
      have less : v j < v n := inc (show j < n from i.isLt)
      have vs : v j < 107 := (less.trans_le (inc.monotone hn)).trans size
      change v j ∈ L.toFinset
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨mem_tiny (hp j) vs, Nat.blt_eq.mpr less⟩,
          by simp [hits j]⟩)
    have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le L)
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at bound
    exact not_lt_of_ge bound (Nat.blt_eq.mp few)
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp outside
    have yes : away z (v 7) = true := by
      rcases lt_or_ge (v 7) 107 with h|h
      · have g := List.all_eq_true.mp a _ (mem_tiny (hp 7) h)
        have s := Nat.blt_eq.mpr (inc (show (6 : Fin 8) < 7 by decide))
        simpa only [s, Bool.not_true, Bool.false_or] using g
      · exact List.all_eq_true.mp b _ (mem_table (hp 7) h top)
    exact Bool.false_ne_true ((hits 7).symm.trans yes)

def Short (lo hi : ℕ) : Prop :=
  ∀ a b c, a ∈ tiny → b ∈ tiny → c ∈ tiny → 11 ≤ a → a < b → b < c →
    lo ≤ (128*a+b)*128+c → (128*a+b)*128+c < hi → trio a b c = true

lemma small_ok {lo hi : ℕ} (ok : region lo hi = true) : Short lo hi := by
  intro a b c ha hb hc la ab bc lk kh
  have t1 := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok _ ha)).resolve_left
    (fun h => not_lt_of_ge la (Nat.blt_eq.mp h))
  have t2 := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp t1 _ hb)).resolve_left (by
    rw [Nat.blt_eq.mpr ab]; decide)
  have t3 := List.all_eq_true.mp t2 _ hc
  dsimp only at t3
  simpa only [Nat.blt_eq.mpr bc,Nat.blt_eq.mpr kh,Bool.not_true,Bool.false_or,
    Bool.or_false,Bool.or_eq_true_iff,Nat.blt_eq,not_lt_of_ge lk,false_or] using t3

lemma glue_short {l m h : ℕ} (a : Short l m) (b : Short m h) : Short l h := by
  intro x y z hx hy hz xl xy yz low high
  rcases lt_or_ge ((128*x+y)*128+z) m with r|r
  · exact a x y z hx hy hz xl xy yz low r
  · exact b x y z hx hy hz xl xy yz r high

end FifthGap

namespace FifthGap
open OMA.S_oeis_a280074
open OMA.R_oeis_a280074_R2 OMA.R_oeis_a280074_R2_H3_R1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1800000 in
theorem exclude_five (big : Within table) (small : Short 0 1753088)
    {k : ℕ} (hi : k+7 ≤ capN)
    (data : ∀ i : Fin 8, ∃ p : ℕ, p.Prime ∧ p^5 ∣ k+i.val ∧ 4*p^5 ≤ capN) : False := by
  choose p hp hd hc using data
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    have h := hd i
    rw [eq] at h
    apply distinct (pow_large (hp j)) (x:=k+i.val) (y:=k+j.val)
      (by omega) (by omega) _ (hd j) h
    intro hne
    exact ne (Fin.ext (by omega))
  obtain ⟨u,inc⟩ := sorted p inj
  let v := fun i => p (u i)
  let x := fun i => k+(u i).val
  have strict : StrictMono v := inc
  have prime (i) : Nat.Prime (v i) := hp (u i)
  have div (i) : v i ^ 5 ∣ x i := hd (u i)
  have capx (i) : x i ≤ capN := by unfold x; omega
  have neighbor (i j) : x i ≤ x j + 7 := by unfold x; omega
  have diff (i j) (h : i < j) : x i ≠ x j := by
    intro eq
    have he : u i = u j := Fin.ext (Nat.add_left_cancel eq)
    exact h.ne (strict.injective (congrArg p he))
  have last : v 7 < 20810 := by
    have h : v 7 < 20816 := by
      by_contra! bad
      have lo := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left bad 5)
      exact (by decide : ¬ (4*20816^5 ≤ capN)) (lo.trans (hc (u 7)))
    by_contra! bad
    have np : ∀ j : Fin 6, ¬ Nat.Prime (20810+j.val) := by decide +kernel
    have e := np ⟨v 7-20810,by omega⟩
    dsimp only at e
    rw [Nat.add_sub_of_le bad] at e
    exact e (prime 7)
  have tiny6 : v 6 < 107 := by
    by_contra! high
    have l5 : 13 ≤ v 5 := lower v strict prime 5
    exact large_case big (prime 6) (prime 7) (prime 5) high
      (strict (by decide)) last l5 (strict (by decide)) (capx 6) (div 6) (div 7)
      (neighbor 6 7) (neighbor 7 6) (diff 6 7 (by decide))
      (close (div 5) (neighbor 6 5) (neighbor 5 6))
  have l3 : 7 ≤ v 3 := lower v strict prime 3
  have l4 : 11 ≤ v 4 := lower v strict prime 4
  have mem (i : Fin 8) (b : i ≤ 6) : v i ∈ tiny :=
    mem_tiny (prime i) ((strict.monotone b).trans_lt tiny6)
  have u4 : v 4 < 107 := (strict.monotone (show (4 : Fin 8) ≤ 6 by decide)).trans_lt tiny6
  have h34 := strict (show (3 : Fin 8) < 4 by decide)
  have h45 := strict (show (4 : Fin 8) < 5 by decide)
  have h56 := strict (show (5 : Fin 8) < 6 by decide)
  have test := small _ _ _ (mem 4 (by decide)) (mem 5 (by decide)) (mem 6 (by decide))
    l4 h45 h56 (by omega) (by omega)
  have offset (i : Fin 8) (a : 4 ≠ i) : x 4%(v i^5) ∈ offsets (v i^5) := by
    apply near_offsets (pow_large (prime i)) (div i) (neighbor 4 i) (neighbor i 4)
    rcases lt_or_gt_of_ne a with lt|gt
    · exact diff 4 i lt
    · exact (diff i 4 gt).symm
  have limited := split_case test (prime 4) (prime 5) (prime 6) (prime 3)
    l3 (mem 3 (by decide)) h34 h45 h56 (capx 4) (div 4)
    (offset 5 (by decide)) (offset 6 (by decide)) (offset 3 (by decide))
  have hit (i : Fin 8) : away (x 4) (v i) = false :=
    close (div i) (neighbor 4 i) (neighbor i 4)
  rcases limited with four|three
  · exact final_impossible strict prime last tiny6 hit 4 (by decide) four
  · exact final_impossible strict prime last tiny6 hit 3 (by decide) three

theorem no_orders (big : Within table) (small : Short 0 1753088)
    {k e : ℕ} (pos : 1 ≤ k) (hi : k < 15629706728408103441368) (he : 5 ≤ e)
    (orders : ∀ i : Fin 8, 2 ∈ sig (k+i.val) ∧ e ∈ sig (k+i.val)) : False := by
  have h : k+7 ≤ capN := by unfold capN; omega
  apply exclude_five big small h
  intro i
  obtain ⟨p,hp,eq⟩ := member (orders i).2
  have b := cap (by omega : 0 < k+i.val) (by omega : 3 ≤ e) hp eq (member (orders i).1)
  have le := Nat.pow_le_pow_right hp.pos he
  exact ⟨p,hp,(hp.pow_dvd_iff_le_factorization (by omega)).mpr (eq.symm ▸ he),
    (Nat.mul_le_mul_left 4 le).trans (b.trans (by omega))⟩

theorem done (big : Within table) (small : Short 0 1753088) :
    OMA.R_oeis_a280074_R2_H3_R1.H3 := by
  intro p f _ _ _ co l _
  dsimp only
  intro positive upper _ allOrders
  exact (no_orders big small positive upper (by decide : 5 ≤ 5) allOrders).elim

end FifthGap



namespace FifthGap
open Words

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma near107 : Holds 107 114 := of_band (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma near114 : Holds 114 132 := of_band (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma near132 : Holds 132 160 := of_band (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma near160 : Holds 160 211 := of_band (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma near211 : Holds 211 401 := of_band (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma near401 : Holds 401 941 := of_band (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma near941 : Holds 941 1373 := of_band (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma near1373 : Holds 1373 1733 := of_band (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma near1733 : Holds 1733 2083 := of_band (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma near2083 : Holds 2083 2381 := of_band (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma near2381 : Holds 2381 2683 := of_band (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma near2683 : Holds 2683 2714 := of_band (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma low : Within firstGroup := start_ok (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue (glue near107 near114) near132) near160) near211) near401) near941) near1373) near1733) near2083) near2381) near2683) (by decide +kernel)

private def base369 : List ℕ :=
  [2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase369 : Within base369 := from_test (by decide +kernel)

private def base401 : List ℕ :=
  [2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase401 : Within base401 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff1 : List ℕ := eval% suggest base369 base401

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block1 : Across base369 base401 := across_checked (hints:=coeff1) (by decide +kernel)

private def joinedbase401 : List ℕ := base369 ++ base401

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase401 : Within joinedbase401 :=
  combine_checked bybase369 bybase401 block1 2971 (by decide +kernel) (by decide +kernel)

private def base433 : List ℕ :=
  [3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase433 : Within base433 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff2 : List ℕ := eval% suggest joinedbase401 base433

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block2 : Across joinedbase401 base433 := across_checked (hints:=coeff2) (by decide +kernel)

private def joinedbase433 : List ℕ := joinedbase401 ++ base433

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase433 : Within joinedbase433 :=
  combine_checked safejoinedbase401 bybase433 block2 3259 (by decide +kernel) (by decide +kernel)

private def base465 : List ℕ :=
  [3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase465 : Within base465 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff3 : List ℕ := eval% suggest joinedbase433 base465

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block3 : Across joinedbase433 base465 := across_checked (hints:=coeff3) (by decide +kernel)

private def joinedbase465 : List ℕ := joinedbase433 ++ base465

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase465 : Within joinedbase465 :=
  combine_checked safejoinedbase433 bybase465 block3 3529 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff4 : List ℕ := eval% suggest firstGroup joinedbase465

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block4 : Across firstGroup joinedbase465 := across_checked (hints:=coeff4) (by decide +kernel)

private def joinedjoinedbase465 : List ℕ := firstGroup ++ joinedbase465

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedjoinedbase465 : Within joinedjoinedbase465 :=
  combine_checked low safejoinedbase465 block4 2719 (by decide +kernel) (by decide +kernel)

private def base497 : List ℕ :=
  [3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase497 : Within base497 := from_test (by decide +kernel)

private def base529 : List ℕ :=
  [4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase529 : Within base529 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff5 : List ℕ := eval% suggest base497 base529

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block5 : Across base497 base529 := across_checked (hints:=coeff5) (by decide +kernel)

private def joinedbase529 : List ℕ := base497 ++ base529

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase529 : Within joinedbase529 :=
  combine_checked bybase497 bybase529 block5 4027 (by decide +kernel) (by decide +kernel)

private def base561 : List ℕ :=
  [4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase561 : Within base561 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff6 : List ℕ := eval% suggest joinedbase529 base561

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block6 : Across joinedbase529 base561 := across_checked (hints:=coeff6) (by decide +kernel)

private def joinedbase561 : List ℕ := joinedbase529 ++ base561

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase561 : Within joinedbase561 :=
  combine_checked safejoinedbase529 bybase561 block6 4289 (by decide +kernel) (by decide +kernel)

private def base593 : List ℕ :=
  [4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase593 : Within base593 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff7 : List ℕ := eval% suggest joinedbase561 base593

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block7 : Across joinedbase561 base593 := across_checked (hints:=coeff7) (by decide +kernel)

private def joinedbase593 : List ℕ := joinedbase561 ++ base593

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase593 : Within joinedbase593 :=
  combine_checked safejoinedbase561 bybase593 block7 4591 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff8 : List ℕ := eval% suggest firstGroup joinedbase593

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block8 : Across firstGroup joinedbase593 := across_checked (hints:=coeff8) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff9 : List ℕ := eval% suggest joinedbase465 joinedbase593

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block9 : Across joinedbase465 joinedbase593 := across_checked (hints:=coeff9) (by decide +kernel)

private def joinedjoinedbase593 : List ℕ := joinedjoinedbase465 ++ joinedbase593

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedjoinedbase593 : Within joinedjoinedbase593 :=
  combine_checked safejoinedjoinedbase465 safejoinedbase593 (link_left block8 block9) 3769 (by decide +kernel) (by decide +kernel)

private def base625 : List ℕ :=
  [4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase625 : Within base625 := from_test (by decide +kernel)

private def base657 : List ℕ :=
  [5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase657 : Within base657 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff10 : List ℕ := eval% suggest base625 base657

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block10 : Across base625 base657 := across_checked (hints:=coeff10) (by decide +kernel)

private def joinedbase657 : List ℕ := base625 ++ base657

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase657 : Within joinedbase657 :=
  combine_checked bybase625 bybase657 block10 5119 (by decide +kernel) (by decide +kernel)

private def base689 : List ℕ :=
  [5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase689 : Within base689 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff11 : List ℕ := eval% suggest joinedbase657 base689

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block11 : Across joinedbase657 base689 := across_checked (hints:=coeff11) (by decide +kernel)

private def joinedbase689 : List ℕ := joinedbase657 ++ base689

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase689 : Within joinedbase689 :=
  combine_checked safejoinedbase657 bybase689 block11 5431 (by decide +kernel) (by decide +kernel)

private def base721 : List ℕ :=
  [5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase721 : Within base721 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff12 : List ℕ := eval% suggest joinedbase689 base721

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block12 : Across joinedbase689 base721 := across_checked (hints:=coeff12) (by decide +kernel)

private def joinedbase721 : List ℕ := joinedbase689 ++ base721

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase721 : Within joinedbase721 :=
  combine_checked safejoinedbase689 bybase721 block12 5689 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff13 : List ℕ := eval% suggest firstGroup joinedbase721

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block13 : Across firstGroup joinedbase721 := across_checked (hints:=coeff13) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff14 : List ℕ := eval% suggest joinedbase465 joinedbase721

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block14 : Across joinedbase465 joinedbase721 := across_checked (hints:=coeff14) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff15 : List ℕ := eval% suggest joinedbase593 joinedbase721

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block15 : Across joinedbase593 joinedbase721 := across_checked (hints:=coeff15) (by decide +kernel)

private def joinedjoinedbase721 : List ℕ := joinedjoinedbase593 ++ joinedbase721

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedjoinedbase721 : Within joinedjoinedbase721 :=
  combine_checked safejoinedjoinedbase593 safejoinedbase721 (link_left (link_left block13 block14) block15) 4877 (by decide +kernel) (by decide +kernel)

private def base753 : List ℕ :=
  [5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase753 : Within base753 := from_test (by decide +kernel)

private def base785 : List ℕ :=
  [6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase785 : Within base785 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff16 : List ℕ := eval% suggest base753 base785

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block16 : Across base753 base785 := across_checked (hints:=coeff16) (by decide +kernel)

private def joinedbase785 : List ℕ := base753 ++ base785

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase785 : Within joinedbase785 :=
  combine_checked bybase753 bybase785 block16 6257 (by decide +kernel) (by decide +kernel)

private def base817 : List ℕ :=
  [6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase817 : Within base817 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff17 : List ℕ := eval% suggest joinedbase785 base817

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block17 : Across joinedbase785 base817 := across_checked (hints:=coeff17) (by decide +kernel)

private def joinedbase817 : List ℕ := joinedbase785 ++ base817

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase817 : Within joinedbase817 :=
  combine_checked safejoinedbase785 bybase817 block17 6547 (by decide +kernel) (by decide +kernel)

private def base849 : List ℕ :=
  [6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase849 : Within base849 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff18 : List ℕ := eval% suggest joinedbase817 base849

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block18 : Across joinedbase817 base849 := across_checked (hints:=coeff18) (by decide +kernel)

private def joinedbase849 : List ℕ := joinedbase817 ++ base849

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase849 : Within joinedbase849 :=
  combine_checked safejoinedbase817 bybase849 block18 6823 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff19 : List ℕ := eval% suggest firstGroup joinedbase849

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block19 : Across firstGroup joinedbase849 := across_checked (hints:=coeff19) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff20 : List ℕ := eval% suggest joinedbase465 joinedbase849

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block20 : Across joinedbase465 joinedbase849 := across_checked (hints:=coeff20) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff21 : List ℕ := eval% suggest joinedbase593 joinedbase849

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block21 : Across joinedbase593 joinedbase849 := across_checked (hints:=coeff21) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff22 : List ℕ := eval% suggest joinedbase721 joinedbase849

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block22 : Across joinedbase721 joinedbase849 := across_checked (hints:=coeff22) (by decide +kernel)

private def joinedjoinedbase849 : List ℕ := joinedjoinedbase721 ++ joinedbase849

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedjoinedbase849 : Within joinedjoinedbase849 :=
  combine_checked safejoinedjoinedbase721 safejoinedbase849 (link_left (link_left (link_left block19 block20) block21) block22) 5953 (by decide +kernel) (by decide +kernel)

private def base881 : List ℕ :=
  [7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase881 : Within base881 := from_test (by decide +kernel)

private def base913 : List ℕ :=
  [7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase913 : Within base913 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff23 : List ℕ := eval% suggest base881 base913

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block23 : Across base881 base913 := across_checked (hints:=coeff23) (by decide +kernel)

private def joinedbase913 : List ℕ := base881 ++ base913

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase913 : Within joinedbase913 :=
  combine_checked bybase881 bybase913 block23 7417 (by decide +kernel) (by decide +kernel)

private def base945 : List ℕ :=
  [7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase945 : Within base945 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff24 : List ℕ := eval% suggest joinedbase913 base945

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block24 : Across joinedbase913 base945 := across_checked (hints:=coeff24) (by decide +kernel)

private def joinedbase945 : List ℕ := joinedbase913 ++ base945

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase945 : Within joinedbase945 :=
  combine_checked safejoinedbase913 bybase945 block24 7673 (by decide +kernel) (by decide +kernel)

private def base977 : List ℕ :=
  [7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase977 : Within base977 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff25 : List ℕ := eval% suggest joinedbase945 base977

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block25 : Across joinedbase945 base977 := across_checked (hints:=coeff25) (by decide +kernel)

private def joinedbase977 : List ℕ := joinedbase945 ++ base977

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase977 : Within joinedbase977 :=
  combine_checked safejoinedbase945 bybase977 block25 7951 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff26 : List ℕ := eval% suggest firstGroup joinedbase977

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block26 : Across firstGroup joinedbase977 := across_checked (hints:=coeff26) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff27 : List ℕ := eval% suggest joinedbase465 joinedbase977

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block27 : Across joinedbase465 joinedbase977 := across_checked (hints:=coeff27) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff28 : List ℕ := eval% suggest joinedbase593 joinedbase977

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block28 : Across joinedbase593 joinedbase977 := across_checked (hints:=coeff28) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff29 : List ℕ := eval% suggest joinedbase721 joinedbase977

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block29 : Across joinedbase721 joinedbase977 := across_checked (hints:=coeff29) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff30 : List ℕ := eval% suggest joinedbase849 joinedbase977

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block30 : Across joinedbase849 joinedbase977 := across_checked (hints:=coeff30) (by decide +kernel)

private def joinedjoinedbase977 : List ℕ := joinedjoinedbase849 ++ joinedbase977

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedjoinedbase977 : Within joinedjoinedbase977 :=
  combine_checked safejoinedjoinedbase849 safejoinedbase977 (link_left (link_left (link_left (link_left block26 block27) block28) block29) block30) 7079 (by decide +kernel) (by decide +kernel)

private def base1009 : List ℕ :=
  [8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1009 : Within base1009 := from_test (by decide +kernel)

private def base1041 : List ℕ :=
  [8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1041 : Within base1041 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff31 : List ℕ := eval% suggest base1009 base1041

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block31 : Across base1009 base1041 := across_checked (hints:=coeff31) (by decide +kernel)

private def joinedbase1041 : List ℕ := base1009 ++ base1041

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1041 : Within joinedbase1041 :=
  combine_checked bybase1009 bybase1041 block31 8581 (by decide +kernel) (by decide +kernel)

private def base1073 : List ℕ :=
  [8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1073 : Within base1073 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff32 : List ℕ := eval% suggest joinedbase1041 base1073

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block32 : Across joinedbase1041 base1073 := across_checked (hints:=coeff32) (by decide +kernel)

private def joinedbase1073 : List ℕ := joinedbase1041 ++ base1073

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1073 : Within joinedbase1073 :=
  combine_checked safejoinedbase1041 bybase1073 block32 8837 (by decide +kernel) (by decide +kernel)

private def base1105 : List ℕ :=
  [9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1105 : Within base1105 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff33 : List ℕ := eval% suggest joinedbase1073 base1105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block33 : Across joinedbase1073 base1105 := across_checked (hints:=coeff33) (by decide +kernel)

private def joinedbase1105 : List ℕ := joinedbase1073 ++ base1105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1105 : Within joinedbase1105 :=
  combine_checked safejoinedbase1073 bybase1105 block33 9137 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff34 : List ℕ := eval% suggest firstGroup joinedbase1105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block34 : Across firstGroup joinedbase1105 := across_checked (hints:=coeff34) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff35 : List ℕ := eval% suggest joinedbase465 joinedbase1105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block35 : Across joinedbase465 joinedbase1105 := across_checked (hints:=coeff35) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff36 : List ℕ := eval% suggest joinedbase593 joinedbase1105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block36 : Across joinedbase593 joinedbase1105 := across_checked (hints:=coeff36) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff37 : List ℕ := eval% suggest joinedbase721 joinedbase1105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block37 : Across joinedbase721 joinedbase1105 := across_checked (hints:=coeff37) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff38 : List ℕ := eval% suggest joinedbase849 joinedbase1105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block38 : Across joinedbase849 joinedbase1105 := across_checked (hints:=coeff38) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff39 : List ℕ := eval% suggest joinedbase977 joinedbase1105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block39 : Across joinedbase977 joinedbase1105 := across_checked (hints:=coeff39) (by decide +kernel)

private def joinedjoinedbase1105 : List ℕ := joinedjoinedbase977 ++ joinedbase1105

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedjoinedbase1105 : Within joinedjoinedbase1105 :=
  combine_checked safejoinedjoinedbase977 safejoinedbase1105 (link_left (link_left (link_left (link_left (link_left block34 block35) block36) block37) block38) block39) 8269 (by decide +kernel) (by decide +kernel)

private def base1137 : List ℕ :=
  [9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1137 : Within base1137 := from_test (by decide +kernel)

private def base1169 : List ℕ :=
  [9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1169 : Within base1169 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff40 : List ℕ := eval% suggest base1137 base1169

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block40 : Across base1137 base1169 := across_checked (hints:=coeff40) (by decide +kernel)

private def joinedbase1169 : List ℕ := base1137 ++ base1169

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1169 : Within joinedbase1169 :=
  combine_checked bybase1137 bybase1169 block40 9697 (by decide +kernel) (by decide +kernel)

private def base1201 : List ℕ :=
  [9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1201 : Within base1201 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff41 : List ℕ := eval% suggest joinedbase1169 base1201

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block41 : Across joinedbase1169 base1201 := across_checked (hints:=coeff41) (by decide +kernel)

private def joinedbase1201 : List ℕ := joinedbase1169 ++ base1201

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1201 : Within joinedbase1201 :=
  combine_checked safejoinedbase1169 bybase1201 block41 9973 (by decide +kernel) (by decide +kernel)

private def base1233 : List ℕ :=
  [10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1233 : Within base1233 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff42 : List ℕ := eval% suggest joinedbase1201 base1233

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block42 : Across joinedbase1201 base1233 := across_checked (hints:=coeff42) (by decide +kernel)

private def joinedbase1233 : List ℕ := joinedbase1201 ++ base1233

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1233 : Within joinedbase1233 :=
  combine_checked safejoinedbase1201 bybase1233 block42 10273 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff43 : List ℕ := eval% suggest firstGroup joinedbase1233

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block43 : Across firstGroup joinedbase1233 := across_checked (hints:=coeff43) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff44 : List ℕ := eval% suggest joinedbase465 joinedbase1233

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block44 : Across joinedbase465 joinedbase1233 := across_checked (hints:=coeff44) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff45 : List ℕ := eval% suggest joinedbase593 joinedbase1233

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block45 : Across joinedbase593 joinedbase1233 := across_checked (hints:=coeff45) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff46 : List ℕ := eval% suggest joinedbase721 joinedbase1233

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block46 : Across joinedbase721 joinedbase1233 := across_checked (hints:=coeff46) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff47 : List ℕ := eval% suggest joinedbase849 joinedbase1233

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block47 : Across joinedbase849 joinedbase1233 := across_checked (hints:=coeff47) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff48 : List ℕ := eval% suggest joinedbase977 joinedbase1233

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block48 : Across joinedbase977 joinedbase1233 := across_checked (hints:=coeff48) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff49 : List ℕ := eval% suggest joinedbase1105 joinedbase1233

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block49 : Across joinedbase1105 joinedbase1233 := across_checked (hints:=coeff49) (by decide +kernel)

private def joinedjoinedbase1233 : List ℕ := joinedjoinedbase1105 ++ joinedbase1233

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedjoinedbase1233 : Within joinedjoinedbase1233 :=
  combine_checked safejoinedjoinedbase1105 safejoinedbase1233 (link_left (link_left (link_left (link_left (link_left (link_left block43 block44) block45) block46) block47) block48) block49) 9419 (by decide +kernel) (by decide +kernel)

private def base1265 : List ℕ :=
  [10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1265 : Within base1265 := from_test (by decide +kernel)

private def base1297 : List ℕ :=
  [10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1297 : Within base1297 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff50 : List ℕ := eval% suggest base1265 base1297

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block50 : Across base1265 base1297 := across_checked (hints:=coeff50) (by decide +kernel)

private def joinedbase1297 : List ℕ := base1265 ++ base1297

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1297 : Within joinedbase1297 :=
  combine_checked bybase1265 bybase1297 block50 10891 (by decide +kernel) (by decide +kernel)

private def base1329 : List ℕ :=
  [11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1329 : Within base1329 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff51 : List ℕ := eval% suggest joinedbase1297 base1329

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block51 : Across joinedbase1297 base1329 := across_checked (hints:=coeff51) (by decide +kernel)

private def joinedbase1329 : List ℕ := joinedbase1297 ++ base1329

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1329 : Within joinedbase1329 :=
  combine_checked safejoinedbase1297 bybase1329 block51 11213 (by decide +kernel) (by decide +kernel)

private def base1361 : List ℕ :=
  [11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1361 : Within base1361 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff52 : List ℕ := eval% suggest joinedbase1329 base1361

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block52 : Across joinedbase1329 base1361 := across_checked (hints:=coeff52) (by decide +kernel)

private def joinedbase1361 : List ℕ := joinedbase1329 ++ base1361

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1361 : Within joinedbase1361 :=
  combine_checked safejoinedbase1329 bybase1361 block52 11519 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff53 : List ℕ := eval% suggest firstGroup joinedbase1361

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block53 : Across firstGroup joinedbase1361 := across_checked (hints:=coeff53) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff54 : List ℕ := eval% suggest joinedbase465 joinedbase1361

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block54 : Across joinedbase465 joinedbase1361 := across_checked (hints:=coeff54) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff55 : List ℕ := eval% suggest joinedbase593 joinedbase1361

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block55 : Across joinedbase593 joinedbase1361 := across_checked (hints:=coeff55) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff56 : List ℕ := eval% suggest joinedbase721 joinedbase1361

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block56 : Across joinedbase721 joinedbase1361 := across_checked (hints:=coeff56) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff57 : List ℕ := eval% suggest joinedbase849 joinedbase1361

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block57 : Across joinedbase849 joinedbase1361 := across_checked (hints:=coeff57) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff58 : List ℕ := eval% suggest joinedbase977 joinedbase1361

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block58 : Across joinedbase977 joinedbase1361 := across_checked (hints:=coeff58) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff59 : List ℕ := eval% suggest joinedbase1105 joinedbase1361

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block59 : Across joinedbase1105 joinedbase1361 := across_checked (hints:=coeff59) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff60 : List ℕ := eval% suggest joinedbase1233 joinedbase1361

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block60 : Across joinedbase1233 joinedbase1361 := across_checked (hints:=coeff60) (by decide +kernel)

private def joinedjoinedbase1361 : List ℕ := joinedjoinedbase1233 ++ joinedbase1361

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedjoinedbase1361 : Within joinedjoinedbase1361 :=
  combine_checked safejoinedjoinedbase1233 safejoinedbase1361 (link_left (link_left (link_left (link_left (link_left (link_left (link_left block53 block54) block55) block56) block57) block58) block59) block60) 10601 (by decide +kernel) (by decide +kernel)

private def base1393 : List ℕ :=
  [11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1393 : Within base1393 := from_test (by decide +kernel)

private def base1425 : List ℕ :=
  [12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1425 : Within base1425 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff61 : List ℕ := eval% suggest base1393 base1425

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block61 : Across base1393 base1425 := across_checked (hints:=coeff61) (by decide +kernel)

private def joinedbase1425 : List ℕ := base1393 ++ base1425

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1425 : Within joinedbase1425 :=
  combine_checked bybase1393 bybase1425 block61 12143 (by decide +kernel) (by decide +kernel)

private def base1457 : List ℕ :=
  [12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1457 : Within base1457 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff62 : List ℕ := eval% suggest joinedbase1425 base1457

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block62 : Across joinedbase1425 base1457 := across_checked (hints:=coeff62) (by decide +kernel)

private def joinedbase1457 : List ℕ := joinedbase1425 ++ base1457

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1457 : Within joinedbase1457 :=
  combine_checked safejoinedbase1425 bybase1457 block62 12437 (by decide +kernel) (by decide +kernel)

private def base1489 : List ℕ :=
  [12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1489 : Within base1489 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff63 : List ℕ := eval% suggest joinedbase1457 base1489

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block63 : Across joinedbase1457 base1489 := across_checked (hints:=coeff63) (by decide +kernel)

private def joinedbase1489 : List ℕ := joinedbase1457 ++ base1489

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1489 : Within joinedbase1489 :=
  combine_checked safejoinedbase1457 bybase1489 block63 12703 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff64 : List ℕ := eval% suggest firstGroup joinedbase1489

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block64 : Across firstGroup joinedbase1489 := across_checked (hints:=coeff64) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff65 : List ℕ := eval% suggest joinedbase465 joinedbase1489

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block65 : Across joinedbase465 joinedbase1489 := across_checked (hints:=coeff65) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff66 : List ℕ := eval% suggest joinedbase593 joinedbase1489

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block66 : Across joinedbase593 joinedbase1489 := across_checked (hints:=coeff66) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff67 : List ℕ := eval% suggest joinedbase721 joinedbase1489

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block67 : Across joinedbase721 joinedbase1489 := across_checked (hints:=coeff67) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff68 : List ℕ := eval% suggest joinedbase849 joinedbase1489

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block68 : Across joinedbase849 joinedbase1489 := across_checked (hints:=coeff68) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff69 : List ℕ := eval% suggest joinedbase977 joinedbase1489

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block69 : Across joinedbase977 joinedbase1489 := across_checked (hints:=coeff69) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff70 : List ℕ := eval% suggest joinedbase1105 joinedbase1489

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block70 : Across joinedbase1105 joinedbase1489 := across_checked (hints:=coeff70) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff71 : List ℕ := eval% suggest joinedbase1233 joinedbase1489

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block71 : Across joinedbase1233 joinedbase1489 := across_checked (hints:=coeff71) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff72 : List ℕ := eval% suggest joinedbase1361 joinedbase1489

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block72 : Across joinedbase1361 joinedbase1489 := across_checked (hints:=coeff72) (by decide +kernel)

private def joinedjoinedbase1489 : List ℕ := joinedjoinedbase1361 ++ joinedbase1489

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedjoinedbase1489 : Within joinedjoinedbase1489 :=
  combine_checked safejoinedjoinedbase1361 safejoinedbase1489 (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left block64 block65) block66) block67) block68) block69) block70) block71) block72) 11839 (by decide +kernel) (by decide +kernel)

private def base1521 : List ℕ :=
  [13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1521 : Within base1521 := from_test (by decide +kernel)

private def base1553 : List ℕ :=
  [13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1553 : Within base1553 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff73 : List ℕ := eval% suggest base1521 base1553

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block73 : Across base1521 base1553 := across_checked (hints:=coeff73) (by decide +kernel)

private def joinedbase1553 : List ℕ := base1521 ++ base1553

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1553 : Within joinedbase1553 :=
  combine_checked bybase1521 bybase1553 block73 13313 (by decide +kernel) (by decide +kernel)

private def base1585 : List ℕ :=
  [13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1585 : Within base1585 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff74 : List ℕ := eval% suggest joinedbase1553 base1585

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block74 : Across joinedbase1553 base1585 := across_checked (hints:=coeff74) (by decide +kernel)

private def joinedbase1585 : List ℕ := joinedbase1553 ++ base1585

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1585 : Within joinedbase1585 :=
  combine_checked safejoinedbase1553 bybase1585 block74 13649 (by decide +kernel) (by decide +kernel)

private def base1617 : List ℕ :=
  [13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1617 : Within base1617 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff75 : List ℕ := eval% suggest joinedbase1585 base1617

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block75 : Across joinedbase1585 base1617 := across_checked (hints:=coeff75) (by decide +kernel)

private def joinedbase1617 : List ℕ := joinedbase1585 ++ base1617

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1617 : Within joinedbase1617 :=
  combine_checked safejoinedbase1585 bybase1617 block75 13913 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff76 : List ℕ := eval% suggest firstGroup joinedbase1617

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block76 : Across firstGroup joinedbase1617 := across_checked (hints:=coeff76) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff77 : List ℕ := eval% suggest joinedbase465 joinedbase1617

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block77 : Across joinedbase465 joinedbase1617 := across_checked (hints:=coeff77) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff78 : List ℕ := eval% suggest joinedbase593 joinedbase1617

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block78 : Across joinedbase593 joinedbase1617 := across_checked (hints:=coeff78) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff79 : List ℕ := eval% suggest joinedbase721 joinedbase1617

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block79 : Across joinedbase721 joinedbase1617 := across_checked (hints:=coeff79) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff80 : List ℕ := eval% suggest joinedbase849 joinedbase1617

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block80 : Across joinedbase849 joinedbase1617 := across_checked (hints:=coeff80) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff81 : List ℕ := eval% suggest joinedbase977 joinedbase1617

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block81 : Across joinedbase977 joinedbase1617 := across_checked (hints:=coeff81) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff82 : List ℕ := eval% suggest joinedbase1105 joinedbase1617

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block82 : Across joinedbase1105 joinedbase1617 := across_checked (hints:=coeff82) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff83 : List ℕ := eval% suggest joinedbase1233 joinedbase1617

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block83 : Across joinedbase1233 joinedbase1617 := across_checked (hints:=coeff83) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff84 : List ℕ := eval% suggest joinedbase1361 joinedbase1617

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block84 : Across joinedbase1361 joinedbase1617 := across_checked (hints:=coeff84) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff85 : List ℕ := eval% suggest joinedbase1489 joinedbase1617

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block85 : Across joinedbase1489 joinedbase1617 := across_checked (hints:=coeff85) (by decide +kernel)

private def joinedjoinedbase1617 : List ℕ := joinedjoinedbase1489 ++ joinedbase1617

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedjoinedbase1617 : Within joinedjoinedbase1617 :=
  combine_checked safejoinedjoinedbase1489 safejoinedbase1617 (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left block76 block77) block78) block79) block80) block81) block82) block83) block84) block85) 13003 (by decide +kernel) (by decide +kernel)

private def base1649 : List ℕ :=
  [14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1649 : Within base1649 := from_test (by decide +kernel)

private def base1681 : List ℕ :=
  [14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1681 : Within base1681 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff86 : List ℕ := eval% suggest base1649 base1681

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block86 : Across base1649 base1681 := across_checked (hints:=coeff86) (by decide +kernel)

private def joinedbase1681 : List ℕ := base1649 ++ base1681

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1681 : Within joinedbase1681 :=
  combine_checked bybase1649 bybase1681 block86 14591 (by decide +kernel) (by decide +kernel)

private def base1713 : List ℕ :=
  [14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1713 : Within base1713 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff87 : List ℕ := eval% suggest joinedbase1681 base1713

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block87 : Across joinedbase1681 base1713 := across_checked (hints:=coeff87) (by decide +kernel)

private def joinedbase1713 : List ℕ := joinedbase1681 ++ base1713

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1713 : Within joinedbase1713 :=
  combine_checked safejoinedbase1681 bybase1713 block87 14867 (by decide +kernel) (by decide +kernel)

private def base1745 : List ℕ :=
  [15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1745 : Within base1745 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff88 : List ℕ := eval% suggest joinedbase1713 base1745

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block88 : Across joinedbase1713 base1745 := across_checked (hints:=coeff88) (by decide +kernel)

private def joinedbase1745 : List ℕ := joinedbase1713 ++ base1745

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1745 : Within joinedbase1745 :=
  combine_checked safejoinedbase1713 bybase1745 block88 15187 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff89 : List ℕ := eval% suggest firstGroup joinedbase1745

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block89 : Across firstGroup joinedbase1745 := across_checked (hints:=coeff89) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff90 : List ℕ := eval% suggest joinedbase465 joinedbase1745

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block90 : Across joinedbase465 joinedbase1745 := across_checked (hints:=coeff90) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff91 : List ℕ := eval% suggest joinedbase593 joinedbase1745

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block91 : Across joinedbase593 joinedbase1745 := across_checked (hints:=coeff91) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff92 : List ℕ := eval% suggest joinedbase721 joinedbase1745

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block92 : Across joinedbase721 joinedbase1745 := across_checked (hints:=coeff92) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff93 : List ℕ := eval% suggest joinedbase849 joinedbase1745

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block93 : Across joinedbase849 joinedbase1745 := across_checked (hints:=coeff93) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff94 : List ℕ := eval% suggest joinedbase977 joinedbase1745

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block94 : Across joinedbase977 joinedbase1745 := across_checked (hints:=coeff94) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff95 : List ℕ := eval% suggest joinedbase1105 joinedbase1745

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block95 : Across joinedbase1105 joinedbase1745 := across_checked (hints:=coeff95) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff96 : List ℕ := eval% suggest joinedbase1233 joinedbase1745

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block96 : Across joinedbase1233 joinedbase1745 := across_checked (hints:=coeff96) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff97 : List ℕ := eval% suggest joinedbase1361 joinedbase1745

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block97 : Across joinedbase1361 joinedbase1745 := across_checked (hints:=coeff97) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff98 : List ℕ := eval% suggest joinedbase1489 joinedbase1745

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block98 : Across joinedbase1489 joinedbase1745 := across_checked (hints:=coeff98) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff99 : List ℕ := eval% suggest joinedbase1617 joinedbase1745

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block99 : Across joinedbase1617 joinedbase1745 := across_checked (hints:=coeff99) (by decide +kernel)

private def joinedjoinedbase1745 : List ℕ := joinedjoinedbase1617 ++ joinedbase1745

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedjoinedbase1745 : Within joinedjoinedbase1745 :=
  combine_checked safejoinedjoinedbase1617 safejoinedbase1745 (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left block89 block90) block91) block92) block93) block94) block95) block96) block97) block98) block99) 14293 (by decide +kernel) (by decide +kernel)

private def base1777 : List ℕ :=
  [15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1777 : Within base1777 := from_test (by decide +kernel)

private def base1809 : List ℕ :=
  [15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1809 : Within base1809 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff100 : List ℕ := eval% suggest base1777 base1809

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block100 : Across base1777 base1809 := across_checked (hints:=coeff100) (by decide +kernel)

private def joinedbase1809 : List ℕ := base1777 ++ base1809

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1809 : Within joinedbase1809 :=
  combine_checked bybase1777 bybase1809 block100 15749 (by decide +kernel) (by decide +kernel)

private def base1841 : List ℕ :=
  [16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1841 : Within base1841 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff101 : List ℕ := eval% suggest joinedbase1809 base1841

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block101 : Across joinedbase1809 base1841 := across_checked (hints:=coeff101) (by decide +kernel)

private def joinedbase1841 : List ℕ := joinedbase1809 ++ base1841

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1841 : Within joinedbase1841 :=
  combine_checked safejoinedbase1809 bybase1841 block101 16067 (by decide +kernel) (by decide +kernel)

private def base1873 : List ℕ :=
  [16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1873 : Within base1873 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff102 : List ℕ := eval% suggest joinedbase1841 base1873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block102 : Across joinedbase1841 base1873 := across_checked (hints:=coeff102) (by decide +kernel)

private def joinedbase1873 : List ℕ := joinedbase1841 ++ base1873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1873 : Within joinedbase1873 :=
  combine_checked safejoinedbase1841 bybase1873 block102 16411 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff103 : List ℕ := eval% suggest firstGroup joinedbase1873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block103 : Across firstGroup joinedbase1873 := across_checked (hints:=coeff103) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff104 : List ℕ := eval% suggest joinedbase465 joinedbase1873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block104 : Across joinedbase465 joinedbase1873 := across_checked (hints:=coeff104) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff105 : List ℕ := eval% suggest joinedbase593 joinedbase1873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block105 : Across joinedbase593 joinedbase1873 := across_checked (hints:=coeff105) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff106 : List ℕ := eval% suggest joinedbase721 joinedbase1873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block106 : Across joinedbase721 joinedbase1873 := across_checked (hints:=coeff106) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff107 : List ℕ := eval% suggest joinedbase849 joinedbase1873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block107 : Across joinedbase849 joinedbase1873 := across_checked (hints:=coeff107) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff108 : List ℕ := eval% suggest joinedbase977 joinedbase1873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block108 : Across joinedbase977 joinedbase1873 := across_checked (hints:=coeff108) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff109 : List ℕ := eval% suggest joinedbase1105 joinedbase1873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block109 : Across joinedbase1105 joinedbase1873 := across_checked (hints:=coeff109) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff110 : List ℕ := eval% suggest joinedbase1233 joinedbase1873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block110 : Across joinedbase1233 joinedbase1873 := across_checked (hints:=coeff110) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff111 : List ℕ := eval% suggest joinedbase1361 joinedbase1873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block111 : Across joinedbase1361 joinedbase1873 := across_checked (hints:=coeff111) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff112 : List ℕ := eval% suggest joinedbase1489 joinedbase1873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block112 : Across joinedbase1489 joinedbase1873 := across_checked (hints:=coeff112) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff113 : List ℕ := eval% suggest joinedbase1617 joinedbase1873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block113 : Across joinedbase1617 joinedbase1873 := across_checked (hints:=coeff113) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff114 : List ℕ := eval% suggest joinedbase1745 joinedbase1873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block114 : Across joinedbase1745 joinedbase1873 := across_checked (hints:=coeff114) (by decide +kernel)

private def joinedjoinedbase1873 : List ℕ := joinedjoinedbase1745 ++ joinedbase1873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedjoinedbase1873 : Within joinedjoinedbase1873 :=
  combine_checked safejoinedjoinedbase1745 safejoinedbase1873 (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left block103 block104) block105) block106) block107) block108) block109) block110) block111) block112) block113) block114) 15451 (by decide +kernel) (by decide +kernel)

private def base1905 : List ℕ :=
  [16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1905 : Within base1905 := from_test (by decide +kernel)

private def base1937 : List ℕ :=
  [17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1937 : Within base1937 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff115 : List ℕ := eval% suggest base1905 base1937

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block115 : Across base1905 base1937 := across_checked (hints:=coeff115) (by decide +kernel)

private def joinedbase1937 : List ℕ := base1905 ++ base1937

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1937 : Within joinedbase1937 :=
  combine_checked bybase1905 bybase1937 block115 17033 (by decide +kernel) (by decide +kernel)

private def base1969 : List ℕ :=
  [17377, 17383, 17387, 17389, 17393, 17401, 17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase1969 : Within base1969 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff116 : List ℕ := eval% suggest joinedbase1937 base1969

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block116 : Across joinedbase1937 base1969 := across_checked (hints:=coeff116) (by decide +kernel)

private def joinedbase1969 : List ℕ := joinedbase1937 ++ base1969

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase1969 : Within joinedbase1969 :=
  combine_checked safejoinedbase1937 bybase1969 block116 17377 (by decide +kernel) (by decide +kernel)

private def base2001 : List ℕ :=
  [17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839, 17851, 17863, 17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase2001 : Within base2001 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff117 : List ℕ := eval% suggest joinedbase1969 base2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block117 : Across joinedbase1969 base2001 := across_checked (hints:=coeff117) (by decide +kernel)

private def joinedbase2001 : List ℕ := joinedbase1969 ++ base2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase2001 : Within joinedbase2001 :=
  combine_checked safejoinedbase1969 bybase2001 block117 17659 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff118 : List ℕ := eval% suggest firstGroup joinedbase2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block118 : Across firstGroup joinedbase2001 := across_checked (hints:=coeff118) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff119 : List ℕ := eval% suggest joinedbase465 joinedbase2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block119 : Across joinedbase465 joinedbase2001 := across_checked (hints:=coeff119) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff120 : List ℕ := eval% suggest joinedbase593 joinedbase2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block120 : Across joinedbase593 joinedbase2001 := across_checked (hints:=coeff120) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff121 : List ℕ := eval% suggest joinedbase721 joinedbase2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block121 : Across joinedbase721 joinedbase2001 := across_checked (hints:=coeff121) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff122 : List ℕ := eval% suggest joinedbase849 joinedbase2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block122 : Across joinedbase849 joinedbase2001 := across_checked (hints:=coeff122) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff123 : List ℕ := eval% suggest joinedbase977 joinedbase2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block123 : Across joinedbase977 joinedbase2001 := across_checked (hints:=coeff123) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff124 : List ℕ := eval% suggest joinedbase1105 joinedbase2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block124 : Across joinedbase1105 joinedbase2001 := across_checked (hints:=coeff124) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff125 : List ℕ := eval% suggest joinedbase1233 joinedbase2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block125 : Across joinedbase1233 joinedbase2001 := across_checked (hints:=coeff125) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff126 : List ℕ := eval% suggest joinedbase1361 joinedbase2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block126 : Across joinedbase1361 joinedbase2001 := across_checked (hints:=coeff126) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff127 : List ℕ := eval% suggest joinedbase1489 joinedbase2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block127 : Across joinedbase1489 joinedbase2001 := across_checked (hints:=coeff127) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff128 : List ℕ := eval% suggest joinedbase1617 joinedbase2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block128 : Across joinedbase1617 joinedbase2001 := across_checked (hints:=coeff128) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff129 : List ℕ := eval% suggest joinedbase1745 joinedbase2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block129 : Across joinedbase1745 joinedbase2001 := across_checked (hints:=coeff129) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff130 : List ℕ := eval% suggest joinedbase1873 joinedbase2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block130 : Across joinedbase1873 joinedbase2001 := across_checked (hints:=coeff130) (by decide +kernel)

private def joinedjoinedbase2001 : List ℕ := joinedjoinedbase1873 ++ joinedbase2001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedjoinedbase2001 : Within joinedjoinedbase2001 :=
  combine_checked safejoinedjoinedbase1873 safejoinedbase2001 (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left block118 block119) block120) block121) block122) block123) block124) block125) block126) block127) block128) block129) block130) 16703 (by decide +kernel) (by decide +kernel)

private def base2033 : List ℕ :=
  [17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase2033 : Within base2033 := from_test (by decide +kernel)

private def base2065 : List ℕ :=
  [18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase2065 : Within base2065 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff131 : List ℕ := eval% suggest base2033 base2065

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block131 : Across base2033 base2065 := across_checked (hints:=coeff131) (by decide +kernel)

private def joinedbase2065 : List ℕ := base2033 ++ base2065

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase2065 : Within joinedbase2065 :=
  combine_checked bybase2033 bybase2065 block131 18257 (by decide +kernel) (by decide +kernel)

private def base2097 : List ℕ :=
  [18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797, 18803, 18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase2097 : Within base2097 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff132 : List ℕ := eval% suggest joinedbase2065 base2097

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block132 : Across joinedbase2065 base2097 := across_checked (hints:=coeff132) (by decide +kernel)

private def joinedbase2097 : List ℕ := joinedbase2065 ++ base2097

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase2097 : Within joinedbase2097 :=
  combine_checked safejoinedbase2065 bybase2097 block132 18553 (by decide +kernel) (by decide +kernel)

private def base2129 : List ℕ :=
  [18973, 18979, 19001, 19009, 19013, 19031, 19037, 19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase2129 : Within base2129 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff133 : List ℕ := eval% suggest joinedbase2097 base2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block133 : Across joinedbase2097 base2129 := across_checked (hints:=coeff133) (by decide +kernel)

private def joinedbase2129 : List ℕ := joinedbase2097 ++ base2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase2129 : Within joinedbase2129 :=
  combine_checked safejoinedbase2097 bybase2129 block133 18973 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff134 : List ℕ := eval% suggest firstGroup joinedbase2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block134 : Across firstGroup joinedbase2129 := across_checked (hints:=coeff134) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff135 : List ℕ := eval% suggest joinedbase465 joinedbase2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block135 : Across joinedbase465 joinedbase2129 := across_checked (hints:=coeff135) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff136 : List ℕ := eval% suggest joinedbase593 joinedbase2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block136 : Across joinedbase593 joinedbase2129 := across_checked (hints:=coeff136) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff137 : List ℕ := eval% suggest joinedbase721 joinedbase2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block137 : Across joinedbase721 joinedbase2129 := across_checked (hints:=coeff137) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff138 : List ℕ := eval% suggest joinedbase849 joinedbase2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block138 : Across joinedbase849 joinedbase2129 := across_checked (hints:=coeff138) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff139 : List ℕ := eval% suggest joinedbase977 joinedbase2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block139 : Across joinedbase977 joinedbase2129 := across_checked (hints:=coeff139) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff140 : List ℕ := eval% suggest joinedbase1105 joinedbase2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block140 : Across joinedbase1105 joinedbase2129 := across_checked (hints:=coeff140) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff141 : List ℕ := eval% suggest joinedbase1233 joinedbase2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block141 : Across joinedbase1233 joinedbase2129 := across_checked (hints:=coeff141) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff142 : List ℕ := eval% suggest joinedbase1361 joinedbase2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block142 : Across joinedbase1361 joinedbase2129 := across_checked (hints:=coeff142) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff143 : List ℕ := eval% suggest joinedbase1489 joinedbase2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block143 : Across joinedbase1489 joinedbase2129 := across_checked (hints:=coeff143) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff144 : List ℕ := eval% suggest joinedbase1617 joinedbase2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block144 : Across joinedbase1617 joinedbase2129 := across_checked (hints:=coeff144) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff145 : List ℕ := eval% suggest joinedbase1745 joinedbase2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block145 : Across joinedbase1745 joinedbase2129 := across_checked (hints:=coeff145) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff146 : List ℕ := eval% suggest joinedbase1873 joinedbase2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block146 : Across joinedbase1873 joinedbase2129 := across_checked (hints:=coeff146) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff147 : List ℕ := eval% suggest joinedbase2001 joinedbase2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block147 : Across joinedbase2001 joinedbase2129 := across_checked (hints:=coeff147) (by decide +kernel)

private def joinedjoinedbase2129 : List ℕ := joinedjoinedbase2001 ++ joinedbase2129

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedjoinedbase2129 : Within joinedjoinedbase2129 :=
  combine_checked safejoinedjoinedbase2001 safejoinedbase2129 (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left block134 block135) block136) block137) block138) block139) block140) block141) block142) block143) block144) block145) block146) block147) 17977 (by decide +kernel) (by decide +kernel)

private def base2161 : List ℕ :=
  [19309, 19319, 19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase2161 : Within base2161 := from_test (by decide +kernel)

private def base2193 : List ℕ :=
  [19577, 19583, 19597, 19603, 19609, 19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801, 19813, 19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase2193 : Within base2193 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff148 : List ℕ := eval% suggest base2161 base2193

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block148 : Across base2161 base2193 := across_checked (hints:=coeff148) (by decide +kernel)

private def joinedbase2193 : List ℕ := base2161 ++ base2193

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase2193 : Within joinedbase2193 :=
  combine_checked bybase2161 bybase2193 block148 19577 (by decide +kernel) (by decide +kernel)

private def base2225 : List ℕ :=
  [19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047, 20051, 20063, 20071, 20089, 20101, 20107, 20113, 20117, 20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase2225 : Within base2225 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff149 : List ℕ := eval% suggest joinedbase2193 base2225

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block149 : Across joinedbase2193 base2225 := across_checked (hints:=coeff149) (by decide +kernel)

private def joinedbase2225 : List ℕ := joinedbase2193 ++ base2225

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase2225 : Within joinedbase2225 :=
  combine_checked safejoinedbase2193 bybase2225 block149 19927 (by decide +kernel) (by decide +kernel)

private def base2257 : List ℕ :=
  [20201, 20219, 20231, 20233, 20249, 20261, 20269, 20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393, 20399, 20407, 20411, 20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509, 20521]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase2257 : Within base2257 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff150 : List ℕ := eval% suggest joinedbase2225 base2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block150 : Across joinedbase2225 base2257 := across_checked (hints:=coeff150) (by decide +kernel)

private def joinedbase2257 : List ℕ := joinedbase2225 ++ base2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase2257 : Within joinedbase2257 :=
  combine_checked safejoinedbase2225 bybase2257 block150 20201 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff151 : List ℕ := eval% suggest firstGroup joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block151 : Across firstGroup joinedbase2257 := across_checked (hints:=coeff151) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff152 : List ℕ := eval% suggest joinedbase465 joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block152 : Across joinedbase465 joinedbase2257 := across_checked (hints:=coeff152) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff153 : List ℕ := eval% suggest joinedbase593 joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block153 : Across joinedbase593 joinedbase2257 := across_checked (hints:=coeff153) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff154 : List ℕ := eval% suggest joinedbase721 joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block154 : Across joinedbase721 joinedbase2257 := across_checked (hints:=coeff154) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff155 : List ℕ := eval% suggest joinedbase849 joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block155 : Across joinedbase849 joinedbase2257 := across_checked (hints:=coeff155) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff156 : List ℕ := eval% suggest joinedbase977 joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block156 : Across joinedbase977 joinedbase2257 := across_checked (hints:=coeff156) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff157 : List ℕ := eval% suggest joinedbase1105 joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block157 : Across joinedbase1105 joinedbase2257 := across_checked (hints:=coeff157) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff158 : List ℕ := eval% suggest joinedbase1233 joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block158 : Across joinedbase1233 joinedbase2257 := across_checked (hints:=coeff158) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff159 : List ℕ := eval% suggest joinedbase1361 joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block159 : Across joinedbase1361 joinedbase2257 := across_checked (hints:=coeff159) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff160 : List ℕ := eval% suggest joinedbase1489 joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block160 : Across joinedbase1489 joinedbase2257 := across_checked (hints:=coeff160) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff161 : List ℕ := eval% suggest joinedbase1617 joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block161 : Across joinedbase1617 joinedbase2257 := across_checked (hints:=coeff161) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff162 : List ℕ := eval% suggest joinedbase1745 joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block162 : Across joinedbase1745 joinedbase2257 := across_checked (hints:=coeff162) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff163 : List ℕ := eval% suggest joinedbase1873 joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block163 : Across joinedbase1873 joinedbase2257 := across_checked (hints:=coeff163) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff164 : List ℕ := eval% suggest joinedbase2001 joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block164 : Across joinedbase2001 joinedbase2257 := across_checked (hints:=coeff164) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff165 : List ℕ := eval% suggest joinedbase2129 joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block165 : Across joinedbase2129 joinedbase2257 := across_checked (hints:=coeff165) (by decide +kernel)

private def joinedjoinedbase2257 : List ℕ := joinedjoinedbase2129 ++ joinedbase2257

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedjoinedbase2257 : Within joinedjoinedbase2257 :=
  combine_checked safejoinedjoinedbase2129 safejoinedbase2257 (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left block151 block152) block153) block154) block155) block156) block157) block158) block159) block160) block161) block162) block163) block164) block165) 19309 (by decide +kernel) (by decide +kernel)

private def base2289 : List ℕ :=
  [20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681, 20693, 20707, 20717, 20719, 20731, 20743, 20747, 20749, 20753, 20759, 20771, 20773, 20789, 20807, 20809]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma bybase2289 : Within base2289 := from_test (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff166 : List ℕ := eval% suggest firstGroup base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block166 : Across firstGroup base2289 := across_checked (hints:=coeff166) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff167 : List ℕ := eval% suggest joinedbase465 base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block167 : Across joinedbase465 base2289 := across_checked (hints:=coeff167) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff168 : List ℕ := eval% suggest joinedbase593 base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block168 : Across joinedbase593 base2289 := across_checked (hints:=coeff168) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff169 : List ℕ := eval% suggest joinedbase721 base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block169 : Across joinedbase721 base2289 := across_checked (hints:=coeff169) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff170 : List ℕ := eval% suggest joinedbase849 base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block170 : Across joinedbase849 base2289 := across_checked (hints:=coeff170) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff171 : List ℕ := eval% suggest joinedbase977 base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block171 : Across joinedbase977 base2289 := across_checked (hints:=coeff171) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff172 : List ℕ := eval% suggest joinedbase1105 base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block172 : Across joinedbase1105 base2289 := across_checked (hints:=coeff172) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff173 : List ℕ := eval% suggest joinedbase1233 base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block173 : Across joinedbase1233 base2289 := across_checked (hints:=coeff173) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff174 : List ℕ := eval% suggest joinedbase1361 base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block174 : Across joinedbase1361 base2289 := across_checked (hints:=coeff174) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff175 : List ℕ := eval% suggest joinedbase1489 base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block175 : Across joinedbase1489 base2289 := across_checked (hints:=coeff175) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff176 : List ℕ := eval% suggest joinedbase1617 base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block176 : Across joinedbase1617 base2289 := across_checked (hints:=coeff176) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff177 : List ℕ := eval% suggest joinedbase1745 base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block177 : Across joinedbase1745 base2289 := across_checked (hints:=coeff177) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff178 : List ℕ := eval% suggest joinedbase1873 base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block178 : Across joinedbase1873 base2289 := across_checked (hints:=coeff178) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff179 : List ℕ := eval% suggest joinedbase2001 base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block179 : Across joinedbase2001 base2289 := across_checked (hints:=coeff179) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff180 : List ℕ := eval% suggest joinedbase2129 base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block180 : Across joinedbase2129 base2289 := across_checked (hints:=coeff180) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def coeff181 : List ℕ := eval% suggest joinedbase2257 base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma block181 : Across joinedbase2257 base2289 := across_checked (hints:=coeff181) (by decide +kernel)

private def joinedbase2289 : List ℕ := joinedjoinedbase2257 ++ base2289

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma safejoinedbase2289 : Within joinedbase2289 :=
  combine_checked safejoinedjoinedbase2257 bybase2289 (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left (link_left block166 block167) block168) block169) block170) block171) block172) block173) block174) block175) block176) block177) block178) block179) block180) block181) 20533 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem big_complete : Within table := map_table safejoinedbase2289 (by decide +kernel)

end FifthGap


namespace FifthGap

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight0 : Short 0 181907 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight181907 : Short 181907 181914 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight181914 : Short 181914 181955 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight181955 : Short 181955 182419 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight182419 : Short 182419 182447 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight182447 : Short 182447 182501 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight182501 : Short 182501 182717 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight182717 : Short 182717 183199 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight183199 : Short 183199 183247 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight183247 : Short 183247 184003 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight184003 : Short 184003 184271 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight184271 : Short 184271 185569 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight185569 : Short 185569 215187 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight215187 : Short 215187 215209 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight215209 : Short 215209 215235 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight215235 : Short 215235 215271 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight215271 : Short 215271 215467 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight215467 : Short 215467 215495 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight215495 : Short 215495 215973 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight215973 : Short 215973 215997 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight215997 : Short 215997 216747 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight216747 : Short 216747 217003 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight217003 : Short 217003 218307 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight218307 : Short 218307 280989 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight280989 : Short 280989 281003 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight281003 : Short 281003 281033 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight281033 : Short 281033 281513 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight281513 : Short 281513 282271 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight282271 : Short 282271 282575 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight282575 : Short 282575 314269 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight314269 : Short 314269 314281 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight314281 : Short 314281 315055 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight315055 : Short 315055 320729 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight320729 : Short 320729 385491 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight385491 : Short 385491 512707 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight512707 : Short 512707 614113 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight614113 : Short 614113 713673 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight713673 : Short 713673 976857 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight976857 : Short 976857 1753088 :=
  small_ok (by decide +kernel)

theorem small_complete : Short 0 1753088 :=
  (glue_short (glue_short (glue_short (glue_short (glue_short tight0 tight181907) (glue_short tight181914 tight181955)) (glue_short (glue_short tight182419 tight182447) (glue_short tight182501 (glue_short tight182717 tight183199)))) (glue_short (glue_short (glue_short tight183247 tight184003) (glue_short tight184271 (glue_short tight185569 tight215187))) (glue_short (glue_short tight215209 tight215235) (glue_short tight215271 (glue_short tight215467 tight215495))))) (glue_short (glue_short (glue_short (glue_short tight215973 tight215997) (glue_short tight216747 (glue_short tight217003 tight218307))) (glue_short (glue_short tight280989 tight281003) (glue_short tight281033 (glue_short tight281513 tight282271)))) (glue_short (glue_short (glue_short tight282575 tight314269) (glue_short tight314281 (glue_short tight315055 tight320729))) (glue_short (glue_short tight385491 tight512707) (glue_short tight614113 (glue_short tight713673 tight976857))))))

end FifthGap

theorem OMA.solution : OMA.R_oeis_a280074_R2_H3_R1.H3 := by
  exact FifthGap.done FifthGap.big_complete FifthGap.small_complete
