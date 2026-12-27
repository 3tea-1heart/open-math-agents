import OMAStatements.S_oeis_a357880
-- Credit: @bjquinn

/-!
# Logarithmically many insertions in a short interval for A357880

By @bjquinn with OpenAI Codex. Scott R. Shannon, https://oeis.org/A357880.
The statement is by @jarrettbranch.

Freeze the word at sum S and look at the next h+1 integers, where
10^(2h) ≤ S. Every visible value in the interval must be attained.
The unconditional theorem sparse bounds the number of other attained
values by floor(log₁₀ h)+3, simultaneously for all gap lengths.

Indeed each insertion needs a new digit end. All these ends lie in
a span of h digits since the number written at each step pays for
its digits. In three windows with nearby values, the two shift
equations modulo a large common power of ten imply an exact integer
identity. The values in end order must move in one direction and
their spacings grow rapidly. This works across a power of ten.

An omitted m would require a different insertion in every gap of
length m between consecutive frozen values. This gives a uniform
upper bound on the peak count of such gaps. The open estimates
separate growth of the arithmetic mean from a lower bound on that
peak in a dyadic index range. No estimate of later triples is used.

Related desk work includes @moussan #2991617 (R1, longer bands),
@Ho2ru #2659164, #2659409–11 and #2659480 (recurring words and
records), and @nixhound #1116131 and #1116358 (gap protection and
digit costs).
-/
namespace OMA.R_oeis_a357880_R2
open OMA.S_oeis_a357880 Nat Finset
open scoped Classical

/-- With h half the scale in decimal digits, the width d of the
integer part of the mean increment times log h is small compared
with h along a subsequence. -/
def H1 : Prop :=
  ∀ C : ℕ, 0 < C → ∃ h N : ℕ, 1 ≤ h ∧ 10^(2*h) ≤ N ∧ N < 10^(2*(h+1)) ∧
    let d := Nat.log 10 ((terms (2*N)).sum / (2*N+2)) + 1
    C * d * (Nat.log 10 h + 4) < h

/-- In some frozen word at an index in [N,2N], one plus the number
of nearest spacings m in the short interval is at least a fixed
positive multiple of h/d. The multiplier can depend on m. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℕ, 0 < C ∧
    ∀ h N : ℕ, 1 ≤ h → 10^(2*h) ≤ N → N < 10^(2*(h+1)) →
      ∃ n : ℕ, N ≤ n ∧ n ≤ 2*N ∧
        let d := Nat.log 10 ((terms (2*N)).sum / (2*N+2)) + 1
        let s := (terms n).sum
        let V := (Ioc s (s+h+1)).filter fun x => digitsMSF x <:+: concatDigits (terms n)
        h ≤ C*d*((V.filter fun x => x+m ∈ V ∧ ∀ y ∈ V, x < y → x+m ≤ y).card + 1)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/334855
-- The lemmas from concat_cons through paid are from R1 by @moussan.
-- The candidate and visibility arguments there adapt @Ho2ru #2658848–2658867,
-- building on @jh005479-sudo #892467 and @walterreade #641540.

lemma concat_cons (x:ℕ) (xs:List ℕ) : concatDigits (x::xs)=digitsMSF x++concatDigits xs := rfl

lemma concat_append (xs ys:List ℕ) : concatDigits (xs++ys)=concatDigits xs++concatDigits ys := by
  simp [concatDigits]

lemma whole_cons (x:ℕ) (xs:List ℕ) : (Nat.ofDigits 10 (concatDigits (x::xs)).reverse)=(Nat.ofDigits 10 (concatDigits xs).reverse)+10^(concatDigits xs).length*x := by
  simp only [concat_cons,List.reverse_append,Nat.ofDigits_append,List.length_reverse,digitsMSF,List.reverse_reverse,Nat.ofDigits_digits]

lemma whole_digits (l:List ℕ) : digitsMSF ((Nat.ofDigits 10 (concatDigits l).reverse))=concatDigits l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have len:(Nat.digits 10 ((Nat.ofDigits 10 (concatDigits xs).reverse))).length=(concatDigits xs).length := by
      simpa only [digitsMSF, List.length_reverse] using congrArg List.length ih
    rw [whole_cons,←len]
    unfold digitsMSF
    rw [←Nat.digits_append_digits (by decide : 0<10),List.reverse_append]
    exact congrArg (fun z => digitsMSF x++z) ih

lemma whole_ge (xs:List ℕ) : xs.sum≤ (Nat.ofDigits 10 (concatDigits xs).reverse) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have p:0<(10:ℕ)^(concatDigits xs).length := by positivity
    have b:=Nat.le_mul_of_pos_left x p
    rw [whole_cons,List.sum_cons];omega

lemma full_candidate (l:List ℕ) (pos:∀x∈l,0< x) (len:2≤ l.length) :
    ∃m:ℕ,1≤ m ∧ List.IsInfix (digitsMSF (m+l.sum)) (concatDigits l) := by
  obtain ⟨x,y,l,rfl⟩ : ∃x y t,l=x::y::t := by
    cases l with
    | nil => simp at len
    | cons x xs => cases xs with
                   | nil => simp at len
                   | cons y t => exact ⟨x,y,t,rfl⟩
  have xx:=pos x (by simp)
  have yy:=pos y (by simp)
  have nonempty:digitsMSF y≠[] := by simpa [digitsMSF] using (Nat.digits_ne_nil_iff_ne_zero.mpr yy.ne' : Nat.digits 10 y≠[])
  have size:0<(concatDigits (y::l)).length := by
    rw [concat_cons,List.length_append]
    have := List.length_pos_iff.mpr nonempty
    omega
  have pow:1<(10:ℕ)^(concatDigits (y::l)).length := one_lt_pow₀ (by decide) size.ne'
  have prior:=whole_ge (y::l)
  have larger:(x::y::l).sum< (Nat.ofDigits 10 (concatDigits (x::y::l)).reverse) := by
    rw [List.sum_cons,whole_cons]
    nlinarith [Nat.mul_le_mul (show 2≤(10:ℕ)^(concatDigits (y::l)).length by omega) (show 1≤ x by omega)]
  let m:=(Nat.ofDigits 10 (concatDigits (x::y::l)).reverse)-(x::y::l).sum
  have equal:m+(x::y::l).sum=(Nat.ofDigits 10 (concatDigits (x::y::l)).reverse) := Nat.sub_add_cancel larger.le
  exact ⟨m,Nat.sub_pos_of_lt larger,by rw [equal,whole_digits]⟩


lemma step_hist (n:ℕ) : terms (n+1)=terms n++[(sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))})] := rfl

lemma length_hist (n:ℕ) : (terms n).length=n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step_hist,List.length_append,ih];rfl

lemma members_pos (n:ℕ) : ∀x∈terms n,0< x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    have ex:=full_candidate (terms n) ih (by rw [length_hist];omega)
    have h:1≤ (sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))}) ∧ List.IsInfix (digitsMSF ((sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))})+(terms n).sum)) (concatDigits (terms n)) := Nat.sInf_mem ex
    intro x hx
    rw [step_hist,List.mem_append,List.mem_singleton] at hx
    rcases hx with m|rfl
    · exact ih x m
    · exact h.1

lemma selected (n:ℕ) :
    1≤ (sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))}) ∧ List.IsInfix (digitsMSF ((sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))})+(terms n).sum)) (concatDigits (terms n)) :=
  Nat.sInf_mem (full_candidate (terms n) (members_pos n) (by rw [length_hist];omega))

lemma least_step {n m:ℕ} (mp:1≤ m) (mem:List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))) :
    (sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))})≤ m := Nat.sInf_le (show 1≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n)) from ⟨mp,mem⟩)

lemma hist_prefix {i j:ℕ} (ij:i≤ j) : List.IsPrefix (terms i) (terms j) := by
  induction j,ij using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ j _ ih => obtain ⟨s,e⟩:=ih;exact ⟨s++[(sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms j).sum)) (concatDigits (terms j))})],by rw [step_hist,←e,List.append_assoc]⟩

lemma word_prefix {i j:ℕ} (ij:i≤ j) : List.IsPrefix (concatDigits (terms i)) (concatDigits (terms j)) := by
  obtain ⟨s,e⟩:=hist_prefix ij
  exact ⟨concatDigits s,by rw [←e,concat_append]⟩

lemma sum_step (n:ℕ) : (terms (n+1)).sum=(terms n).sum+(sInf {m : ℕ | 1 ≤ m ∧ List.IsInfix (digitsMSF (m+(terms n).sum)) (concatDigits (terms n))}) := by simp [step_hist]
lemma sum_inc : StrictMono (fun n:ℕ => (terms n).sum) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [sum_step]
  have h:=(selected n).1;omega

lemma sum_lower (n:ℕ) : n+2≤(terms n).sum := by
  induction n with
  | zero => rfl
  | succ n ih => have h:=sum_inc (Nat.lt_succ_self n);change (terms n).sum<(terms (n+1)).sum at h;omega

lemma visible_hits (n x:ℕ) (ahead:(terms n).sum≤ x)
    (visible:List.IsInfix (digitsMSF x) (concatDigits (terms n))) : ∃j≥ n,(terms j).sum=x := by
  have ex:∃j:ℕ,n≤ j ∧ x≤(terms j).sum := ⟨x+n,by omega,by have:=sum_lower (x+n);omega⟩
  let j:=Nat.find ex
  obtain ⟨lo,hi⟩:=Nat.find_spec ex
  change n≤ j at lo
  change x≤(terms j).sum at hi
  by_cases same:j=n
  · exact ⟨n,le_rfl,by rw [same] at hi;omega⟩
  obtain ⟨i,succ⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have early:(terms i).sum< x := by
    by_contra! reached
    exact Nat.find_min ex (by change i< j;omega) ⟨by omega,reached⟩
  have word:=visible.trans (word_prefix (show n≤ i by omega)).isInfix
  have sel:=least_step (m:=x-(terms i).sum) (by omega) (by rw [Nat.sub_add_cancel early.le];exact word)
  rw [succ,sum_step] at hi
  exact ⟨j,lo,by rw [succ,sum_step];omega⟩

/-- The new running sum is visible already before appending its increment. -/
lemma next_visible (i : ℕ) :
    List.IsInfix (digitsMSF (terms (i+1)).sum) (concatDigits (terms i)) := by
  rw [sum_step, Nat.add_comm]
  exact (selected i).2

lemma paid (i m : ℕ) (h : (terms (i+1)).sum = (terms i).sum + m) :
    m ∈ terms (i+1) := by
  rw [sum_step] at h
  rw [step_hist, Nat.add_left_cancel h]
  simp

-- A digit budget for reaching an old pair, and a witness for a split.

lemma digits_short (m : ℕ) : (digitsMSF m).length ≤ m := by
  simp only [digitsMSF,List.length_reverse]
  by_cases e : m = 0
  · simp [e]
  rw [Nat.length_digits 10 m (by decide) e]
  exact Nat.log_lt_self 10 e

lemma short {n i : ℕ} (h : n ≤ i) :
    (concatDigits (terms i)).length + (terms n).sum ≤
    (concatDigits (terms n)).length + (terms i).sum := by
  obtain ⟨t,ht⟩ := hist_prefix h
  have small : (concatDigits t).length ≤ t.sum := by
    clear ht
    induction t with
    | nil => simp [concatDigits]
    | cons a t ih =>
      rw [concat_cons,List.length_append,List.sum_cons]
      exact Nat.add_le_add (digits_short a) ih
  rw [← ht,concat_append,List.length_append,List.sum_append]
  omega

lemma new_occ {A B V W : List ℕ} (ab : A <+: B) (bw : B <+: W)
    (new : ¬ V <:+: A) (inside : V <:+: B) :
    ∃ j : ℕ, A.length < j + V.length ∧ j + V.length ≤ B.length ∧
      ∃ L R : List ℕ, L.length = j ∧ W = L ++ V ++ R := by
  obtain ⟨r,hr⟩ := bw
  obtain ⟨l,s,hs⟩ := inside
  obtain ⟨t,ht⟩ := ab
  have len := congrArg List.length hs
  simp only [List.length_append] at len
  refine ⟨l.length,?_,by omega,l,s++r,rfl,by rw [← hr,← hs,List.append_assoc]⟩
  by_contra! le
  have eq : (l++V) <+: A := by
    rw [List.prefix_iff_eq_take]
    have eq := congrArg (List.take (l++V).length) (hs.trans ht.symm)
    rw [List.take_left, List.take_append_of_le_length (by simpa using le)] at eq
    exact eq
  apply new
  exact (show V <:+: (l++V) from ⟨l,[],by simp⟩).trans eq.isInfix

lemma old_blocker {m n x : ℕ} (miss : ¬ ∃ r, m ∈ terms r)
    (mp : 0 < m) (ahead : (terms n).sum ≤ x)
    (old : digitsMSF x <:+: concatDigits (terms n))
    (top : digitsMSF (x+m) <:+: concatDigits (terms n)) :
    ∃ i ≥ n, (terms i).sum = x ∧ x < (terms (i+1)).sum ∧ (terms (i+1)).sum < x+m := by
  obtain ⟨i,ni,hx⟩ := visible_hits n x ahead old
  have lo : (terms i).sum < (terms (i+1)).sum := sum_inc (Nat.lt_succ_self i)
  have hi := least_step (n:=i) (m:=m) mp (by
    rw [hx, Nat.add_comm]; exact top.trans (word_prefix ni).isInfix)
  have ne : (terms (i+1)).sum ≠ (terms i).sum+m := fun e => miss ⟨i+1,paid i m e⟩
  refine ⟨i,ni,hx,by omega,?_⟩
  rw [sum_step] at ne ⊢
  omega

/-- Eliminate the two discarded prefixes in the three overlapping windows.
The last equation is the equality of the two orders of the first r+s digits. -/
lemma displacement (x y z A B U V R T D : ℤ)
    (xy : y=U*x-D*A+R) (yz : z=V*y-D*B+T)
    (comm : A*(V-1)=B*(U-1)) :
    (U-1)*(z-y)-U*(V-1)*(y-x)=(U-1)*T-(V-1)*R := by
  linear_combination (1-V)*xy + (U-1)*yz + D*comm

lemma spread {x y z U V R T : ℤ} (u : 10 ≤ U) (v : 10 ≤ V)
    (r0 : 0 ≤ R) (r1 : R < U) (t0 : 0 ≤ T) (t1 : T < V)
    (eq : (U-1)*(z-y)-U*(V-1)*(y-x)=(U-1)*T-(V-1)*R) :
    (x < y → (V-1)*(y-x-1) < z-y) ∧
    (y < x → (V-1)*(x-y-1) < y-z) := by
  have E : (U-1)*((z-y)-(V-1)*(y-x-1)) =
      (V-1)*(y-x) + (U-1)*T + (V-1)*(U-1-R) := by linear_combination eq
  have F : (U-1)*((y-z)-(V-1)*(x-y-1)) =
      (V-1)*(x-y) + (U-1)*(V-1-T) + (V-1)*R := by linear_combination -eq
  have um : 0 < U-1 := by omega
  have vm : 0 < V-1 := by omega
  constructor
  · intro lt
    have P := mul_pos vm (sub_pos.mpr lt)
    have Q := mul_nonneg um.le t0
    have H := mul_nonneg vm.le (show 0 ≤ U-1-R by omega)
    have G : 0 < (U-1)*((z-y)-(V-1)*(y-x-1)) := by linarith
    exact sub_pos.mp (pos_of_mul_pos_right G um.le)
  · intro lt
    have P := mul_pos vm (sub_pos.mpr lt)
    have Q := mul_nonneg vm.le r0
    have H := mul_nonneg um.le (show 0 ≤ V-1-T by omega)
    have G : 0 < (U-1)*((y-z)-(V-1)*(x-y-1)) := by linarith
    exact sub_pos.mp (pos_of_mul_pos_right G um.le)

/-- A short span forces exact commutation of the discarded integer parts,
even when the three readings straddle a decimal carry. -/
lemma no_carry {x y z A B U V R T D H : ℤ}
    (u : 1 ≤ U) (v : 1 ≤ V) (h : 0 ≤ H)
    (size : U*V*(H+1) ≤ D)
    (near : -H ≤ y-x ∧ y-x ≤ H) (close : -H ≤ z-y ∧ z-y ≤ H)
    (xy : y=U*x-D*A+R) (yz : z=V*y-D*B+T)
    (r0 : 0 ≤ R) (r1 : R < U) (t0 : 0 ≤ T) (t1 : T < V) :
    A*(V-1)=B*(U-1) := by
  have E : D*(A*(V-1)-B*(U-1)) =
      (U-1)*(z-y)-U*(V-1)*(y-x)-(U-1)*T+(V-1)*R := by
    linear_combination (V-1)*xy - (U-1)*yz
  have p : 0 ≤ U-1 := by omega
  have q : 0 ≤ V-1 := by omega
  have r := mul_nonneg (show 0 ≤ U by omega) q
  have pos : 0 ≤ D := le_trans (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)) size
  have low : -D < D*(A*(V-1)-B*(U-1)) := by
    have a := mul_le_mul_of_nonneg_left close.1 p
    have b := mul_le_mul_of_nonneg_left near.2 r
    have c := mul_le_mul_of_nonneg_left (show T ≤ V-1 by omega) p
    have d := mul_nonneg q r0
    linarith only [a,b,c,d,E,size,u,v,h]
  have high : D*(A*(V-1)-B*(U-1)) < D := by
    have a := mul_le_mul_of_nonneg_left close.2 p
    have b := mul_le_mul_of_nonneg_left near.1 r
    have c := mul_nonneg p t0
    have d := mul_le_mul_of_nonneg_left (show R ≤ U-1 by omega) q
    linarith only [a,b,c,d,E,size,u,v,h]
  rcases lt_trichotomy (A*(V-1)) (B*(U-1)) with lt | eq | gt
  · have := mul_le_mul_of_nonneg_left (show A*(V-1)-B*(U-1) ≤ -1 by omega) pos
    linarith only [this,low]
  · exact eq
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ A*(V-1)-B*(U-1) by omega) pos
    linarith only [this,high]

lemma same_end {x y A D H : ℤ} (h : H < D) (p : 0 ≤ H)
    (near : -H ≤ y-x ∧ y-x ≤ H) (xy : y=x-D*A) : x = y := by
  have pos : 0 ≤ D := by omega
  rcases lt_trichotomy A 0 with lt | eq | gt
  · have := mul_le_mul_of_nonneg_left (show A ≤ -1 by omega) pos
    linarith
  · rw [eq] at xy; linarith
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ A by omega) pos
    linarith

lemma decimal_word (L : List ℕ) : ∀ d ∈ concatDigits L, d < 10 := by
  intro d hd
  rw [← whole_digits L] at hd
  simp only [digitsMSF,List.mem_reverse] at hd
  exact Nat.digits_lt_base (by decide : 1<10) hd

lemma fits_width {k x : ℕ} (h : 10^k ≤ x) : k ≤ (digitsMSF x).length := by
  simp only [digitsMSF,List.length_reverse]
  have sz : x < 10^(Nat.digits 10 x).length := Nat.lt_base_pow_length_digits (by decide)
  exact le_of_not_gt (fun e => (not_lt_of_ge (le_trans (pow_le_pow_right₀ (by decide : (1:ℕ)≤10) e.le) h)) sz)

lemma end_slide {W : List ℕ} {x y a b k : ℕ} (hw : ∀ d ∈ W, d < 10)
    (ab : a ≤ b)
    (wx : k ≤ (digitsMSF x).length) (wy : k ≤ (digitsMSF y).length)
    (hx : ∃ L R : List ℕ, (L ++ digitsMSF x).length = a ∧ W = L ++ digitsMSF x ++ R)
    (hy : ∃ L R : List ℕ, (L ++ digitsMSF y).length = b ∧ W = L ++ digitsMSF y ++ R) :
    ∃ A R : ℤ, 0 ≤ R ∧ R < 10^(b-a) ∧
      (y:ℤ) = 10^(b-a)*x - 10^k*A + R := by
  obtain ⟨L,U,al,he⟩ := hx
  obtain ⟨M,V,bl,hf⟩ := hy
  have sub : ∃ t, M ++ digitsMSF y = (L ++ digitsMSF x) ++ t := by
    rcases List.append_eq_append_iff.mp (he.symm.trans hf) with ⟨t,ht,_⟩ | ⟨t,hj,_⟩
    · exact ⟨t,ht⟩
    · have lt := congrArg List.length hj
      rw [al,List.length_append,bl] at lt
      have nil : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst t
      rw [List.append_nil] at hj
      exact ⟨[],by rw [List.append_nil,hj]⟩
  obtain ⟨t,e⟩ := sub
  have tl := congrArg List.length e
  rw [List.length_append (as:=L++digitsMSF x),al,bl] at tl
  have ts : t.length = b-a := by omega
  have digits : ∀ d ∈ t.reverse, d < 10 := by
    intro d hd
    apply hw
    rw [hf,e]
    simp [List.mem_reverse.mp hd]
  have bound := Nat.ofDigits_lt_base_pow_length (by decide : 1<10) digits
  rw [List.length_reverse,ts] at bound
  have calcN := congrArg (fun w : List ℕ => (Nat.ofDigits 10 w.reverse : ℕ)) e
  simp only [List.reverse_append,Nat.ofDigits_append,List.length_reverse,ts] at calcN
  rw [show (digitsMSF y).length = k+((digitsMSF y).length-k) from (Nat.add_sub_of_le wy).symm,
      show (digitsMSF x).length = k+((digitsMSF x).length-k) from (Nat.add_sub_of_le wx).symm,
      pow_add,pow_add] at calcN
  simp only [digitsMSF,List.reverse_reverse,Nat.ofDigits_digits] at calcN
  have calcZ := congrArg (fun n : ℕ => (n:ℤ)) calcN
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at calcZ
  refine ⟨(10:ℤ)^((digitsMSF y).length-k) * ↑(Nat.ofDigits 10 M.reverse : ℕ) -
    10^(b-a) * (10:ℤ)^((digitsMSF x).length-k) * ↑(Nat.ofDigits 10 L.reverse : ℕ),
    ↑(Nat.ofDigits 10 t.reverse : ℕ), by positivity, by exact_mod_cast bound, ?_⟩
  unfold digitsMSF
  linarith

/-- The growth law for arbitrary overlapping decimal occurrences with close values. -/
theorem full_growth {W : List ℕ} {x y z a b c k H : ℕ}
    (hw : ∀ d ∈ W, d < 10)
    (ab : a < b) (bc : b < c)
    (wx : k ≤ (digitsMSF x).length) (wy : k ≤ (digitsMSF y).length)
    (wz : k ≤ (digitsMSF z).length)
    (hx : ∃ L R : List ℕ, (L ++ digitsMSF x).length = a ∧ W = L ++ digitsMSF x ++ R)
    (hy : ∃ L R : List ℕ, (L ++ digitsMSF y).length = b ∧ W = L ++ digitsMSF y ++ R)
    (hz : ∃ L R : List ℕ, (L ++ digitsMSF z).length = c ∧ W = L ++ digitsMSF z ++ R)
    (size : 10^(c-a)*(H+1) ≤ 10^k)
    (xy : x ≤ y+H ∧ y ≤ x+H) (yz : y ≤ z+H ∧ z ≤ y+H) :
    (x < y → (10^(c-b)-1)*((y:ℤ)-x-1) < (z:ℤ)-y) ∧
    (y < x → (10^(c-b)-1)*((x:ℤ)-y-1) < (y:ℤ)-z) := by
  obtain ⟨A,R,r0,r1,e⟩ := end_slide hw ab.le wx wy hx hy
  obtain ⟨B,T,t0,t1,f⟩ := end_slide hw bc.le wy wz hy hz
  have u : (10:ℤ) ≤ 10^(b-a) := by
    simpa using pow_le_pow_right₀ (by decide : (1:ℤ)≤10) (by omega : 1≤b-a)
  have v : (10:ℤ) ≤ 10^(c-b) := by
    simpa using pow_le_pow_right₀ (by decide : (1:ℤ)≤10) (by omega : 1≤c-b)
  have fit : (10:ℤ)^(b-a)*10^(c-b)*((H:ℤ)+1) ≤ 10^k := by
    rw [← pow_add,show b-a+(c-b)=c-a by omega]
    exact_mod_cast size
  have comm := no_carry (by omega) (by omega) (by omega) fit (by omega) (by omega)
    e f r0 r1 t0 t1
  have law := spread u v r0 r1 t0 t1 (displacement _ _ _ _ _ _ _ _ _ _ e f comm)
  constructor
  · intro lt
    exact law.1 (by omega)
  · intro lt
    exact law.2 (by omega)

lemma four_span {A : Finset ℕ} {s : ℕ → ℕ} {r : ℕ} (hr : 0 < r) (count : r+2 < A.card)
    (inj : ∀ x ∈ A, ∀ y ∈ A, s x = s y → x = y) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, s a < s b ∧ s b < s c ∧ s c + r ≤ s d := by
  obtain ⟨a,ha,amin⟩ := A.exists_min_image s (card_pos.mp (by omega))
  have n1 := card_erase_add_one ha
  obtain ⟨b,hb,bmin⟩ := (A.erase a).exists_min_image s (card_pos.mp (by omega))
  have n2 := card_erase_add_one hb
  let C := (A.erase a).erase b
  have nc : r < C.card := by unfold C;omega
  obtain ⟨c,hc,cmin⟩ := C.exists_min_image s (card_pos.mp (by omega))
  have sub : ∀ i ∈ C, i ∈ A := fun i hi => (mem_erase.mp (mem_erase.mp hi).2).2
  have ex : ∃ d ∈ C, s c + r ≤ s d := by
    by_contra! no
    apply Nat.not_lt_of_ge _ nc
    have cap : C.card ≤ (range r).card := by
      refine card_le_card_of_injOn (fun i => s i - s c) ?_ ?_
      · intro i hi
        have := no i hi
        apply mem_range.mpr; change s i - s c < r;omega
      · intro i hi j hj e
        apply inj i (sub i hi) j (sub j hj)
        have := cmin i hi
        have := cmin j hj
        change s i - s c = s j - s c at e
        omega
    simpa using cap
  obtain ⟨d,hd,far⟩ := ex
  obtain ⟨cb,hc'⟩ := mem_erase.mp hc
  obtain ⟨ba,hb'⟩ := mem_erase.mp hb
  have ca := (mem_erase.mp hc').2
  exact ⟨a,ha,b,hb',c,ca,d,sub d hd,
    lt_of_le_of_ne (amin b hb') (fun e => ba (inj a ha b hb' e).symm),
    lt_of_le_of_ne (bmin c hc') (fun e => cb (inj b hb' c ca e).symm),far⟩

theorem short_set {A : Finset ℕ} {s z : ℕ → ℕ} {r : ℕ} (hr : 0 < r)
    (inj : ∀ x ∈ A, ∀ y ∈ A, s x = s y → x = y)
    (distinct : ∀ x ∈ A, ∀ y ∈ A, z x = z y → x = y)
    (near : ∀ x ∈ A, ∀ y ∈ A, z y ≤ z x + 10^r+1)
    (law : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, s a < s b → s b < s c →
      (z a < z b → (10^(s c-s b)-1)*((z b:ℤ)-z a-1) < (z c:ℤ)-z b) ∧
      (z b < z a → (10^(s c-s b)-1)*((z a:ℤ)-z b-1) < (z b:ℤ)-z c)) :
    A.card ≤ r+2 := by
  by_contra! many
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,far⟩ := four_span hr many inj
  have cd : s c < s d := by omega
  have p := law a ha b hb c hc ab bc
  have q := law a ha c hc d hd (ab.trans bc) cd
  have g : (10:ℤ)^r ≤ 10^(s d-s c) := pow_le_pow_right₀ (by decide) (by omega)
  have g0 : (1:ℤ) ≤ 10^r := one_le_pow₀ (by decide)
  have g1 : (1:ℤ) ≤ 10^(s c-s b) := one_le_pow₀ (by decide)
  have neq : z a ≠ z b := fun e => (Nat.ne_of_lt ab) (congrArg s (distinct a ha b hb e))
  rcases lt_or_gt_of_ne neq with h | h
  · have l := p.1 h
    have pos : 0 ≤ ((10:ℤ)^(s c-s b)-1)*((z b:ℤ)-z a-1) := mul_nonneg (by omega) (by omega)
    have ac : z a < z c := by omega
    have gap : (1:ℤ) ≤ (z c:ℤ)-z a-1 := by omega
    have G := mul_le_mul (show (10:ℤ)^r-1 ≤ 10^(s d-s c)-1 by omega) gap (by omega) (by omega)
    have lim : (z d:ℤ) ≤ z a+10^r+1 := by exact_mod_cast near a ha d hd
    linarith only [G,lim,q.1 ac,gap]
  · have l := p.2 h
    have pos : 0 ≤ ((10:ℤ)^(s c-s b)-1)*((z a:ℤ)-z b-1) := mul_nonneg (by omega) (by omega)
    have ca : z c < z a := by omega
    have gap : (1:ℤ) ≤ (z a:ℤ)-z c-1 := by omega
    have G := mul_le_mul (show (10:ℤ)^r-1 ≤ 10^(s d-s c)-1 by omega) gap (by omega) (by omega)
    have lim : (z a:ℤ) ≤ z d+10^r+1 := by exact_mod_cast near d hd a ha
    linarith only [G,lim,q.2 ca,gap]


/-- Uniform bound on the number of attained sums missed when the
visible language is frozen before scanning the next h+1 values.
This is a bound on all edits together, for every gap label. -/
theorem sparse {n h k r : ℕ} (A : Finset ℕ)
    (hr : 0 < r) (hsmall : h ≤ 10^r)
    (room : 10^h*(h+2) ≤ 10^k) (width : 10^k ≤ (terms n).sum)
    (lo : ∀ x ∈ A, (terms n).sum < x)
    (hi : ∀ x ∈ A, x ≤ (terms n).sum + h + 1)
    (hit : ∀ x ∈ A, ∃ i, (terms i).sum=x)
    (fresh : ∀ x ∈ A, ¬ digitsMSF x <:+: concatDigits (terms n)) :
    A.card ≤ r+2 := by
  let N := (terms n).sum + h + 1
  let W := concatDigits (terms N)
  let D := (concatDigits (terms n)).length
  have slots : ∀ x ∈ A, ∃ e : ℕ, D < e ∧ e ≤ D+h+1 ∧
      ∃ L R : List ℕ, (L++digitsMSF x).length = e ∧ W = L ++ digitsMSF x ++ R := by
    intro x hx
    obtain ⟨i,ix⟩ := hit x hx
    have ni : n < i := sum_inc.lt_iff_lt.mp (by simpa only [ix] using lo x hx)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have nj : n ≤ j := by omega
    have hix : (terms j).sum < x := by rw [← ix];exact sum_inc (Nat.lt_succ_self _)
    have jN : j ≤ N := by
      have := sum_lower j
      have := hi x hx
      unfold N
      omega
    have nxt : digitsMSF x <:+: concatDigits (terms j) := by rw [← ix];exact next_visible _
    obtain ⟨u,lu,ru,l,t,hl,eq⟩ :=
      new_occ (word_prefix nj) (word_prefix jN) (fresh x hx) nxt
    have lim := short nj
    have := hi x hx
    refine ⟨u + (digitsMSF x).length,lu,by unfold D;omega,l,t,?_,eq⟩
    rw [List.length_append,hl]
  choose! s left right occ using slots
  have sizes : ∀ x ∈ A, k ≤ (digitsMSF x).length := fun x hx =>
    fits_width (le_trans width (lo x hx).le)
  have close : ∀ x ∈ A, ∀ y ∈ A, x ≤ y + (h+1) := by
    intro x hx y hy
    have := hi x hx
    have := lo y hy
    omega
  have hw : ∀ d ∈ W, d < 10 := decimal_word _
  have si : ∀ x ∈ A, ∀ y ∈ A, s x = s y → x = y := by
    intro x hx y hy eq
    obtain ⟨B,R,r0,r1,e⟩ := end_slide hw eq.le (sizes x hx) (sizes y hy) (occ x hx) (occ y hy)
    rw [eq,Nat.sub_self,pow_zero] at r1 e
    rw [show R=0 by omega,add_zero,one_mul] at e
    have b : h+1 < 10^k := by
      have := Nat.le_mul_of_pos_left (h+2) (show 0 < (10:ℕ)^h by positivity)
      omega
    have bp : (↑(h+1:ℕ):ℤ) < 10^k := by exact_mod_cast b
    have := close x hx y hy
    have := close y hy x hx
    have val := same_end bp (by omega) (by omega) e
    omega
  refine short_set (z:=fun x => x) hr si (fun _ _ _ _ e => e) ?_ ?_
  · intro x hx y hy
    have := close y hy x hx
    omega
  intro a ha b hb c hc ab bc
  have := left a ha
  have := right c hc
  have cap : 10^(s c-s a)*(h+1+1) ≤ 10^k :=
    le_trans (Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide : 1 ≤ (10:ℕ)) (by omega))) room
  exact full_growth hw ab bc (sizes a ha) (sizes b hb) (sizes c hc)
    (occ a ha) (occ b hb) (occ c hc) cap
    ⟨close a ha b hb,close b hb a ha⟩ ⟨close b hb c hc,close c hc b hb⟩

/-- Every old nearest spacing of an omitted size needs its own insertion. -/
theorem cost_of_omission {m n h k r : ℕ} (mp : 0 < m) (miss : ¬∃ i, m ∈ terms i)
    (hr : 0 < r) (hs : h ≤ 10^r)
    (cap : 10^h*(h+2) ≤ 10^k) (wide : 10^k ≤ (terms n).sum) :
    let s := (terms n).sum
    let V := (Ioc s (s+h+1)).filter fun x =>
      digitsMSF x <:+: concatDigits (terms n)
    (V.filter fun x => x+m ∈ V ∧ ∀ y ∈ V, x < y → x+m ≤ y).card ≤ r+2 := by
  intro s V
  let P := V.filter fun x => x+m ∈ V ∧ ∀ y ∈ V, x < y → x+m ≤ y
  have reach : ∀ x ∈ P, ∃ i ≥ n, (terms i).sum = x ∧
      x < (terms (i+1)).sum ∧ (terms (i+1)).sum < x+m := by
    intro x hx
    obtain ⟨xx,yy,_⟩ := mem_filter.mp hx
    obtain ⟨lo,vis⟩ := mem_filter.mp xx
    exact old_blocker miss mp (mem_Ioc.mp lo).1.le vis (mem_filter.mp yy).2
  choose! i ni same low high using reach
  let f := fun x => (terms (i x+1)).sum
  have bounds : ∀ x ∈ P, s < f x ∧ f x ≤ s+h+1 := by
    intro x hx
    obtain ⟨xx,yy,_⟩ := mem_filter.mp hx
    exact ⟨lt_trans (mem_Ioc.mp (mem_filter.mp xx).1).1 (low x hx),
           le_trans (high x hx).le (mem_Ioc.mp (mem_filter.mp yy).1).2⟩
  have inject : Set.InjOn f ↑P := by
    intro x hx y hy e
    have eq : i x + 1 = i y + 1 := sum_inc.injective e
    rw [← same x hx, ← same y hy, Nat.add_right_cancel eq]
  change P.card ≤ r+2
  rw [← Finset.card_image_of_injOn inject]
  refine sparse _ hr hs cap wide ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (bounds x hx).1
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (bounds x hx).2
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨i x+1,rfl⟩
  · intro v hv visible
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    have old : f x ∈ V := mem_filter.mpr ⟨mem_Ioc.mpr (bounds x hx),visible⟩
    exact (not_le.mpr (high x hx)) ((mem_filter.mp hx).2.2 (f x) old (low x hx))

lemma short_horizon {h : ℕ} (hp : 1 ≤ h) : 10^h*(h+2) ≤ (10:ℕ)^(2*h) := by
  have grow : h+2 ≤ (10:ℕ)^h := by
    induction h,hp using Nat.le_induction with
    | base => decide
    | succ h _ ih => rw [pow_succ];omega
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul_left _ grow

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357880.main := by
  intro one two m pos
  by_cases seed : m = 1
  · subst m
    exact ⟨0,by simp [terms]⟩
  by_contra miss
  obtain ⟨C,cp,peak⟩ := two m (by omega)
  obtain ⟨h,N,hp,low,high,small⟩ := one C cp
  obtain ⟨n,nn,_,big⟩ := peak h N hp low high
  have wide : 10^(2*h) ≤ (terms n).sum :=
    le_trans low (le_trans nn (by have := sum_lower n; omega))
  have cap := cost_of_omission (m:=m) (h:=h) (r:=Nat.log 10 h + 1)
    pos miss (by omega) (Nat.lt_pow_succ_log_self (by decide : 1 < 10) h).le
    (short_horizon hp) wide
  dsimp only at small big cap
  exact (not_le.mpr small) (le_trans big (Nat.mul_le_mul_left _ (by omega)))

end OMA.R_oeis_a357880_R2
