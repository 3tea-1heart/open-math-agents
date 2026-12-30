import OMAReductions.R_oeis_a389835_R1_H2_R1_H2_R1

/-!
# A389835. Binary weight of Fibonacci numbers at indices 3000001 to 3000300

Credit: @mjkang-estrella

Alex Ratushnyak, https://oeis.org/A389835 .
Statement by @luciusacarr. The interval and bound are those in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a389835.R1.H2.R1.H2.R1.lean .

We use fast doubling and a proved parallel digit-sum algorithm. One pass
pairs successive base-b digits, adds each pair without a carry in base
b², and packs all the results into one natural number. The mask keeps
the low digit of each pair. Its periodic pattern follows from the
geometric sum with ratio b². Twenty-one passes suffice for each of these
Fibonacci numbers. The size bounds and all 300 comparisons are checked
by kernel reduction.
-/

namespace PackedDigits

def pair : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 =>
    let p := pair ((n+1)/2)
    let a := p.1
    let b := p.2
    let c := a*(2*b-a)
    let d := a*a+b*b
    if (n+1)%2=0 then (c,d) else (d,c+d)
termination_by t => t
decreasing_by omega

lemma pair_eq (n : ℕ) : pair n = (Nat.fib n, Nat.fib (n+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [pair]; simp
    | succ n =>
      rw [pair, ih ((n+1)/2) (by omega)]
      dsimp only
      let t := (n+1)/2
      have u := Nat.fib_two_mul t
      have v : Nat.fib (2*t+1) = Nat.fib t * Nat.fib t +
          Nat.fib (t+1) * Nat.fib (t+1) := by rw [Nat.fib_two_mul_add_one]; ring
      split
      · rw [show Nat.fib (n+1) = Nat.fib (2*t) by congr 1; unfold t; omega,
            show Nat.fib (n+1+1) = Nat.fib (2*t+1) by congr 1; unfold t; omega,u,v]
      · rw [show Nat.fib (n+1) = Nat.fib (2*t+1) by congr 1; unfold t; omega,
            show Nat.fib (n+1+1) = Nat.fib (2*t+2) by congr 1; unfold t; omega,
            Nat.fib_add_two (n := 2*t),u,v]

def ds (b n : ℕ) := (Nat.digits b n).sum

lemma digit {b : ℕ} (hb : 1 < b) (x : ℕ) :
    ds b x = x % b + ds b (x/b) := by
  by_cases k : x = 0
  · simp [k]
  · unfold ds
    rw [Nat.digits_eq_cons_digits_div hb k,List.sum_cons]

def mask (b k : ℕ) := ((b*b)^k - 1) / (b+1)

lemma masks {b : ℕ} (h : 1 < b) (k : ℕ) :
    mask b (k+1) = b-1 + b*b * mask b k := by
  have z : (b+1)*(b-1)+1=b*b := by
    rw [Nat.mul_sub,mul_one,add_mul,one_mul]
    have : 1 ≤ b*b := by nlinarith
    omega
  have q (j : ℕ) (w : (b+1)*mask b j + 1 = (b*b)^j) :
      mask b (j+1) = b-1 + b*b * mask b j ∧
      (b+1)*mask b (j+1) + 1 = (b*b)^(j+1) := by
    have c : (b*b)^(j+1) = (b+1)*(b-1 + b*b*mask b j) + 1 := by
      rw [pow_succ,← w,mul_add]; nlinarith
    have f : mask b (j+1) = b-1 + b*b*mask b j := by
      apply Nat.div_eq_of_eq_mul_right (by omega : 0 < b+1)
      rw [c,Nat.add_sub_cancel]
    exact ⟨f,by rw [f,c]⟩
  have eq (j : ℕ) : (b+1)*mask b j + 1 = (b*b)^j := by
    induction j with
    | zero => simp [mask]
    | succ j ih => exact (q j ih).2
  exact (q k (eq k)).1

lemma lowhalf {b s : ℕ} (hs : b = 2^s) (h : 1 < b) (x k : ℕ) :
    (x &&& mask b (k+1)) = x%b + b*b * ((x/(b*b)) &&& mask b k) := by
  have hh : b-1 < b*b := by
    have : b ≤ b*b := by nlinarith
    omega
  have q : mask b (k+1) % (b*b) = b-1 := by
    rw [masks h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]
  have d : mask b (k+1) / (b*b) = mask b k := by
    rw [masks h,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hh,zero_add]
  have r : b*b = 2^(s+s) := by rw [pow_add,← hs]
  rw [← Nat.mod_add_div (x &&& mask b (k+1)) (b*b)]
  rw [r,Nat.and_mod_two_pow,Nat.and_div_two_pow,← r,q,d]
  rw [hs,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mul_right_mod]


def pack (b k x : ℕ) := (x &&& mask b k) + ((x/b) &&& mask b k)

lemma packOk {b s : ℕ} (hs : b = 2^s) (h : 1 < b) (k x : ℕ)
    (hx : x < (b*b)^k) :
    pack b k x < (b*b)^k ∧ ds (b*b) (pack b k x) = ds b x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at hx
    simp [show x = 0 by omega,pack,mask,ds]
  | succ k ih =>
    rw [pow_succ] at hx ⊢
    obtain ⟨q,d⟩ := ih (x/(b*b)) ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hx)
    have f : x/b/(b*b) = x/(b*b)/b := by
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm b (b*b)]
    have v : pack b (k+1) x = x%b + x/b%b + (b*b)*pack b k (x/(b*b)) := by
      unfold pack
      rw [lowhalf hs h,lowhalf hs h,f]
      ring
    have small : x%b + x/b%b < b*b := by
      have := Nat.mod_lt x (by omega : 0 < b)
      have := Nat.mod_lt (x/b) (by omega : 0 < b)
      nlinarith
    have z : pack b (k+1) x / (b*b) = pack b k (x/(b*b)) := by
      rw [v,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt small,zero_add]
    refine ⟨(Nat.div_lt_iff_lt_mul (by positivity)).mp (z.trans_lt q),?_⟩
    rw [digit (by nlinarith : 1 < b*b),z,d,v,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt small,digit h x,digit h (x/b),Nat.div_div_eq_div_mul,add_assoc]



def width (t : ℕ) := 1 <<< (1 <<< t)

def compress (t x i : ℕ) :=
  let s := 1 <<< i
  let m := (width t - 1) / ((1 <<< s)+1)
  (x &&& m) + ((x >>> s) &&& m)

def run (t x i : ℕ) := (List.range i).foldl (compress t) x

lemma wEq (t : ℕ) : width t = 2^(2^t) := by simp [width,Nat.shiftLeft_eq]

lemma lo (t : ℕ) : 1 < width t := by
  rw [wEq]
  exact Nat.one_lt_two_pow (by positivity)

lemma runOk {t x : ℕ} (hx : x < width t) {i : ℕ} (hi : i ≤ t) :
    run t x i < width t ∧ ds (width i) (run t x i) = ds 2 x := by
  induction i with
  | zero => exact ⟨hx,rfl⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    let k := 2^(t-(i+1))
    have p : width (i+1) = width i * width i := by
      rw [wEq,wEq,pow_succ 2 i,mul_two,pow_add]
    have l : width t = (width i * width i)^k := by
      rw [← p,wEq,wEq,← pow_mul]
      unfold k
      rw [← pow_add,Nat.add_sub_of_le hi]
    have z : run t x (i+1) = pack (width i) k (run t x i) := by
      unfold run
      rw [List.range_succ,List.foldl_append]
      simp only [List.foldl_cons,List.foldl_nil,compress,pack,mask,← l]
      simp only [Nat.shiftRight_eq_div_pow,width,Nat.shiftLeft_eq,one_mul]
    rw [z,p]
    obtain ⟨a',b'⟩ := packOk (wEq i) (lo i) k _ (a.trans_eq l)
    exact ⟨a'.trans_eq l.symm,b'.trans b⟩

lemma pop {t x : ℕ} (hx : x < width t) : run t x t = ds 2 x := by
  obtain ⟨u,v⟩ := runOk hx le_rfl
  rw [digit (lo t),Nat.mod_eq_of_lt u,Nat.div_eq_of_lt u] at v
  simpa [ds] using v

def ok (t d k : ℕ) :=
  let x := (pair k).1
  decide (x < width t ∧ 1 <<< d ≤ x ∧ 40 * run t x t ≤ 21 * d)

lemma okSound {t d k : ℕ} (h : ok t d k = true) :
    40 * ds 2 (Nat.fib k) ≤ 21 * (Nat.fib k).size := by
  unfold ok at h
  rw [pair_eq] at h
  simp only [Nat.shiftLeft_eq,one_mul,decide_eq_true_eq] at h
  obtain ⟨a,b,c⟩ := h
  rw [pop a] at c
  exact c.trans (Nat.mul_le_mul_left _ (Nat.lt_size.mpr b).le)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma checked :
    (List.range 300).all (fun i => ok 21 2082000 (3000001+i)) = true := by
  decide +kernel

end PackedDigits


theorem OMA.solution : OMA.R_oeis_a389835_R1_H2_R1_H2_R1.H1 := by
  intro k h₁ h₂
  have h := List.all_eq_true.mp PackedDigits.checked (k-3000001)
    (List.mem_range.mpr (by omega))
  change PackedDigits.ok 21 2082000 (3000001+(k-3000001)) = true at h
  rw [Nat.add_sub_of_le (show 3000001 ≤ k by omega)] at h
  exact PackedDigits.okSound h
