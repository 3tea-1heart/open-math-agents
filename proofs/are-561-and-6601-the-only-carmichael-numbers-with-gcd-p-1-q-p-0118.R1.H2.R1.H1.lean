import OMAReductions.R_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118_R1_H2_R1

-- Step are-561-and-6601-the-only-carmichael-numbers-with-gcd-p-1-q-p-0118.R1.H2.R1.H1
-- Credit: @notnotnotnoone
-- Reuses the Su telescoping framework from R1.H2.R1.H2 by @qizhihuanying.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/are-561-and-6601-the-only-carmichael-numbers-with-gcd-p-1-q-p-0118.R1.H2.R1.H2.lean (via LTS Wiki)
-- Statement by @cenyejinxi. Parent split by @PaulClark4AWC.
-- Recursion suggested in the public notes by @Harry-Jing.

/-!
For exactly 5 distinct prime factors there is no bound on n in the hypothesis.
Write p_i = 2 d_i + 1. Pairwise coprimality of the d_i gives n = 2 m ∏ d_i + 1.
For a prefix with prime product P and half-factor product D, let r be the
remaining count, A = 2^(r-2) P and g = m D - 2 A. For r ≥ 2, the next
half-factor x satisfies A < g x < r A by a telescoping product inequality.
This reduces the fixed count to finite arithmetic (e = false, r = 3). The last
pair satisfies the endpoint divisibility, coprimality and small-prime gate test.
The certificates split the final progression into 64 residue classes. The Lean
kernel checks every class.
-/

namespace Su
open Finset

def pp (s : Finset ℕ) := ∏ x ∈ s, (2*x+1)
def dd (s : Finset ℕ) := ∏ x ∈ s, x

@[simp] theorem pp_empty : pp ∅ = 1 := by simp [pp]
@[simp] theorem dd_empty : dd ∅ = 1 := by simp [dd]
theorem pp_ins {a : ℕ} {s : Finset ℕ} (h : a ∉ s) :
    pp (insert a s) = (2*a+1) * pp s := prod_insert h
theorem dd_ins {a : ℕ} {s : Finset ℕ} (h : a ∉ s) :
    dd (insert a s) = a * dd s := prod_insert h

structure Good (s : Finset ℕ) : Prop where
  primes : ∀ a ∈ s, Nat.Prime (2*a+1)
  pairwise : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a.Coprime b

theorem Good.pos {s : Finset ℕ} (hg : Good s) {a : ℕ} (ha : a ∈ s) : 0 < a := by
  have := (hg.primes a ha).two_le
  omega

theorem Good.sub {s t : Finset ℕ} (hg : Good s) (h : t ⊆ s) : Good t :=
  ⟨fun a ha => hg.primes a (h ha), fun a ha b hb => hg.pairwise a (h ha) b (h hb)⟩

theorem Good.product_dvd {s : Finset ℕ} (hg : Good s)
    {n : ℕ} (hn : ∀ a ∈ s, a ∣ n) : dd s ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have he := hg.sub (subset_insert a s)
    have hu : a.Coprime (dd s) := Nat.Coprime.prod_right fun b hb =>
      hg.pairwise a (mem_insert_self _ _) b (mem_insert_of_mem hb)
        (by rintro rfl; contradiction)
    rw [dd_ins ha]
    exact hu.mul_dvd_of_dvd_of_dvd (hn _ (mem_insert_self _ _))
      (ih he (fun b hb => hn _ (mem_insert_of_mem hb)))

theorem extract {n : ℕ} (hsq : Squarefree n) (ho : Odd n)
    (hd : ∀ p ∈ n.primeFactors, p-1 ∣ n-1)
    (hc : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
      Nat.gcd (p-1) (q-1) = 2) :
    ∃ (s : Finset ℕ) (m : ℕ), s.card = n.primeFactors.card ∧ Good s ∧
      n = pp s ∧ pp s = 2*m*dd s + 1 := by
  have oddp (p : ℕ) (h : p ∈ n.primeFactors) : 2 * (p/2) + 1 = p := by
    have := Nat.odd_iff.mp (Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors h))
    omega
  let s := n.primeFactors.image fun p => p/2
  have inj : Set.InjOn (fun p : ℕ => p/2) ↑n.primeFactors := by
    intro p hp q hq e
    change p / 2 = q / 2 at e
    have := oddp p hp
    have := oddp q hq
    omega
  have hp : pp s = n := by
    unfold pp s
    rw [prod_image inj]
    exact (prod_congr rfl oddp).trans (Nat.prod_primeFactors_of_squarefree hsq)
  have good : Good s := by
    constructor
    · intro a ha
      obtain ⟨p,hp',rfl⟩ := mem_image.mp ha
      rw [oddp p hp']
      exact Nat.prime_of_mem_primeFactors hp'
    · intro a ha b hb hab
      obtain ⟨p,hp',rfl⟩ := mem_image.mp ha
      obtain ⟨q,hq',rfl⟩ := mem_image.mp hb
      have h := hc _ hp' _ hq' (by rintro rfl; contradiction)
      have hp1 := oddp p hp'
      have hq1 := oddp q hq'
      rw [show p-1 = 2*(p/2) by omega, show q-1 = 2*(q/2) by omega, Nat.gcd_mul_left] at h
      unfold Nat.Coprime
      omega
  have dv : dd s ∣ n/2 := by
    refine good.product_dvd ?_
    intro a ha
    obtain ⟨p,hp',rfl⟩ := mem_image.mp ha
    have h := hd p hp'
    have := Nat.odd_iff.mp ho
    have := oddp p hp'
    rw [show p-1 = 2*(p/2) by omega, show n-1 = 2*(n/2) by omega] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide) h
  obtain ⟨m,hm⟩ := dv
  refine ⟨s,m,card_image_of_injOn inj,good,hp.symm,?_⟩
  rw [hp, mul_assoc, mul_comm m, ← hm]
  have := Nat.odd_iff.mp ho
  omega

theorem pp_pos (s : Finset ℕ) : 0 < pp s :=
  prod_pos fun x _ => by omega

theorem ratio_lower (s : Finset ℕ) :
    2^s.card * dd s ≤ pp s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [pp_ins ha, dd_ins ha, card_insert_of_notMem ha, pow_succ]
    calc
      _ = (2*a) * (2^s.card * dd s) := by ring
      _ ≤ (2*a) * pp s := Nat.mul_le_mul_left _ ih
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem ratio_upper (s : Finset ℕ) (x : ℕ) (h : ∀ y ∈ s, x ≤ y) :
    2*x * pp s ≤ (2*x + s.card) * (2^s.card * dd s) := by
  induction s using Finset.induction_on_min generalizing x with
  | empty => simp
  | insert a s ha ih =>
    have hx := h a (mem_insert_self _ _)
    have hn : a ∉ s := fun he => lt_irrefl a (ha a he)
    have tail := ih (x+1) (fun y hy => by have := ha y hy; omega)
    have small : (2*x+1)*pp s ≤ (2*x+1+s.card)*(2^s.card*dd s) := by
      have hle := ratio_lower s
      nlinarith only [tail, hle]
    rw [pp_ins hn, dd_ins hn, card_insert_of_notMem hn, pow_succ]
    calc
      _ = (2*x*(2*a+1))*pp s := by ring
      _ ≤ (2*a*(2*x+1))*pp s := Nat.mul_le_mul_right _ (by nlinarith only [hx])
      _ = 2*a*((2*x+1)*pp s) := by ring
      _ ≤ 2*a*((2*x+1+s.card)*(2^s.card*dd s)) := Nat.mul_le_mul_left _ small
      _ = _ := by ring

theorem positive_gap {P B : ℕ} {s : Finset ℕ} (hP : 1 < P) (hs : s.Nonempty)
    (eq : P * pp s = 2*B*dd s+1) : 2^s.card * P < 2*B := by
  obtain ⟨x,hx⟩ := hs
  let t := s.erase x
  have hn : x ∉ t := notMem_erase _ _
  have es : s = insert x t := (insert_erase hx).symm
  have strong : 2^s.card * dd s + 1 ≤ pp s := by
    rw [es, pp_ins hn, dd_ins hn, card_insert_of_notMem hn, pow_succ]
    have h := Nat.mul_le_mul_left (2*x) (ratio_lower t)
    have := pp_pos t
    nlinarith only [h, this]
  apply Nat.lt_of_mul_lt_mul_right (a := dd s)
  nlinarith only [eq, Nat.mul_le_mul_left P strong, hP]

/-- Sharp integral interval. It works equally well at the root, where P = 1. -/
theorem interval {P B x r : ℕ} {t : Finset ℕ} (hP : 0 < P)
    (hx : 0 < x) (hn : x ∉ t) (lo : ∀ y ∈ t, x < y) (hc : t.card = r+1)
    (eq : P * pp (insert x t) = 2*B*dd (insert x t)+1) :
    let A := 2^r*P
    2*A < B ∧ A < x*(B-2*A) ∧ x*(B-2*A) < (r+2)*A := by
  let A := 2^r*P
  have nex : t.Nonempty := card_pos.mp (by omega)
  have rel : P*(2*x+1) * pp t = 2*(B*x)*dd t+1 := by
    rw [pp_ins hn, dd_ins hn] at eq
    simpa only [mul_assoc] using eq
  have hp' : 1 < P*(2*x+1) := by nlinarith
  have aux := positive_gap hp' nex rel
  rw [hc, pow_succ] at aux
  have hl : 2*A*x + A < B*x := by
    dsimp [A]
    nlinarith only [aux]
  have hA : 0 < A := by unfold A; positivity
  have hg : 2*A < B := Nat.lt_of_mul_lt_mul_right (by omega : 2*A*x < B*x)
  have e : x * (B-2*A) = B*x - 2*A*x := by rw [mul_comm x, Nat.sub_mul]
  have hw := ratio_upper (insert x t) x (by
    intro a ha
    rcases mem_insert.mp ha with h|h
    · omega
    · exact (lo a h).le)
  have hd : 2*x * (2*B*dd (insert x t)+1) ≤
      P * ((2*x + (insert x t).card) * (2^(insert x t).card * dd (insert x t))) := by
    rw [← eq, mul_left_comm]
    exact Nat.mul_le_mul_left P hw
  rw [card_insert_of_notMem hn, hc, pow_succ, pow_succ] at hd
  have he : B*x = x*(B-2*A)+2*A*x := by omega
  refine ⟨hg, by change A < x*(B-2*A); omega, ?_⟩
  change x*(B-2*A) < (r+2)*A
  apply Nat.lt_of_mul_lt_mul_right (a := 4*dd (insert x t))
  have hmul := congrArg (fun z => 4*z*dd (insert x t)) he
  dsimp [A] at hmul ⊢
  nlinarith only [hd, hx, hmul]

end Su

namespace Su
open Finset

theorem prod_cong {s : Finset ℕ} {M a : ℕ} {f : ℕ → ℕ}
    (h : ∀ x ∈ s, f x ≡ a [MOD M]) :
    (∏ x ∈ s, f x) ≡ a^s.card [MOD M] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert x s hx ih =>
    rw [prod_insert hx, card_insert_of_notMem hx, pow_succ']
    exact (h _ (mem_insert_self _ _)).mul (ih fun y hy => h _ (mem_insert_of_mem hy))

theorem powEven {M a : ℕ} (h : a*a ≡ 1 [MOD M]) (t : ℕ) :
    a^(2*t) ≡ 1 [MOD M] := by
  rw [pow_mul, sq]
  simpa using h.pow t

theorem powOdd {M a : ℕ} (h : a*a ≡ 1 [MOD M]) (t : ℕ) :
    a^(2*t+1) ≡ a [MOD M] := by
  rw [pow_succ]
  simpa using (powEven h t).mul (Nat.ModEq.refl a)

theorem cop {P B : ℕ} {s : Finset ℕ} (he : P * pp s = 2*B*dd s+1) :
    (P * pp s).Coprime (2*B*dd s) := by
  rw [he]
  exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)

theorem cross {s : Finset ℕ} {m : ℕ} (he : pp s = 2*m*dd s+1) :
    ∀ x ∈ s, ∀ y ∈ s, (2*x+1).Coprime y := by
  have h : (pp s).Coprime (2*m*dd s) := by
    rw [he]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  intro x hx y hy
  exact Nat.Coprime.of_dvd_right ((dvd_prod_of_mem (fun t => t) hy).trans
    (dvd_mul_left _ (2*m))) (Nat.Coprime.of_dvd_left (dvd_prod_of_mem (fun t => 2*t+1) hx) h)

theorem no_common {a b d : ℕ} (h : a.Coprime b) (hd : 1 < d)
    (ha : d ∣ a) (hb : d ∣ b) : False := by
  have he := Nat.dvd_gcd ha hb
  rw [h.gcd_eq_one, Nat.dvd_one] at he
  omega

theorem prime_residue {a : ℕ} (h : (2*a+1).Prime) :
    a=1 ∨ a%3=0 ∨ a%3=2 := by
  by_cases he : (2*a+1)%3=0
  · have hx := h.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he)
    omega
  · omega

theorem even_shape {s : Finset ℕ} {m t : ℕ} (hg : Good s)
    (he : pp s = 2*m*dd s+1) (hc : s.card = 2*t+2) :
    ∀ x ∈ s, x=1 ∨ x%6=5 := by
  intro x hx
  let u := s.erase x
  have hn : x ∉ u := notMem_erase _ _
  have es : s = insert x u := (insert_erase hx).symm
  have cu : u.card = 2*t+1 := by
    unfold u
    rw [card_erase_of_mem hx]
    omega
  have ee : (2*x+1)*pp u = 2*m*(x*dd u)+1 := by
    rwa [es, pp_ins hn, dd_ins hn] at he
  have xo : x%2 = 1 := by
    by_contra h
    have hx2 : 2 ∣ x := by omega
    have mod4 : pp u ≡ 3^u.card [MOD 4] := by
      apply prod_cong
      intro y hy
      have ⟨hyx,hy'⟩ := mem_erase.mp hy
      have ny : ¬ 2 ∣ y := no_common (hg.pairwise x hx y hy' (Ne.symm hyx)) (by decide) hx2
      change (2*y+1)%4 = 3%4
      omega
    rw [cu] at mod4
    have h4 := mod4.trans (powOdd (by decide : 3*3 ≡ 1 [MOD 4]) t)
    have e4 : (2*x+1) ≡ 1 [MOD 4] := by unfold Nat.ModEq; omega
    have r := e4.mul h4
    have dv : 4 ∣ 2*m*(x*dd u) := by
      obtain ⟨v,hv⟩ := hx2
      exact ⟨m*v*dd u,by rw [hv];ring⟩
    rw [ee] at r
    unfold Nat.ModEq at r
    omega
  have x3 : ¬3 ∣ x := by
    intro hx3
    have mod3 : pp u ≡ 2^u.card [MOD 3] := by
      apply prod_cong
      intro y hy
      have ⟨hyx,hy'⟩ := mem_erase.mp hy
      have ny : ¬3 ∣ y := no_common (hg.pairwise x hx y hy' (Ne.symm hyx)) (by decide) hx3
      have ne : y ≠ 1 := by
        rintro rfl
        exact no_common (cross he 1 hy' x hx) (by decide) (by decide : 3 ∣ 2*1+1) hx3
      have := prime_residue (hg.primes y hy')
      change (2*y+1)%3 = 2%3
      omega
    rw [cu] at mod3
    have h3 := mod3.trans (powOdd (by decide : 2*2 ≡ 1 [MOD 3]) t)
    have e3 : (2*x+1) ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
    have r := e3.mul h3
    have dv : 3 ∣ 2*m*(x*dd u) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hx3 _) _
    rw [ee] at r
    unfold Nat.ModEq at r
    omega
  have := prime_residue (hg.primes x hx)
  omega

theorem even_m {s : Finset ℕ} {m t : ℕ}
    (h : ∀ x ∈ s, x=1 ∨ x%6=5)
    (he : pp s = 2*m*dd s+1) (hc : s.card = 2*t+2) :
    (1 ∈ s ∧ m%6=2) ∨ (1 ∉ s ∧ m%6=0) := by
  have aux (u : Finset ℕ) (sub : u ⊆ s) (hne : 1 ∉ u) :
      pp u ≡ 11^u.card [MOD 12] ∧ dd u ≡ 5^u.card [MOD 6] := by
    have hs : ∀ x ∈ u, x%6=5 := by
      intro x hx
      exact (h x (sub hx)).resolve_left (by rintro rfl; contradiction)
    constructor
    · apply prod_cong
      intro x hx
      have := hs _ hx
      change (2*x+1)%12 = 11%12
      omega
    · apply prod_cong
      intro x hx
      exact hs _ hx
  have p : 11*11 ≡ 1 [MOD 12] := by decide
  have d : 5*5 ≡ 1 [MOD 6] := by decide
  have transfer (a b : ℕ) (u : Finset ℕ) (hd : dd u ≡ b [MOD 6])
      (e : 2*m*dd u + 1 ≡ a [MOD 12]) : 2*b*m + 1 ≡ a [MOD 12] := by
    have ee : 2*dd u ≡ 2*b [MOD 12] := by unfold Nat.ModEq at *;omega
    have ee' := (ee.mul (Nat.ModEq.refl m)).add (Nat.ModEq.refl 1)
    rw [show 2*dd u*m = 2*m*dd u by ring] at ee'
    exact ee'.symm.trans e
  by_cases h1 : 1 ∈ s
  · left
    refine ⟨h1,?_⟩
    let u := s.erase 1
    have hn : 1 ∉ u := notMem_erase _ _
    have es : s = insert 1 u := (insert_erase h1).symm
    have cu : u.card = 2*t+1 := by
      unfold u
      rw [card_erase_of_mem h1]
      omega
    obtain ⟨hp,hd⟩ := aux u (erase_subset _ _) hn
    rw [cu] at hp hd
    have hh := (Nat.ModEq.refl 3).mul (hp.trans (powOdd p t))
    rw [es, pp_ins hn, dd_ins hn,one_mul] at he
    change 3*pp u = _ at he
    rw [he] at hh
    have z := transfer _ _ _ (hd.trans (powOdd d t)) hh
    unfold Nat.ModEq at z
    omega
  · right
    refine ⟨h1,?_⟩
    obtain ⟨hp,hd⟩ := aux s (Subset.refl _) h1
    rw [show s.card = 2*(t+1) by omega] at hp hd
    rw [he] at hp
    have z := transfer _ _ _ (hd.trans (powEven d (t+1))) (hp.trans (powEven p (t+1)))
    unfold Nat.ModEq at z
    omega

end Su

namespace Su
open Finset

/-- Scanning a finite progression. Blocks bound the stack depth during kernel reduction. -/
def anyN (f : ℕ → Bool) : ℕ → Bool :=
  Nat.rec false (fun i old => f i || old)

theorem anyN_hit {f : ℕ → Bool} {i n : ℕ} (hi : i < n) (h : f i = true) :
    anyN f n = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n || anyN f n) = true
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · simp [← e,h]
    · simp [ih e]

abbrev Walker := ℕ → ℕ → ℕ → Bool
def Hits (f : ℕ → Bool) (run : Walker) : Prop :=
  ∀ b d n i, i < n → f (b+d*i) = true → run b d n = true

def linear (f : ℕ → Bool) : Walker := fun b d n =>
  anyN (fun i => f (Nat.add b (Nat.mul d i))) n

theorem linear_hit (f : ℕ → Bool) : Hits f (linear f) := by
  intro b d n i hi h
  exact anyN_hit hi h

def tile (run : Walker) (w : ℕ) : Walker := fun b d n =>
  (anyN (fun i => run (b + d*w*i) d w) (n/w)) ||
    run (b + d*w*(n/w)) d (n%w)

theorem tile_hit {f : ℕ → Bool} {run : Walker} {w : ℕ}
    (hr : Hits f run) (hw : 0 < w) : Hits f (tile run w) := by
  intro b d n i hi h
  have eq : b + d*w*(i/w) + d*(i%w) = b + d*i := by
    calc
      _ = b + d*(i%w + w*(i/w)) := by ring
      _ = _ := by rw [Nat.mod_add_div]
  unfold tile
  apply Bool.or_eq_true_iff.mpr
  rcases Nat.eq_or_lt_of_le (Nat.div_le_div_right hi.le : i/w ≤ n/w) with e|e
  · right
    have h1 := Nat.mod_add_div i w
    rw [e] at h1 eq
    have h2 := Nat.mod_add_div n w
    exact hr _ _ _ (i%w) (by omega) (by rwa [eq])
  · left
    apply anyN_hit e
    exact hr _ _ _ (i%w) (Nat.mod_lt _ hw) (by rwa [eq])

def scan (f : ℕ → Bool) := tile (tile (linear f) 128) 16384

theorem scan_hit (f : ℕ → Bool) : Hits f (scan f) :=
  tile_hit (tile_hit (linear_hit f) (by decide)) (by decide)

/-- In the even case a noninitial half-factor has residue 5 mod 6. -/
def base (e : Bool) (l : ℕ) := if e && decide (1 < l) then l/6*6+5 else l
def stride (e : Bool) (l : ℕ) := if e && decide (1 < l) then 6 else 1
def width (b d u : ℕ) := (u+d-b)/d

theorem on_grid {e : Bool} {x l u : ℕ} (hl : l ≤ x) (hu : x ≤ u)
    (hx : e = true → x=1 ∨ x%6=5) :
    ∃ i, i < width (base e l) (stride e l) u ∧ x = base e l + stride e l * i := by
  unfold base stride width
  split
  next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := hx h.1
    exact ⟨x/6-l/6, by omega, by omega⟩
  next => exact ⟨x-l, by omega, by omega⟩

/-- A necessary test only. Small trial divisors suffice for the certificates below. -/
def gate (p : ℕ) : Bool :=
  if p ≤ 227 then decide p.Prime else Nat.beq (Nat.gcd p (Nat.factorial 227)) 1

theorem gate_true {p : ℕ} (hp : p.Prime) : gate p = true := by
  unfold gate
  split
  · exact decide_eq_true hp
  next h =>
    have hh := hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp h)
    exact Nat.beq_eq.mpr hh.gcd_eq_one

def gateLast (p : ℕ) : Bool :=
  gate p && (if 41719 < p then Nat.beq (Nat.gcd p (337*41719)) 1 else true)

theorem gateLast_true {p : ℕ} (hp : p.Prime) : gateLast p = true := by
  unfold gateLast
  rw [gate_true hp, Bool.true_and]
  split
  next h =>
    apply Nat.beq_eq.mpr
    apply (hp.coprime_iff_not_dvd.mpr _).gcd_eq_one
    intro hd
    rcases hp.dvd_mul.mp hd with h'|h'
    · have := Nat.le_of_dvd (by decide) h';omega
    · have := Nat.le_of_dvd (by decide) h';omega
  · rfl

/-- Endpoint test. For an actual solution E=gx-P divides the constant M.
If it passes, the last half-factor is forced. -/
def endpoint (P D g M E : ℕ) : Bool :=
  Nat.beq (Nat.mod M E) 0 &&
    (let x := (E+P)/g
     let u := P*(2*x+1)-1
     let y := u/(2*E)
     Nat.beq (u%(2*E)) 0 && decide (x<y) &&
       Nat.beq (Nat.gcd (P*D) x) 1 &&
       Nat.beq (Nat.gcd (D*x) y) 1 &&
       gateLast (2*x+1) && gateLast (2*y+1) &&
       decide (P*(2*x+1)*(2*y+1) ≠ 561) && decide (P*(2*x+1)*(2*y+1) ≠ 6601))

theorem endpoint_hit {P D g x y : ℕ} (hg : 0 < g) (hE : P < g*x)
    (hp : (2*x+1).Prime) (hq : (2*y+1).Prime)
    (hxy : x < y) (hx : (P*D).Coprime x) (hy : (D*x).Coprime y)
    (hn1 : P*(2*x+1)*(2*y+1) ≠ 561) (hn2 : P*(2*x+1)*(2*y+1) ≠ 6601)
    (eq : P*(2*x+1)*(2*y+1) = 2*(2*P+g)*x*y + 1) :
    endpoint P D g (2*P*P+g*(P-1)) (g*x-P) = true := by
  let E := g*x-P
  have e0 : E + P = g*x := Nat.sub_add_cancel hE.le
  have e1 : P*(2*x+1) = 2*E*y+1 := by
    have r := congrArg (fun v => 2*v*y) e0
    nlinarith only [r,eq]
  have e2 : P*(2*x+1)-1 = 2*E*y := by omega
  have hP : 1 ≤ P := by
    by_contra h
    rw [show P=0 by omega,zero_mul] at e1
    omega
  have dv : E ∣ 2*P*P+g*(P-1) := by
    have r := congrArg (fun v => g*v) e1
    have r' := congrArg (fun v => 2*v*P) e0
    have r'' := congrArg (fun v => g*v) (Nat.sub_add_cancel hP)
    have eqn : 2*P*P+g*(P-1) + E*(2*P) = E*(2*g*y) := by
      nlinarith only [r,r',r'']
    exact (Nat.dvd_add_left (dvd_mul_right E (2*P))).mp
      (by rw [eqn]; exact dvd_mul_right _ _)
  have epos : 0 < E := Nat.sub_pos_of_lt hE
  change endpoint P D g _ E = true
  have ex : (E+P)/g = x := by rw [e0,Nat.mul_div_cancel_left _ hg]
  have ey : 2*E*y/(2*E) = y := Nat.mul_div_cancel_left _ (by omega)
  unfold endpoint
  dsimp only
  have z : Nat.mod (2*P*P+g*(P-1)) E = 0 := Nat.mod_eq_zero_of_dvd dv
  rw [z,ex,e2,ey, Nat.mul_mod_right,
      gateLast_true hp,gateLast_true hq,hx.gcd_eq_one,hy.gcd_eq_one,decide_eq_true hxy,
      decide_eq_true hn1,decide_eq_true hn2]
  rfl

end Su

namespace Su
open Finset

/-- Evaluate one residue class of the terminal progression at a time.
The division into R classes changes only peak verification memory. -/
def scanPart (R c : ℕ) (f : ℕ → Bool) (b d n : ℕ) : Bool :=
  scan f (b+d*c) (d*R) ((n+R-1-c)/R)

theorem scanPart_hit {R b d n i : ℕ} {f : ℕ → Bool} (hR : 0 < R)
    (hi : i < n) (h : f (b+d*i) = true) :
    ∃ c < R, scanPart R c f b d n = true := by
  refine ⟨i%R,Nat.mod_lt _ hR,?_⟩
  unfold scanPart
  apply scan_hit _ _ _ _ (i/R)
  · have e := Nat.mod_add_div i R
    rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le hR,Nat.succ_mul, mul_comm (i/R) R]
    omega
  · have e : b + d*(i%R) + d*R*(i/R) = b+d*i := by
      calc
        _ = b + d*(i%R+R*(i/R)) := by ring
        _ = _ := by rw [Nat.mod_add_div]
    rwa [e]

def lower (L A g : ℕ) := max L (A/g+1)
def upper (r A g : ℕ) := ((r+2)*A-1)/g

def terminal (e : Bool) (P D g M : ℕ) : ℕ → Bool :=
  if e then (fun E => Nat.beq (Nat.mod M E) 0)
  else endpoint P D g M

def finish (e : Bool) (R c P B D L : ℕ) : Bool :=
  let g := B-2*P
  let l := lower L P g
  let b := base e l
  let d := stride e l
  let u := upper 0 P g
  scanPart R c (terminal e P D g (2*P*P+g*(P-1))) (g*b-P) (g*d) (width b d u)

def extend (e : Bool) (r P B D L : ℕ) (next : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  let A := 2^(r+1)*P
  let g := B-2*A
  let l := lower L A g
  let b := base e l
  let d := stride e l
  let u := upper (r+1) A g
  scan (fun x =>
    Nat.beq (Nat.gcd (P*D) x) 1 &&
    gate (2*x+1) && (!e || Nat.beq x 1 || Nat.beq (x%6) 5) &&
    next (P*(2*x+1)) (B*x) (D*x) (x+1)) b d (width b d u)

def tree (e : Bool) (R c : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (finish e R c) (fun r next P B D L => extend e r P B D L next)

def root (e : Bool) (r R c : ℕ) : Bool :=
  anyN (fun i =>
    let m := 2^(r+1)+1+i
    (!e || Nat.beq (m%6) 0 || Nat.beq (m%6) 2) &&
    tree e R c r 1 m 1 1) ((r+2)*2^r-1)

end Su

namespace Su

def forceNat (x : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (f 0) (fun i _ => f (i+1)) x

@[simp] theorem force_eq (x : ℕ) (f : ℕ → Bool) : forceNat x f = f x := by
  cases x <;> rfl

def stage (next : ℕ → ℕ → ℕ → ℕ → Bool) (P B D L : ℕ) : Bool :=
  forceNat P fun p => forceNat B fun b => forceNat D fun d => forceNat L fun l => next p b d l

def fastExtend (e : Bool) (r P B D L : ℕ) (next : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  let A := 2^(r+1)*P
  let g := B-2*A
  let l := lower L A g
  let b := base e l
  let d := stride e l
  let u := upper (r+1) A g
  forceNat b fun b' => forceNat d fun d' =>
    scan (fun y => forceNat y fun x =>
      Nat.beq (Nat.gcd (P*D) x) 1 &&
      gate (2*x+1) && (!e || Nat.beq x 1 || Nat.beq (x%6) 5) &&
      stage next (P*(2*x+1)) (B*x) (D*x) (x+1)) b' d' (width b d u)

def fastFinish (e : Bool) (R c P B D L : ℕ) : Bool :=
  let g := B-2*P
  let l := lower L P g
  let b := base e l
  let d := stride e l
  let u := upper 0 P g
  forceNat (2*P*P+g*(P-1)) fun M =>
  forceNat (g*b-P) fun b' => forceNat (g*d) fun d' =>
  forceNat (width b d u) fun n =>
    scanPart R c (terminal e P D g M) b' d' n

def fastTree (e : Bool) (R c : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fastFinish e R c) (fun r next P B D L => fastExtend e r P B D L next)

def runFast (e : Bool) (r R c : ℕ) : Bool :=
  anyN (fun i =>
    let m := 2^(r+1)+1+i
    (!e || Nat.beq (m%6) 0 || Nat.beq (m%6) 2) &&
    stage (fastTree e R c r) 1 m 1 1) ((r+2)*2^r-1)

theorem fastTree_eq (e : Bool) (R c r : ℕ) :
    fastTree e R c r = tree e R c r := by
  induction r with
  | zero =>
    funext P B D L
    change fastFinish e R c P B D L = finish e R c P B D L
    simp only [fastFinish, finish, force_eq]
  | succ r ih =>
    funext P B D L
    change fastExtend e r P B D L (fastTree e R c r) = extend e r P B D L (tree e R c r)
    rw [ih]
    simp only [fastExtend,extend,force_eq,stage]

theorem runFast_eq (e : Bool) (r R c : ℕ) : runFast e r R c = root e r R c := by
  simp only [runFast, root, force_eq, stage, fastTree_eq]

end Su

namespace Su
open Finset

theorem bound {x L A B r : ℕ} (hl : L ≤ x) (hg : 2*A < B)
    (hlo : A < x*(B-2*A)) (hu : x*(B-2*A) < (r+2)*A) :
    lower L A (B-2*A) ≤ x ∧ x ≤ upper r A (B-2*A) := by
  have h : 0 < B-2*A := Nat.sub_pos_of_lt hg
  unfold lower upper
  exact ⟨max_le hl ((Nat.div_lt_iff_lt_mul h).mpr hlo),
    (Nat.le_div_iff_mul_le h).mpr (by omega)⟩

theorem tree_hit {e : Bool} {R r P B D L : ℕ} {s : Finset ℕ} (hR : 0 < R)
    (hg : Good s) (hc : s.card = r+2) (hp : 0 < P)
    (hn1 : P*pp s ≠ 561) (hn2 : P*pp s ≠ 6601)
    (he : P*pp s = 2*B*dd s+1) (hd : D.Coprime (dd s))
    (hl : ∀ x ∈ s, L ≤ x) (hev : e = true → ∀ x ∈ s, x=1 ∨ x%6=5) :
    ∃ c < R, tree e R c r P B D L = true := by
  induction s using Finset.induction_on_min generalizing P B D r L with
  | empty => simp at hc
  | insert x t ho ih =>
    have hn : x ∉ t := fun ht => lt_irrefl _ (ho x ht)
    have hx : x ∈ insert x t := mem_insert_self _ _
    have xpos := hg.pos hx
    have ht : t.card = r+1 := by rw [card_insert_of_notMem hn] at hc; omega
    have ⟨gap,low,up⟩ := interval hp xpos hn ho ht he
    have ⟨lb,ub⟩ := bound (hl _ hx) gap low up
    obtain ⟨i,hi,ei⟩ := on_grid lb ub (fun h => hev h x hx)
    have gc := cop he
    rw [dd_ins hn] at hd gc
    have hpd : (P*D).Coprime x := by
      apply Nat.Coprime.mul_left
      · exact Nat.Coprime.of_dvd_left (dvd_mul_right P _) (Nat.Coprime.of_dvd_right
          (dvd_mul_of_dvd_right (dvd_mul_right x _) _) gc)
      · exact (Nat.coprime_mul_iff_right.mp hd).1
    have hnext : (D*x).Coprime (dd t) := by
      apply Nat.Coprime.mul_left (Nat.coprime_mul_iff_right.mp hd).2
      exact Nat.Coprime.prod_right (fun a ha =>
        hg.pairwise _ hx a (mem_insert_of_mem ha) (ho _ ha).ne)
    have xt := hg.primes _ hx
    have gt := hg.sub (subset_insert x t)
    rw [pp_ins hn, dd_ins hn] at he
    rw [pp_ins hn, ← mul_assoc] at hn1 hn2
    cases r with
    | zero =>
      obtain ⟨y,rfl⟩ := card_eq_one.mp ht
      have hy : y ∈ ({y} : Finset ℕ) := mem_singleton_self _
      have hxy := ho y hy
      have py := gt.primes y hy
      have pp1 : pp {y} = 2*y+1 := by simp [pp]
      have dd1 : dd {y} = y := by simp [dd]
      rw [pp1,dd1] at he
      rw [pp1] at hn1 hn2
      rw [dd1] at hnext
      simp only [pow_zero, one_mul] at gap low up hi ei
      let g := B-2*P
      let l := lower L P g
      let b := base e l
      let d := stride e l
      have hg' : 0 < g := Nat.sub_pos_of_lt gap
      have pb : P < g*b := by
        have h1 : P/g < l := le_max_right L _
        have h2 : l ≤ b := by unfold b base; split <;> omega
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul hg').mp (by omega)
      have px : P < g*x := by rw [mul_comm];exact low
      have hit : endpoint P D g (2*P*P+g*(P-1)) (g*x-P) = true := by
        apply endpoint_hit hg' px xt py hxy hpd hnext hn1 hn2
        rw [show 2*P+g=B by unfold g;omega]
        simpa only [mul_assoc] using he
      have e' : g*b-P + g*d*i = g*x-P := by
        change x = b+d*i at ei
        rw [ei, mul_add g, ← mul_assoc]
        omega
      rw [← e'] at hit
      have hit' : terminal e P D g (2*P*P+g*(P-1)) (g*b-P + g*d*i) = true := by
        cases e with
        | false => exact hit
        | true => exact (Bool.and_eq_true_iff.mp hit).1
      exact scanPart_hit (f := terminal e P D g (2*P*P+g*(P-1)))
        (b:=g*b-P) (d:=g*d) hR hi hit'
    | succ r =>
      have next : P*(2*x+1)*pp t = 2*(B*x)*dd t+1 := by
        simpa only [mul_assoc] using he
      obtain ⟨c,cc,ok⟩ := ih gt ht (Nat.mul_pos hp (by omega)) hn1 hn2 next hnext
        (L:=x+1) (fun a ha => ho a ha)
        (fun h a ha => hev h a (mem_insert_of_mem ha))
      refine ⟨c,cc,?_⟩
      change extend e r P B D L (tree e R c r) = true
      unfold extend
      dsimp only
      apply scan_hit _ _ _ _ i hi
      have ex : (!e || Nat.beq x 1 || Nat.beq (x%6) 5) = true := by
        cases e with
        | false => rfl
        | true =>
          rcases hev rfl x hx with h|h <;> rw [h] <;> simp
      rw [← ei,hpd.gcd_eq_one,gate_true xt,ex,ok]
      rfl

theorem root_hit {s : Finset ℕ} {m r R : ℕ} {e : Bool} (hR : 0 < R)
    (hg : Good s) (hc : s.card = r+2) (he : pp s = 2*m*dd s+1)
    (hn1 : pp s ≠ 561) (hn2 : pp s ≠ 6601)
    (hev : e = true → ∃ t, s.card = 2*t+2) :
    ∃ c < R, root e r R c = true := by
  have shape : e = true → ∀ x ∈ s, x=1 ∨ x%6=5 := by
    intro h
    obtain ⟨t,ht⟩ := hev h
    exact even_shape hg he ht
  have hm : (!e || Nat.beq (m%6) 0 || Nat.beq (m%6) 2) = true := by
    cases e with
    | false => rfl
    | true =>
      obtain ⟨t,ht⟩ := hev rfl
      rcases even_m (shape rfl) he ht with h|h <;> rw [h.2] <;> rfl
  have ht : 2^(r+1) < m ∧ m < 2^(r+1)+(r+2)*2^r := by
    have ne : s.Nonempty := card_pos.mp (by omega)
    let x := s.min' ne
    let t := s.erase x
    have hx : x ∈ s := min'_mem _ _
    have hn : x ∉ t := notMem_erase _ _
    have cu : t.card = r+1 := by unfold t; rw [card_erase_of_mem hx];omega
    have ho : ∀ a ∈ t, x < a := fun a ha => s.min'_lt_of_mem_erase_min' ne ha
    have eq : 1*pp (insert x t) = 2*m*dd (insert x t)+1 := by
      unfold t
      rw [one_mul,insert_erase hx]
      exact he
    have px := hg.pos hx
    have ⟨hl,_,hu⟩ := interval (by decide : 0<1) px hn ho cu eq
    simp only [mul_one] at hl hu
    have le := Nat.mul_le_mul_right (m-2*2^r) (show 1 ≤ x from px)
    rw [one_mul] at le
    rw [pow_succ']
    omega
  have eq : 1*pp s = 2*m*dd s+1 := by rwa [one_mul]
  obtain ⟨c,hc',ok⟩ := tree_hit hR hg hc (by decide : 0 < 1)
    (by rwa [one_mul]) (by rwa [one_mul]) eq (Nat.coprime_one_left _)
    (L:=1) (fun _ hx => hg.pos hx) shape
  refine ⟨c,hc',?_⟩
  unfold root
  apply anyN_hit (i := m-(2^(r+1)+1)) (by omega)
  dsimp only
  rw [show 2^(r+1)+1+(m-(2^(r+1)+1))=m by omega,hm,ok]
  rfl

end Su

namespace Su
open OMA.S_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118

/- Check all 64 classes separately, in the same proof, to limit peak memory. -/
set_option maxHeartbeats 3000000000 in
set_option maxRecDepth 4096 in
theorem close5 : ∀ c < 64, runFast false 3 64 c = false := by
  intro c hc
  interval_cases c <;> decide +kernel

end Su

open Su

theorem OMA.solution : OMA.R_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118_R1_H2_R1.H1 := by
  intro n h hcard hp
  by_contra bad
  obtain ⟨s,m,hs,hg,en,he⟩ := extract h.1 h.2.1 h.2.2.2.2 hp
  have h1 : pp s ≠ 561 := fun e => bad (Or.inl (en.trans e))
  have h2 : pp s ≠ 6601 := fun e => bad (Or.inr (en.trans e))
  have h5 : s.card = 5 := hs.trans hcard
  obtain ⟨c,hc',hit⟩ := root_hit (r:=3) (e:=false) (R:=64) (by decide)
    hg h5 he h1 h2 (fun h => Bool.noConfusion h)
  have hh := close5 c hc'
  exact Bool.noConfusion (hit.symm.trans ((runFast_eq _ _ _ _).symm.trans hh))
