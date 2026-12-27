import OMAStatements.S_oeis_a085044

-- Credit: @Cameron-Lyons

/-!
# Additive divisor counts for every positive shift

For every n > 0 and every signed odd z there are fixed positive integers
A, B with A - B = z such that, for arbitrarily large u,

    τ(n u²) = τ(n) A,     τ(n (u² - 1)) = τ(n) B.

Take z = 1 and k = n (u² - 1) to obtain OEIS A085044.

## Proof outline

We build many triples of affine forms with a common divisor on each
triple. After cancellation we get u and u ± 1. The remaining prime
factors are controlled by a finite elementary sieve. Its bounds give
a fixed finite alphabet of possible numbers of distinct primes, with
all residuals squarefree. Predictions on the overlapping triples are
chosen to be correct somewhere for every assignment of that alphabet.

At chosen primes the valuations in the numerator and denominator
are coordinated. Cancellation compensates for the predicted counts
of prime factors. Two choices of length let us control a parity in
this calculation. The two resulting constants have disjoint prime
supports. One more prime at each vertex implements a positive solution
of a linear Diophantine equation, giving the requested difference.

## Sources

* OEIS A085044, https://oeis.org/A085044 . Lean statement by @Dugongue.
* The guessing and common-factor ideas were inspired by Q.-Y. Zheng,
  https://hexagonmath.org/pdf/2612.04318v1 and
  https://hexagonmath.org/pdf/2612.03710v1 .
* Earlier approach by this contributor,
  https://wiki.lefttosolve.com/api/knowledge/insights/5ff44ec91ed7cf460451 .
  Here the elementary sieve replaces the prime-tuple input.
* Some elementary tools are adapted from this contributor's solution
  for A093493 part (2), https://lefttosolve.com/r/153965 .
-/

/-! ## 1. Chinese remaindering -/

namespace Twins
open Finset

theorem crt {I : Type} (s : Finset I) (modu a : I → ℕ)
    (pos : ∀ i ∈ s, 0 < modu i)
    (cop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (modu i).Coprime (modu j)) :
    ∃ r < ∏ i ∈ s, modu i, ∀ i ∈ s, r ≡ a i [MOD modu i] := by
  have pp : Set.Pairwise (↑s : Set I) (fun i j => (modu i).Coprime (modu j)) :=
    fun i hi j hj => cop i hi j hj
  have p0 : ∀ i ∈ s, modu i ≠ 0 := fun i hi => (pos i hi).ne'
  exact ⟨(Nat.chineseRemainderOfFinset a modu s p0 pp).val,
    Nat.chineseRemainderOfFinset_lt_prod a modu p0 pp,
    (Nat.chineseRemainderOfFinset a modu s p0 pp).property⟩

theorem crt2 {d e : ℕ} (pd : 0 < d) (pe : 0 < e) (cop : d.Coprime e) (a b : ℕ) :
    ∃ r < d*e, r ≡ a [MOD d] ∧ r ≡ b [MOD e] :=
  ⟨(Nat.chineseRemainder cop a b).val,
    Nat.chineseRemainder_lt_mul cop a b pd.ne' pe.ne',
    (Nat.chineseRemainder cop a b).property⟩

lemma prod_dvd_of_all {I : Type} {s : Finset I} {f : I → ℕ} {b : ℕ}
    (cop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Coprime (f j))
    (all : ∀ i ∈ s, f i ∣ b) : (∏ i ∈ s, f i) ∣ b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have rel : (f i).Coprime (∏ j ∈ s, f j) := Nat.Coprime.prod_right fun j hj =>
      cop i (mem_insert_self ..) j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    rw [prod_insert hi]
    exact rel.mul_dvd_of_dvd_of_dvd (all i (mem_insert_self ..))
      (ih (fun j hj k hk => cop j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
          (fun j hj => all j (mem_insert_of_mem hj)))

end Twins

/-! ## 2. Spacing and square factors -/

namespace Twins
open Finset

/-- Spacing data for the residual of a progression on a finite interval. -/
structure Sparse (W P B : ℕ) (f : ℕ → ℕ) : Prop where
  pos : ∀ i < W, 0 < f i
  small : ∀ i < W, ∀ p : ℕ, p.Prime → p ≤ P → ¬ p ∣ f i
  bound : ∀ i < W, f i ≤ B * B
  spacing : ∀ i < W, ∀ j < W, ∀ d, d ∣ f i → d ∣ f j → i ≡ j [MOD d]

variable {W P B : ℕ} {f : ℕ → ℕ}

theorem Sparse.hit (h : Sparse W P B f) {d : ℕ} :
    #{i ∈ range W | d ∣ f i} ≤ W/d+1 := by
  have : #{i ∈ range W | d ∣ f i} ≤ #(range (W/d+1)) := by
    refine card_le_card_of_injOn (fun i => i / d) ?_ ?_
    · intro i hi
      obtain ⟨hi, _⟩ := mem_filter.mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hi).le))
    · intro i hi j hj heq
      obtain ⟨hi,di⟩ := mem_filter.mp hi
      obtain ⟨hj,dj⟩ := mem_filter.mp hj
      have mod : i%d=j%d := h.spacing i (mem_range.mp hi) j (mem_range.mp hj) d di dj
      change i / d = j / d at heq
      have e := Nat.div_add_mod i d
      rw [heq,mod,Nat.div_add_mod] at e
      exact e.symm
  rwa [card_range] at this

lemma div_square_step (W d : ℕ) (hd : 0 < d) :
    W/((d+1)*(d+1)) + W/(d+1) ≤ W/d := by
  apply (Nat.le_div_iff_mul_le hd).2
  let a := W/((d+1)*(d+1))
  let b := W/(d+1)
  have ha : a*((d+1)*(d+1)) ≤ W := Nat.div_mul_le_self _ _
  have hb : b*(d+1) ≤ W := Nat.div_mul_le_self _ _
  have hab : a*d ≤ b := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos d)).2
    calc
      a*d*(d+1) ≤ a*((d+1)*(d+1)) := by rw [mul_assoc];gcongr;omega
      _ ≤ W := ha
  change (a+b)*d ≤ W
  nlinarith

lemma sum_square_tail (W P k : ℕ) (hp : 0 < P) :
    ∑ d ∈ Ico (P+1) (k+1), W/(d*d) ≤ W/P := by
  by_cases e : k < P
  · simp [Ico_eq_empty_of_le (by omega : k+1 ≤ P+1)]
  have hk : P ≤ k := by omega
  clear e
  have t : (∑ d ∈ Ico (P+1) (k+1), W/(d*d)) + W/k ≤ W/P := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top (by omega : P+1 ≤ k+1),add_assoc]
      exact (Nat.add_le_add_left (div_square_step W k (by omega)) _).trans ih
  exact (Nat.le_add_right _ _).trans t

end Twins

/-! ## 3. Pairing divisors -/

namespace Twins
open Finset

theorem small_divisor_bound {n B : ℕ} (hn : 0 < n) (hB : n ≤ B*B) :
    n.divisors.card ≤ 2 * #{d ∈ Ico 1 (B+1) | d ∣ n} := by
  let s := (Ico 1 (B+1)).filter fun d => d ∣ n
  have sub : n.divisors ⊆ s ∪ s.image (fun d => n / d) := by
    intro d hd
    have dvd := (Nat.mem_divisors.mp hd).1
    have pos := Nat.pos_of_dvd_of_pos dvd hn
    by_cases h : d ≤ B
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨pos,by omega⟩,dvd⟩)
    refine mem_union_right _ (mem_image.mpr ⟨n/d, ?_, Nat.div_div_self dvd hn.ne'⟩)
    have eq := Nat.mul_div_cancel' dvd
    have dm : n/d ∣ n := ⟨d,by rw [mul_comm,eq]⟩
    have dp := Nat.pos_of_dvd_of_pos dm hn
    have db : n/d < B+1 := Nat.div_lt_of_lt_mul (by nlinarith)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨dp,db⟩,dm⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ s.card + (s.image (fun d => n / d)).card := card_union_le _ _
    _ ≤ s.card + s.card := Nat.add_le_add_left card_image_le _
    _ = _ := (two_mul _).symm

end Twins

/-! ## 4. Reciprocal sums on intervals between successive squares -/

namespace Twins
open Finset

/-- A factorial counts multiples of each prime in the interval.
This substitutes for prime number estimates throughout the sieve. -/
lemma square_reciprocal {x : ℕ} (hx : 2 ≤ x) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ x < p ∧ p ≤ x*x) :
    ∑ p ∈ s, 1 / (p:ℝ) ≤ 4 := by
  let n := x*x
  have pn : 0 < n := Nat.mul_pos (by omega) (by omega)
  have fact : (∏ p ∈ s, p^(n/p)) ∣ n.factorial := by
    apply prod_dvd_of_all
    · intro p hp q hq ne
      exact (((Nat.coprime_primes (hs p hp).1 (hs q hq).1).2 ne).pow_left _).pow_right _
    · intro p hp
      apply (Nat.Prime.pow_dvd_factorial_iff (hs p hp).1
        (show Nat.log p n < Nat.log p n + 2 by omega)).2
      simpa using (single_le_sum (f:=fun i => n/p^i) (fun i _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp))
  have hsum : (∑ p ∈ s, n/p) ≤ 2*n := by
    apply (Nat.pow_le_pow_iff_right (by omega : 1 < x)).mp
    calc
      _ = ∏ p ∈ s, x^(n/p) := Finset.prod_pow_eq_pow_sum .. |>.symm
      _ ≤ ∏ p ∈ s, p^(n/p) :=
        prod_le_prod' (fun p hp => Nat.pow_le_pow_left (hs p hp).2.1.le _)
      _ ≤ n.factorial := Nat.le_of_dvd (Nat.factorial_pos _) fact
      _ ≤ n^n := Nat.factorial_le_pow _
      _ = _ := by rw [pow_mul x 2 n, sq]
  have one (p) (hp : p ∈ s) : n * (1 / (p:ℝ)) ≤ 2 * ((n/p : ℕ):ℝ) := by
    have pos := (hs p hp).1.pos
    have a : 1 ≤ n / p := (Nat.le_div_iff_mul_le pos).2 (by simpa using (hs p hp).2.2)
    have b := (Nat.div_lt_iff_lt_mul pos).1 (Nat.lt_succ_self (n/p))
    have c : n ≤ 2*(n/p)*p := b.le.trans (Nat.mul_le_mul_right _ (by omega))
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    exact_mod_cast c
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  rw [mul_sum]
  refine (sum_le_sum one).trans ?_
  rw [← mul_sum, ← Nat.cast_sum]
  have hh : (↑(∑ p ∈ s, n/p):ℝ) ≤ 2*n := by exact_mod_cast hsum
  linarith

def peak (x j : ℕ) : ℕ := x^(2^j)

lemma peak_step (x j : ℕ) : peak x (j+1) = peak x j * peak x j := by
  rw [peak,peak,pow_succ 2,pow_mul,sq]

lemma peak_ge {x : ℕ} (hx : 0 < x) (j : ℕ) : x ≤ peak x j := by
  exact (pow_one x).ge.trans (Nat.pow_le_pow_right hx (by positivity : 0 < 2^j))

lemma peak_join (x i j : ℕ) : peak (peak x i) j = peak x (i+j) := by
  rw [peak,peak,peak,pow_add,pow_mul]

lemma across_squares {x : ℕ} (hx : 2 ≤ x) (j : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ x < p ∧ p ≤ peak x j) :
    ∑ p ∈ s, 1 / (p:ℝ) ≤ 4 * (j:ℝ) := by
  induction j generalizing s with
  | zero =>
    have hz : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      (hs p hp).2.1.not_ge (by simpa [peak] using (hs p hp).2.2)
    simp [hz]
  | succ j ih =>
    have hj := hx.trans (peak_ge (by omega) j)
    have a := ih (s.filter fun p => p ≤ peak x j) (fun p hp =>
      ⟨(hs p (mem_filter.mp hp).1).1,(hs p (mem_filter.mp hp).1).2.1,(mem_filter.mp hp).2⟩)
    have b := square_reciprocal hj (s.filter fun p => ¬ p ≤ peak x j) (by
      intro p hp
      obtain ⟨hp,gt⟩ := mem_filter.mp hp
      exact ⟨(hs p hp).1,lt_of_not_ge gt,by rw [←peak_step];exact (hs p hp).2.2⟩)
    rw [← sum_filter_add_sum_filter_not s (fun p => p ≤ peak x j)]
    push_cast
    linarith

end Twins

/-! ## 5. Exact counts and bounds on discrepancies -/

namespace Twins
open Finset

def sectionAt (W d a : ℕ) := {i ∈ range W | i ≡ a [MOD d]}

/-- Discrepancy on progressions whose step avoids all the marked primes. -/
def Tracks (W P : ℕ) (f : ℕ → ℝ) (m err : ℝ) : Prop :=
  ∀ d a : ℕ, 0 < d → d.Coprime P →
    |(∑ i ∈ sectionAt W d a, f i) - (W:ℝ) * m / d| ≤ err

lemma bare_track (W : ℕ) : Tracks W 1 (fun _ => 1) 1 1 := by
  intro d a pd _
  let s := sectionAt W d a
  have lower : W/d ≤ s.card := by
    rw [← card_range (W/d)]
    apply card_le_card_of_injOn (fun j => d*j + a%d)
    · intro j hj
      have le : d*j+d ≤ W := by
        rw [← Nat.mul_succ]
        exact (Nat.mul_le_mul_left d (mem_range.mp hj)).trans (Nat.mul_div_le _ _)
      refine mem_filter.mpr ⟨mem_range.mpr (by dsimp; have := Nat.mod_lt a pd;omega),?_⟩
      show (d*j+a%d)%d = a%d
      simp [Nat.add_mod]
    · intro j _ k _ eq
      exact Nat.eq_of_mul_eq_mul_left pd (Nat.add_right_cancel eq)
  have upper : s.card ≤ W/d+1 := by
    rw [← card_range (W/d+1)]
    apply card_le_card_of_injOn (fun j => j/d)
    · intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hj).1).le))
    · intro j hj k hk eq
      have same : j%d = k%d := (mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm
      change j/d=k/d at eq
      have a₁ := Nat.div_add_mod j d
      rw [eq,same,Nat.div_add_mod] at a₁
      exact a₁.symm
  have a₁ : (s.card:ℝ)*d ≤ W+d := by
    exact_mod_cast ((Nat.mul_le_mul_right d upper).trans
      (by rw [add_mul,one_mul];exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _))
  have a₂ : (W:ℝ) ≤ (s.card+1:ℝ)*d := by
    exact_mod_cast (((Nat.div_lt_iff_lt_mul pd).mp
      (Nat.lt_succ_of_le lower)).le)
  rw [sum_const,nsmul_eq_mul,mul_one,mul_one,abs_sub_le_iff]
  change (s.card:ℝ)-W/d ≤ 1 ∧ (W:ℝ)/d-s.card ≤ 1
  have dp : 0 < (d:ℝ) := by positivity
  constructor
  · rw [sub_le_comm, le_div_iff₀ dp]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ dp]
    linarith

/-- Multiplication by this weight preserves discrepancy estimates on
coprime sets of primes. The cost multiplies the old error bound. -/
def Packet (P : ℕ) (f : ℕ → ℝ) (m cost : ℝ) : Prop :=
  ∀ ⦃W Q : ℕ⦄ ⦃g : ℕ → ℝ⦄ ⦃n e : ℝ⦄, P.Coprime Q → 0 ≤ e →
    Tracks W Q g n e → Tracks W (P*Q) (fun i => f i * g i) (m*n) (cost*e)

namespace Packet
variable {P Q : ℕ} {f g : ℕ → ℝ} {m n c d : ℝ}

lemma track (h : Packet P f m c) (W : ℕ) : Tracks W P f m c := by
  simpa using h (Nat.coprime_one_right _) zero_le_one (bare_track W)

lemma one : Packet 1 (fun _ => 1) 1 1 := by
  intro W Q g n e cp pe hg
  simpa using hg

lemma zero (P : ℕ) : Packet P (fun _ => 0) 0 0 := by
  intro W Q g n e cp pe hg d a pd cpd
  simp

lemma enlarge (h : Packet P f m c) (hp : P ∣ Q) (hc : c ≤ d) :
    Packet Q f m d := by
  intro W M u v e cp pe ht k a pk ck
  exact (h (cp.of_dvd_left hp) pe ht k a pk
    (ck.of_dvd_right (Nat.mul_dvd_mul_right hp M))).trans (mul_le_mul_of_nonneg_right hc pe)

lemma scale (h : Packet P f m c) (r : ℝ) :
    Packet P (fun i => r * f i) (r*m) (|r| * c) := by
  intro W Q g n e cp pe hg k a pk ck
  have step := mul_le_mul_of_nonneg_left (h cp pe hg k a pk ck) (abs_nonneg r)
  simp_rw [mul_assoc r, ← mul_sum]
  rw [show (W:ℝ) * (r * (m*n)) / k = r * (W * (m*n) / k) by ring, ← mul_sub, abs_mul,
    mul_assoc]
  exact step

lemma add (h : Packet P f m c) (j : Packet P g n d) :
    Packet P (fun i => f i + g i) (m+n) (c+d) := by
  intro W M u v e cp pe ht k a pk ck
  simp_rw [add_mul, sum_add_distrib, mul_add,add_div]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h cp pe ht k a pk ck) (j cp pe ht k a pk ck))

lemma sub (h : Packet P f m c) (j : Packet P g n d) :
    Packet P (fun i => f i - g i) (m-n) (c+d) := by
  intro W M u v e cp pe ht
  simpa only [neg_mul,one_mul,abs_neg,abs_one,sub_eq_add_neg] using h.add (j.scale (-1)) cp pe ht

lemma mul (h : Packet P f m c) (j : Packet Q g n d) (hp : P.Coprime Q) (bd : 0 ≤ d) :
    Packet (P*Q) (fun i => f i * g i) (m*n) (c*d) := by
  intro W M u v e cp pe ht
  have h₁ := j (cp.of_dvd_left (dvd_mul_left Q P)) pe ht
  have h₂ := h (hp.mul_right (cp.of_dvd_left (dvd_mul_right P Q))) (mul_nonneg bd pe) h₁
  simpa only [mul_assoc] using h₂

end Packet
end Twins

/-! ## 6. Operations on finite sums of congruence indicators -/

namespace Twins
open Finset

namespace Packet
variable {P : ℕ}

lemma sum {I : Type} {s : Finset I} {f : I → ℕ → ℝ} {m c : I → ℝ}
    (h : ∀ i ∈ s, Packet P (f i) (m i) (c i)) :
    Packet P (fun j => ∑ i ∈ s, f i j) (∑ i ∈ s, m i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [sum_empty]
    exact zero P
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma prod {s : Finset ℕ} {f : ℕ → ℕ → ℝ} {m c : ℕ → ℝ}
    (pr : ∀ p ∈ s, p.Prime) (hc : ∀ p ∈ s, 0 ≤ c p)
    (h : ∀ p ∈ s, Packet p (f p) (m p) (c p)) :
    Packet (∏ p ∈ s, p) (fun j => ∏ p ∈ s, f p j) (∏ p ∈ s, m p) (∏ p ∈ s, c p) := by
  induction s using Finset.induction with
  | empty =>
    simp only [prod_empty]
    exact one
  | @insert p s hp ih =>
    have sp : ∀ q ∈ s, q.Prime := fun q hq => pr q (mem_insert_of_mem hq)
    have sc : ∀ q ∈ s, 0 ≤ c q := fun q hq => hc q (mem_insert_of_mem hq)
    have cp : p.Coprime (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes (pr p (mem_insert_self ..)) (sp q hq)).2
          (by rintro rfl;contradiction)
    simp only [prod_insert hp]
    exact (h p (mem_insert_self ..)).mul (ih sp sc (fun q hq => h q (mem_insert_of_mem hq)))
      cp (prod_nonneg sc)

lemma residue {p : ℕ} (pp : 0 < p) (b : ℕ) :
    Packet p (fun i => if i ≡ b [MOD p] then 1 else 0) (1/(p:ℝ)) 1 := by
  intro W Q g n e cp pe ht d a pd cd
  have dp := cd.of_dvd_right (dvd_mul_right p Q)
  obtain ⟨r,_,hd,hp⟩ := crt2 pd pp dp a b
  have eq : (sectionAt W d a).filter (fun i => i ≡ b [MOD p]) = sectionAt W (d*p) r := by
    ext i
    simp only [sectionAt, mem_filter, ← Nat.modEq_and_modEq_iff_modEq_mul dp]
    rw [and_assoc]
    exact and_congr_right fun _ => and_congr ⟨fun h => h.trans hd.symm,
      fun h => h.trans hd⟩ ⟨fun h => h.trans hp.symm,fun h => h.trans hp⟩
  simp only [ite_mul,one_mul,zero_mul, ← sum_filter,eq]
  rw [show (W:ℝ)*(1/p*n)/d = W*n/↑(d*p) by push_cast;ring]
  exact ht _ _ (Nat.mul_pos pd pp)
    ((cd.of_dvd_right (dvd_mul_left Q p)).mul_left cp)

end Packet

def marked (p : ℕ) (s : Finset ℕ) (i : ℕ) : ℝ := if i%p ∈ s then 1 else 0

lemma marked_packet {p : ℕ} (pp : 0 < p) (s : Finset ℕ)
    (h : ∀ i ∈ s, i < p) :
    Packet p (marked p s) ((s.card:ℝ)/p) (p:ℝ) := by
  have eq : marked p s = fun i => ∑ b ∈ s, if i ≡ b [MOD p] then (1:ℝ) else 0 := by
    funext i
    have same (b) (hb : b ∈ s) : i ≡ b [MOD p] ↔ i%p=b := by
      change i%p=b%p ↔ _
      rw [Nat.mod_eq_of_lt (h b hb)]
    rw [sum_congr rfl (fun b hb => if_congr (same b hb) rfl rfl),sum_ite_eq]
    rfl
  have sz : s.card ≤ p := by
    simpa using card_le_card (show s ⊆ range p from fun i hi => mem_range.mpr (h i hi))
  rw [eq]
  have we : (s.card:ℝ)/p = ∑ _b ∈ s, 1/(p:ℝ) := by simp [div_eq_mul_inv]
  rw [we]
  exact (Packet.sum (s:=s) (c:=fun _ => (1:ℝ))
    (fun b _ => Packet.residue pp b)).enlarge (dvd_refl _) (by simp; exact sz)

end Twins

/-! ## 7. Two sides of inclusion and exclusion -/

namespace Twins
open Finset

/-- Truncated expansion of a product of one plus the given weights. -/
def expand (s : Finset ℕ) (k : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, if t.card ≤ k then ∏ p ∈ t, u p else 0

lemma expand_zero (s : Finset ℕ) (u : ℕ → ℝ) : expand s 0 u = 1 := by
  unfold expand
  simp only [Nat.le_zero,card_eq_zero]
  rw [sum_ite_eq']
  simp

lemma expand_step {s : Finset ℕ} {p : ℕ} (hp : p ∉ s) (k : ℕ) (u : ℕ → ℝ) :
    expand (insert p s) (k+1) u = expand s (k+1) u + u p * expand s k u := by
  unfold expand
  rw [sum_powerset_insert hp, mul_sum]
  congr 1
  refine sum_congr rfl ?_
  intro t ht
  have hn : p ∉ t := fun h => hp (mem_powerset.mp ht h)
  rw [card_insert_of_notMem hn,prod_insert hn, mul_ite,mul_zero]
  simp

lemma expand_le {s : Finset ℕ} {u : ℕ → ℝ} (k : ℕ)
    (hn : ∀ p ∈ s, 0 ≤ u p) :
    expand s k u ≤ ∏ p ∈ s, (1+u p) := by
  rw [prod_one_add]
  unfold expand
  refine sum_le_sum fun t ht => ?_
  split
  · exact le_rfl
  · exact prod_nonneg fun i hi => hn i (mem_powerset.mp ht hi)

/-- Signed remainder with a positive majorant of the same degree.
The estimate applies both to indicators and to probabilities. -/
lemma signed_remainder {s : Finset ℕ} {x : ℕ → ℝ} (hx : ∀ p ∈ s, x p ∈ Set.Icc 0 1)
    (k : ℕ) :
    let err := (-2:ℝ)^k * (expand s k (fun i => -x i) - ∏ p ∈ s, (1-x p))
    0 ≤ err ∧ err ≤ expand s k (fun i => 2*x i) := by
  induction s using Finset.induction generalizing k with
  | empty => simp [expand]
  | @insert p s hp ih =>
    have rest : ∀ q ∈ s, x q ∈ Set.Icc 0 1 := fun q hq => hx q (mem_insert_of_mem hq)
    have hx₀ := (hx p (mem_insert_self ..)).1
    have hx₁ := (hx p (mem_insert_self ..)).2
    cases k with
    | zero =>
      simp only [pow_zero,one_mul,expand_zero]
      have v : 0 ≤ ∏ i ∈ insert p s, (1-x i) :=
        prod_nonneg fun i hi => sub_nonneg.mpr (hx i hi).2
      have w : (∏ i ∈ insert p s, (1-x i)) ≤ 1 :=
        prod_le_one (fun i hi => sub_nonneg.mpr (hx i hi).2)
          (fun i hi => sub_le_self _ (hx i hi).1)
      exact ⟨sub_nonneg.mpr w,sub_le_self _ v⟩
    | succ k =>
      have a := ih rest (k+1)
      have b := ih rest k
      dsimp only at a b ⊢
      rw [expand_step hp,prod_insert hp,expand_step hp]
      have eq : (-2:ℝ)^(k+1) * (expand s (k+1) (fun i => -x i) +
          -x p * expand s k (fun i => -x i) - (1-x p)*(∏ i ∈ s, (1-x i))) =
        (-2:ℝ)^(k+1)*(expand s (k+1) (fun i => -x i) - ∏ i ∈ s, (1-x i)) +
        2*x p*((-2:ℝ)^k*(expand s k (fun i => -x i) - ∏ i ∈ s, (1-x i))) := by ring
      rw [eq]
      have nn : 0 ≤ 2*x p := by positivity
      exact ⟨add_nonneg a.1 (mul_nonneg nn b.1),add_le_add a.2
        (mul_le_mul_of_nonneg_left b.2 nn)⟩

def top (s : Finset ℕ) (k : ℕ) (x : ℕ → ℝ) := expand s k (fun i => -x i)
noncomputable def slack (s : Finset ℕ) (k : ℕ) (x : ℕ → ℝ) :=
  (1/(2:ℝ)^k) * expand s k (fun i => 2*x i)

lemma truncate_bounds {s : Finset ℕ} {x : ℕ → ℝ}
    (hx : ∀ p ∈ s, x p ∈ Set.Icc 0 1)
    {k : ℕ} (hk : Even k) :
    top s k x - slack s k x ≤ ∏ p ∈ s, (1-x p) ∧
      (∏ p ∈ s, (1-x p)) ≤ top s k x := by
  have rem := signed_remainder hx k
  dsimp only at rem
  rw [hk.neg_pow] at rem
  have pt : (0:ℝ) < 2^k := by positivity
  have low := nonneg_of_mul_nonneg_right rem.1 pt
  unfold top slack
  rw [one_div, inv_mul_eq_div]
  exact ⟨sub_le_comm.mpr ((le_div_iff₀ pt).mpr (by rw [mul_comm];exact rem.2)), sub_nonneg.mp low⟩

end Twins

/-! ## 8. Bounds for the main terms -/

namespace Twins
open Finset

lemma product_bound {s : Finset ℕ} {f : ℕ → ℝ} {n : ℕ}
    (nn : ∀ i ∈ s, 0 ≤ f i) (sum : ∑ i ∈ s, f i ≤ (n:ℝ)) :
    (∏ i ∈ s, (1 + f i)) ≤ (2:ℝ)^(2*n) := by
  calc
    _ ≤ ∏ i ∈ s, Real.exp (f i) := by
      apply prod_le_prod (fun i hi => add_nonneg zero_le_one (nn i hi))
      intro i hi
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp (∑ i ∈ s, f i) := (Real.exp_sum ..).symm
    _ ≤ Real.exp (↑n * 1) := Real.exp_le_exp.mpr (by rwa [mul_one])
    _ ≤ _ := by
      rw [Real.exp_nat_mul, pow_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le
        (by linarith [Real.exp_one_lt_d9]) n

def depthLimit (R j : ℕ) := 2*(32*R+j+3)

/-- A block with total mass at most 4R can be cut off at a degree
linear in R and depth while controlling its relative error. -/
lemma top_weight {s : Finset ℕ} {u : ℕ → ℝ} {R j k : ℕ}
    (small : ∀ p ∈ s, 0 ≤ u p ∧ u p ≤ 1/2) (total : ∑ p ∈ s, u p ≤ 4*(R:ℝ))
    (hk : k = depthLimit R j) :
    1/(2:ℝ)^(16*R) ≤ top s k u ∧
    slack s k u ≤ 1/(2:ℝ)^(j+3)*top s k u := by
  have nn : ∀ p ∈ s, 0 ≤ 2*u p := fun p hp => mul_nonneg (by norm_num) (small p hp).1
  have dbl : ∑ p ∈ s, 2*u p ≤ (↑(8*R):ℝ) := by rw [← mul_sum];push_cast;linarith
  have eq : 2*(8*R) = 16*R := by ring
  have prod := product_bound nn dbl
  rw [eq] at prod
  have pos : 0 ≤ ∏ i ∈ s, (1-u i) :=
    prod_nonneg fun i hi => sub_nonneg.mpr (by linarith [(small i hi).2])
  have rev : 1 ≤ (∏ i ∈ s, (1-u i)) * 2^(16*R) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left prod pos)
    rw [← prod_mul_distrib]
    refine one_le_prod ?_
    intro i hi
    obtain ⟨a,b⟩ := small i hi
    nlinarith
  have le : 1/(2:ℝ)^(16*R) ≤ top s k u := by
    refine ((div_le_iff₀ (by positivity : (0:ℝ)<2^(16*R))).mpr rev).trans
      (truncate_bounds ?_ ?_).2
    · intro p hp
      exact ⟨(small p hp).1,by linarith [(small p hp).2]⟩
    · rw [hk,depthLimit]
      exact even_two_mul _
  refine ⟨le,?_⟩
  unfold slack
  calc
    _ ≤ 1/(2:ℝ)^k * 2^(16*R) :=
      mul_le_mul_of_nonneg_left ((expand_le k nn).trans prod) (by positivity)
    _ ≤ 1/(2:ℝ)^(j+3) * (1/(2:ℝ)^(16*R)) := by
      rw [div_mul_eq_mul_div, one_mul, div_mul_div_comm,one_mul,←pow_add,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      rw [hk,depthLimit]
      omega
    _ ≤ _ := mul_le_mul_of_nonneg_left le (by positivity)

/-- The model weight also bounds the sum over the small squarefree divisors
of a rough number. -/
lemma rough_weight {z j B : ℕ} (hz : 2 ≤ z) (hb : B ≤ peak z j)
    (s : Finset ℕ)
    (hs : ∀ d ∈ s, Squarefree d ∧ d ≤ B ∧ ∀ p ∈ d.primeFactors, z < p) :
    ∑ d ∈ s, 1/(d:ℝ) ≤ (2:ℝ)^(8*j) := by
  let P := (Ioc z B).filter Nat.Prime
  have cond (p) (hp : p ∈ P) : p.Prime ∧ z < p ∧ p ≤ peak z j := by
    obtain ⟨h,pr⟩ := mem_filter.mp hp
    exact ⟨pr,(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans hb⟩
  have sub : s.image Nat.primeFactors ⊆ P.powerset := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨sf,lim,rough⟩ := hs d hd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨rough p hp,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero sf.ne_zero) (Nat.dvd_of_mem_primeFactors hp)).trans lim⟩,
      Nat.prime_of_mem_primeFactors hp⟩
  have inject : Set.InjOn Nat.primeFactors s := by
    intro i hi j hj e
    exact (Nat.prod_primeFactors_of_squarefree (hs i hi).1).symm.trans
      (e ▸ Nat.prod_primeFactors_of_squarefree (hs j hj).1)
  have bd : ∑ i ∈ P, 1/(i:ℝ) ≤ (↑(4*j):ℝ) := by
    push_cast
    exact across_squares hz j P cond
  calc
    _ = ∑ t ∈ s.image Nat.primeFactors, ∏ p ∈ t, (1/(p:ℝ)) := by
      rw [sum_image inject]
      refine sum_congr rfl ?_
      intro d hd
      simp
      have key := congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree (hs d hd).1).symm
      rw [Nat.cast_prod] at key
      exact key
    _ ≤ ∑ t ∈ P.powerset, ∏ p ∈ t, (1/(p:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => prod_nonneg (fun _ _ => by positivity))
    _ ≤ _ := by
      rw [← prod_one_add]
      simpa only [show 2*(4*j)=8*j by ring] using
        product_bound (fun i (_ : i ∈ P) => by positivity) bd

end Twins

/-! ## 9. Cost of the truncated expansions -/

namespace Twins
open Finset

lemma expansion_cost {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (sz : s.card ≤ z)
    (k : ℕ) :
    expand s k (fun _ => 2*(z:ℝ)) ≤ (z:ℝ)^(3*k+2) := by
  have lower : (2:ℝ) ≤ z := by exact_mod_cast hz
  have pz : (0:ℝ) < z := by linarith
  have sum : (∑ _p ∈ s, 1/(z:ℝ)) ≤ (↑(1:ℕ):ℝ) := by
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,Nat.cast_one,div_le_iff₀ pz,one_mul]
    exact_mod_cast sz
  have prob := product_bound (s:=s) (f:=fun _ => 1/(z:ℝ)) (fun _ _ => by positivity) sum
  rw [prod_one_add] at prob
  calc
    _ ≤ (z:ℝ)^(3*k) * (∑ t ∈ s.powerset, ∏ _p ∈ t, 1/(z:ℝ)) := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro t _
      simp only [prod_const, one_div, inv_pow, ← div_eq_mul_inv]
      split
      · rename_i ht
        rw [le_div_iff₀ (by positivity), ← mul_pow,pow_mul (z:ℝ) 3 k]
        have a : 2*(z:ℝ)*z ≤ (z:ℝ)^3 := by
          rw [pow_succ, sq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lower pz.le) pz.le
        exact (pow_le_pow_left₀ (by positivity) a _).trans
          (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) ht)
      · positivity
    _ ≤ (z:ℝ)^(3*k) * 2^(2*1) := mul_le_mul_of_nonneg_left prob (by positivity)
    _ ≤ _ := by
      rw [pow_add,mul_one]
      gcongr

variable {s : Finset ℕ} {f : ℕ → ℕ → ℝ} {x : ℕ → ℝ} {z : ℕ}

lemma expansion_packet (pr : ∀ p ∈ s, p.Prime)
    (hz : 2 ≤ z) (sz : s.card ≤ z)
    (h : ∀ p ∈ s, Packet p (f p) (x p) (2*(z:ℝ))) (k : ℕ) :
    Packet (∏ p ∈ s, p) (fun i => expand s k (fun p => f p i)) (expand s k x)
      ((z:ℝ)^(3*k+2)) := by
  let P := ∏ p ∈ s, p
  have sub (t : Finset ℕ) (ht : t ∈ s.powerset) :
      Packet P (fun i => if t.card ≤ k then ∏ p ∈ t, f p i else 0)
        (if t.card ≤ k then ∏ p ∈ t, x p else 0)
        (if t.card ≤ k then ∏ _p ∈ t, 2*(z:ℝ) else 0) := by
    by_cases a : t.card ≤ k
    · simp only [if_pos a]
      have st := mem_powerset.mp ht
      exact (Packet.prod (fun p hp => pr p (st hp)) (fun p _ => by positivity)
        (fun p hp => h p (st hp))).enlarge (Finset.prod_dvd_prod_of_subset t s (fun p => p) st) le_rfl
    · simp only [if_neg a]
      exact Packet.zero _
  exact (Packet.sum sub).enlarge (dvd_refl _) (expansion_cost hz sz k)

lemma truncation_packet (pr : ∀ p ∈ s, p.Prime)
    (hz : 2 ≤ z) (sz : s.card ≤ z)
    (h : ∀ p ∈ s, Packet p (f p) (x p) (p:ℝ)) (up : ∀ p ∈ s, p ≤ z) (k : ℕ) :
    Packet (∏ p ∈ s, p) (fun i => top s k (fun p => f p i)) (top s k x)
      ((z:ℝ)^(3*k+3)) ∧
    Packet (∏ p ∈ s, p) (fun i => top s k (fun p => f p i) - slack s k (fun p => f p i))
      (top s k x - slack s k x) ((z:ℝ)^(3*k+3)) := by
  have topP := expansion_packet (f:=fun p i => -f p i) (x:=fun p => -x p) pr hz sz
    (by
      intro p hp
      have pp : (p:ℝ) ≤ z := by exact_mod_cast up p hp
      simpa only [neg_mul,one_mul] using ((h p hp).scale (-1)).enlarge
        (dvd_refl p) (show |(-1:ℝ)| * p ≤ 2*z by rw [abs_neg,abs_one];linarith)) k
  have slackP := expansion_packet (f:=fun p i => 2*f p i) (x:=fun p => 2*x p) pr hz sz
    (by
      intro p hp
      have pp : (p:ℝ) ≤ z := by exact_mod_cast up p hp
      exact ((h p hp).scale 2).enlarge (dvd_refl p)
        (by rw [abs_of_pos (by norm_num : (0:ℝ) < 2)];gcongr)) k
  have cap : (z:ℝ)^(3*k+2) + |1/(2:ℝ)^k| * (z:ℝ)^(3*k+2) ≤ (z:ℝ)^(3*k+3) := by
    have a : |1/(2:ℝ)^k| ≤ 1 := by
      rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity),one_mul]
      exact one_le_pow₀ (by norm_num)
    have b : (2:ℝ) ≤ z := by exact_mod_cast hz
    rw [← one_add_mul, pow_succ' (z:ℝ) (3*k+2)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact ⟨topP.enlarge (dvd_refl _) ((le_add_of_nonneg_right (by positivity)).trans cap),
    (topP.sub (slackP.scale (1/2^k))).enlarge (dvd_refl _) cap⟩

end Twins

/-! ## 10. Composing upper and lower bounds -/

namespace Twins
open Finset

/-- Upper and lower approximants with a common error budget and
a controlled relative gap between their model means. -/
def Brackets (P : ℕ) (f : ℕ → ℝ) (C D δ : ℝ) : Prop :=
  ∃ (U L : ℕ → ℝ) (u l : ℝ),
    Packet P U u C ∧ Packet P L l C ∧
    D ≤ u ∧ 0 ≤ u ∧ u - l ≤ δ*u ∧
    ∀ i, 0 ≤ f i ∧ L i ≤ f i ∧ f i ≤ U i

namespace Brackets
variable {P Q : ℕ} {f g : ℕ → ℝ} {a b c d δ ε : ℝ}

lemma relax (h : Brackets P f a c δ) {a' c' δ' : ℝ}
    (ha : a ≤ a') (hc : c' ≤ c) (hd : δ ≤ δ') : Brackets P f a' c' δ' := by
  obtain ⟨U,L,u,l,hi,lo,m,pos,gap,br⟩ := h
  exact ⟨U,L,u,l,hi.enlarge (dvd_refl _) ha,lo.enlarge (dvd_refl _) ha,hc.trans m,
    pos,gap.trans (mul_le_mul_of_nonneg_right hd pos),br⟩

lemma base : Brackets 1 (fun _ => 1) 1 1 0 :=
  ⟨_,_,_,_,Packet.one,Packet.one,le_rfl,zero_le_one,by norm_num,
    fun _ => ⟨zero_le_one,le_rfl,le_rfl⟩⟩

lemma join (h : Brackets P f a c δ) (k : Brackets Q g b d ε) (cp : P.Coprime Q)
    (na : 0 ≤ a) (nb : 0 ≤ b) (nd : 0 ≤ d) :
    Brackets (P*Q) (fun i => f i * g i) (3*(a*b)) (c*d) (δ+ε) := by
  obtain ⟨U,L,u,l,hi,lo,m,pos,gap,br⟩ := h
  obtain ⟨V,K,v,t,hv,ht,bnd,pv,loss,other⟩ := k
  have topP := hi.mul hv cp nb
  have lowP := ((lo.mul hv cp nb).add (hi.mul ht cp nb)).sub topP
  refine ⟨_,_,_,_,topP.enlarge (dvd_refl _) (by nlinarith [mul_nonneg na nb]),
    lowP.enlarge (dvd_refl _) (by linarith), mul_le_mul m bnd nd pos,
    mul_nonneg pos pv, ?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right gap pv, mul_le_mul_of_nonneg_left loss pos]
  · intro i
    dsimp only
    obtain ⟨ef,lf,fu⟩ := br i
    obtain ⟨eg,kg,gv⟩ := other i
    have nU := ef.trans fu
    have nV := eg.trans gv
    refine ⟨mul_nonneg ef eg,?_,mul_le_mul fu gv eg nU⟩
    linarith [mul_le_mul_of_nonneg_right lf nV, mul_le_mul_of_nonneg_left kg nU,
      mul_nonneg (sub_nonneg.mpr fu) (sub_nonneg.mpr gv)]

end Brackets

def clearWeight (s : Finset ℕ) (F : ℕ → Finset ℕ) (i : ℕ) : ℝ :=
  ∏ p ∈ s, (1 - marked p (F p) i)

lemma clearWeight_eq {s : Finset ℕ} (F : ℕ → Finset ℕ) (i : ℕ) :
    clearWeight s F i = if ∀ p ∈ s, i%p ∉ F p then 1 else 0 := by
  unfold clearWeight
  split
  · rename_i h
    exact prod_eq_one fun p hp => by simp [marked,h p hp]
  · rename_i h
    push Not at h
    obtain ⟨p,hp,e⟩ := h
    exact prod_eq_zero hp (by simp [marked,e])

lemma block_brackets {R z : ℕ} (hz : 2 ≤ z) (hr : 2*R ≤ z) (j : ℕ)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ z < p ∧ p ≤ z*z)
    (F : ℕ → Finset ℕ)
    (hh : ∀ p ∈ s, (F p).card ≤ R ∧ ∀ i ∈ F p, i < p) :
    Brackets (∏ p ∈ s, p) (clearWeight s F)
      ((↑(z*z):ℝ)^(3*depthLimit R j+3)) (1/2^(16*R)) (1/2^(j+3)) := by
  let f := fun p => marked p (F p)
  let x := fun p => ((F p).card:ℝ)/p
  let k := depthLimit R j
  have small (p) (hp : p ∈ s) : 0 ≤ x p ∧ x p ≤ 1/2 := by
    have pp := (hs p hp).1.pos
    have h : 2*(F p).card ≤ p := by have := (hh p hp).1;have := (hs p hp).2.1;omega
    have re : 2*((F p).card:ℝ) ≤ p := by exact_mod_cast h
    unfold x
    exact ⟨by positivity,by rw [div_le_iff₀ (by positivity)];linarith⟩
  have total : ∑ p ∈ s, x p ≤ 4*(R:ℝ) := by
    calc
      _ ≤ ∑ p ∈ s, R * (1/(p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        rw [← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (hh p hp).1) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum,mul_comm (4:ℝ)]
        exact mul_le_mul_of_nonneg_left (square_reciprocal hz s hs) (by positivity)
  obtain ⟨lo,loss⟩ := top_weight small total (show k = depthLimit R j from rfl)
  have card : s.card ≤ z*z := by
    have sub : s ⊆ Icc 1 (z*z) := fun p hp =>
      mem_Icc.mpr ⟨(hs p hp).1.pos,(hs p hp).2.2⟩
    simpa [Nat.card_Icc] using card_le_card sub
  obtain ⟨hu,hl⟩ := truncation_packet (f:=f) (x:=x)
    (fun p hp => (hs p hp).1) (by nlinarith : 2 ≤ z*z) card
    (fun p hp => marked_packet (hs p hp).1.pos _ (hh p hp).2)
    (fun p hp => (hs p hp).2.2) k
  refine ⟨_,_,_,_,hu,hl,lo,le_trans (by positivity) lo,?_,?_⟩
  · rwa [sub_sub_cancel]
  intro i
  have bd (p : ℕ) (_ : p ∈ s) : f p i ∈ Set.Icc 0 1 := by
    unfold f marked
    split <;> simp
  have e : Even k := even_two_mul _
  exact ⟨prod_nonneg (fun p hp => sub_nonneg.mpr (bd p hp).2), truncate_bounds bd e⟩

end Twins

/-! ## 11. Sieving in successive layers -/

namespace Twins
open Finset

def band (a b : ℕ) := (Ioc a b).filter Nat.Prime

lemma mem_band {a b p : ℕ} : p ∈ band a b ↔ p.Prime ∧ a < p ∧ p ≤ b := by
  simp [band,and_comm]

lemma adjacent {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    band a c = band a b ∪ band b c ∧ Disjoint (band a b) (band b c) := by
  constructor
  · ext p
    rw [mem_union,mem_band,mem_band,mem_band]
    by_cases h : p.Prime
    · simp only [h,true_and];omega
    · simp [h]
  · exact disjoint_left.mpr fun p hp hq =>
      (mem_band.mp hq).2.1.not_ge (mem_band.mp hp).2.2

lemma band_coprime {a b c : ℕ} :
    (∏ p ∈ band a b, p).Coprime (∏ q ∈ band b c, q) := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have pp := mem_band.mp hp
  have pq := mem_band.mp hq
  exact (Nat.coprime_primes pp.1 pq.1).2 (pp.2.2.trans_lt pq.2.1).ne

def maxCost (R j : ℕ) := 1024*(R+j+1)

lemma cost_step {z R : ℕ} (hz : 2 ≤ z) (hr : 1 ≤ R) (j : ℕ) :
    3*((z:ℝ)^maxCost R (j+1) * (↑(z*z):ℝ)^(3*depthLimit R j+3))
    ≤ (↑(z*z):ℝ)^maxCost R j := by
  have a : 2 ≤ (z:ℝ) := by exact_mod_cast hz
  have b : 3 ≤ (z:ℝ)^2 := by nlinarith
  rw [Nat.cast_mul,←sq,←pow_mul,←pow_mul]
  refine (mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤
    (z:ℝ)^maxCost R (j+1) * (z:ℝ)^(2*(3*depthLimit R j+3)))).trans ?_
  rw [←pow_add,←pow_add]
  apply pow_le_pow_right₀ (by linarith)
  unfold maxCost depthLimit
  omega

lemma inverse_split (n : ℕ) :
    1/(2:ℝ)^(n+3) + 1/2^(n+3) = 1/2^(n+2) := by
  rw [pow_succ (2:ℝ) (n+2)]
  field_simp
  ring

/-- Recursively split prime ranges at square roots. Smaller primes get
more terms of inclusion-exclusion. -/
theorem sieve_brackets {R A : ℕ} (hr : 1 ≤ R) (ha : 2*R ≤ A)
    (N j : ℕ) (F : ℕ → Finset ℕ)
    (hh : ∀ p ∈ band A (peak A N), (F p).card ≤ R ∧ ∀ i ∈ F p, i < p) :
    Brackets (∏ p ∈ band A (peak A N), p) (clearWeight (band A (peak A N)) F)
      ((peak A N:ℝ)^maxCost R j) (1/2^(16*R*N)) (1/2^(j+2)) := by
  have hA : 2 ≤ A := by omega
  induction N generalizing j with
  | zero =>
    have e : band A (peak A 0) = ∅ := by simp [band,peak]
    rw [e,prod_empty,mul_zero,pow_zero,div_one]
    have f : clearWeight ∅ F = fun _ => 1 := by ext; simp [clearWeight]
    rw [f]
    have w : (1:ℝ) ≤ peak A 0 := by simpa [peak] using (show 1 ≤ A by omega)
    exact Brackets.base.relax (one_le_pow₀ w) le_rfl (by positivity)
  | succ N ih =>
    let z := peak A N
    have az : A ≤ z := peak_ge (by omega) _
    have hz : 2 ≤ z := by omega
    have zz : z ≤ z*z := Nat.le_mul_of_pos_left z (by omega)
    obtain ⟨eq,dis⟩ := adjacent az zz
    rw [peak_step] at hh ⊢
    rw [eq] at hh
    have low := ih (j+1) (fun p hp => hh p (mem_union_left _ hp))
    have high := block_brackets hz (ha.trans az) j (band z (z*z))
      (fun _ hp => mem_band.mp hp) F (fun p hp => hh p (mem_union_right _ hp))
    have joined := low.join high band_coprime (by positivity) (by positivity) (by positivity)
    have both : clearWeight (band A (z*z)) F = fun i =>
        clearWeight (band A z) F i * clearWeight (band z (z*z)) F i := by
      funext i
      unfold clearWeight
      rw [eq,prod_union dis]
    rw [both,eq,prod_union dis]
    refine joined.relax (cost_step hz hr j) ?_ ?_
    · rw [div_mul_div_comm,one_mul,←pow_add,mul_add,mul_one]
    · exact (inverse_split j).le

end Twins

/-! ## 12. Counting inputs after sieving -/

namespace Twins
open Finset

def Sifted (W z : ℕ) (S : Finset ℕ) (u C : ℝ) : Prop :=
  S ⊆ range W ∧ (W:ℝ)*u/2 ≤ S.card ∧
    ∀ d a : ℕ, 0 < d → (∀ p ∈ d.primeFactors, z < p) →
      (#{i ∈ S | i ≡ a [MOD d]}:ℝ) ≤ W*u/d+C

lemma sieve_counts {W z A : ℕ} {F : ℕ → Finset ℕ} {C D : ℝ}
    (h : Brackets (∏ p ∈ band A z, p) (clearWeight (band A z) F) C D (1/4))
    (budget : 4*C ≤ (W:ℝ)*D) :
    ∃ (S : Finset ℕ) (u : ℝ), D ≤ u ∧ Sifted W z S u C ∧
      ∀ i ∈ S, ∀ p ∈ band A z, i%p ∉ F p := by
  let t := band A z
  let S := {i ∈ range W | ∀ p ∈ t, i%p ∉ F p}
  obtain ⟨U,L,u,l,topP,lowP,du,pu,gap,br⟩ := h
  refine ⟨S,u,du,⟨filter_subset _ _,?_,?_⟩, fun i hi => (mem_filter.mp hi).2⟩
  · have card : (S.card:ℝ) = ∑ i ∈ range W, clearWeight t F i := by
      simp only [S,clearWeight_eq, ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have tr := (abs_sub_le_iff.mp (lowP.track W 1 0 (by decide) (Nat.coprime_one_left _))).2
    have eq : sectionAt W 1 0 = range W := by
      ext i
      simp [sectionAt,Nat.ModEq];omega
    rw [eq,Nat.cast_one,div_one] at tr
    rw [card]
    refine le_trans ?_ (sum_le_sum (s:=range W)
      (fun i _ => show L i ≤ clearWeight t F i from (br i).2.1))
    linarith [mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) W),
      mul_le_mul_of_nonneg_left du (Nat.cast_nonneg (α:=ℝ) W)]
  · intro d a pd hpf
    have cop : d.Coprime (∏ p ∈ t, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have pp := mem_band.mp hp
      exact Nat.Coprime.symm (pp.1.coprime_iff_not_dvd.mpr fun hd =>
        (hpf p (Nat.mem_primeFactors.mpr ⟨pp.1,hd,pd.ne'⟩)).not_ge pp.2.2)
    have eq : {i ∈ S | i ≡ a [MOD d]} =
        {i ∈ sectionAt W d a | ∀ p ∈ t, i%p ∉ F p} := by
      ext i
      simp only [S,sectionAt,mem_filter]
      tauto
    have key := (abs_sub_le_iff.mp (topP.track W d a pd cop)).1
    calc
      _ = ∑ i ∈ sectionAt W d a, clearWeight t F i := by
        rw [eq]
        simp only [clearWeight_eq,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      _ ≤ ∑ i ∈ sectionAt W d a, U i := sum_le_sum fun i _ => (br i).2.2
      _ ≤ _ := by linarith

lemma model_lower {R A N : ℕ} (hr : 1 ≤ R) (base : 1024*R*2^(16*R) ≤ A) :
    (1024:ℝ)*R ≤ (peak A N:ℝ) * (1/2^(16*R*N)) := by
  have a : 0 < A := lt_of_lt_of_le (by positivity) base
  have top : 1024*R*2^(16*R*N) ≤ peak A N := by
    have h1 : 1024*R ≤ A := (Nat.le_mul_of_pos_right _ (by positivity)).trans base
    have h2 : 2^(16*R) ≤ A := (Nat.le_mul_of_pos_left _ (by positivity)).trans base
    rw [pow_mul]
    refine (Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 N)).trans ?_
    rw [←pow_succ']
    exact Nat.pow_le_pow_right a Nat.lt_two_pow_self
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast top

/-- Keep the sieve model mean u, so progressions can be compared to the
actual sifted population without first estimating its order of magnitude. -/
lemma sift {R A N r z Y : ℕ} (hr : R = 2^r) (base : 1024*R*2^(16*R) ≤ A)
    (hz : z = peak A N) (hy : Y = peak z (r+12)) (F : ℕ → Finset ℕ)
    (hh : ∀ p ∈ band A z, (F p).card ≤ R ∧ ∀ i ∈ F p, i < p) :
    ∃ (S : Finset ℕ) (u : ℝ), 1024*R ≤ (z:ℝ)*u ∧ Sifted (Y^8) z S u Y ∧
      ∀ i ∈ S, ∀ p ∈ band A z, i%p ∉ F p := by
  have pr : 1 ≤ R := hr.symm ▸ (by positivity : 0 < 2^r)
  have a : 1024*R ≤ A := (Nat.le_mul_of_pos_right _ (by positivity)).trans base
  have pz : 2 ≤ z := hz.symm ▸ (show 2 ≤ peak A N from
    le_trans (by omega) (peak_ge (by omega) _))
  have zy : z ≤ Y := hy.symm ▸ peak_ge (by omega) _
  have exp : maxCost R 0 ≤ 2^(r+12) := by
    rw [maxCost,pow_add,←hr]
    norm_num
    omega
  have cost : (z:ℝ)^maxCost R 0 ≤ Y := by
    rw [hy,peak,Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ z)) exp
  have br : Brackets (∏ p ∈ band A z, p) (clearWeight (band A z) F)
      (Y:ℝ) (1/2^(16*R*N)) (1/4) := by
    subst z
    exact (sieve_brackets pr (by omega) N 0 F hh).relax cost le_rfl (by norm_num)
  have ml : (1024:ℝ)*R ≤ z*(1/2^(16*R*N)) := by rw [hz];exact model_lower pr base
  have bu : 4*(Y:ℝ) ≤ (↑(Y^8):ℝ)*(1/2^(16*R*N)) := by
    have sz : 4 ≤ (1024:ℝ)*R := by
      have h : (1:ℝ) ≤ R := by exact_mod_cast pr
      linarith
    calc
      _ ≤ z*(1/2^(16*R*N))*(Y:ℝ) := mul_le_mul_of_nonneg_right (sz.trans ml) (by positivity)
      _ = (↑(z*Y):ℝ)*(1/2^(16*R*N)) := by push_cast;ring
      _ ≤ _ := by
        have cap : z*Y ≤ Y^8 := by
          refine (Nat.mul_le_mul_right _ zy).trans ?_
          rw [←sq]
          exact Nat.pow_le_pow_right (by omega) (by decide)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity)
  obtain ⟨S,u,hu,hs,cut⟩ := sieve_counts br bu
  exact ⟨S,u,ml.trans (mul_le_mul_of_nonneg_left hu (by positivity)),hs,cut⟩

end Twins

/-! ## 13. Divisor sums on the sifted set -/

namespace Twins
open Finset

theorem count_squarefree {n : ℕ} (hs : Squarefree n) :
    n.divisors.card = 2^n.primeFactors.card := by
  rw [Nat.card_divisors hs.ne_zero]
  calc
    _ = ∏ _p ∈ n.primeFactors, (2 : ℕ) := by
      refine prod_congr rfl ?_
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree hs
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
    _ = _ := by rw [prod_const]


variable {W P B z : ℕ} {f : ℕ → ℕ} {S : Finset ℕ} {u C : ℝ}

lemma small_square_losses (h : Sparse W P B f) (hp : 0 < z)
    (hs : S ⊆ range W) (rough : ∀ i ∈ S, ∀ p ∈ (f i).primeFactors, z < p) :
    #{i ∈ S | ¬ Squarefree (f i)} ≤ W/z + B := by
  let bad (d : ℕ) := (range W).filter fun i => d*d ∣ f i
  have sub : {i ∈ S | ¬ Squarefree (f i)} ⊆ (Ico (z+1) (B+1)).biUnion bad := by
    intro i hi
    obtain ⟨hi,ns⟩ := mem_filter.mp hi
    have iw := mem_range.mp (hs hi)
    rw [Nat.squarefree_iff_prime_squarefree] at ns
    push Not at ns
    obtain ⟨p,pr,d⟩ := ns
    have pb : p*p ≤ B*B := (Nat.le_of_dvd (h.pos i iw) d).trans (h.bound i iw)
    have pl : z < p := rough i hi p (Nat.mem_primeFactors.mpr
      ⟨pr,dvd_trans (dvd_mul_right p p) d,(h.pos i iw).ne'⟩)
    exact mem_biUnion.mpr ⟨p,mem_Ico.mpr ⟨pl,by nlinarith⟩, mem_filter.mpr ⟨hs hi,d⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ d ∈ Ico (z+1) (B+1), (W/(d*d)+1) := sum_le_sum fun d _ => h.hit
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine Nat.add_le_add (sum_square_tail W z B hp) ?_
      simp [Nat.card_Ico]

lemma few_in_class (sifted : Sifted W z S u C) (h : Sparse W P B f)
    (nu : 0 ≤ u) (nc : 0 ≤ C) {d : ℕ} (pd : 0 < d) (hpf : ∀ p ∈ d.primeFactors, z < p) :
    (#{i ∈ S | d ∣ f i}:ℝ) ≤ (W:ℝ)*u/d + C := by
  by_cases ex : ∃ j ∈ S, d ∣ f j
  · obtain ⟨j,hj,dj⟩ := ex
    have sub : {i ∈ S | d ∣ f i} ⊆ {i ∈ S | i ≡ j [MOD d]} := by
      intro i hi
      obtain ⟨hi,di⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,h.spacing i (mem_range.mp (sifted.1 hi)) j
        (mem_range.mp (sifted.1 hj)) d di dj⟩
    exact le_trans (Nat.cast_le.mpr (card_le_card sub)) (sifted.2.2 d j pd hpf)
  · have e : {i ∈ S | d ∣ f i} = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      ex ⟨i,mem_filter.mp hi⟩
    rw [e,card_empty,Nat.cast_zero]
    positivity

lemma sifted_divisors {j : ℕ} (sifted : Sifted W z S u C) (h : Sparse W P B f)
    (nu : 0 ≤ u) (nc : 0 ≤ C) (hz : 2 ≤ z) (hb : B ≤ peak z j)
    (rough : ∀ i ∈ S, ∀ p ∈ (f i).primeFactors, z < p)
    (T : Finset ℕ) (sub : T ⊆ S) (sf : ∀ i ∈ T, Squarefree (f i)) :
    (∑ i ∈ T, ((f i).divisors.card:ℝ)) ≤ 2*(W*u*2^(8*j)+(B:ℝ)*C) := by
  classical
  let D := {d ∈ Ico 1 (B+1) | Squarefree d ∧ ∀ p ∈ d.primeFactors, z < p}
  have ht (i) (hi : i ∈ T) : (f i).divisors.card ≤ 2*#{d ∈ D | d ∣ f i} := by
    have iw := mem_range.mp (sifted.1 (sub hi))
    have pfi := h.pos i iw
    refine (small_divisor_bound pfi (h.bound i iw)).trans (Nat.mul_le_mul_left 2
      (card_le_card ?_))
    intro d hd
    obtain ⟨hd,dvd⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hd,(sf i hi).squarefree_of_dvd dvd,
      fun p hp => rough i (sub hi) p (Nat.primeFactors_mono dvd pfi.ne' hp)⟩,dvd⟩
  have cost : ∑ d ∈ D, 1/(d:ℝ) ≤ (2:ℝ)^(8*j) := by
    refine rough_weight hz hb D ?_
    intro d hd
    obtain ⟨hd,sdf,hdp⟩ := mem_filter.mp hd
    exact ⟨sdf,Nat.le_of_lt_succ (mem_Ico.mp hd).2,hdp⟩
  have size : D.card ≤ B := by simpa [Nat.card_Ico] using
    (card_le_card (show D ⊆ Ico 1 (B+1) from filter_subset _ _))
  have count : ∑ i ∈ T, #{d ∈ D | d ∣ f i} ≤ ∑ d ∈ D, #{i ∈ S | d ∣ f i} := by
    have eq : ∑ i ∈ T, #{d ∈ D | d ∣ f i} = ∑ d ∈ D, #{i ∈ T | d ∣ f i} := by
      simp only [card_filter]
      rw [sum_comm]
    rw [eq]
    exact sum_le_sum fun d _ => card_le_card (filter_subset_filter _ sub)
  calc
    _ ≤ ∑ i ∈ T, (2:ℝ)*#{d ∈ D | d ∣ f i} := sum_le_sum (fun i hi => by exact_mod_cast ht i hi)
    _ ≤ 2*∑ d ∈ D, (#{i ∈ S | d ∣ f i}:ℝ) := by
      rw [← mul_sum,←Nat.cast_sum,←Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count) (by norm_num)
    _ ≤ 2*∑ d ∈ D, ((W:ℝ)*u/d+C) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro d hd
      obtain ⟨hd,_,hpf⟩ := mem_filter.mp hd
      exact few_in_class sifted h nu nc (mem_Ico.mp hd).1 hpf
    _ ≤ _ := by
      simp_rw [sum_add_distrib,sum_const,nsmul_eq_mul,show ∀ d : ℕ,
        (W:ℝ)*u/d = (W:ℝ)*u*(1/d) by intro d;ring]
      rw [←mul_sum]
      gcongr

end Twins

/-! ## 14. Discarding large divisor counts and repeated factors -/

namespace Twins
open Finset

def colours (r : ℕ) := 16*(r+20)

lemma colour_room {r R : ℕ} (hr : R = 2^r) :
    64*(R:ℝ)*(2:ℝ)^(8*(r+15)) ≤ (2:ℝ)^colours r := by
  rw [hr,Nat.cast_pow,Nat.cast_ofNat,show (64:ℝ) = 2^6 by norm_num,←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold colours;omega)

lemma losses_sum {Y W z r R a b : ℕ} {u : ℝ} (hr : R = 2^r)
    (hz : 2 ≤ z) (zy : z ≤ Y) (hw : W = Y^8) (lo : 1024*R ≤ (z:ℝ)*u)
    (sq : a ≤ W/z+Y^5)
    (many : (b:ℝ)*2^colours r ≤ 2*(W*u*2^(8*(r+15))+(↑(Y^5 : ℕ):ℝ)*(Y:ℝ))) :
    8*(R:ℝ)*(↑a+↑b) ≤ (W:ℝ)*u := by
  have pr : (1:ℝ) ≤ R := by rw [hr,Nat.cast_pow,Nat.cast_ofNat];exact one_le_pow₀ (by norm_num)
  have pz : 0 < (z:ℝ) := by exact_mod_cast (by omega : 0 < z)
  have py : 1 ≤ (Y:ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  have nu : 0 ≤ u := nonneg_of_mul_nonneg_right (le_trans (by positivity) lo) pz
  have one : ((↑(Y^5 : ℕ):ℝ):ℝ) * Y ≤ (W:ℝ)/z := by
    rw [le_div_iff₀ pz]
    have bd : Y^5*Y*z ≤ W := by
      rw [hw,←pow_succ]
      exact (Nat.mul_le_mul_left _ zy).trans (by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by omega) (by decide))
    exact_mod_cast bd
  have main : 1024*R*((W:ℝ)/z) ≤ (W:ℝ)*u := by
    rw [←mul_div_assoc,div_le_iff₀ pz]
    linarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) W)]
  have cheap : (W:ℝ)/z ≤ W*u := by
    exact (le_mul_of_one_le_left (by positivity) (by linarith : (1:ℝ) ≤ 1024*R)).trans main
  have small : (a:ℝ) ≤ 2*((W:ℝ)/z) := by
    have eq : (a:ℝ) ≤ ↑(W/z)+(↑(Y^5 : ℕ):ℝ) := by exact_mod_cast sq
    have hd : (↑(W/z):ℝ) ≤ (W:ℝ)/z := (le_div_iff₀ pz).mpr (by exact_mod_cast Nat.div_mul_le_self W z)
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (Y^5)) py]
  have fa : 16*(R:ℝ)*a ≤ (W:ℝ)*u := by
    have lt : 0 ≤ (R:ℝ)*((W:ℝ)/z) := by positivity
    linarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) R)]
  have fb : 16*(R:ℝ)*b ≤ (W:ℝ)*u := by
    have high : ((↑(Y^5 : ℕ):ℝ):ℝ)*Y ≤ W*u*2^(8*(r+15)) := (one.trans cheap).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<4*2^(8*(r+15)))
    linarith [mul_le_mul_of_nonneg_left (colour_room hr) (Nat.cast_nonneg (α:=ℝ) b)]
  linarith

def Ready (r n : ℕ) := Squarefree n ∧ n.primeFactors.card < colours r

set_option maxHeartbeats 430000 in
lemma vertex_losses {r R Y z P : ℕ} {S : Finset ℕ} {u : ℝ} {f : ℕ → ℕ}
    (hr : R = 2^r) (hz : 2 ≤ z) (hy : Y = peak z (r+12))
    (lo : 1024*R ≤ (z:ℝ)*u) (ht : Sifted (Y^8) z S u Y)
    (h : Sparse (Y^8) P (Y^5) f) (rough : ∀ i ∈ S, ∀ p ∈ (f i).primeFactors, z < p)
    [DecidablePred fun i => ¬ Ready r (f i)] :
    8*(R:ℝ)*#{i ∈ S | ¬ Ready r (f i)} ≤ (↑(Y^8 : ℕ):ℝ)*u := by
  classical
  let T := {i ∈ S | Squarefree (f i) ∧ colours r ≤ (f i).primeFactors.card}
  let A := {i ∈ S | ¬ Squarefree (f i)}
  have zy : z ≤ Y := by rw [hy];exact peak_ge (by omega) _
  have pb : Y^5 ≤ peak z (r+15) := by
    rw [show r+15=r+12+3 by omega,←peak_join,←hy]
    exact Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 2^3)
  have nu : 0 ≤ u := nonneg_of_mul_nonneg_right (le_trans (by positivity) lo)
    (by exact_mod_cast (by omega : 0 < z))
  have count : (T.card:ℝ)*2^colours r ≤ 2*((↑(Y^8 : ℕ):ℝ)*u*2^(8*(r+15))+(↑(Y^5 : ℕ):ℝ)*(Y:ℝ)) := by
    have divs := sifted_divisors (j:=r+15) (W:=Y^8) (B:=Y^5) (C:=(Y:ℝ)) ht h nu
      (Nat.cast_nonneg Y) hz pb rough T (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2.1)
    refine le_trans ?_ divs
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum ?_
    intro i hi
    obtain ⟨_,sf,big⟩ := mem_filter.mp hi
    rw [count_squarefree sf,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) big
  have sub : {i ∈ S | ¬ Ready r (f i)} ⊆ A ∪ T := by
    intro i hi
    obtain ⟨hi,nb⟩ := mem_filter.mp hi
    by_cases a : Squarefree (f i)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,a,le_of_not_gt (fun e => nb ⟨a,e⟩)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,a⟩)
  have cb := (card_le_card sub).trans (card_union_le A T)
  refine le_trans ?_ (losses_sum (W:=Y^8) (a:=A.card) (b:=T.card) hr hz zy rfl lo
    (small_square_losses h (by omega) ht.1 rough) count)
  have cm := Nat.cast_le (α:=ℝ) |>.mpr cb
  rw [Nat.cast_add] at cm
  exact mul_le_mul_of_nonneg_left cm (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

end Twins

/-! ## 15. Simultaneous control of finitely many residuals -/

namespace Twins
open Finset

variable {V : Type} [Fintype V] {W B A R r Y z N : ℕ} {F : V → ℕ → ℕ}

/-- Spacing alone gives one forbidden residue per form and per prime. -/
lemma forbidden_classes (sp : ∀ v, Sparse W A B (F v)) :
    ∃ G : ℕ → Finset ℕ, (∀ p : ℕ, p.Prime → (G p).card ≤ Fintype.card V ∧
      ∀ a ∈ G p, a < p) ∧ ∀ i < W, ∀ v, ∀ p ∈ (F v i).primeFactors, i%p ∈ G p := by
  classical
  let H := fun p v => ({i ∈ range W | p ∣ F v i}).image (fun i => i % p)
  refine ⟨fun p => univ.biUnion (H p),?_,?_⟩
  · intro p pp
    have one (v) : (H p v).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro a ha b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      obtain ⟨hi,di⟩ := mem_filter.mp hi
      obtain ⟨hj,dj⟩ := mem_filter.mp hj
      exact (sp v).spacing i (mem_range.mp hi) j (mem_range.mp hj) p di dj
    constructor
    · exact card_biUnion_le.trans ((sum_le_sum (fun v _ => one v)).trans (by simp))
    · intro a ha
      obtain ⟨v,_,h⟩ := mem_biUnion.mp ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact Nat.mod_lt i pp.pos
  intro i hi v p hp
  exact mem_biUnion.mpr ⟨v,mem_univ v,mem_image.mpr ⟨i,mem_filter.mpr
    ⟨mem_range.mpr hi,Nat.dvd_of_mem_primeFactors hp⟩,rfl⟩⟩

lemma pick_joint {u : ℝ} {S : Finset ℕ}
    (hr : R = 2^r) (card : Fintype.card V ≤ R)
    (hz : 2 ≤ z) (hy : Y = peak z (r+12)) (lo : 1024*R ≤ (z:ℝ)*u)
    (ht : Sifted (Y^8) z S u Y) (sp : ∀ v, Sparse (Y^8) A (Y^5) (F v))
    (rough : ∀ v, ∀ i ∈ S, ∀ p ∈ (F v i).primeFactors, z < p) :
    ∃ i < Y^8, ∀ v, Ready r (F v i) := by
  classical
  let bad := fun v => {i ∈ S | ¬ Ready r (F v i)}
  let X := (↑(Y^8:ℕ):ℝ)*u
  have pR : (0:ℝ) < R := by rw [hr];positivity
  have pz : 0 < (z:ℝ) := by exact_mod_cast (by omega : 0 < z)
  have pu := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) lo) pz.le
  have py : 0 < Y := by rw [hy,peak]; positivity
  have px : 0 < X := by unfold X;positivity
  have bound (v) : 8*(R:ℝ)*((bad v).card:ℝ) ≤ X :=
    vertex_losses hr hz hy lo ht (sp v) (rough v)
  by_contra! hn
  have sub : S ⊆ univ.biUnion bad := by
    intro i hi
    obtain ⟨v,hv⟩ := hn i (mem_range.mp (ht.1 hi))
    exact mem_biUnion.mpr ⟨v,mem_univ v,mem_filter.mpr ⟨hi,hv⟩⟩
  have total : (S.card:ℝ) ≤ ∑ v, ((bad v).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)
  have big : 8*R*(X/2) ≤ (R:ℝ)*X := by
    calc
      _ ≤ 8*R*∑ v, ((bad v).card:ℝ) :=
        mul_le_mul_of_nonneg_left (ht.2.1.trans total) (by positivity)
      _ = ∑ v, 8*(R:ℝ)*((bad v).card:ℝ) := mul_sum _ _ _
      _ ≤ ∑ _v : V, X := sum_le_sum (fun v _ => bound v)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_univ]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) px.le
  linarith [mul_pos pR px]

/-- A simultaneous, dimension-uniform bound for the number of prime
factors of squarefree residuals. No prime tuple theorem is used. -/
theorem simultaneous (hr : R = 2^r) (card : Fintype.card V ≤ R)
    (base : 1024*R*2^(16*R) ≤ A)
    (hz : z = peak A N) (hy : Y = peak z (r+12))
    (sp : ∀ v, Sparse (Y^8) A (Y^5) (F v)) :
    ∃ i < Y^8, ∀ v, Ready r (F v i) := by
  have a : 1024*R ≤ A := (Nat.le_mul_of_pos_right _ (by positivity)).trans base
  have pr : 0 < R := by rw [hr];positivity
  have big : 2 ≤ z := by rw [hz];exact le_trans (by omega) (peak_ge (by omega) N)
  obtain ⟨G,size,hit⟩ := forbidden_classes sp
  obtain ⟨S,u,lo,ht,hg⟩ := sift hr base hz hy G (fun p hp => by
    have h := size p (mem_band.mp hp).1
    exact ⟨h.1.trans card,h.2⟩)
  apply pick_joint hr card big hy lo ht sp
  intro v i hi p hp
  have iw := mem_range.mp (ht.1 hi)
  have pp := Nat.prime_of_mem_primeFactors hp
  have pa : A < p := lt_of_not_ge (fun le =>
    (sp v).small i iw p pp le (Nat.dvd_of_mem_primeFactors hp))
  exact lt_of_not_ge fun le => hg i hi p (mem_band.mpr ⟨pp,pa,le⟩) (hit i iw v p hp)

end Twins

/-! ## 16. Prescribing exact valuations -/

namespace Twins
open Finset

/-- Exact prime exponent, also for signed linear forms. -/
def Level (p a : ℕ) (x : ℤ) : Prop :=
  (p:ℤ)^a ∣ x ∧ ¬ (p:ℤ)^(a+1) ∣ x

namespace Level
variable {p a b n : ℕ} {x y : ℤ}

lemma iff_zero : Level p 0 x ↔ ¬ (p:ℤ) ∣ x := by simp [Level]

lemma of_eq (h : x = (p:ℤ)^a * y) (hp : 0 < p) (hy : ¬ (p:ℤ) ∣ y) :
    Level p a x := by
  rw [h]
  refine ⟨dvd_mul_right .., ?_⟩
  rw [pow_succ]
  rintro ⟨k,hk⟩
  rw [mul_assoc] at hk
  exact hy ⟨k,mul_left_cancel₀ (by positivity : (p:ℤ)^a ≠ 0) hk⟩

lemma pure (hp : p.Prime) (a : ℕ) : Level p a ((p:ℤ)^a) := by
  exact of_eq (mul_one _).symm hp.pos (by
    have h : ¬ p ∣ 1 := hp.not_dvd_one
    exact_mod_cast h)

lemma transfer (hx : Level p a x) (e : y ≡ x [ZMOD (p:ℤ)^b]) (le : a < b) :
    Level p a y :=
  ⟨(Int.ModEq.of_dvd (pow_dvd_pow _ le.le) e).dvd_iff.mpr hx.1,
    fun h => hx.2 ((Int.ModEq.of_dvd (pow_dvd_pow _ le) e).dvd_iff.mp h)⟩

lemma exact_nat (hp : p.Prime) (hn : 0 < n) :
    Level p a (n:ℤ) ↔ n.factorization p = a := by
  unfold Level
  rw [← Int.natCast_pow, ← Int.natCast_pow,Int.natCast_dvd_natCast,Int.natCast_dvd_natCast,
    hp.pow_dvd_iff_le_factorization hn.ne', hp.pow_dvd_iff_le_factorization hn.ne']
  omega

end Level

/-- A finite family of distinct primes. -/
structure Primes {I : Type} (p : I → ℕ) : Prop where
  prime : ∀ i, (p i).Prime
  inj : Function.Injective p

namespace Primes
variable {I : Type} {p : I → ℕ} (h : Primes p)
include h

lemma pos (i : I) : 0 < p i := (h.prime i).pos

lemma cop {i j : I} (ne : i ≠ j) : (p i).Coprime (p j) :=
  (Nat.coprime_primes (h.prime i) (h.prime j)).mpr (fun e => ne (h.inj e))

variable [Fintype I]

lemma prod_pos (b : I → ℕ) : 0 < ∏ i, p i ^ b i :=
  Finset.prod_pos (fun _ _ => pow_pos (h.pos _) _)

lemma locate {q : ℕ} (hq : q.Prime) {b : I → ℕ} (d : q ∣ ∏ i, p i ^ b i) :
    ∃ i, q = p i := by
  obtain ⟨i,_,dvd⟩ := (hq.prime.dvd_finsetProd_iff _).mp d
  exact ⟨i,(Nat.prime_dvd_prime_iff_eq hq (h.prime i)).mp (hq.dvd_of_dvd_pow dvd)⟩

lemma prod_level (b : I → ℕ) (i : I) :
    (∏ j, p j ^ b j).factorization (p i) = b i := by
  classical
  rw [Nat.factorization_prod_apply (fun j _ => (pow_pos (h.pos j) (b j)).ne'),
    sum_eq_single i]
  · exact Nat.factorization_pow_self (h.prime i)
  · intro j _ ne
    apply Nat.factorization_eq_zero_of_not_dvd
    exact (h.prime i).coprime_iff_not_dvd.mp ((h.cop ne.symm).pow_right _)
  · simp

lemma place (b : I → ℕ) (res : I → ℤ) :
    ∃ a : ℕ, ∀ i, (a:ℤ) ≡ res i [ZMOD (p i:ℤ)^b i] := by
  let M (i) := p i ^ b i
  let v i := (res i % (M i:ℤ)).toNat
  obtain ⟨a,_,ha⟩ := crt univ M v (fun i _ => pow_pos (h.pos i) _)
    (fun i _ j _ ne => ((h.cop ne).pow_left _).pow_right _)
  refine ⟨a,fun i => ?_⟩
  rw [←Int.natCast_pow]
  apply (Int.natCast_modEq_iff.mpr (ha i (mem_univ i))).trans
  have nn : (M i:ℤ) ≠ 0 := by exact_mod_cast (pow_pos (h.pos i) (b i)).ne'
  unfold v
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ nn)]
  exact Int.mod_modEq _ _

end Primes
end Twins

/-! ## 17. The remaining primes of each value -/

namespace Twins
open Finset

variable {V I : Type} [Fintype I] {p : I → ℕ} {n r : ℕ} {a : I → ℕ}

/-- The prime support outside the prescribed family. -/
def rest (p : I → ℕ) (n : ℕ) : Finset ℕ :=
  n.primeFactors \ (univ.image p)

lemma mem_rest {q : ℕ} : q ∈ rest p n ↔ q ∈ n.primeFactors ∧ ∀ i, q ≠ p i := by
  simp [rest,eq_comm]

structure Profile (r : ℕ) (p : I → ℕ) (a : I → ℕ) (n : ℕ) : Prop where
  pos : 0 < n
  fixed : ∀ i, n.factorization (p i) = a i
  single : ∀ q ∈ rest p n, n.factorization q = 1
  few : (rest p n).card < colours r

lemma Profile.outside (h : Profile r p a n) {q : ℕ}
    (off : ∀ i, q ≠ p i) (pr : q.Prime) :
    n.factorization q = if q ∈ rest p n then 1 else 0 := by
  split
  · rename_i hp;exact h.single _ hp
  · rename_i hp
    exact Nat.factorization_eq_zero_of_not_dvd (fun d =>
      hp (mem_rest.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,d,h.pos.ne'⟩,off⟩))

lemma Profile.shrink {J : Type} [Fintype J] {u : I ⊕ J → ℕ} {x : I ⊕ J → ℕ}
    (h : Profile r u x n) (low : ∀ i, u (.inl i) = p i)
    (la : ∀ i, x (.inl i) = a i) (zer : ∀ j, x (.inr j) = 0)
    (pr : Primes u) : Profile r p a n := by
  have sub : rest p n ⊆ rest u n := by
    intro q hq
    obtain ⟨hq,off⟩ := mem_rest.mp hq
    apply mem_rest.mpr
    refine ⟨hq,?_⟩
    rintro (i|j)
    · rw [low];exact off i
    · intro e
      subst q
      have eq := (h.fixed (.inr j)).trans (zer j)
      have dvd := Nat.dvd_of_mem_primeFactors hq
      have lv := ((pr.prime (.inr j)).pow_dvd_iff_le_factorization
        (k:=1) h.pos.ne').mp (by simpa)
      omega
  refine ⟨h.pos,?_,fun q hq => h.single q (sub hq), (card_le_card sub).trans_lt h.few⟩
  intro i
  rw [← low, h.fixed, la]

lemma fixed_product_div (pr : Primes p) (pn : 0 < n)
    (fixed : ∀ i, n.factorization (p i) = a i) :
    (∏ i, p i ^ a i) ∣ n := by
  apply prod_dvd_of_all
  · intro i _ j _ ne
    exact ((pr.cop ne).pow_left _).pow_right _
  · intro i _
    exact ((pr.prime i).pow_dvd_iff_le_factorization pn.ne').mpr (fixed i).ge

lemma residual_coprime (pr : Primes p) (pn : 0 < n)
    (fixed : ∀ i, n.factorization (p i) = a i) (b : I → ℕ) :
    (n / (∏ i, p i ^ a i)).Coprime (∏ i, p i ^ b i) := by
  have dv := fixed_product_div pr pn fixed
  have pos := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dv) pn
  apply Nat.coprime_of_dvd
  intro q pq dq dm
  obtain ⟨i,rfl⟩ := pr.locate pq dm
  have lv := (pq.pow_dvd_iff_le_factorization (k:=1) pos.ne').mp (by simpa)
  rw [Nat.factorization_div dv,Finsupp.tsub_apply,pr.prod_level,fixed] at lv
  omega

lemma profile_of_ready (pr : Primes p) (pn : 0 < n)
    (fixed : ∀ i, n.factorization (p i) = a i)
    (ready : Ready r (n / (∏ i, p i ^ a i))) :
    Profile r p a n := by
  let d := ∏ i, p i ^ a i
  have dv := fixed_product_div pr pn fixed
  have pos := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dv) pn
  have eq (q) (hq : q ∈ rest p n) : (n/d).factorization q = n.factorization q := by
    obtain ⟨hq,off⟩ := mem_rest.mp hq
    have nd : ¬ q ∣ d := by
      intro dd
      obtain ⟨i,e⟩ := pr.locate (Nat.prime_of_mem_primeFactors hq) dd
      exact off i e
    rw [Nat.factorization_div dv,Finsupp.tsub_apply,Nat.factorization_eq_zero_of_not_dvd nd,
      Nat.sub_zero]
  have sub : rest p n ⊆ (n/d).primeFactors := by
    intro q hq
    have hp := (mem_rest.mp hq).1
    have pq := Nat.prime_of_mem_primeFactors hp
    have l := (pq.pow_dvd_iff_le_factorization (k:=1) pn.ne').mp
      (by simpa using Nat.dvd_of_mem_primeFactors hp)
    rw [← eq q hq] at l
    exact Nat.mem_primeFactors.mpr ⟨pq,by simpa using
      (pq.pow_dvd_iff_le_factorization pos.ne').mpr l,pos.ne'⟩
  refine ⟨pn,fixed,?_,(card_le_card sub).trans_lt ready.2⟩
  intro q hq
  rw [← eq q hq]
  exact Nat.factorization_eq_one_of_squarefree ready.1
    (Nat.prime_of_mem_primeFactors (sub hq)) (Nat.dvd_of_mem_primeFactors (sub hq))

end Twins

/-! ## 18. Affine progressions of residuals -/

namespace Twins
open Finset

variable {V I : Type} [Fintype V] [Fintype I] {p : I → ℕ} {A R r : ℕ}

/-- A simultaneous local prescription for the translates. -/
def Feasible (p : I → ℕ) (a : I → V → ℕ) (x : V → ℤ) : Prop :=
  ∀ i, ∃ t : ℤ, ∀ v, Level (p i) (a i v) (t+x v)

lemma shift_progression (pr : Primes p) {a : I → V → ℕ} {x : V → ℤ}
    (res : I → ℤ) (extra : I → ℕ)
    (localLevel : ∀ i v, Level (p i) (a i v) (res i+x v)) (low : ℕ) :
    ∃ (t : ℕ) (n : V → ℕ) (b : I → ℕ),
    low < t ∧ (∀ v, 0 < n v ∧ (n v:ℤ) = t+x v) ∧ (∀ i, 0 < b i) ∧
      (∀ j : ℕ, ∀ i, (↑(t+(∏ k, p k ^ b k)*j) : ℤ) ≡ res i [ZMOD (p i:ℤ)^extra i]) ∧
      ∀ v j i, (n v + (∏ k, p k ^ b k)*j).factorization (p i) = a i v := by
  classical
  let b := fun i => univ.sup (a i) + extra i + 1
  have lt (i v) : a i v < b i := Nat.lt_succ_of_le
    ((le_sup (f:=a i) (mem_univ v)).trans (Nat.le_add_right _ _))
  let M := ∏ i, p i ^ b i
  obtain ⟨z,hz⟩ := pr.place b res
  let bound := low + univ.sup (fun v => (x v).natAbs) + 1
  let t := z+M*bound
  have tb : bound ≤ t := (Nat.le_mul_of_pos_left bound (pr.prod_pos b)).trans
    (Nat.le_add_left _ _)
  let n := fun v => ((t:ℤ)+x v).toNat
  have nv (v) : 0 < n v ∧ (n v:ℤ) = t+x v := by
    have le : (x v).natAbs ≤ univ.sup (fun w => (x w).natAbs) :=
      le_sup (f:=fun w => (x w).natAbs) (mem_univ v)
    unfold bound at tb
    unfold n
    omega
  have locks (j : ℕ) (i) : (↑(t+M*j):ℤ) ≡ res i [ZMOD (p i:ℤ)^b i] := by
    have hd : p i ^ b i ∣ M := dvd_prod_of_mem _ (mem_univ i)
    have hc : (t + M*j) ≡ z [MOD p i ^ b i] := by
      unfold t
      rw [add_assoc]
      exact (Nat.ModEq.refl z).add
        (Nat.modEq_zero_iff_dvd.mpr (dvd_add (dvd_mul_of_dvd_left hd bound)
          (dvd_mul_of_dvd_left hd j)))
    have hcz := Int.natCast_modEq_iff.mpr hc
    rw [Int.natCast_pow] at hcz
    exact hcz.trans (hz i)
  refine ⟨t,n,b,by unfold bound at tb;omega,nv,fun i => Nat.succ_pos _,?_,?_⟩
  · intro j i
    exact (locks j i).of_dvd (pow_dvd_pow _ (by unfold b;omega))
  intro v j i
  have ne : 0 < n v + M*j := Nat.add_pos_left (nv v).1 _
  apply (Level.exact_nat (pr.prime i) ne).mp
  apply (localLevel i v).transfer _ (lt i v)
  have e := (locks j i).add_right (x v)
  rw [Int.natCast_add] at e
  rw [Int.natCast_add,(nv v).2,add_right_comm]
  exact e

lemma affine_profile (pr : Primes p)
    (base : 1024*R*2^(16*R) ≤ A) (cover : ∀ q : ℕ, q.Prime → q ≤ A → ∃ i, q = p i)
    (hr : R = 2^r) (card : Fintype.card V ≤ R)
    (x : V → ℤ) (a : I → V → ℕ) (res : I → ℤ) (extra : I → ℕ)
    (localLevel : ∀ i v, Level (p i) (a i v) (res i+x v)) (low : ℕ) :
    ∃ (t : ℕ) (f : V → ℕ), low < t ∧ (∀ i, (t:ℤ) ≡ res i [ZMOD (p i:ℤ)^extra i]) ∧
      ∀ v, (f v:ℤ) = t+x v ∧ Profile r p (fun i => a i v) (f v) := by
  obtain ⟨t,n,b,tb,nv,pb,locks,fixed⟩ := shift_progression pr res extra localLevel low
  let M := ∏ k, p k ^ b k
  let N := M + univ.sup n
  let z := peak A N
  let Y := peak z (r+12)
  let F := fun v j => n v + M*j
  let fac := fun v => ∏ i, p i ^ a i v
  let g := fun v j => F v j / fac v
  have bigA : 2 ≤ A := by
    have one : 0 < R := by rw [hr];positivity
    have le := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^(16*R))).trans base
    omega
  have nz : N ≤ z := (Nat.lt_two_pow_self (n:=N)).le.trans
    ((Nat.pow_le_pow_left bigA N).trans (Nat.pow_le_pow_right
      (by omega : 0 < A) Nat.lt_two_pow_self.le))
  have zy : z ≤ Y := peak_ge (lt_of_lt_of_le (by omega : 0 < A) (peak_ge (by omega) _)) _
  have py : 1 ≤ Y := ((show 1 ≤ A by omega).trans (peak_ge (by omega) N)).trans zy
  have pf (v j) : 0 < F v j := Nat.add_pos_left (nv v).1 _
  have div (v j) : fac v ∣ F v j := fixed_product_div pr (pf v j) (fixed v j)
  have cp (v j) : (g v j).Coprime M := residual_coprime pr (pf v j) (fixed v j) b
  have sp (v) : Sparse (Y^8) A (Y^5) (g v) := by
    constructor
    · intro i _
      exact Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (div v i)) (pf v i)
    · intro i _ q pq qa d
      obtain ⟨k,rfl⟩ := cover q pq qa
      exact pq.coprime_iff_not_dvd.mp ((cp v i).of_dvd_left d) (dvd_trans
        (dvd_pow_self _ (pb k).ne') (dvd_prod_of_mem (fun j => p j ^ b j) (mem_univ k)))
    · intro i hi
      have yn := nz.trans zy
      have nn : n v ≤ univ.sup n := le_sup (f:=n) (mem_univ v)
      unfold N at yn
      refine (Nat.div_le_self _ _).trans ?_
      calc
        F v i ≤ Y+Y*i := Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega))
        _ = Y*(i+1) := by ring
        _ ≤ Y*Y^8 := Nat.mul_le_mul_left _ hi
        _ ≤ Y^5*Y^5 := by
          rw [← pow_succ',←pow_add]
          exact Nat.pow_le_pow_right py (by decide)
    · intro i _ j _ d di dj
      have ri : d ∣ F v i := dvd_trans di (Nat.div_dvd_of_dvd (div v i))
      have rj : d ∣ F v j := dvd_trans dj (Nat.div_dvd_of_dvd (div v j))
      have e : F v i ≡ F v j [MOD d] := (Nat.modEq_zero_iff_dvd.mpr ri).trans
        (Nat.modEq_zero_iff_dvd.mpr rj).symm
      exact Nat.ModEq.cancel_left_of_coprime ((cp v i).of_dvd_left di).gcd_eq_one
        (Nat.ModEq.add_left_cancel' (n v) e)
  obtain ⟨j,_,all⟩ := simultaneous (N:=N) hr card base rfl rfl sp
  refine ⟨t+M*j,fun v => F v j,by omega,locks j,fun v => ⟨?_,?_⟩⟩
  · unfold F
    rw [Int.natCast_add,(nv v).2,Int.natCast_add,add_right_comm]
  · exact profile_of_ready pr (pf v j) (fixed v j) (all v)

end Twins

/-! ## 19. Realizing a valuation prescription -/

namespace Twins
open Finset

variable {I J : Type} {p : I → ℕ} {q : J → ℕ}

lemma Primes.join (hp : Primes p) (hq : Primes q) (ne : ∀ i j, p i ≠ q j) :
    Primes (Sum.elim p q) := by
  constructor
  · rintro (i|j)
    · exact hp.prime i
    · exact hq.prime j
  · rintro (i|j) (i'|j') he
    · exact congrArg Sum.inl (hp.inj he)
    · exact (ne i j' he).elim
    · exact (ne i' j he.symm).elim
    · exact congrArg Sum.inr (hq.inj he)

lemma Primes.part {K : Type} (hp : Primes p) {f : K → I} (inj : Function.Injective f) :
    Primes (fun k => p (f k)) := ⟨fun _ => hp.prime _, hp.inj.comp inj⟩

theorem fresh [Fintype I] (L : ℕ) :
    ∃ p : I → ℕ, Primes p ∧ ∀ i, L < p i := by
  classical
  have hi : {q : ℕ | q.Prime ∧ L < q}.Infinite := by
    intro fin
    obtain ⟨n,hn⟩ := fin.bddAbove
    obtain ⟨q,b,pr⟩ := Nat.exists_infinite_primes (n+L+1)
    have le := hn (show q ∈ {q : ℕ | q.Prime ∧ L < q} from ⟨pr,by omega⟩)
    omega
  let e := hi.natEmbedding
  let g := (Fintype.equivFin I).toEmbedding.trans Fin.valEmbedding
  refine ⟨fun i => (e (g i)).val,⟨fun i => (e (g i)).property.1,?_⟩,
    fun i => (e (g i)).property.2⟩
  intro i j h
  exact g.injective (e.injective (Subtype.ext h))

/-- Missing a small finite list of residue classes at a single prime. -/
lemma avoid_offsets [Fintype I] {p : ℕ} (size : Fintype.card I < p) (x : I → ℤ) :
    ∃ t : ℤ, ∀ i, Level p 0 (t+x i) := by
  classical
  have pp : 0 < (p:ℤ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) size)
  let bad := fun i => ((-x i) % (p:ℤ)).toNat
  obtain ⟨a,ha,hd⟩ := exists_mem_notMem_of_card_lt_card
    (show #(univ.image bad) < #(range p) by
      rw [card_range];exact card_image_le.trans_lt (by simpa using size))
  have av := mem_range.mp ha
  refine ⟨a,fun i => Level.iff_zero.mpr ?_⟩
  intro dv
  have eq : -x i ≡ (a:ℤ) [ZMOD p] := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add]
    exact dv
  apply hd
  refine mem_image.mpr ⟨i,mem_univ i,?_⟩
  change -x i % (p:ℤ) = (a:ℤ) % p at eq
  unfold bad
  rw [eq,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

variable {V : Type} [Fintype V] [Fintype I] {R r : ℕ}

/-- We can exclude any further finite interval of primes from the unknown
factors. This separates the steps without bounding their sizes. -/
theorem prescribe_fixed (pr : Primes p)
    (hr : R = 2^r) (card : Fintype.card V ≤ R)
    (cover : ∀ q : ℕ, q.Prime → q ≤ R → ∃ i, q = p i)
    (x : V → ℤ) (a : I → V → ℕ) (res : I → ℤ) (extra : I → ℕ)
    (loc : ∀ i v, Level (p i) (a i v) (res i+x v)) (low lim : ℕ) :
    ∃ (t : ℕ) (f : V → ℕ), low < t ∧ (∀ i, (t:ℤ) ≡ res i [ZMOD (p i:ℤ)^extra i]) ∧
      ∀ v, (f v:ℤ) = t+x v ∧ Profile r p (fun i => a i v) (f v) ∧
        ∀ q ∈ rest p (f v), lim < q := by
  classical
  let A := 1024*R*2^(16*R)+lim
  let S := (band 0 A) \ univ.image p
  let q := fun j : ↥S => j.val
  have qp (j : ↥S) : (q j).Prime := (mem_band.mp (mem_sdiff.mp j.property).1).1
  have ne (i) (j : ↥S) : p i ≠ q j := fun e =>
    (mem_sdiff.mp j.property).2 (mem_image.mpr ⟨i,mem_univ i,e⟩)
  have pq := pr.join (show Primes q from ⟨qp,Subtype.val_injective⟩) ne
  let b : I ⊕ ↥S → V → ℕ := Sum.elim a (fun _ v => 0)
  have all (k : ℕ) (pk : k.Prime) (lk : k ≤ A) : ∃ i, k = Sum.elim p q i := by
    by_cases old : k ∈ univ.image p
    · obtain ⟨i,_,eq⟩ := mem_image.mp old
      exact ⟨.inl i,eq.symm⟩
    · have e : k ∈ S := mem_sdiff.mpr ⟨mem_band.mpr ⟨pk,pk.pos,lk⟩,old⟩
      exact ⟨.inr ⟨k,e⟩,rfl⟩
  have ok (j : ↥S) : ∃ t : ℤ, ∀ v, Level (q j) 0 (t+x v) := by
    have size : R < q j := lt_of_not_ge fun le => by
      obtain ⟨i,e⟩ := cover (q j) (qp j) le
      exact ne i j e.symm
    exact avoid_offsets (card.trans_lt size) x
  choose t₂ ht₂ using ok
  obtain ⟨t,f,ht,locks,hf⟩ := affine_profile pq (Nat.le_add_right _ lim) all hr card x b
    (Sum.elim res t₂) (Sum.elim extra (fun _ => 0)) (by
      rintro (i|j)
      · exact loc i
      · exact ht₂ j) low
  refine ⟨t,f,ht,fun i => locks (.inl i),fun v => ⟨(hf v).1,(hf v).2.shrink (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) pq,?_⟩⟩
  intro k hk
  obtain ⟨mem,off⟩ := mem_rest.mp hk
  have pk := Nat.prime_of_mem_primeFactors mem
  by_contra! le
  obtain ⟨i,rfl⟩ := all k pk (le.trans (Nat.le_add_left ..))
  cases i with
  | inl i => exact off i rfl
  | inr j =>
    have eq : (f v).factorization (q j) = 0 := (hf v).2.fixed (.inr j)
    have lv : 1 ≤ (f v).factorization (q j) := ((qp j).pow_dvd_iff_le_factorization
      (hf v).2.pos.ne').mp (by rw [pow_one];exact Nat.dvd_of_mem_primeFactors mem)
    omega

theorem prescribe (pr : Primes p)
    (hr : R = 2^r) (card : Fintype.card V ≤ R)
    (cover : ∀ q : ℕ, q.Prime → q ≤ R → ∃ i, q = p i)
    (x : V → ℤ) (a : I → V → ℕ) (feas : Feasible p a x) (low lim : ℕ) :
    ∃ (t : ℕ) (f : V → ℕ), low < t ∧
      ∀ v, (f v:ℤ) = t+x v ∧ Profile r p (fun i => a i v) (f v) ∧
        ∀ q ∈ rest p (f v), lim < q := by
  choose res loc using feas
  obtain ⟨t,f,ht,_,done⟩ := prescribe_fixed pr hr card cover x a res (fun _ => 0) loc low lim
  exact ⟨t,f,ht,done⟩

end Twins

/-! ## 20. A family of overlapping arithmetic progressions -/

namespace Twins
open Finset

abbrev Arc := Fin 6
abbrev Ink := Fin 3
def first : Arc → Ink := ![0,0,1,1,2,2]
def last : Arc → Ink := ![1,2,0,2,0,1]
def missing : Arc → Ink := ![2,1,2,0,1,0]

lemma endpoints_ne : ∀ a, first a ≠ last a := by decide
lemma arc_ext : ∀ a b, first a = first b → last a = last b → a = b := by decide

lemma complement (u : Ink → ℤ) (a : Arc) :
    u 0 + u 1 + u 2 - u (missing a) = u (first a) + u (last a) := by
  fin_cases a <;> simp [missing,first,last] <;> ring

abbrev Word (s : ℕ) := Fin s → Ink
abbrev Path (s : ℕ) := Fin s → Arc
abbrev Edge (s : ℕ) := Bool → Path s
abbrev Core (s : ℕ) := Bool → Word s
abbrev Endpoint (s : ℕ) := Word s × Path s
abbrev Vertex (s : ℕ) := Core s ⊕ (Bool × Bool × Endpoint s)
abbrev Coords (s : ℕ) := Bool → Fin s → Ink → ℤ

variable {s : ℕ}

def pathEnd (a : Path s) (b : Bool) : Word s := fun i =>
  if b then last (a i) else first (a i)
def absent (a : Path s) : Word s := fun i => missing (a i)
def mid (e : Edge s) : Vertex s := .inl (fun t => absent (e t))
def tip (e : Edge s) (t b : Bool) : Vertex s :=
  .inr (t,b,pathEnd (e t) b,e (!t))

/-- The signed multiplier of the basic step. -/
def len (l : ℕ) (t : Bool) : ℕ := if t then l else 1
def sign (b : Bool) : ℤ := if b then 1 else -1
def side (l : ℕ) (t b : Bool) : ℤ := sign b * len l t
def slope (l : ℕ) : Vertex s → ℤ
  | .inl _ => 0
  | .inr (t,b,_) => side l t b

def wordVal (Z : Coords s) (t : Bool) (w : Word s) : ℤ := ∑ i, Z t i (w i)
def duo (Z : Coords s) (t : Bool) (w : Word s) : ℤ :=
  ∑ i, (Z t i 0 + Z t i 1 + Z t i 2 - Z t i (w i))
def delta (Z : Coords s) (t : Bool) (a : Path s) : ℤ :=
  wordVal Z t (pathEnd a true) - wordVal Z t (pathEnd a false)
def step (Z : Coords s) (e : Edge s) := delta Z false (e false) + delta Z true (e true)
def offset (l : ℕ) (Z : Coords s) : Vertex s → ℤ
  | .inl w => duo Z false (w false) + l * duo Z true (w true)
  | .inr (t,b,w,a) => 2*(len l t:ℤ)*wordVal Z t w +
      len l (!t) * duo Z (!t) (absent a) + side l t b * delta Z (!t) a
def posAt (l : ℕ) (Z : Coords s) (H : ℤ) (v : Vertex s) := offset l Z v + slope l v * H

lemma duo_path (Z : Coords s) (t : Bool) (a : Path s) :
    duo Z t (absent a) = wordVal Z t (pathEnd a false) + wordVal Z t (pathEnd a true) := by
  unfold duo wordVal
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => complement (Z t i) (a i)

lemma offset_tip (l : ℕ) (Z : Coords s) (e : Edge s) (t b : Bool) :
    offset l Z (tip e t b) = offset l Z (mid e) + side l t b * step Z e := by
  cases t <;> cases b <;>
    simp only [tip,mid,offset,Bool.not_false,Bool.not_true,duo_path,
      step,delta,side,len,sign,Bool.false_eq_true,if_false,if_true,Nat.cast_one] <;> ring

lemma at_tip (l : ℕ) (Z : Coords s) (H : ℤ) (e : Edge s) (t b : Bool) :
    posAt l Z H (tip e t b) = posAt l Z H (mid e) + side l t b * (H+step Z e) := by
  unfold posAt
  rw [offset_tip]
  change _ + side l t b * H = offset l Z (mid e) + 0 * H + _
  ring

lemma centre_card (s : ℕ) : Fintype.card (Core s) = 9^s := by
  simp only [Core,Word,Ink,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [← pow_mul,mul_comm,pow_mul]
  rfl

lemma edge_card (s : ℕ) : Fintype.card (Edge s) = 36^s := by
  simp only [Edge,Path,Arc,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [← pow_mul,mul_comm,pow_mul]
  rfl

lemma vertex_card (s : ℕ) : Fintype.card (Vertex s) = 9^s+4*18^s := by
  rw [Fintype.card_sum,centre_card]
  simp only [Endpoint,Word,Ink,Path,Arc,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,←mul_pow]
  ring

end Twins

/-! ## 21. Linear tests for separating the vertices -/

namespace Twins
open Finset

/-- A finite list of integer linear forms has a single test point at which
only the identically zero forms vanish. -/
lemma separates {I X : Type} [Nonempty X] (s : Finset I) (f : I → X → ℤ)
    (add : ∀ (x y : X) (k : ℤ), ∃ z, ∀ i, f i z = f i y + k*f i x) :
    ∃ x, ∀ i ∈ s, f i x = 0 → ∀ y, f i y = 0 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Classical.arbitrary X,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x,good⟩ := ih
    by_cases key : f i x = 0 → ∀ y, f i y = 0
    · refine ⟨x,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact key
      · exact good j h
    push Not at key
    obtain ⟨off,y,ne⟩ := key
    let k := s.sup (fun j => (f j y).natAbs)+1
    obtain ⟨z,hz⟩ := add x y k
    refine ⟨z,?_⟩
    intro j hj zero
    rw [hz] at zero
    rcases mem_insert.mp hj with rfl|h
    · rw [off,mul_zero,add_zero] at zero
      contradiction
    refine good j h ?_
    have small : (f j y).natAbs < k :=
      Nat.lt_succ_of_le (le_sup (f:=fun t => (f t y).natAbs) h)
    have pk : (0:ℤ) < k := by omega
    have limits : -(k:ℤ) < f j y ∧ f j y < k := by omega
    rcases lt_trichotomy (f j x) 0 with lt|e|gt
    · have bd : f j x ≤ -1 := by omega
      nlinarith
    · exact e
    · have bd : 1 ≤ f j x := by omega
      nlinarith

variable {s : ℕ}

def mix (X Y : Coords s) (k : ℤ) : Coords s := fun t i j => Y t i j + k * X t i j

lemma word_mix (X Y : Coords s) (k : ℤ) (t) (w) :
    wordVal (mix X Y k) t w = wordVal Y t w + k * wordVal X t w := by
  simp [wordVal,mix,sum_add_distrib,mul_sum]

lemma duo_mix (X Y : Coords s) (k : ℤ) (t) (w) :
    duo (mix X Y k) t w = duo Y t w + k * duo X t w := by
  unfold duo mix
  rw [mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma step_mix (X Y : Coords s) (k : ℤ) (e) :
    step (mix X Y k) e = step Y e + k * step X e := by
  simp only [step,delta,word_mix]
  ring

lemma offset_mix (l) (X Y : Coords s) (k : ℤ) (v) :
    offset l (mix X Y k) v = offset l Y v + k * offset l X v := by
  rcases v with w|⟨t,b,w,a⟩ <;> simp only [offset,duo_mix,delta,word_mix] <;> ring

def tests (l : ℕ) (Z : Coords s) (i : Edge s ⊕ Vertex s) :=
  Sum.elim (step Z) (offset l Z) i

lemma generic_test (l s : ℕ) :
    ∃ Z : Coords s, ∀ i j, tests l Z i = tests l Z j → ∀ Y, tests l Y i = tests l Y j := by
  classical
  have lin (X Y : Coords s) (k : ℤ) (i) :
      tests l (mix X Y k) i = tests l Y i + k * tests l X i := by
    rcases i with e|v
    · exact step_mix ..
    · exact offset_mix ..
  let f := fun t : (Edge s ⊕ Vertex s) × (Edge s ⊕ Vertex s) =>
    fun Z : Coords s => tests l Z t.1 - tests l Z t.2
  obtain ⟨Z,hz⟩ := separates univ f (by
    intro X Y k
    refine ⟨mix X Y k,fun i => ?_⟩
    simp only [f,lin];ring)
  exact ⟨Z,fun i j e Y =>
    sub_eq_zero.mp (hz (i,j) (mem_univ _) (sub_eq_zero.mpr e) Y)⟩

lemma side_distinct {l : ℕ} (hl : 2 ≤ l) {t b u c} (eq : side l t b = side l u c) :
    t = u ∧ b = c := by
  cases t <;> cases u <;> cases b <;> cases c <;> simp [side,sign,len] at eq ⊢ <;> omega

lemma side_ne_zero {l : ℕ} (hl : 2 ≤ l) (t b) : side l t b ≠ 0 := by
  cases t <;> cases b <;> simp [side,sign,len] <;> omega

end Twins

/-! ## 22. A simultaneous separating choice -/

namespace Twins
open Finset

def ink : Ink → ℤ := ![0,1,3]
def hue (a : Arc) := ink (last a) - ink (first a)
def totalInk (a : Arc) := ink (first a) + ink (last a)

lemma ink_unique : ∀ a b, ink a = ink b → a = b := by decide
lemma hue_unique : ∀ a b, hue a = hue b → a = b := by decide
lemma hue_range : ∀ a, -3 ≤ hue a ∧ hue a ≤ 3 := by decide
lemma total_range : ∀ a, 1 ≤ totalInk a ∧ totalInk a ≤ 4 := by decide

lemma small_multiple {l : ℕ} (hl : 7 ≤ l) {x y : ℤ} (lo : -6 ≤ y) (hi : y ≤ 6)
    (e : (l:ℤ)*x = y) : x = 0 ∧ y = 0 := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · have a : x ≤ -1 := by omega
    have b : (7:ℤ) ≤ l := by omega
    nlinarith
  · simp at e;omega
  · have a : 1 ≤ x := by omega
    have b : (7:ℤ) ≤ l := by omega
    nlinarith

lemma other_ink {l : ℕ} (hl : 7 ≤ l) (t b : Bool) (a c : Arc)
    (eq : (len l (!t):ℤ)*totalInk a + side l t b*hue a =
      (len l (!t):ℤ)*totalInk c + side l t b*hue c) : a = c := by
  apply hue_unique
  have ra := hue_range a
  have rc := hue_range c
  have ta := total_range a
  have tc := total_range c
  cases t
  · have e : (l:ℤ)*(totalInk a-totalInk c) = sign b * (hue c - hue a) := by
      simp [side,len] at eq
      linarith
    have sm := small_multiple hl (by cases b <;> simp [sign] <;> omega)
      (by cases b <;> simp [sign] <;> omega) e
    cases b <;> simp [sign] at sm <;> omega
  · have e : (l:ℤ)*(sign b*(hue a-hue c)) = totalInk c-totalInk a := by
      simp [side,len] at eq
      linarith
    have sm := small_multiple hl (by omega) (by omega) e
    cases b <;> simp [sign] at sm <;> omega

variable {s : ℕ}
def probe (t : Bool) (i : Fin s) : Coords s :=
  fun u j c => if j = i then (if t = u then ink c else 0) else 0

lemma word_probe (t u : Bool) (i : Fin s) (w : Word s) :
    wordVal (probe t i) u w = if t = u then ink (w i) else 0 := by
  simp [wordVal,probe]

lemma duo_probe (t u : Bool) (i : Fin s) (w : Word s) :
    duo (probe t i) u w = if t = u then 4-ink (w i) else 0 := by
  unfold duo
  rw [sum_eq_single i]
  · by_cases e : t = u
    · simp [probe,e,ink]
    · simp [probe,e]
  · intro j _ ne
    simp [probe,ne]
  · simp

lemma delta_probe (t u : Bool) (i : Fin s) (a : Path s) :
    delta (probe t i) u a = if t = u then hue (a i) else 0 := by
  by_cases e : t = u <;> simp [delta,word_probe,e,hue,pathEnd]

lemma duo_arc_probe (t u : Bool) (i : Fin s) (a : Path s) :
    duo (probe t i) u (absent a) = if t = u then totalInk (a i) else 0 := by
  rw [duo_path]
  by_cases e : t = u <;> simp [word_probe,e,totalInk,pathEnd]

lemma path_test (a b : Edge s) (e : ∀ Z, step Z a = step Z b) : a = b := by
  funext t i
  have h := e (probe t i)
  apply hue_unique
  cases t <;> simpa [step,delta_probe] using h

lemma core_test {l : ℕ} (hl : 7 ≤ l) (v w : Core s)
    (e : ∀ Z, offset l Z (.inl v) = offset l Z (.inl w)) : v = w := by
  funext t i
  have h := e (probe t i)
  apply ink_unique
  have ne : l ≠ 0 := by omega
  cases t <;> simp [offset,duo_probe,ne] at h <;> omega

lemma end_test {l : ℕ} (hl : 7 ≤ l) (t b : Bool) (v w : Word s) (a c : Path s)
    (e : ∀ Z, offset l Z (.inr (t,b,v,a)) = offset l Z (.inr (t,b,w,c))) :
    v = w ∧ a = c := by
  constructor
  · funext i
    have h := e (probe t i)
    have ne : len l t ≠ 0 := by cases t <;> simp [len]; omega
    apply ink_unique
    simpa [offset,word_probe,duo_arc_probe,delta_probe,ne] using h
  · funext i
    apply other_ink hl t b
    simpa [offset,word_probe,duo_arc_probe,delta_probe] using e (probe (!t) i)

structure Separate (l : ℕ) (Z : Coords s) : Prop where
  paths : Function.Injective (step Z)
  vertices : ∀ v w, slope l v = slope l w → offset l Z v = offset l Z w → v = w

lemma separation {l : ℕ} (hl : 7 ≤ l) (s : ℕ) :
    ∃ Z : Coords s, Separate l Z := by
  obtain ⟨Z,test⟩ := generic_test l s
  refine ⟨Z,fun a b eq => path_test a b (test (.inl a) (.inl b) eq),?_⟩
  intro v w sl eq
  have same : ∀ Y, offset l Y v = offset l Y w := test (.inr v) (.inr w) eq
  rcases v with a|⟨t,b,y,c⟩ <;> rcases w with d|⟨u,g,z,j⟩
  · exact congrArg Sum.inl (core_test hl a d same)
  · exact (side_ne_zero (by omega : 2 ≤ l) u g sl.symm).elim
  · exact (side_ne_zero (by omega : 2 ≤ l) t b sl).elim
  · change side l t b = side l u g at sl
    obtain ⟨rfl,rfl⟩ := side_distinct (by omega : 2 ≤ l) sl
    obtain ⟨rfl,rfl⟩ := end_test hl t b y z c j same
    rfl

end Twins

/-! ## 23. A finite array of predictions -/

namespace Twins

open Finset

private lemma twoTerms (b r : ℕ) :
    b^(r+1)+(r+1)*b^r ≤ (b+1)^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ ≤ (b^(r+1)+(r+1)*b^r)*(b+1) := by
        simp only [pow_succ]
        nlinarith [Nat.zero_le ((r+1)*b^r)]
      _ ≤ (b+1)^(r+1+1) := by rw [pow_succ (b+1) (r+1)]; gcongr

private lemma dropOne (s : ℕ) (hs : 0 < s) : 2 * (s-1)^s ≤ s^s := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  change 2 * b^(b+1) ≤ (b+1)^(b+1)
  have h := twoTerms b b
  rw [pow_succ b b] at h ⊢
  nlinarith [Nat.zero_le (b^b)]

private lemma cover_bound {q k v m : ℕ} (hk : 0 < k)
    (room : k*(q*v+1) ≤ m) : q^v*(k-1)^m < k^m := by
  let a := q*v+1
  have e : q^v < 2^a := by
    calc
      _ ≤ (2^q)^v := Nat.pow_le_pow_left Nat.lt_two_pow_self.le v
      _ = 2^(q*v) := (pow_mul ..).symm
      _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  obtain ⟨r,he⟩ := Nat.exists_eq_add_of_le room
  change m = k*a+r at he
  by_cases h : k = 1
  · subst k
    have pm : 0 < m := by omega
    simp [pm.ne']
  have pk : 0 < k-1 := by omega
  calc
    _ < 2^a*(k-1)^m := Nat.mul_lt_mul_of_pos_right e (by positivity)
    _ = (2*(k-1)^k)^a * (k-1)^r := by rw [he,pow_add (k-1) (k*a) r,pow_mul (k-1) k a,mul_pow,mul_assoc]
    _ ≤ (k^k)^a*k^r := Nat.mul_le_mul (Nat.pow_le_pow_left (dropOne k hk) _)
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    _ = k^m := by rw [he,pow_add k (k*a) r,pow_mul k k a]

theorem guess_family {V E L : Type} [Fintype V] [Fintype E] [Fintype L]
    {q : ℕ} (hk : 0 < Fintype.card L)
    (room : Fintype.card L*(q*Fintype.card V+1) ≤ Fintype.card E)
    (readout : (V → Fin q) → E → L) :
    ∃ g : E → L, ∀ a : V → Fin q, ∃ e, g e = readout a e := by
  classical
  let C := V → Fin q
  let Away (c : C) (e : E) := {v : L // ¬ v = readout c e}
  let Bad := (c : C) × ((e : E) → Away c e)
  let proj : Bad → (E → L) := fun z e => (z.2 e).val
  by_contra! h
  have surj : Function.Surjective proj := by
    intro g
    obtain ⟨a,hg⟩ := h g
    exact ⟨⟨a,fun e => ⟨g e,hg e⟩⟩,rfl⟩
  have bound := Fintype.card_le_of_surjective proj surj
  have card (c : C) (e : E) : Fintype.card (Away c e) = Fintype.card L-1 := by
    unfold Away
    rw [Fintype.card_subtype_compl (fun v => v=readout c e), Fintype.card_subtype_eq]
  have ct : Fintype.card Bad = q^Fintype.card V*(Fintype.card L-1)^Fintype.card E := by
    unfold Bad
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_pi,card]
    simp [C]
  change Fintype.card (E → L) ≤ Fintype.card Bad at bound
  rw [ct,Fintype.card_fun] at bound
  exact (cover_bound hk room).not_ge bound

abbrev Guess (r : ℕ) := Fin (colours r) × (Bool → Bool → Fin (colours r))
def reading {s r : ℕ} (a : Vertex s → Fin (colours r)) (e : Edge s) : Guess r :=
  (a (mid e),fun t b => a (tip e t b))

structure Room (s r : ℕ) : Prop where
  paths : Fintype.card (Edge s) ≤ 2^r
  vertices : Fintype.card (Vertex s) ≤ 2^r
  labels : Fintype.card (Guess r)*(colours r*Fintype.card (Vertex s)+1)
    ≤ Fintype.card (Edge s)

/-- A fixed finite dimension works for all shifts n. -/
lemma enough_room : ∃ s r, Room s r := by
  have label (r : ℕ) : Fintype.card (Guess r) = colours r ^ 5 := by
    simp only [Guess,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    ring
  refine ⟨128,772,?_⟩
  constructor
  · rw [edge_card,show 772=4*193 by rfl,pow_mul 2 4 193]
    decide
  · rw [vertex_card,show 772=4*193 by rfl,pow_mul 2 4 193]
    decide
  · rw [edge_card,vertex_card,label]
    decide

lemma Room.labels_exist {s r : ℕ} (h : Room s r) :
    ∃ g : Edge s → Guess r, ∀ a : Vertex s → Fin (colours r), ∃ e, g e = reading a e := by
  refine guess_family ?_ h.labels reading
  let z : Fin (colours r) := ⟨0,by unfold colours;omega⟩
  exact Fintype.card_pos_iff.mpr ⟨(z,fun _ _ => z)⟩

end Twins

/-! ## 24. Lifting a separating choice -/

namespace Twins
open Finset

def height {I : Type} [Fintype I] (f : I → ℤ) : ℕ :=
  univ.sup fun i => (f i).natAbs

lemma ht_le {I : Type} [Fintype I] (f : I → ℤ) (i : I) : (f i).natAbs ≤ height f :=
  le_sup (f:=fun j => (f j).natAbs) (mem_univ i)

lemma small_nondiv {x : ℤ} {p : ℕ} (lt : x.natAbs < p) (ne : x ≠ 0) : ¬ (p:ℤ) ∣ x :=
  fun d => lt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.ofNat_dvd_left.mp d))

lemma small_equal {x y : ℤ} {p : ℕ} (h : x ≡ y [ZMOD p]) (lt : (y-x).natAbs < p) :
    x = y := by
  by_contra ne
  exact small_nondiv lt (sub_ne_zero.mpr (Ne.symm ne)) (Int.modEq_iff_dvd.mp h)

lemma dominate {x y a b : ℤ} {k : ℕ} (lt : x.natAbs + y.natAbs < k)
    (eq : x + k*a = y + k*b) : a = b := by
  have pk : (k:ℤ) ≠ 0 := by omega
  have dv : (k:ℤ) ∣ y-x := ⟨a-b,by linarith⟩
  have e : x = y := small_equal (Int.modEq_iff_dvd.mpr dv) (by omega)
  exact mul_left_cancel₀ pk (by linarith : (k:ℤ)*a = k*b)

variable {s l : ℕ} {Z X : Coords s} {d : ℤ}
def CoordEq (d : ℤ) (Z X : Coords s) : Prop := ∀ t i j, Z t i j ≡ X t i j [ZMOD d]

namespace CoordEq
variable (h : CoordEq d Z X)
include h

lemma word (t w) : wordVal Z t w ≡ wordVal X t w [ZMOD d] :=
  Int.ModEq.sum fun i _ => h t i (w i)

lemma two (t w) : duo Z t w ≡ duo X t w [ZMOD d] :=
  Int.ModEq.sum fun i _ => (((h t i 0).add (h t i 1)).add (h t i 2)).sub (h t i (w i))

lemma diff (t a) : delta Z t a ≡ delta X t a [ZMOD d] :=
  (h.word t _).sub (h.word t _)

lemma path (e) : step Z e ≡ step X e [ZMOD d] :=
  (h.diff _ _).add (h.diff _ _)

lemma point (l v) : offset l Z v ≡ offset l X v [ZMOD d] := by
  rcases v with w|⟨t,b,w,a⟩
  · exact (h.two _ _).add ((h.two _ _).mul_left _)
  · exact (((h.word _ _).mul_left _).add ((h.two _ _).mul_left _)).add
      ((h.diff _ _).mul_left _)

end CoordEq

lemma separated_placement {I : Type} [Fintype I] {p : I → ℕ} (pr : Primes p)
    (hl : 7 ≤ l) (b : I → ℕ) (X : I → Coords s) :
    ∃ Z, Separate l Z ∧ ∀ i, CoordEq ((p i:ℤ)^b i) Z (X i) := by
  classical
  obtain ⟨U,good⟩ := separation hl s
  choose r hr using fun t j a => pr.place b (fun i => X i t j a)
  let Y : Coords s := fun t j a => r t j a
  let M := ∏ i, p i ^ b i
  let D := height (step Y) + height (offset l Y)
  let k := M*(2*D+1)
  have high : 2*D < k := Nat.le_mul_of_pos_left _ (pr.prod_pos b)
  refine ⟨mix U Y k,⟨?_,?_⟩,?_⟩
  · intro e f eq
    rw [step_mix,step_mix] at eq
    have a := ht_le (step Y) e
    have c := ht_le (step Y) f
    unfold D at high
    exact good.paths (dominate (by omega) eq)
  · intro v w he eq
    rw [offset_mix,offset_mix] at eq
    have a := ht_le (offset l Y) v
    have c := ht_le (offset l Y) w
    unfold D at high
    exact good.vertices _ _ he (dominate (by omega) eq)
  · intro i t j a
    have dv : p i ^ b i ∣ k := dvd_mul_of_dvd_left
      (dvd_prod_of_mem (fun u => p u ^ b u) (mem_univ i)) _
    have dd : (p i:ℤ)^b i ∣ k := by exact_mod_cast dv
    apply Int.ModEq.trans _ (hr t j a i)
    change Y t j a + (k:ℤ)*U t j a ≡ Y t j a [ZMOD _]
    simpa using (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dd (U t j a))).add_left (Y t j a)

lemma Separate.injective (h : Separate l Z) {H : ℕ} (hi : 2*height (offset l Z) < H) :
    Function.Injective (posAt l Z H) := by
  intro v w e
  unfold posAt at e
  rw [mul_comm (slope l v),mul_comm (slope l w)] at e
  have a := ht_le (offset l Z) v
  have b := ht_le (offset l Z) w
  have same := dominate (by omega) e
  rw [same] at e
  exact h.vertices v w same (add_right_cancel e)

end Twins

/-! ## 25. Constructing the common divisors -/

namespace Twins
open Finset

variable {s l : ℕ}

def anchor (e : Edge s) : Vertex s → Vertex s
  | .inl _ => mid e
  | .inr (t,b,_) => tip e t b

def focal (e : Edge s) (v : Vertex s) : Prop := v = anchor e v

instance (e : Edge s) (v : Vertex s) : Decidable (focal e v) := by
  unfold focal
  infer_instance

lemma focal_mid (e f : Edge s) : focal e (mid f) ↔ mid f = mid e := Iff.rfl
lemma focal_tip (e f : Edge s) (t b) : focal e (tip f t b) ↔ tip f t b = tip e t b := Iff.rfl

lemma anchor_slope (e : Edge s) (v) : slope l (anchor e v) = slope l v := by
  rcases v with w|⟨t,b,y⟩ <;> rfl

lemma anchor_formula (Z : Coords s) (H : ℤ) (e : Edge s) (v) :
    posAt l Z H v - posAt l Z H (mid e) =
      offset l Z v - offset l Z (anchor e v) + slope l v*(H+step Z e) := by
  rcases v with w|⟨t,b,y⟩
  · simp [posAt,mid,anchor,slope]
  · unfold posAt
    rw [anchor,offset_tip]
    change _ + side l t b * H - (offset l Z (mid e) + 0 * H) =
      _ - _ + side l t b * _
    ring

def separationBound (l : ℕ) (Z : Coords s) :=
  2*(height (offset l Z)+height (step Z))

lemma Separate.offset_small {Z : Coords s} (h : Separate l Z) {p : ℕ}
    (large : separationBound l Z < p) {e : Edge s} {v : Vertex s} (ne : ¬ focal e v) :
    ¬ (p:ℤ) ∣ offset l Z v - offset l Z (anchor e v) := by
  have a := ht_le (offset l Z) v
  have b := ht_le (offset l Z) (anchor e v)
  unfold separationBound at large
  exact small_nondiv (by omega)
    (sub_ne_zero.mpr fun eq => ne (h.vertices _ _ (anchor_slope e v).symm eq))

lemma Separate.step_small {Z : Coords s} (h : Separate l Z) {p : ℕ}
    (large : separationBound l Z < p) {e f : Edge s} (ne : f ≠ e) :
    ¬ (p:ℤ) ∣ step Z f - step Z e := by
  have a := ht_le (step Z) f
  have b := ht_le (step Z) e
  unfold separationBound at large
  exact small_nondiv (by omega) (sub_ne_zero.mpr fun eq => ne (h.paths eq))

/-- A local choice, made independently for each marked prime.
Its translate is allowed to depend on a later decision. -/
abbrev Mode := Bool × Bool

def AtPrime (l p : ℕ) (d : Edge s → ℕ) (a : Mode → Vertex s → ℕ) : Prop :=
  ∃ (X : Coords s) (H : ℤ),
    (∀ e, Level p (d e) (H + step X e)) ∧
    ∀ c, ∃ T : ℤ, ∀ v, Level p (a c v) (T+posAt l X H v)

variable {I : Type} [Fintype I]

structure Frame (r l : ℕ) (p : I → ℕ) (d : I → Edge s → ℕ)
    (x : Vertex s → ℤ) (h : Edge s → ℕ) : Prop where
  distinct : Function.Injective x
  line : ∀ e t b, x (tip e t b) = x (mid e) + side l t b * h e
  levels : ∀ e, Profile r p (fun i => d i e) (h e)
  only : ∀ e, ∀ q ∈ rest p (h e), ∀ f, f ≠ e → ¬ q ∣ h f
  away : ∀ e, ∀ q ∈ rest p (h e), ∀ v, ¬ focal e v → ¬ (q:ℤ) ∣ x v - x (mid e)

lemma make_frame {Z : Coords s} (sep : Separate l Z) {H r : ℕ}
    (big : 2*height (offset l Z) < H)
    {p : I → ℕ} {d : I → Edge s → ℕ} {h : Edge s → ℕ}
    (stepInfo : ∀ e, (h e:ℤ) = H+step Z e ∧ Profile r p (fun i => d i e) (h e) ∧
      ∀ q ∈ rest p (h e), separationBound l Z < q) :
    Frame r l p d (posAt l Z H) h := by
  have divs (e) (q) (hq : q ∈ rest p (h e)) : (q:ℤ) ∣ H+step Z e := by
    rw [← (stepInfo e).1,Int.natCast_dvd_natCast]
    exact Nat.dvd_of_mem_primeFactors (mem_rest.mp hq).1
  refine ⟨sep.injective big,?_,fun e => (stepInfo e).2.1,?_,?_⟩
  · intro e t b
    rw [at_tip,(stepInfo e).1]
  · intro e q hq f ne dv
    have dv' := Int.natCast_dvd_natCast.mpr dv
    rw [(stepInfo f).1] at dv'
    have sub := dvd_sub dv' (divs e q hq)
    rw [add_sub_add_left_eq_sub] at sub
    exact sep.step_small ((stepInfo e).2.2 q hq) ne sub
  · intro e q hq v ne dv
    rw [anchor_formula] at dv
    exact sep.offset_small ((stepInfo e).2.2 q hq) ne
      ((dvd_add_left (dvd_mul_of_dvd_right (divs e q hq) _)).mp dv)

end Twins

/-! ## 26. Collecting unprescribed prime factors -/

namespace Twins
open Finset

variable {s r l : ℕ} {I : Type} [Fintype I] {p : I → ℕ}

/-- Combine the local data, then choose steps using the first application
of the sieve. Each local mode remains available at the translate stage. -/
theorem stage (pr : Primes p) (hl : 7 ≤ l) (room : Room s r)
    (cover : ∀ q : ℕ, q.Prime → q ≤ 2^r → ∃ i, q = p i)
    {d : I → Edge s → ℕ} {a : I → Mode → Vertex s → ℕ}
    (localData : ∀ i, AtPrime l (p i) (d i) (a i)) :
    ∃ (x : Vertex s → ℤ) (h : Edge s → ℕ), Frame r l p d x h ∧
      ∀ c : I → Mode, Feasible p (fun i => a i (c i)) x := by
  classical
  choose X H data using localData
  let b (i : I) := univ.sup (d i) + univ.sup (fun t : Mode × Vertex s => a i t.1 t.2) + 1
  have steple (i e) : d i e < b i := by
    have le := le_sup (s:=univ) (f:=d i) (mem_univ e)
    unfold b;omega
  have posle (i c v) : a i c v < b i := by
    have le : a i c v ≤ univ.sup (fun t : Mode × Vertex s => a i t.1 t.2) :=
      le_sup (f:=fun t : Mode × Vertex s => a i t.1 t.2) (mem_univ (c,v))
    unfold b;omega
  obtain ⟨Z,sep,modZ⟩ := separated_placement pr hl b X
  have localStep (i e) : Level (p i) (d i e) (H i+step Z e) :=
    ((data i).1 e).transfer (((modZ i).path e).add_left _) (steple i e)
  obtain ⟨u,h,hu,lock,info⟩ := prescribe_fixed pr rfl room.paths cover (step Z) d H b localStep
    (2*height (offset l Z)) (separationBound l Z)
  refine ⟨posAt l Z u,h,make_frame sep hu info,?_⟩
  intro c i
  obtain ⟨T,hT⟩ := (data i).2 (c i)
  refine ⟨T,fun v => (hT v).transfer ?_ (posle i (c i) v)⟩
  exact (((modZ i).point l v).add ((lock i).mul_left (slope l v))).add_left T

/-- The CRT choice for the other prime factors of the steps. -/
abbrev FreeIndex (p : I → ℕ) (h : Edge s → ℕ) := (e : Edge s) × ↥(rest p (h e))

def freePrime {h : Edge s → ℕ} (w : FreeIndex p h) : ℕ := w.2.val

variable {d : I → Edge s → ℕ} {x : Vertex s → ℤ} {h : Edge s → ℕ}

lemma Frame.extend (frame : Frame r l p d x h) (pr : Primes p) :
    Primes (Sum.elim p (freePrime (p:=p) (h:=h))) := by
  have mem (w : FreeIndex p h) := mem_rest.mp w.2.property
  apply pr.join
  · constructor
    · exact fun w => Nat.prime_of_mem_primeFactors (mem w).1
    · rintro ⟨e,i⟩ ⟨f,j⟩ eq
      change i.val = j.val at eq
      have same : f = e := by
        by_contra ne
        exact frame.only e i.val i.property f ne (by
          rw [eq];exact Nat.dvd_of_mem_primeFactors (mem_rest.mp j.property).1)
      subst f
      rw [Subtype.ext eq]
  · exact fun i w => ((mem w).2 i).symm

end Twins

/-! ## 27. The first two nonzero digits -/

namespace Twins
open Finset

/-- At a step of exact level d, this choice of the center lifts just
the selected position by k. With k zero there is no lift. -/
def lead (p l k : ℕ) (m : ℤ) : ℤ :=
  if k = 0 then l+1 else (p:ℤ)^k - m

lemma lead_level {p l : ℕ} (pp : p.Prime) (big : 2*l+1 < p) (d k : ℕ)
    {m z : ℤ} (hm : m.natAbs ≤ l) (hz : z.natAbs ≤ l) :
    Level p (d + if z=m then k else 0) ((p:ℤ)^d*(lead p l k m + z)) := by
  by_cases e : k = 0
  · subst k
    simp only [ite_self,add_zero,lead,if_true]
    exact Level.of_eq rfl pp.pos (small_nondiv (by omega) (by omega))
  rw [lead,if_neg e]
  split
  · rename_i eq
    rw [eq,sub_add_cancel,←pow_add]
    exact Level.pure pp _
  · rename_i ne
    rw [add_zero]
    apply Level.of_eq rfl pp.pos
    intro dv
    have dd : (p:ℤ) ∣ (p:ℤ)^k := dvd_pow_self _ e
    apply small_nondiv (by omega : (z-m).natAbs < p) (sub_ne_zero.mpr ne)
    rw [show z-m = (p:ℤ)^k - m + z - (p:ℤ)^k by ring]
    exact dvd_sub dv dd

lemma two_digits {p : ℕ} (pp : p.Prime) (a b c : ℤ)
    (small : a.natAbs < p) (unit : ¬ (p:ℤ) ∣ b) :
    Level p (if a = 0 then 1 else 0) (a+p*b+(p:ℤ)^2*c) := by
  by_cases e : a = 0
  · rw [if_pos e,e]
    apply Level.of_eq (y:=b+(p:ℤ)*c) (by ring) pp.pos
    exact fun dv => unit ((dvd_add_left (dvd_mul_right _ _)).mp dv)
  rw [if_neg e,Level.iff_zero]
  intro dv
  exact small_nondiv small e ((dvd_add_left (dvd_mul_right _ _)).mp
    ((dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)).mp dv))

variable {s l : ℕ}

lemma slope_small (hl : 1 ≤ l) (v : Vertex s) : (slope l v).natAbs ≤ l := by
  rcases v with w|⟨t,b,y⟩
  · simp [slope]
  · cases t <;> cases b <;> simp [slope,side,sign,len] <;> omega

lemma offset_zero (l : ℕ) (v : Vertex s) : offset l 0 v = 0 := by
  rcases v with w|⟨t,b,y,a⟩ <;> simp [offset,duo,delta,wordVal]

lemma step_zero (e : Edge s) : step 0 e = 0 := by simp [step,delta,wordVal]

def concentrated (e : Edge s) (d : ℕ) (g : Edge s) := if g = e then d else 0

def raised (l : ℕ) (e : Edge s) (d k : ℕ) (m : ℤ) (v : Vertex s) : ℕ :=
  if focal e v then d + if slope l v = m then k else 0 else 0

lemma isolated_prime {p : ℕ} {U : Coords s} (sep : Separate l U)
    (hl : 1 ≤ l) (pp : p.Prime) (bound : separationBound l U < p) (big : 2*l+1 < p)
    (e : Edge s) {d : ℕ} (pd : 0 < d) (k : Mode → ℕ) (m : Mode → ℤ)
    (small : ∀ c, (m c).natAbs ≤ l) :
    AtPrime l p (concentrated e d) (fun c => raised l e d (k c) (m c)) := by
  let H := (p:ℤ)^d - step U e
  have key : H + step U e = (p:ℤ)^d := sub_add_cancel _ _
  have dvd : (p:ℤ) ∣ (p:ℤ)^d := dvd_pow_self _ pd.ne'
  refine ⟨U,H,?_,?_⟩
  · intro g
    unfold concentrated
    split
    · rename_i eq; rw [eq,key];exact Level.pure pp _
    · rename_i ne
      rw [Level.iff_zero]
      intro dv
      have both := dvd_sub dv (show (p:ℤ) ∣ H+step U e by rw [key];exact dvd)
      rw [add_sub_add_left_eq_sub] at both
      exact sep.step_small bound ne both
  intro c
  refine ⟨(p:ℤ)^d*lead p l (k c) (m c) - posAt l U H (mid e),fun v => ?_⟩
  have eq : (p:ℤ)^d*lead p l (k c) (m c) - posAt l U H (mid e) + posAt l U H v =
      offset l U v - offset l U (anchor e v) +
        (p:ℤ)^d*(lead p l (k c) (m c) + slope l v) := by
    have a := anchor_formula (l:=l) U H e v
    rw [key] at a
    linarith
  simp only [eq,raised]
  split
  · rename_i h
    have he : offset l U v = offset l U (anchor e v) := congrArg (offset l U) h
    rw [he,sub_self,zero_add]
    exact lead_level pp big d _ (small c) (slope_small hl v)
  · rename_i ne
    rw [Level.iff_zero]
    exact fun dv => sep.offset_small bound ne
      ((dvd_add_left (dvd_mul_of_dvd_left dvd _)).mp dv)

end Twins

/-! ## 28. Exposing a single step -/

namespace Twins
open Finset

variable {s : ℕ}

def countInk (v w : Word s) := #{i | w i = v i}

lemma count_top (v w : Word s) : countInk v w ≤ s := by
  simpa [countInk] using (card_le_card (filter_subset (fun i => w i = v i) univ))

lemma count_full {v w : Word s} : countInk v w = s ↔ w = v := by
  constructor
  · intro h
    have full : {i ∈ (univ : Finset (Fin s)) | w i = v i} = univ :=
      eq_of_subset_of_card_le (filter_subset _ _) (by simpa [countInk] using h.ge)
    funext i
    exact (mem_filter.mp (show i ∈ {j ∈ (univ : Finset (Fin s)) | w j = v j} by rw [full];simp)).2
  · rintro rfl
    simp [countInk]

lemma count_none (a : Path s) : countInk (pathEnd a false) (pathEnd a true) = 0 := by
  unfold countInk
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun i h =>
    endpoints_ne (a i) (mem_filter.mp h).2.symm

def pointAt (t : Bool) (w : Word s) : Coords s :=
  fun u i j => if t = u then if j = w i then 1 else 0 else 0

lemma word_count (t u : Bool) (v w : Word s) :
    wordVal (pointAt t v) u w = if t = u then (countInk v w:ℤ) else 0 := by
  by_cases e : t=u
  · simp [pointAt,wordVal,e,countInk]
  · simp [pointAt,wordVal,e]

lemma step_count (t : Bool) (w : Word s) (g : Edge s) :
    step (pointAt t w) g =
      (countInk w (pathEnd (g t) true):ℤ) - countInk w (pathEnd (g t) false) := by
  cases t <;> simp [step,delta,word_count]

lemma mid_count (l : ℕ) (t : Bool) (w : Word s) (g : Edge s) :
    offset l (pointAt t w) (mid g) =
      (len l t:ℤ) * (countInk w (pathEnd (g t) false) + (countInk w (pathEnd (g t) true):ℤ)) := by
  cases t <;> simp [mid,offset,duo_path,word_count,len]

def expose (e : Edge s) (t bit : Bool) : Coords s :=
  if bit then pointAt t (pathEnd (e t) false) else 0

lemma same_step (e g : Edge s) (t bit : Bool) :
    step (expose e t bit) g = step (expose e t bit) e ↔
      bit = false ∨ pathEnd (g t) false = pathEnd (e t) false := by
  cases bit
  · simp [expose,step_zero]
  simp only [expose,if_true,step_count,count_none,count_full.mpr (rfl :
    pathEnd (e t) false = pathEnd (e t) false), Bool.true_eq_false,false_or]
  constructor
  · intro h
    have bd := count_top (pathEnd (e t) false) (pathEnd (g t) false)
    apply count_full.mp
    omega
  · intro e₁
    rw [←e₁,count_none,count_full.mpr rfl]

lemma same_mid (l : ℕ) (e g : Edge s) (t bit : Bool)
    (eq : step (expose e t bit) g = step (expose e t bit) e) :
    offset l (expose e t bit) (mid g) = offset l (expose e t bit) (mid e) := by
  rcases (same_step e g t bit).mp eq with rfl|same
  · simp [expose,offset_zero]
  cases bit
  · simp [expose,offset_zero]
  simp only [expose,if_true,mid_count]
  have ce : countInk (pathEnd (e t) false) (pathEnd (g t) true) = 0 := by
    rw [← same,count_none]
  rw [ce,count_none,same]

lemma same_tip (l : ℕ) (e g : Edge s) (t bit u b : Bool)
    (eq : step (expose e t bit) g = step (expose e t bit) e) :
    offset l (expose e t bit) (tip g u b) = offset l (expose e t bit) (tip e u b) := by
  rw [offset_tip,offset_tip,eq,same_mid l e g t bit eq]

lemma equal_tip_cases {e g : Edge s} {t u b : Bool} (bit : Bool)
    (hit : focal e (tip g u b)) :
    step (expose e t bit) g = step (expose e t bit) e ∨
      (bit = true ∧ u = t ∧ b = true) := by
  have eq : tip g u b = tip e u b := hit
  have pair : pathEnd (g u) b = pathEnd (e u) b ∧ g (!u) = e (!u) := by
    simpa [tip] using eq
  rw [same_step]
  by_cases h : u = t
  · subst u
    cases bit <;> cases b <;> simp_all
  · have same : (!u) = t := by cases u <;> cases t <;> simp_all
    exact Or.inl (Or.inr (by rw [←same,pair.2]))

lemma other_high_step {e g : Edge s} {t : Bool} (ne : g ≠ e)
    (hit : focal e (tip g t true)) :
    step (expose e t true) g ≠ step (expose e t true) e := by
  intro eq
  have left := ((same_step e g t true).mp eq).resolve_left (by decide)
  have ep : tip g t true = tip e t true := hit
  have right : pathEnd (g t) true = pathEnd (e t) true ∧ g (!t) = e (!t) := by
    simpa [tip] using ep
  have both : g t = e t := by
    funext i
    exact arc_ext _ _ (congrFun left i) (congrFun right.1 i)
  apply ne
  funext u
  by_cases h : u=t
  · rw [h,both]
  · have diff : u = (!t) := by cases u <;> cases t <;> simp_all
    rw [diff,right.2]

end Twins

/-! ## 29. Choosing between the two lengths -/

namespace Twins
open Finset

variable {s l : ℕ}

def switchD (e : Edge s) (t bit : Bool) (g : Edge s) : ℕ :=
  if g=e then 2 else if step (expose e t bit) g = step (expose e t bit) e then 1 else 0

def switchA (l : ℕ) (e : Edge s) (t bit : Bool) (v : Vertex s) : ℕ :=
  if focal e v then 2 + if slope l v = side l t true then bit.toNat else 0
  else if offset l (expose e t bit) v = offset l (expose e t bit) (anchor e v) then 1 else 0

lemma switch_A_mid {e g : Edge s} {t bit : Bool} (hl : 2 ≤ l) :
    switchA l e t bit (mid g) =
      if mid g = mid e then 2 else
      if offset l (expose e t bit) (mid g) = offset l (expose e t bit) (mid e) then 1 else 0 := by
  have z : (0:ℤ) ≠ side l t true := (side_ne_zero hl _ _).symm
  simp only [switchA,focal_mid,show slope l (mid g) = 0 by rfl, if_neg z, add_zero]
  rfl

lemma switch_A_tip {e g : Edge s} {t bit u b : Bool} (hl : 2 ≤ l) :
    switchA l e t bit (tip g u b) =
      if focal e (tip g u b) then 2+(if u=t ∧ b=true then bit.toNat else 0)
      else if offset l (expose e t bit) (tip g u b) =
        offset l (expose e t bit) (tip e u b) then 1 else 0 := by
  have eq : slope l (tip g u b) = side l t true ↔ u=t ∧ b=true :=
    ⟨fun h => side_distinct hl (show side l u b = side l t true from h),
      by rintro ⟨rfl,rfl⟩;rfl⟩
  simp only [switchA,eq]
  rfl

/-- Two independent digits prescribe a bit at one incident pair. The
first keeps adjacent pairs compatible, the second separates all other forms. -/
lemma switch_prime {p : ℕ} {U : Coords s} (sep : Separate l U)
    (hl : 2 ≤ l) (pp : p.Prime) (bound : separationBound l U < p)
    (big : 2*l+1 < p) (e : Edge s) (t bit : Bool)
    (tiny : separationBound l (expose e t bit) < p) :
    AtPrime l p (switchD e t bit) (fun _ => switchA l e t bit) := by
  let X := expose e t bit
  let Z := mix U X p
  let H := (p:ℤ)^2 - step Z e
  let m := side l t true
  let w := lead p l bit.toNat m
  let T := (p:ℤ)^2*w - posAt l Z H (mid e)
  have hh : H + step Z e = (p:ℤ)^2 := sub_add_cancel _ _
  have small : 2*(height (offset l X)+height (step X)) < p := tiny
  refine ⟨Z,H,?_,fun _ => ⟨T,?_⟩⟩
  · intro g
    unfold switchD
    by_cases ne : g = e
    · rw [if_pos ne,ne,hh]
      exact Level.pure pp _
    rw [if_neg ne]
    have h1 := ht_le (step X) g
    have h2 := ht_le (step X) e
    have eq : H + step Z g = step X g - step X e +
        (p:ℤ)*(step U g-step U e) + (p:ℤ)^2*1 := by
      unfold H Z
      rw [step_mix,step_mix];ring
    rw [eq]
    simpa only [sub_eq_zero] using
      two_digits pp (step X g-step X e) (step U g-step U e) 1 (by omega)
        (sep.step_small bound ne)
  · intro v
    have eq : T + posAt l Z H v = offset l Z v - offset l Z (anchor e v) +
        (p:ℤ)^2*(w+slope l v) := by
      have a := anchor_formula (l:=l) Z H e v
      rw [hh] at a
      unfold T
      linarith
    rw [eq]
    change Level p (switchA l e t bit v) _
    unfold switchA
    by_cases he : focal e v
    · rw [if_pos he,show offset l Z v = offset l Z (anchor e v) from congrArg _ he,
        sub_self,zero_add]
      have sm : m.natAbs ≤ l := by
        change (side l t true).natAbs ≤ l
        cases t <;> simp [side,sign,len]; omega
      exact lead_level pp big 2 bit.toNat sm (slope_small (by omega) v)
    · rw [if_neg he]
      have eq' : offset l Z v - offset l Z (anchor e v) =
          offset l X v - offset l X (anchor e v) +
          (p:ℤ)*(offset l U v - offset l U (anchor e v)) := by
        unfold Z
        rw [offset_mix,offset_mix];ring
      rw [eq']
      have h1 := ht_le (offset l X) v
      have h2 := ht_le (offset l X) (anchor e v)
      simpa only [sub_eq_zero] using
        two_digits pp (offset l X v - offset l X (anchor e v))
          (offset l U v - offset l U (anchor e v)) (w+slope l v)
          (by omega) (sep.offset_small bound he)

end Twins

/-! ## 30. Compatible patterns of small exponents -/

namespace Twins
open Finset

/-- Only the third case can change the parity of the outer exponent. -/
def Allowed (d x y b : ℕ) : Prop :=
  (d=0 ∧ b=0 ∧ (x≤1 ∨ x=3) ∧ (y≤1 ∨ y=3)) ∨
  (d=1 ∧ b=0 ∧ (x=1 ∨ x=2) ∧ (y=1 ∨ y=2)) ∨
  (d=2 ∧ b≤1 ∧ x=2 ∧ y=2+b)

variable {s l : ℕ}

structure Compatible (d : Edge s → ℕ) (a : Vertex s → ℕ) (k : Edge s → Bool → ℕ) : Prop where
  center : ∀ g, d g ≤ a (mid g) ∧ a (mid g) ≤ 2
  pair : ∀ g u, Allowed (d g) (a (tip g u false)) (a (tip g u true)) (k g u)

def switchBit (e : Edge s) (t bit : Bool) (g : Edge s) (u : Bool) :=
  if (e,t) = (g,u) then bit.toNat else 0

lemma outer_unit {e g : Edge s} {t bit : Bool} (hl : 2 ≤ l)
    (h : step (expose e t bit) g ≠ step (expose e t bit) e) (u b : Bool) :
    switchA l e t bit (tip g u b) ≤ 1 ∨ switchA l e t bit (tip g u b) = 3 := by
  rw [switch_A_tip hl]
  by_cases hit : focal e (tip g u b)
  · obtain ⟨rfl,rfl,rfl⟩ := (equal_tip_cases (t:=t) bit hit).resolve_left h
    simp [hit]
  · rw [if_neg hit]
    split <;> omega

lemma outer_one {e g : Edge s} {t bit : Bool} (hl : 2 ≤ l) (ne : g ≠ e)
    (h : step (expose e t bit) g = step (expose e t bit) e) (u b : Bool) :
    switchA l e t bit (tip g u b) = 1 ∨ switchA l e t bit (tip g u b) = 2 := by
  rw [switch_A_tip hl]
  by_cases hit : focal e (tip g u b)
  · rw [if_pos hit]
    by_cases high : u=t ∧ b=true
    · obtain ⟨rfl,rfl⟩ := high
      cases bit
      · simp
      · exact (other_high_step ne hit h).elim
    · simp [high]
  · rw [if_neg hit,if_pos (same_tip l e g t bit u b h)]
    exact Or.inl rfl

lemma compatible_switch (hl : 2 ≤ l) (e : Edge s) (t bit : Bool) :
    Compatible (switchD e t bit) (switchA l e t bit) (switchBit e t bit) := by
  constructor
  · intro g
    rw [switch_A_mid hl,switchD]
    by_cases ge : g = e
    · subst g;simp
    rw [if_neg ge]
    by_cases eq : step (expose e t bit) g = step (expose e t bit) e
    · rw [if_pos eq,if_pos (same_mid l e g t bit eq)]
      split <;> omega
    · rw [if_neg eq]
      split_ifs <;> omega
  intro g u
  by_cases ne : g = e
  · subst g
    have a (b) : focal e (tip e u b) := rfl
    refine Or.inr (Or.inr ?_)
    rw [switch_A_tip hl,switch_A_tip hl,if_pos (a false),if_pos (a true)]
    by_cases eq : u=t <;> cases bit <;> simp [switchBit,switchD,eq,show t=u ↔ u=t from eq_comm]
  have key : switchBit e t bit g u = 0 := by
    rw [switchBit,if_neg]
    exact fun h => ne (congrArg Prod.fst h.symm)
  rw [key,switchD,if_neg ne]
  by_cases h : step (expose e t bit) g = step (expose e t bit) e
  · rw [if_pos h]
    exact Or.inr (Or.inl ⟨rfl,rfl,outer_one hl ne h _ _,outer_one hl ne h _ _⟩)
  · rw [if_neg h]
    exact Or.inl ⟨rfl,rfl,outer_unit hl h _ _,outer_unit hl h _ _⟩

def freeLevel (e : Edge s) (v : Vertex s) : ℕ := if focal e v then 1 else 0

lemma compatible_free (e : Edge s) :
    Compatible (concentrated e 1) (freeLevel e) (fun _ _ => 0) := by
  constructor
  · intro g
    by_cases ge : g = e
    · subst g;simp [concentrated,freeLevel,focal_mid]
    · simp [concentrated,ge,freeLevel];split <;> omega
  intro g u
  by_cases ge : g = e
  · subst g
    exact Or.inr (Or.inl (by simp [concentrated,freeLevel,focal_tip]))
  · refine Or.inl ?_
    simp only [concentrated,if_neg ge,freeLevel]
    split_ifs <;> simp

end Twins

/-! ## 31. The additional prime divisors of the steps -/

namespace Twins
open Finset
variable {s l r : ℕ} {I : Type} [Fintype I] {p : I → ℕ} {h : Edge s → ℕ}
    {d : I → Edge s → ℕ} {x : Vertex s → ℤ}

def Covers (p : I → ℕ) (a : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ≤ a → ∃ i, q = p i

omit [Fintype I] in
lemma Covers.mono {a b : ℕ} (h : Covers p a) (le : b ≤ a) : Covers p b :=
  fun q hp hb => h q hp (hb.trans le)

lemma Covers.free {a : ℕ} (cv : Covers p a) (w : FreeIndex p h) : a < freePrime w := by
  obtain ⟨hq,off⟩ := mem_rest.mp w.2.property
  by_contra! le
  obtain ⟨i,hi⟩ := cv w.2.val (Nat.prime_of_mem_primeFactors hq) le
  exact off i hi

lemma Frame.free_count (fr : Frame r l p d x h) :
    Fintype.card (FreeIndex p h) ≤ Fintype.card (Edge s)*colours r := by
  unfold FreeIndex
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _e : Edge s, colours r := by
      apply sum_le_sum
      intro e _
      rw [Fintype.card_coe]
      exact (fr.levels e).few.le
    _ = _ := by simp

lemma Frame.free_val (fr : Frame r l p d x h) (g : Edge s) (w : FreeIndex p h) :
    (h g).factorization (freePrime w) = concentrated w.1 1 g := by
  unfold concentrated
  split
  · rename_i he
    subst g
    exact (fr.levels w.1).single _ w.2.property
  · rename_i ne
    exact Nat.factorization_eq_zero_of_not_dvd (fr.only _ _ w.2.property g ne)

lemma Frame.prime_support (_fr : Frame r l p d x h) (g : Edge s)
    {q : ℕ} (mem : q ∈ (h g).primeFactors) :
    (∃ i, q = p i) ∨ ∃ w : FreeIndex p h, q = freePrime w := by
  by_cases hit : ∃ i, q = p i
  · exact .inl hit
  · have out : q ∈ rest p (h g) := mem_rest.mpr ⟨mem,not_exists.mp hit⟩
    exact .inr ⟨⟨g,⟨q,out⟩⟩,rfl⟩

lemma Frame.at_anchor (fr : Frame r l p d x h) (e : Edge s) (v) :
    x (anchor e v) = x (mid e) + slope l v * h e := by
  rcases v with w|⟨t,b,y⟩
  · simp [anchor,slope]
  · exact fr.line e t b

lemma Frame.free_placement (fr : Frame r l p d x h)
    (hl : 1 ≤ l) (cv : Covers p (2*l+1)) :
    Feasible (freePrime (p:=p) (h:=h)) (fun w => freeLevel w.1) x := by
  intro w
  let e := w.1
  let q := freePrime w
  have large : 2*l+1 < q := cv.free w
  have pp : q.Prime := Nat.prime_of_mem_primeFactors (mem_rest.mp w.2.property).1
  have one : Level q 1 (h e:ℤ) := (Level.exact_nat pp (fr.levels e).pos).mpr
    ((fr.levels e).single q w.2.property)
  have hd : (q:ℤ) ∣ h e := by simpa using one.1
  refine ⟨(l+1:ℤ)*h e-x (mid e),fun v => ?_⟩
  change Level q (freeLevel e v) _
  unfold freeLevel
  split
  · rename_i key
    have eq : x v = x (mid e) + slope l v * h e :=
      (congrArg x key).trans (fr.at_anchor e v)
    rw [eq,show (l+1:ℤ)*h e-x (mid e)+(x (mid e)+slope l v*h e) =
      (l+1+slope l v)*h e by ring]
    have sm := slope_small hl v
    have unit : ¬(q:ℤ) ∣ (l+1+slope l v) := small_nondiv (by omega) (by omega)
    refine ⟨dvd_mul_of_dvd_right one.1 _,fun d₂ => ?_⟩
    obtain ⟨y,hy⟩ := hd
    rw [hy,mul_left_comm, pow_succ, pow_one] at d₂
    obtain ⟨b,hb⟩ := d₂
    have pz : (q:ℤ) ≠ 0 := by omega
    rw [mul_assoc] at hb
    have div : (q:ℤ) ∣ (l+1+slope l v)*y := ⟨b,mul_left_cancel₀ pz hb⟩
    have dv := (Int.prime_iff_natAbs_prime.mpr (by simpa using pp :
      (q:ℤ).natAbs.Prime)).dvd_or_dvd div
    apply one.2
    rw [hy,pow_succ,pow_one]
    exact mul_dvd_mul (dvd_refl _) (dv.resolve_left unit)
  · rename_i key
    rw [Level.iff_zero]
    intro dv
    have sub := dvd_sub dv (dvd_mul_of_dvd_right hd (l+1:ℤ))
    apply fr.away e q w.2.property v key
    rw [show x v - x (mid e) = (l+1:ℤ)*h e-x (mid e)+x v-(l+1)*h e by ring]
    exact sub

end Twins

/-! ## 32. Divisor counts after cancellation -/

namespace Twins
open Finset

lemma divisors_on {n : ℕ} {S : Finset ℕ} (h : n ≠ 0) (hs : n.primeFactors ⊆ S) :
    n.divisors.card = ∏ p ∈ S, (n.factorization p + 1) := by
  rw [Nat.card_divisors h]
  refine prod_subset hs ?_
  intro p _ hp
  have hz : n.factorization p = 0 := by
    rw [Nat.factorization_eq_zero_iff]
    by_contra! q
    exact hp (Nat.mem_primeFactors.mpr ⟨q.1,q.2.1,h⟩)
  simp [hz]

variable {I : Type} [Fintype I] {p : I → ℕ} {r n d x : ℕ} {a : I → ℕ}

def Known (p : I → ℕ) (n : ℕ) : Prop :=
  ∀ q ∈ n.primeFactors, ∃ i, q = p i

omit [Fintype I] in
lemma Known.one (p : I → ℕ) : Known p 1 := by simp [Known]

omit [Fintype I] in
lemma Known.lift {J : Type} (h : Known p n) {q : J → ℕ} (embed : ∀ i, ∃ j, p i = q j) :
    Known q n := by
  intro k hk
  obtain ⟨i,rfl⟩ := h k hk
  exact embed i

omit [Fintype I] in
lemma Known.off (h : Known p n) {q : ℕ} (hne : ∀ i, q ≠ p i) : n.factorization q = 0 := by
  rw [Nat.factorization_eq_zero_iff]
  by_contra! key
  exact (not_exists.mpr hne) (h q (Nat.mem_primeFactors.mpr ⟨key.1,key.2.1,key.2.2⟩))

lemma Known.card (h : Known p n) (pr : Primes p) (hn : 0 < n) :
    n.divisors.card = ∏ i, (n.factorization (p i)+1) := by
  have sub : n.primeFactors ⊆ univ.image p := by
    intro q hq
    obtain ⟨i,rfl⟩ := h q hq
    exact mem_image_of_mem p (mem_univ i)
  rw [divisors_on hn.ne' sub,prod_image pr.inj.injOn]

lemma known_divides (kd : Known p d) (hd : 0 < d) (hx : 0 < x)
    (le : ∀ i, d.factorization (p i) ≤ x.factorization (p i)) : d ∣ x := by
  apply (Nat.factorization_le_iff_dvd hd.ne' hx.ne').mp
  apply Finsupp.le_def.mpr
  intro q
  by_cases haveq : ∃ i, q = p i
  · obtain ⟨i,rfl⟩ := haveq
    exact le i
  rw [kd.off (not_exists.mp haveq)]
  exact Nat.zero_le _

def localCount (m k d a : ℕ) : ℕ := m+k*(a-d)+1

/-- Divisors of n times the k-th power of a quotient. Outside the
prescribed primes the squarefree factors contribute exactly (k+1) each. -/
lemma count_quotient (pr : Primes p) (prof : Profile r p a x)
    (hn : 0 < n) (kn : Known p n) (kd : Known p d)
    (dvd : d ∣ x) (k : ℕ) :
    (n*(x/d)^k).divisors.card =
      (∏ i, localCount (n.factorization (p i)) k (d.factorization (p i)) (a i)) *
        (k+1)^(rest p x).card := by
  let M := n*(x/d)^k
  have pc := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dvd) prof.pos
  have pm : 0 < M := Nat.mul_pos hn (pow_pos pc k)
  have levels (q) : M.factorization q =
      n.factorization q + k*(x.factorization q - d.factorization q) := by
    unfold M
    rw [Nat.factorization_mul hn.ne' (pow_pos pc k).ne',Nat.factorization_pow,
      Nat.factorization_div dvd,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.tsub_apply,
      smul_eq_mul]
  have sub : M.primeFactors ⊆ univ.image p ∪ rest p x := by
    intro q hq
    by_cases hit : ∃ i, q = p i
    · obtain ⟨i,rfl⟩ := hit
      exact mem_union_left _ (mem_image_of_mem p (mem_univ i))
    have off := not_exists.mp hit
    apply mem_union_right
    rw [mem_rest]
    refine ⟨?_,off⟩
    have pp := Nat.prime_of_mem_primeFactors hq
    have dv := pp.dvd_mul.mp (show q ∣ n*(x/d)^k from Nat.dvd_of_mem_primeFactors hq)
    have dn : ¬ q ∣ n := fun e => hit (kn q (Nat.mem_primeFactors.mpr ⟨pp,e,hn.ne'⟩))
    exact Nat.mem_primeFactors.mpr ⟨pp,dvd_trans (pp.dvd_of_dvd_pow (dv.resolve_left dn))
      (Nat.div_dvd_of_dvd dvd),prof.pos.ne'⟩
  have dis : Disjoint (univ.image p) (rest p x) := by
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  rw [divisors_on pm.ne' sub,prod_union dis,prod_image pr.inj.injOn]
  congr 1
  · refine prod_congr rfl ?_
    intro i _
    rw [levels,prof.fixed]
    rfl
  · rw [←prod_const]
    refine prod_congr rfl ?_
    intro q hq
    have off := (mem_rest.mp hq).2
    rw [levels,prof.single q hq,kn.off off,kd.off off]
    simp

end Twins

/-! ## 33. Local counts for a triple -/

namespace Twins
open Finset

def outerCount (d x y : ℕ) := (x-d+1)*(y-d+1)

structure Fits (d x y z : ℕ) : Prop where
  mid : d ≤ x
  left : d ≤ y
  right : d ≤ z

variable {s n : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {p : I → ℕ} {d : I → ℕ} {a : I → Vertex s → ℕ} {g : Edge s} {t : Bool}
  {D E C B : ℕ}

/-- Local divisor products after dividing the center and both endpoints
by a common step. D and E clear the two normalizing denominators. -/
structure Counts (n : ℕ) (p : I → ℕ) (d : I → ℕ) (a : I → Vertex s → ℕ) (g : Edge s)
    (t : Bool) (D E C B : ℕ) : Prop where
  fits : ∀ i, Fits (d i) (a i (mid g)) (a i (tip g t false)) (a i (tip g t true))
  center : (∏ i, localCount (n.factorization (p i)) 2 (d i) (a i (mid g))) * D = C
  outer : (∏ i, outerCount (d i) (a i (tip g t false)) (a i (tip g t true))) * E = B

lemma Counts.join {p' : J → ℕ} {d' : J → ℕ} {a' : J → Vertex s → ℕ} {D' E' C' B' : ℕ}
    (h : Counts n p d a g t D E C B) (k : Counts n p' d' a' g t D' E' C' B') :
    Counts n (Sum.elim p p') (Sum.elim d d') (Sum.elim a a') g t
      (D*D') (E*E') (C*C') (B*B') := by
  constructor
  · rintro (i|j)
    · exact h.fits i
    · exact k.fits j
  · rw [Fintype.prod_sum_type, mul_mul_mul_comm]
    exact congrArg₂ Nat.mul h.center k.center
  · rw [Fintype.prod_sum_type, mul_mul_mul_comm]
    exact congrArg₂ Nat.mul h.outer k.outer

lemma Counts.change (h : Counts n p d a g t D E C B) {D' E' C' B' : ℕ}
    (d₁ : D = D') (d₂ : E = E') (e₁ : C = C') (e₂ : B = B') :
    Counts n p d a g t D' E' C' B' := by
  rwa [←d₁,←d₂,←e₁,←e₂]

lemma Counts.realize {r h : ℕ} {f : Vertex s → ℕ}
    (hc : Counts n p d a g t D E C B)
    (pr : Primes p) (hn : 0 < n) (kn : Known p n) (ph : 0 < h)
    (kh : Known p h) (exp : ∀ i, h.factorization (p i) = d i)
    (prof : ∀ v, Profile r p (fun i => a i v) (f v)) :
    h ∣ f (mid g) ∧ h ∣ f (tip g t false) ∧ h ∣ f (tip g t true) ∧
    (n*(f (mid g)/h)^2).divisors.card * D = C * 3^(rest p (f (mid g))).card ∧
    ((f (tip g t false)/h).divisors.card * (f (tip g t true)/h).divisors.card) * E =
      B * 2^((rest p (f (tip g t false))).card+(rest p (f (tip g t true))).card) := by
  have cut (v) (fit : ∀ i, d i ≤ a i v) : h ∣ f v := by
    apply known_divides kh ph (prof v).pos
    intro i
    rw [exp,(prof v).fixed]
    exact fit i
  have cm := cut (mid g) fun i => (hc.fits i).mid
  have cl := cut (tip g t false) fun i => (hc.fits i).left
  have cr := cut (tip g t true) fun i => (hc.fits i).right
  refine ⟨cm,cl,cr,?_,?_⟩
  · rw [count_quotient pr (prof _) hn kn kh cm 2,mul_right_comm]
    simp_rw [exp,hc.center]
  · have eq (v) (dvd : h ∣ f v) : (f v/h).divisors.card =
        (∏ i, (a i v-d i+1)) * 2^(rest p (f v)).card := by
      simpa only [pow_one,one_mul,localCount,Nat.factorization_one,Finsupp.zero_apply,
        zero_add,exp] using
        count_quotient pr (prof v) (by decide : 0 < 1) (Known.one _) kh dvd 1
    rw [eq _ cl, eq _ cr, mul_mul_mul_comm,mul_right_comm,←prod_mul_distrib,
      ←pow_add]
    exact congrArg (fun z => z * 2^((rest p (f (tip g t false))).card+
      (rest p (f (tip g t true))).card)) hc.outer

end Twins

/-! ## 34. Contributions of small exponents -/

namespace Twins
open Finset

def rawC (a : ℕ) := if a = 1 then 3 else if a = 2 then 5 else 1
def rawO (a : ℕ) := if a = 1 then 2 else if a = 3 then 4 else 1

/-- The extra factor 15 clears both possible denominator factors. -/
lemma low_core {d a : ℕ} (h : d ≤ a ∧ a ≤ 2) :
    ∃ u v : ℕ, u ≤ 2 ∧ v ≤ 2 ∧
      localCount 0 2 d a * 15 = rawC a * 3^u * 5^v := by
  by_cases e : d=0
  · refine ⟨1,1,by decide,by decide,?_⟩
    subst d
    have bd := h.2
    interval_cases a <;> decide
  have dd : d=1 ∨ d=2 := by omega
  rcases dd with rfl|rfl
  · rcases (by omega : a=1 ∨ a=2) with rfl|rfl
    · exact ⟨0,1,by decide⟩
    · exact ⟨2,0,by decide⟩
  · have eq : a=2 := by omega
    subst a;exact ⟨1,0,by decide⟩

lemma low_ends {d x y b : ℕ} (h : Allowed d x y b) :
    ∃ w : ℕ, w ≤ 3 ∧
      outerCount d x y * 16 = rawO x * rawO y * 2^(2*w+b) := by
  rcases h with ⟨rfl,rfl,xh,yh⟩|⟨rfl,rfl,xh,yh⟩|⟨rfl,hb,rfl,rfl⟩
  · have eq (a : ℕ) (ha : a ≤ 1 ∨ a = 3) : rawO a = a+1 := by
      rcases ha with h|rfl
      · interval_cases a <;> decide
      · decide
    exact ⟨2,by decide,by rw [eq x xh,eq y yh];rfl⟩
  · rcases xh with rfl|rfl <;> rcases yh with rfl|rfl
    · exact ⟨1,by decide⟩
    · exact ⟨2,by decide⟩
    · exact ⟨2,by decide⟩
    · exact ⟨3,by decide⟩
  · interval_cases b
    · exact ⟨2,by decide⟩
    · exact ⟨1,by decide⟩

lemma Allowed.le {d x y b : ℕ} (h : Allowed d x y b) : d ≤ x ∧ d ≤ y := by
  unfold Allowed at h
  omega

lemma large_off {n p : ℕ} (hn : 0 < n) (hp : n < p) : n.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun d => hp.not_ge (Nat.le_of_dvd hn d)

variable {I : Type} [Fintype I] {s n : ℕ}

def lowC (a : I → Vertex s → ℕ) (v : Vertex s) := ∏ i, rawC (a i v)
def lowO (a : I → Vertex s → ℕ) (v : Vertex s) := ∏ i, rawO (a i v)

theorem low_counts {p : I → ℕ} (hn : 0 < n) (hp : ∀ i, n < p i)
    {d : I → Edge s → ℕ} {a : I → Vertex s → ℕ} {k : I → Edge s → Bool → ℕ}
    (h : ∀ i, Compatible (d i) (a i) (k i)) (g : Edge s) (t : Bool) :
    ∃ u v w : ℕ, u ≤ 2*Fintype.card I ∧ v ≤ 2*Fintype.card I ∧ w ≤ 3*Fintype.card I ∧
      Counts n p (fun i => d i g) a g t (15^Fintype.card I) (16^Fintype.card I)
        (lowC a (mid g) * 3^u * 5^v)
        (lowO a (tip g t false) * lowO a (tip g t true) * 2^(2*w+∑ i, k i g t)) := by
  choose U V hm using fun i => low_core ((h i).center g)
  choose W ho using fun i => low_ends ((h i).pair g t)
  have ub (b : I → ℕ) (c : ℕ) (hb : ∀ i, b i ≤ c) :
      ∑ i, b i ≤ c*Fintype.card I :=
    (sum_le_sum (s:=univ) (fun i _ => hb i)).trans (by simp [mul_comm])
  refine ⟨∑ i, U i,∑ i, V i,∑ i, W i,ub _ _ (fun i => (hm i).1),
    ub _ _ (fun i => (hm i).2.1),ub _ _ (fun i => (ho i).1),?_⟩
  constructor
  · intro i
    have bound := ((h i).pair g t).le
    exact ⟨((h i).center g).1,bound.1,bound.2⟩
  · have prod := prod_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => (hm i).2.2)
    simp_rw [fun i => large_off hn (hp i)]
    simpa only [prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum,lowC] using prod
  · have prod := prod_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => (ho i).2)
    simpa only [prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum,lowO,
      sum_add_distrib,←mul_sum] using prod

end Twins

/-! ## 35. Changing the gain at one prime -/

namespace Twins
open Finset

abbrev Kind := Fin 3
def baseLevel : Kind → ℕ := ![22,27,7]
def addition : Kind → ℕ := ![5,121,6]
def gainC : Kind → ℕ := ![9,45,1]
def gainO : Kind → ℕ := ![1,1,4]
def costC (k : Kind) := 2 * baseLevel k + 1
def costO (k : Kind) := (baseLevel k + 1)^2

variable {s l : ℕ}
def raiseBy (k : Kind) (c : Mode) := if c.1 then addition k else 0
def raiseAt (l : ℕ) (k : Kind) (c : Mode) : ℤ := if k=2 then side l c.2 true else 0

def activeD (e : Edge s) (k : Kind) := concentrated e (baseLevel k)
def activeA (l : ℕ) (e : Edge s) (k : Kind) (c : Mode) :=
  raised l e (baseLevel k) (raiseBy k c) (raiseAt l k c)

lemma active_prime {p : ℕ} {U : Coords s} (sep : Separate l U)
    (hl : 2 ≤ l) (pp : p.Prime) (bound : separationBound l U < p)
    (big : 2*l+1 < p) (e : Edge s) (k : Kind) :
    AtPrime l p (activeD e k) (activeA l e k) := by
  apply isolated_prime sep (by omega) pp bound big e (by fin_cases k <;> decide)
  intro c
  rw [raiseAt]
  split
  · cases h : c.2 <;> simp [side,sign,len];omega
  · simp

lemma center_level (hl : 2 ≤ l) (e : Edge s) (k : Kind) (c : Mode) :
    activeA l e k c (mid e) = baseLevel k + if k=2 then 0 else raiseBy k c := by
  have ne := (side_ne_zero hl c.2 true).symm
  unfold activeA raised raiseAt
  rw [if_pos (show focal e (mid e) from rfl), show slope l (mid e) = 0 from rfl]
  by_cases h : k = 2 <;> simp [h,ne]

lemma end_level (hl : 2 ≤ l) (e : Edge s) (k : Kind) (c : Mode) (b : Bool) :
    activeA l e k c (tip e c.2 b) =
      baseLevel k + if k=2 ∧ b=true then raiseBy k c else 0 := by
  have ne := side_ne_zero hl c.2 b
  have same : side l c.2 b = side l c.2 true ↔ b = true :=
    ⟨fun h => (side_distinct hl h).2,by rintro rfl;rfl⟩
  unfold activeA raised raiseAt
  rw [if_pos (show focal e (tip e c.2 b) from rfl),
    show slope l (tip e c.2 b) = side l c.2 b from rfl]
  by_cases h : k = 2 <;> simp [h,ne,same]

/-- At an activated prime the two normalized gains are respectively
(9,1), (45,1), or (1,4). -/
lemma active_local (hl : 2 ≤ l) (e g : Edge s) (k : Kind) (c : Mode)
    (t : Bool) (same : g = e → c.2 = t) :
    let d := activeD e k g
    let m := activeA l e k c (mid g)
    let x := activeA l e k c (tip g t false)
    let y := activeA l e k c (tip g t true)
    Fits d m x y ∧
    localCount 0 2 d m * (if g=e then costC k else 1) =
      (2*m+1)*(if g=e then if c.1 then gainC k else 1 else 1) ∧
    outerCount d x y * (if g=e then costO k else 1) =
      ((x+1)*(y+1))*(if g=e then if c.1 then gainO k else 1 else 1) := by
  dsimp only
  by_cases eq : g = e
  · subst g
    rw [←same rfl,center_level hl,end_level hl,end_level hl]
    simp only [activeD,concentrated,if_true]
    refine ⟨⟨Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..⟩,?_⟩
    rcases c with ⟨flag,t⟩
    have pick : k=0 ∨ k=1 ∨ k=2 := (by decide : ∀ i : Kind, i=0 ∨ i=1 ∨ i=2) k
    rcases pick with rfl|rfl|rfl <;> cases flag <;> cases t <;> decide
  · have zero : activeD e k g = 0 := if_neg eq
    simp only [zero,if_neg eq,localCount,outerCount,Nat.sub_zero,zero_add,mul_one]
    exact ⟨⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,trivial,trivial⟩

end Twins

/-! ## 36. Products over the available slots -/

namespace Twins
open Finset

abbrev Slot (s L : ℕ) := Kind × Fin L × Edge s
variable {s L l : ℕ}

def slotsD (j : Slot s L) := activeD j.2.2 j.1
def slotsA (l : ℕ) (j : Slot s L) := activeA l j.2.2 j.1

def selectMode (win : Edge s → Bool) (cut : Edge s → Kind → ℕ) (j : Slot s L) : Mode :=
  (decide (j.2.1.val < cut j.2.2 j.1),win j.2.2)

def slotCost (v : Kind → ℕ) (L : ℕ) := ∏ k, v k ^ L
def slotGain (v : Kind → ℕ) (d : Kind → ℕ) := ∏ k, v k ^ d k

lemma initial_slots {L d : ℕ} (hd : d ≤ L) (b : ℕ) :
    (∏ i : Fin L, if i.val < d then b else 1) = b^d := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < d then b else 1) L,←prod_filter]
  have s : {j ∈ range L | j < d} = range d := by ext j;simp;omega
  rw [s,prod_const,card_range]

lemma cost_slots (v : Kind → ℕ) (g : Edge s) :
    (∏ j : Slot s L, if g=j.2.2 then v j.1 else 1) = slotCost v L := by
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl ?_
  intro k _
  rw [Fintype.prod_prod_type]
  simp

lemma gain_slots {win : Edge s → Bool} {cut : Edge s → Kind → ℕ}
    (bound : ∀ g k, cut g k ≤ L) (v : Kind → ℕ) (g : Edge s) :
    (∏ j : Slot s L, if g=j.2.2 then if (selectMode win cut j).1 then v j.1 else 1 else 1)
      = slotGain v (cut g) := by
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl ?_
  intro k _
  rw [Fintype.prod_prod_type,←initial_slots (bound g k)]
  refine prod_congr rfl ?_
  intro i _
  simp only [selectMode,decide_eq_true_eq]
  exact Fintype.prod_ite_eq g (fun e => if i.val < cut e k then v k else 1)

lemma center_gain (a : Kind → ℕ) :
    slotGain gainC a = 3^(2*a 0+2*a 1) * 5^a 1 := by
  rw [slotGain,Fin.prod_univ_three]
  change 9^a 0 * 45^a 1 * 1^a 2 = _
  rw [show (9:ℕ) = 3^2 by rfl,show (45:ℕ)=3^2*5 by rfl,mul_pow,
    one_pow,mul_one,←pow_mul,←pow_mul,←mul_assoc,←pow_add]

lemma outer_gain (a : Kind → ℕ) :
    slotGain gainO a = 2^(2*a 2) := by
  rw [slotGain,Fin.prod_univ_three]
  change 1^a 0 * 1^a 1 * 4^a 2 = _
  rw [one_pow,one_pow,one_mul,one_mul,pow_mul]
  rfl

def slotC (a : Slot s L → Vertex s → ℕ) (v : Vertex s) := ∏ i, (2*a i v+1)
def slotO (a : Slot s L → Vertex s → ℕ) (v : Vertex s) := ∏ i, (a i v+1)

lemma slot_counts {p : Slot s L → ℕ} {n : ℕ} (hn : 0 < n) (hp : ∀ i, n < p i)
    (hl : 2 ≤ l) (win : Edge s → Bool) {cut : Edge s → Kind → ℕ}
    (bound : ∀ g k, cut g k ≤ L) (g : Edge s) :
    let a := fun j : Slot s L => slotsA l j (selectMode win cut j)
    Counts n p (fun j => slotsD j g) a g (win g) (slotCost costC L) (slotCost costO L)
      (slotC a (mid g)*3^(2*cut g 0+2*cut g 1)*5^cut g 1)
      (slotO a (tip g (win g) false)*slotO a (tip g (win g) true)*2^(2*cut g 2)) := by
  intro a
  have single (j : Slot s L) :=
    active_local hl j.2.2 g j.1 (selectMode win cut j) (win g) (by
      intro eq;change win j.2.2 = win g;rw [eq])
  constructor
  · exact fun j => (single j).1
  · have eq := prod_congr (s₁:=univ) (s₂:=univ) rfl (fun j _ => (single j).2.1)
    rw [prod_mul_distrib,prod_mul_distrib,cost_slots,gain_slots bound,center_gain,←mul_assoc] at eq
    simp_rw [fun j => large_off hn (hp j)]
    exact eq
  · have eq := prod_congr (s₁:=univ) (s₂:=univ) rfl (fun j _ => (single j).2.2)
    rw [prod_mul_distrib,prod_mul_distrib,cost_slots,gain_slots bound,outer_gain,
      prod_mul_distrib] at eq
    exact eq

end Twins

/-! ## 37. All small primes and the prime for the second length -/

namespace Twins
open Finset

variable {l p n s P : ℕ}

def smallSet (P l : ℕ) := (band 0 P).erase l
abbrev Small (P l : ℕ) := ↥(smallSet P l)
abbrev Base (P l : ℕ) := Small P l ⊕ Unit
def rootPrime (i : Base P l) : ℕ := Sum.elim (fun j : Small P l => j.val) (fun _ => l) i

lemma small_spec (i : Small P l) : i.val.Prime ∧ i.val ≤ P ∧ i.val ≠ l :=
  let h := mem_erase.mp i.property
  ⟨(mem_band.mp h.2).1,(mem_band.mp h.2).2.2,h.1⟩

lemma root_prime (pl : l.Prime) : Primes (rootPrime (P:=P) (l:=l)) := by
  apply Primes.join
  · exact ⟨fun i => (small_spec i).1, Subtype.val_injective⟩
  · exact ⟨fun _ => pl, fun _ _ _ => Subsingleton.elim _ _⟩
  · exact fun i _ => (small_spec i).2.2

lemma cover_base (P l : ℕ) : Covers (rootPrime (P:=P) (l:=l)) P := by
  intro q pq le
  by_cases e : q = l
  · exact ⟨.inr (),e⟩
  · have m : q ∈ smallSet P l := mem_erase.mpr ⟨e,mem_band.mpr ⟨pq,pq.pos,le⟩⟩
    exact ⟨.inl ⟨q,m⟩,rfl⟩

lemma base_small (le : l ≤ P) (i : Base P l) : rootPrime i ≤ P := by
  rcases i with j|_
  · exact (small_spec j).2.1
  · exact le

def baseA (n : ℕ) (i : Base P l) : Vertex s → ℕ :=
  Sum.elim
    (fun j : Small P l => fun v : Vertex s =>
      Sum.elim (fun _ => n.factorization j.val+1) (fun _ => 0) v)
    (fun _ => fun v : Vertex s =>
      Sum.elim (fun _ => 1) (fun y => y.1.toNat) v) i

def baseD (t : Bool) (i : Base P l) : ℕ :=
  Sum.elim (fun _ => 0) (fun _ => t.toNat) i

def short (t : Bool) := if t then 0 else 1

lemma small_place (pl : l.Prime) (i : Small P l) (n : ℕ) :
    AtPrime (s:=s) l i.val (fun _ => 0) (fun _ => baseA n (.inl i)) := by
  have pp := (small_spec i).1
  have nd : ¬ (i.val:ℤ) ∣ (l:ℤ) := fun e => (small_spec i).2.2
    ((Nat.prime_dvd_prime_iff_eq pp pl).mp (Int.natCast_dvd_natCast.mp e))
  have none : ¬ (i.val:ℤ) ∣ (1:ℤ) := by exact_mod_cast pp.not_dvd_one
  let k := n.factorization i.val + 1
  refine ⟨0,1,fun e => by rw [step_zero,add_zero,Level.iff_zero];exact none,
    fun _ => ⟨(i.val:ℤ)^k,?_⟩⟩
  intro v
  rw [posAt,offset_zero,zero_add,mul_one]
  rcases v with w|⟨t,b,y⟩
  · change Level i.val k ((i.val:ℤ)^k+0)
    rw [add_zero];exact Level.pure pp _
  · change Level i.val 0 ((i.val:ℤ)^k + side l t b)
    rw [Level.iff_zero,dvd_add_right (dvd_pow_self _ (Nat.succ_ne_zero _))]
    cases t <;> cases b <;> simp [side,sign,len,none,nd]

lemma length_place (pl : l.Prime) (large : 7 ≤ l) (n : ℕ) :
    AtPrime (s:=s) l l (fun _ => 0) (fun _ => baseA (P:=P) (l:=l) n (.inr ())) := by
  have none : ¬ (l:ℤ) ∣ (1:ℤ) := by exact_mod_cast pl.not_dvd_one
  refine ⟨0,1,fun e => by rw [step_zero,add_zero,Level.iff_zero];exact none,
    fun _ => ⟨2*(l:ℤ),?_⟩⟩
  intro v
  rw [posAt,offset_zero,zero_add,mul_one]
  rcases v with w|⟨t,b,y⟩
  · change Level l 1 (2*(l:ℤ)+0)
    exact Level.of_eq (y:=2) (by ring) pl.pos (small_nondiv (by omega) (by decide))
  · change Level l t.toNat (2*(l:ℤ)+side l t b)
    cases t
    · change Level l 0 _
      rw [Level.iff_zero,dvd_add_right (dvd_mul_left (l:ℤ) 2)]
      cases b <;> simp [side,sign,len,none]
    · change Level l 1 _
      cases b
      · exact Level.of_eq (y:=1) (by simp [side,len,sign];ring) pl.pos none
      · exact Level.of_eq (y:=3) (by simp [side,len,sign];ring) pl.pos
          (small_nondiv (by omega) (by decide))

lemma base_place (pl : l.Prime) (large : 7 ≤ l) (n : ℕ) (i : Base P l) :
    AtPrime (s:=s) l (rootPrime i) (fun _ => 0) (fun _ => baseA n i) := by
  rcases i with j|⟨⟩
  · exact small_place pl j n
  · exact length_place pl large n

end Twins

/-! ## 38. Separating the factor contributed by n -/

namespace Twins
open Finset

variable {s n l P : ℕ}

lemma small_known (hn : 0 < n) (lt : n < l) (lp : l ≤ P) :
    Known (fun j : Small P l => j.val) n := by
  intro q hq
  have pq := Nat.prime_of_mem_primeFactors hq
  have le := (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)).trans_lt lt
  have mem : q ∈ smallSet P l := mem_erase.mpr ⟨le.ne,mem_band.mpr
    ⟨pq,pq.pos,le.le.trans lp⟩⟩
  exact ⟨⟨q,mem⟩,rfl⟩

lemma base_counts (hn : 0 < n) (lt : n < l) (lp : l ≤ P) (g : Edge s) (t : Bool) :
    Counts n (rootPrime (P:=P) (l:=l)) (baseD t) (baseA n) g t 1 1
      (n.divisors.card * 3^Fintype.card (Small P l) * 3^short t) 1 := by
  have pr : Primes (fun j : Small P l => j.val) :=
    ⟨fun j => (small_spec j).1,Subtype.val_injective⟩
  have known := small_known hn lt lp
  constructor
  · rintro (i|j)
    · exact ⟨Nat.zero_le _,le_rfl,le_rfl⟩
    · exact ⟨by change t.toNat ≤ 1; cases t <;> decide,le_rfl,le_rfl⟩
  · rw [Fintype.prod_sum_type, Fintype.prod_unique (ι:=Unit),mul_one,known.card pr hn]
    have mid1 (i : Small P l) :
        localCount (n.factorization i.val) 2 0 (n.factorization i.val+1) =
        (n.factorization i.val+1)*3 := by unfold localCount;omega
    have outer : localCount (n.factorization l) 2 t.toNat 1 = 3^short t := by
      rw [large_off hn lt];cases t <;> decide
    congr 1
    · rw [←card_univ,← prod_const,←prod_mul_distrib]
      exact prod_congr (s₁:=univ) (s₂:=univ) rfl fun i _ => mid1 i
  · rw [mul_one]
    apply prod_eq_one
    rintro (i|j) _
    · rfl
    · change outerCount t.toNat t.toNat t.toNat = 1
      simp [outerCount]

lemma base_length {i : Base P l} (t : Bool) (pl : l.Prime) :
    (len l t).factorization (rootPrime i) = baseD t i := by
  cases t
  · rw [show len l false = 1 by rfl,Nat.factorization_one]
    rcases i with j|u <;> rfl
  · change l.factorization (rootPrime i) = _
    rcases i with j|u
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h =>
        (small_spec j).2.2 ((Nat.prime_dvd_prime_iff_eq (small_spec j).1 pl).mp h))
    · exact pl.factorization_self

lemma base_mid_positive (g : Edge s) (i : Base P l) :
    0 < baseA n i (mid g) := by
  rcases i with j|u
  · exact Nat.succ_pos _
  · exact Nat.zero_lt_one

lemma base_len_support (P : ℕ) (pl : l.Prime) (t : Bool) :
    Known (rootPrime (P:=P) (l:=l)) (len l t) := by
  intro q hq
  have le : q ∣ len l t := Nat.dvd_of_mem_primeFactors hq
  cases t
  · exact ((Nat.prime_of_mem_primeFactors hq).not_dvd_one le).elim
  · exact ⟨.inr (), (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) pl).mp le⟩

end Twins

/-! ## 39. Choosing the numbers of active slots -/

namespace Twins
open Finset

variable {s r M L : ℕ}

def endpointGuess (a : Guess r) (t : Bool) : ℕ :=
  (a.2 t false).val + (a.2 t true).val
def parity (a : Guess r) (t : Bool) : Bool := decide (endpointGuess a t % 2 = 1)

lemma parity_val (a : Guess r) (t : Bool) :
    (parity a t).toNat = endpointGuess a t % 2 := by
  unfold parity
  by_cases h : endpointGuess a t % 2 = 1
  · simp [h]
  · have h₀ : endpointGuess a t % 2 = 0 := by omega
    simp [h₀]

structure Adjusted (M L : ℕ) (a : Guess r) (u v w : ℕ) (t : Bool) (k : Kind → ℕ) : Prop where
  bound : ∀ i, k i ≤ L
  fives : v+k 1 = 2*M
  threes : short t + u + (2*k 0+2*k 1) + a.1.val = 2*L
  twos : 2*w+(parity a t).toNat + 2*k 2 + endpointGuess a t = 2*L

/-- The choice of length toggles the parity at the center. The endpoint
parity is handled by the switch indexed by that length. -/
lemma choose_adjustments (cost : 8*(M+colours r+1) ≤ L) (a : Guess r)
    {u v : ℕ} {w : Bool → ℕ} (hu : u ≤ 2*M) (hv : v ≤ 2*M)
    (hw : ∀ t, w t ≤ 3*M) :
    ∃ t k, Adjusted M L a u v (w t) t k := by
  let t := decide ((u+a.1.val)%2 = 0)
  let y := 2*M-v
  let x := L-y-(u+a.1.val+short t)/2
  let z := L-w t-(endpointGuess a t+(parity a t).toNat)/2
  have low := a.1.isLt
  have hi := hw t
  have endBound : endpointGuess a t < 2*colours r := by
    unfold endpointGuess
    have l := (a.2 t false).isLt
    have h := (a.2 t true).isLt
    omega
  have bit : (u+a.1.val+short t)%2 = 0 := by
    by_cases eq : (u+a.1.val)%2 = 0
    · simp [t,eq,short]
    · simp [t,eq,short];omega
  let k : Kind → ℕ := ![x,y,z]
  refine ⟨t,k,?_,?_,?_,?_⟩
  · intro i
    have h : i=0 ∨ i=1 ∨ i=2 := (by decide : ∀ j : Kind, j=0 ∨ j=1 ∨ j=2) i
    rcases h with rfl|rfl|rfl
    · change x ≤ L;unfold x;omega
    · change y ≤ L;unfold y;omega
    · change z ≤ L;unfold z;omega
  · change v+y=2*M
    unfold y;omega
  · change short t+u+(2*x+2*y)+a.1.val=2*L
    have sht : short t ≤ 1 := by unfold short;split <;> omega
    unfold x y;omega
  · change 2*w t+(parity a t).toNat+2*z+endpointGuess a t=2*L
    unfold z
    rw [parity_val]
    omega

variable {I : Type} [Fintype I] {n : ℕ} {p : I → ℕ} {d : I → Edge s → ℕ}
  {a : I → Vertex s → ℕ} {k : I → Edge s → Bool → ℕ}

/-- Obtain compatible cuts for all three sets of slots. The center
counts are the same in the two low-prime products. -/
lemma adjustable (cost : 8*(Fintype.card I+colours r+1) ≤ L)
    (hn : 0 < n) (hp : ∀ i, n < p i)
    (good : ∀ i, Compatible (d i) (a i) (k i)) (label : Edge s → Guess r)
    (bits : ∀ g t, ∑ i, k i g t = (parity (label g) t).toNat) (g : Edge s) :
    ∃ t cut u v w, Adjusted (Fintype.card I) L (label g) u v w t cut ∧
      Counts n p (fun i => d i g) a g t (15^Fintype.card I) (16^Fintype.card I)
        (lowC a (mid g)*3^u*5^v)
        (lowO a (tip g t false)*lowO a (tip g t true)*2^(2*w+(parity (label g) t).toNat)) := by
  obtain ⟨u,v,_,hu,hv,_,hc⟩ := low_counts hn hp good g false
  choose u' v' W h using fun t => low_counts hn hp good g t
  obtain ⟨t,cut,adj⟩ := choose_adjustments cost (label g) (w:=W) hu hv
    (fun t => (h t).2.2.1)
  have pair := (h t).2.2.2
  refine ⟨t,cut,u,v,W t,adj,pair.fits,hc.center,?_⟩
  rw [← bits]
  exact pair.outer

end Twins

/-! ## 40. Normalizing the predicted counts -/

namespace Twins
open Finset

variable {s r l P n M L : ℕ} {I : Type} [Fintype I]

/-- These equations include the guessed powers for the three residuals. -/
def Predicted (n : ℕ) (p : I → ℕ) (d : I → ℕ) (a : I → Vertex s → ℕ)
    (g : Edge s) (t : Bool) (label : Guess r) (D E C B : ℕ) : Prop :=
  ∃ c b, Counts n p d a g t D E c b ∧ c * 3^label.1.val = n.divisors.card * C ∧
    b * 2^endpointGuess label t = B

def coreScale (N L M : ℕ) := 3^N * 3^(2*L) * 5^(2*M)
def endScale (L : ℕ) := 2^(2*L)
def coreCost (L M : ℕ) := slotCost costC L * 15^M
def endCost (L M : ℕ) := slotCost costO L * 16^M

lemma core_cancel {a : Guess r} {u v w : ℕ} {t : Bool} {k : Kind → ℕ}
    (adj : Adjusted M L a u v w t k) (N A B X : ℕ) :
    (X * 3^N * 3^short t * (A*3^(2*k 0+2*k 1)*5^k 1)) *
      (B*3^u*5^v)*3^a.1.val = X * (coreScale N L M * (A*B)) := by
  unfold coreScale
  rw [←adj.fives,←adj.threes]
  simp only [pow_add]
  ac_rfl

lemma end_cancel {a : Guess r} {u v w : ℕ} {t : Bool} {k : Kind → ℕ}
    (adj : Adjusted M L a u v w t k) (A B C D : ℕ) :
    1*(A*B*2^(2*k 2))*(C*D*2^(2*w+(parity a t).toNat))*2^endpointGuess a t =
      endScale L * (A*C) * (B*D) := by
  unfold endScale
  rw [←adj.twos]
  simp only [one_mul,pow_add]
  ac_rfl

abbrev Group (P l s L : ℕ) (I : Type) := (Base P l ⊕ Slot s L) ⊕ I

def groupP (P l : ℕ) (q : Slot s L → ℕ) (p : I → ℕ) : Group P l s L I → ℕ :=
  Sum.elim (Sum.elim rootPrime q) p

def groupD (P l L : ℕ) (d : I → Edge s → ℕ) (g : Edge s) (t : Bool) :
    Group P l s L I → ℕ :=
  Sum.elim (Sum.elim (baseD t) (fun i => slotsD i g)) (fun i => d i g)

def groupA (P l n : ℕ) (b : Slot s L → Vertex s → ℕ) (a : I → Vertex s → ℕ) :
    Group P l s L I → Vertex s → ℕ := Sum.elim (Sum.elim (baseA n) b) a

def coreRaw (b : Slot s L → Vertex s → ℕ) (a : I → Vertex s → ℕ) (v : Vertex s) :=
  slotC b v * lowC a v
def endRaw (b : Slot s L → Vertex s → ℕ) (a : I → Vertex s → ℕ) (v : Vertex s) :=
  slotO b v * lowO a v

theorem normalize_counts {p : I → ℕ} {d : I → Edge s → ℕ} {a : I → Vertex s → ℕ}
    {k : I → Edge s → Bool → ℕ} {q : Slot s L → ℕ}
    (cost : 8*(Fintype.card I+colours r+1) ≤ L)
    (hn : 0 < n) (hp : ∀ i, n < p i) (hq : ∀ j, n < q j)
    (hl : 2 ≤ l) (lt : n < l) (lp : l ≤ P)
    (good : ∀ i, Compatible (d i) (a i) (k i)) (label : Edge s → Guess r)
    (bits : ∀ g t, ∑ i, k i g t = (parity (label g) t).toNat) :
    ∃ (win : Edge s → Bool) (mode : Slot s L → Mode),
      let b := fun j : Slot s L => slotsA l j (mode j)
      ∀ g, Predicted n (groupP P l q p) (groupD P l L d g (win g))
        (groupA P l n b a) g (win g) (label g)
        (coreCost L (Fintype.card I)) (endCost L (Fintype.card I))
        (coreScale (Fintype.card (Small P l)) L (Fintype.card I)*coreRaw b a (mid g))
        (endScale L * endRaw b a (tip g (win g) false) * endRaw b a (tip g (win g) true)) := by
  choose win cut u v w law using adjustable cost hn hp good label bits
  refine ⟨win,selectMode win cut,fun g => ?_⟩
  have act := slot_counts hn hq hl win (cut:=cut) (fun e => (law e).1.bound) g
  have whole := ((base_counts hn lt lp g (win g)).join act).join (law g).2
  rw [one_mul,one_mul] at whole
  exact ⟨_,_,whole, core_cancel (law g).1 _ _ _ _, end_cancel (law g).1 _ _ _ _⟩

end Twins

/-! ## 41. Disjoint prime supports -/

namespace Twins
open Finset

def Supported (b x : ℕ) : Prop := ∃ k : ℕ, x ∣ b^k

namespace Supported
variable {b c x y : ℕ}

lemma one (b : ℕ) : Supported b 1 := ⟨0,one_dvd _⟩

lemma mul (hx : Supported b x) (hy : Supported b y) : Supported b (x*y) := by
  obtain ⟨k,l⟩ := hx
  obtain ⟨j,r⟩ := hy
  exact ⟨k+j,by rw [pow_add];exact mul_dvd_mul l r⟩

lemma pow (hx : Supported b x) (e : ℕ) : Supported b (x^e) := by
  obtain ⟨k,l⟩ := hx
  exact ⟨k*e,by rw [pow_mul];exact pow_dvd_pow_of_dvd l _⟩

lemma prod {I : Type} {S : Finset I} {f : I → ℕ} (h : ∀ i ∈ S, Supported b (f i)) :
    Supported b (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp only [prod_empty];exact one b
  | @insert i s ne ih =>
    rw [prod_insert ne]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma positive (hx : Supported b x) (hb : 0 < b) : 0 < x := by
  obtain ⟨k,l⟩ := hx
  exact Nat.pos_of_dvd_of_pos l (pow_pos hb _)

lemma coprime (hx : Supported b x) (hy : Supported c y) (h : b.Coprime c) :
    x.Coprime y := by
  obtain ⟨k,l⟩ := hx
  obtain ⟨j,r⟩ := hy
  exact ((((h.pow_left k).pow_right j).of_dvd_left l).of_dvd_right r)

lemma odd (hx : Supported b x) (hb : Odd b) : Odd x := by
  obtain ⟨k,l⟩ := hx
  by_contra h
  have even : Even x := Nat.not_odd_iff_even.mp h
  have ee : Even (b^k) := even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp even) l)
  exact (Nat.not_even_iff_odd.mpr hb.pow) ee

end Supported

def ca := 3*5*11
def oa := 2*7*23*149

lemma low_support (a : ℕ) : Supported ca (rawC a) ∧ Supported oa (rawO a) := by
  unfold rawC rawO
  split_ifs <;> exact ⟨⟨2,by decide⟩,⟨2,by decide⟩⟩

variable {s L l M : ℕ} {I : Type} [Fintype I]

lemma active_support (j : Slot s L) (c : Mode) (v : Vertex s) :
    Supported ca (2*slotsA l j c v+1) ∧ Supported oa (slotsA l j c v+1) := by
  have general (a : ℕ) (ha : a=0 ∨ a=22 ∨ a=27 ∨ a=148 ∨ a=7 ∨ a=13) :
      Supported ca (2*a+1) ∧ Supported oa (a+1) := by
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨⟨3,by decide⟩,⟨3,by decide⟩⟩
  apply general
  unfold slotsA activeA raised raiseBy
  have pick : j.1=0 ∨ j.1=1 ∨ j.1=2 :=
    (by decide : ∀ i : Kind, i=0 ∨ i=1 ∨ i=2) _
  rcases pick with h|h|h <;> rw [h] <;> split_ifs <;> decide

lemma fixed_support (L M N : ℕ) :
    Supported ca (coreCost L M) ∧ Supported oa (endCost L M) ∧
    Supported ca (coreScale N L M) ∧ Supported oa (endScale L) := by
  have j (k : Kind) : Supported ca (costC k) ∧ Supported oa (costO k) := by
    fin_cases k <;> exact ⟨⟨2,by decide⟩,⟨6,by decide⟩⟩
  have a : Supported ca 15 := ⟨1,by decide⟩
  have b : Supported oa 16 := ⟨4,by decide⟩
  have c : Supported ca 3 := ⟨1,by decide⟩
  have d : Supported ca 5 := ⟨1,by decide⟩
  have e : Supported oa 2 := ⟨1,by decide⟩
  exact ⟨(Supported.prod fun k _ => (j k).1.pow L).mul (a.pow M),
    (Supported.prod fun k _ => (j k).2.pow L).mul (b.pow M),
    ((c.pow N).mul (c.pow (2*L))).mul (d.pow (2*M)),e.pow (2*L)⟩

lemma raw_support (mode : Slot s L → Mode) (a : I → Vertex s → ℕ) (v : Vertex s) :
    let b := fun j => slotsA l j (mode j)
    Supported ca (coreRaw b a v) ∧ Supported oa (endRaw b a v) := by
  intro b
  exact ⟨(Supported.prod fun j _ => (active_support (l:=l) j (mode j) v).1).mul
      (Supported.prod fun i _ => (low_support (a i v)).1),
    (Supported.prod fun j _ => (active_support (l:=l) j (mode j) v).2).mul
      (Supported.prod fun i _ => (low_support (a i v)).2)⟩

end Twins

/-! ## 42. Prescribing the signed difference -/

namespace Twins
open Finset

lemma positive_linear {A B : ℕ} (pA : 0 < A) (pB : 0 < B) (cp : A.Coprime B)
    (eb : Even B) {r : ℤ} (hr : Odd r) :
    ∃ a b : ℕ, Odd a ∧ 0 < b ∧ (A:ℤ)*a - (B:ℤ)*b = r := by
  have id := Nat.gcd_eq_gcd_ab A B
  rw [cp.gcd_eq_one,Nat.cast_one] at id
  let x := A.gcdA B*r
  let y := -(A.gcdB B*r)
  have lin : (A:ℤ)*x-(B:ℤ)*y = r := by
    unfold x y
    linarith [congrArg (fun z => z*r) id]
  let k := |x| + |y| + 1
  have kx : -x < k := by unfold k;linarith [neg_le_abs x,abs_nonneg y]
  have ky : -y < k := by unfold k;linarith [neg_le_abs y,abs_nonneg x]
  have pk : 0 < k := by unfold k;positivity
  have ax : 0 < x + (B:ℤ)*k := by
    have a : (1:ℤ) ≤ B := by omega
    linarith [le_mul_of_one_le_left pk.le a]
  have byy : 0 < y + (A:ℤ)*k := by
    have a : (1:ℤ) ≤ A := by omega
    linarith [le_mul_of_one_le_left pk.le a]
  let a := (x + B*k).toNat
  let b := (y + A*k).toNat
  have eq : (A:ℤ)*a - (B:ℤ)*b = r := by
    unfold a b
    rw [Int.toNat_of_nonneg ax.le, Int.toNat_of_nonneg byy.le]
    linarith
  refine ⟨a,b,?_,by unfold b;omega,eq⟩
  by_contra bad
  have ev := (Int.even_coe_nat a).mpr (Nat.not_odd_iff_even.mp bad)
  have er := (ev.mul_left (A:ℤ)).sub (((Int.even_coe_nat B).mpr eb).mul_right (b:ℤ))
  rw [eq] at er
  exact Int.not_even_iff_odd.mpr hr er

variable {V : Type} [Fintype V]

/-- The center exponent realizes an odd factor, while each outer
exponent can realize any positive factor. -/
theorem choose_padding {C O : V → ℕ} {D E X Y : ℕ}
    (c : ∀ v, Supported ca (C v)) (o : ∀ v, Supported oa (O v))
    (d : Supported ca D) (e : Supported oa E)
    (x : Supported ca X) (y : Supported oa Y) (ev : Even Y)
    {r : ℤ} (hr : Odd r) :
    ∃ (A B : ℕ) (m : V → ℕ) (j : Bool → V → ℕ),
      (A:ℤ)-B = r ∧
      (∀ v, (X*C v)*(2*m v+1) = A*D) ∧
      ∀ v w, (Y*O v*O w)*((j false v+1)*(j true w+1)) = B*E := by
  classical
  let Ac := X * ∏ v, C v
  let Bo := Y * E * (∏ v, O v) * (∏ v, O v)
  have ax : Supported ca Ac := x.mul (Supported.prod fun i _ => c i)
  have byy : Supported oa Bo := ((y.mul e).mul (Supported.prod fun i _ => o i)).mul
    (Supported.prod fun i _ => o i)
  have pe := e.positive (by decide)
  have eb : Even Bo := ((ev.mul_right _).mul_right _).mul_right _
  obtain ⟨a,b,oa',pb,lin⟩ := positive_linear (ax.positive (by decide)) (byy.positive (by decide))
    (ax.coprime byy (by decide)) eb hr
  let M := fun v => D * (∏ i ∈ univ.erase v, C i) * a
  let J := fun (t : Bool) v => E * (∏ i ∈ univ.erase v, O i) * (if t then 1 else b)
  have odd (v) : Odd (M v) :=
    ((d.mul (Supported.prod fun i _ => c i)).odd (by decide)).mul oa'
  have pos (t v) : 0 < J t v := by
    have rest := (Supported.prod (S:=univ.erase v) (fun i _ => o i)).positive (by decide)
    unfold J
    exact Nat.mul_pos (Nat.mul_pos pe rest) (by split <;> omega)
  choose m hm using odd
  refine ⟨Ac*a,Bo*b,m,fun t v => J t v - 1,?_,?_,?_⟩
  · simpa only [Nat.cast_mul] using lin
  · intro v
    rw [← hm]
    unfold Ac M
    rw [← mul_prod_erase univ C (mem_univ v)]
    ac_rfl
  · intro v w
    rw [Nat.sub_add_cancel (pos false v),Nat.sub_add_cancel (pos true w)]
    have eq : Bo = Y*E*(O v*∏ i ∈ univ.erase v, O i)*(O w*∏ i ∈ univ.erase w, O i) := by
      rw [mul_prod_erase univ O (mem_univ v),mul_prod_erase univ O (mem_univ w)]
    rw [eq]
    simp only [J, Bool.false_eq_true, if_false,if_true,mul_one]
    ac_rfl

end Twins

/-! ## 43. A private prime at each vertex -/

namespace Twins
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {p : V → ℕ} {x : V → ℤ}

def isolated (k : V → ℕ) (i v : V) : ℕ := if v=i then k v else 0

lemma private_placement (inj : Function.Injective x) (pr : Primes p)
    (big : ∀ i, 2*height x < p i) (sz : ∀ i, Fintype.card V < p i) (k : V → ℕ) :
    Feasible p (isolated k) x := by
  intro i
  by_cases off : k i=0
  · obtain ⟨t,ht⟩ := avoid_offsets (sz i) x
    refine ⟨t,fun v => ?_⟩
    have zero : isolated k i v = 0 := by
      by_cases h : v=i
      · simp [isolated,h,off]
      · simp [isolated,h]
    rw [zero];exact ht v
  refine ⟨(p i:ℤ)^k i - x i,fun v => ?_⟩
  by_cases e : v=i
  · subst v
    rw [sub_add_cancel, isolated, if_pos rfl]
    exact Level.pure (pr.prime i) _
  rw [isolated,if_neg e,Level.iff_zero,sub_add_eq_add_sub,add_sub_assoc]
  have dv : (p i:ℤ) ∣ (p i:ℤ)^k i := dvd_pow_self _ off
  rw [dvd_add_right dv]
  have bi := big i
  have a := ht_le x i
  have b := ht_le x v
  exact small_nondiv (by omega) (sub_ne_zero.mpr (fun h => e (inj h)))

lemma isolated_count (k : V → ℕ) (d : ℕ) (v : V) :
    (∏ i, (d * isolated k i v+1)) = d*k v+1 := by
  rw [prod_eq_single v]
  · simp [isolated]
  · intro i _ ne
    simp [isolated,ne.symm]
  · simp

variable {s n : ℕ}

def padding (m : Vertex s → ℕ) (j : Bool → Vertex s → ℕ) (v : Vertex s) : ℕ :=
  match v with
  | .inl _ => m v
  | .inr (_,b,_) => j b v

open scoped Classical in
lemma private_count {q : Vertex s → ℕ} (hn : 0 < n) (big : ∀ i, n < q i)
    (m : Vertex s → ℕ) (j : Bool → Vertex s → ℕ) (g : Edge s) (t : Bool) :
    Counts n q (fun _ => 0) (isolated (padding m j)) g t 1 1
      (2*m (mid g)+1) ((j false (tip g t false)+1)*(j true (tip g t true)+1)) := by
  constructor
  · exact fun _ => ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  · simp only [fun i => large_off hn (big i),localCount,Nat.sub_zero,zero_add,mul_one]
    exact isolated_count (padding m j) 2 (mid g)
  · simp only [outerCount,Nat.sub_zero,mul_one,prod_mul_distrib]
    have arg (b) : (∏ i, (isolated (padding m j) i (tip g t b)+1)) = j b (tip g t b)+1 := by
      have h := isolated_count (padding m j) 1 (tip g t b)
      simp only [one_mul] at h
      exact h
    rw [arg,arg]

omit [Fintype V] [DecidableEq V] in
lemma feasible_join {I J : Type} {p : I → ℕ} {q : J → ℕ} {x : V → ℤ}
    {a : I → V → ℕ} {b : J → V → ℕ}
    (h : Feasible p a x) (g : Feasible q b x) :
    Feasible (Sum.elim p q) (Sum.elim a b) x := by
  rintro (i|j)
  · exact h i
  · exact g j

/-- One private prime per position realizes arbitrarily large correction
factors, leaving only a squarefree residual with few primes. -/
theorem add_private {I : Type} [Fintype I] {p : I → ℕ} {a : I → V → ℕ}
    {r : ℕ} (pr : Primes p) (cv : Covers p (2^r)) (inj : Function.Injective x)
    (sz : Fintype.card V ≤ 2^r) (feas : Feasible p a x) (n : ℕ) (k : V → ℕ) :
    ∃ q : V → ℕ, Primes (Sum.elim p q) ∧ (∀ i, n < q i) ∧ (∀ i, univ.sup p < q i) ∧
      ∀ low, ∃ (t : ℕ) (f : V → ℕ), low < t ∧ ∀ v, (f v:ℤ) = t+x v ∧
        Profile r (Sum.elim p q) (fun i => Sum.elim a (isolated k) i v) (f v) := by
  classical
  obtain ⟨q,pq,hu⟩ := fresh (I:=V) (n+univ.sup p+2*height x+2^r)
  have pv (i) : n < q i := by have := hu i;omega
  have above (i) : univ.sup p < q i := by have := hu i;omega
  have all := pr.join pq (fun i j => ((le_sup (f:=p) (mem_univ i)).trans_lt (above j)).ne)
  have priv := private_placement inj pq (fun i => by have := hu i;omega)
    (fun i => by have := hu i;omega) k
  have cv' : Covers (Sum.elim p q) (2^r) := by
    intro u pu sm
    obtain ⟨i,eq⟩ := cv u pu sm
    exact ⟨.inl i,eq⟩
  refine ⟨q,all,pv,above,fun low => ?_⟩
  obtain ⟨t,f,ht,info⟩ := prescribe all rfl sz cv' x _ (feasible_join feas priv) low 0
  exact ⟨t,f,ht,fun v => ⟨(info v).1,(info v).2.1⟩⟩

end Twins

/-! ## 44. Putting the valuations together -/

namespace Twins
open Finset

variable {s r n : ℕ} {I : Type} [Fintype I] {p : I → ℕ}
    {a : I → Vertex s → ℕ} {x : Vertex s → ℤ} {h : Edge s → ℕ} {win : Edge s → Bool}

/-- At the selected length each step divides the three forms. The
prime factors of 2n divide the center and avoid that step. -/
structure Scheme (n r : ℕ) (p : I → ℕ) (a : I → Vertex s → ℕ) (x : Vertex s → ℤ)
    (h : Edge s → ℕ) (win : Edge s → Bool) : Prop where
  primes : Primes p
  cover : Covers p (2^r)
  known : Known p n
  distinct : Function.Injective x
  feasible : Feasible p a x
  pos : ∀ g, 0 < h g
  support : ∀ g, Known p (h g)
  line : ∀ g b, x (tip g (win g) b) = x (mid g) + sign b * h g
  small : ∀ g, ∀ q : ℕ, q.Prime → (q=2 ∨ q ∣ n) →
    ∃ i, q = p i ∧ (h g).factorization (p i) = 0 ∧ 0 < a i (mid g)

/-- Before the private primes are introduced, the two products already
depend on the selected vertices through separate integer weights. -/
def Normalized (n : ℕ) (p : I → ℕ) (a : I → Vertex s → ℕ)
    (h : Edge s → ℕ) (win : Edge s → Bool) (label : Edge s → Guess r) : Prop :=
  ∃ (D E X Y : ℕ) (C O : Vertex s → ℕ), Supported ca D ∧ Supported oa E ∧
    Supported ca X ∧ Supported oa Y ∧ Even Y ∧
    (∀ v, Supported ca (C v)) ∧ (∀ v, Supported oa (O v)) ∧
    ∀ g, Predicted n p (fun i => (h g).factorization (p i)) a g (win g) (label g)
      D E (X*C (mid g)) (Y*O (tip g (win g) false)*O (tip g (win g) true))

omit [Fintype I] in
lemma Scheme.divides_mid (syst : Scheme n r p a x h win) (g : Edge s)
    {v : ℕ} (hv : 0 < v) (hd : h g ∣ v) (fixed : ∀ i, v.factorization (p i) = a i (mid g)) :
    ∀ q : ℕ, q.Prime → (q = 2 ∨ q ∣ n) → q ∣ v / h g := by
  intro q pq hit
  obtain ⟨i,rfl,off,present⟩ := syst.small g q pq hit
  have none : ¬ p i ∣ h g := by
    intro d
    have le : 1 ≤ (h g).factorization (p i) := (pq.pow_dvd_iff_le_factorization
      (syst.pos g).ne').mp (by simpa using d)
    omega
  have dv : p i ∣ v := by
    rw [←fixed i] at present
    simpa using (pq.pow_dvd_iff_le_factorization (k:=1) hv.ne').mpr present
  have d : p i ∣ h g * (v / h g) := by rw [Nat.mul_div_cancel' hd];exact dv
  exact (pq.dvd_mul.mp d).resolve_left none

omit [Fintype I] in
lemma Known.right_zero {y : ℕ} {J : Type} {q : J → ℕ}
    (h : Known p y) (pr : Primes (Sum.elim p q)) (j : J) :
    y.factorization (q j) = 0 := h.off fun i e =>
  (show (Sum.inr j : I ⊕ J) ≠ .inl i by simp) (pr.inj e)

omit [Fintype I] in
lemma joined_exp {y : ℕ} {J : Type} {q : J → ℕ}
    (h : Known p y) (pr : Primes (Sum.elim p q)) (i : I ⊕ J) :
    y.factorization (Sum.elim p q i) =
      Sum.elim (fun k => y.factorization (p k)) (fun _ => 0) i := by
  rcases i with i|j
  · rfl
  · exact h.right_zero pr j

omit [Fintype I] in
lemma Known.extend {y : ℕ} {J : Type} (h : Known p y) (q : J → ℕ) :
    Known (Sum.elim p q) y := h.lift (fun i => ⟨.inl i,rfl⟩)

end Twins

/-! ## 45. Selecting a correctly predicted triple -/

namespace Twins
open Finset

variable {s r n : ℕ} {I : Type} [Fintype I] {p : I → ℕ}
  {a : I → Vertex s → ℕ} {x : Vertex s → ℤ} {h : Edge s → ℕ}
  {win : Edge s → Bool} {label : Edge s → Guess r}

def GuessesAll (label : Edge s → Guess r) : Prop :=
  ∀ a : Vertex s → Fin (colours r), ∃ g, label g = reading a g

lemma GuessesAll.match_at (h : GuessesAll label) {f : Vertex s → ℕ}
    (prof : ∀ v, Profile r p (fun i => a i v) (f v)) :
    ∃ g, (rest p (f (mid g))).card = (label g).1.val ∧
      ∀ t, (rest p (f (tip g t false))).card + (rest p (f (tip g t true))).card =
        endpointGuess (label g) t := by
  obtain ⟨g,hg⟩ := h (fun v => ⟨_,(prof v).few⟩)
  refine ⟨g,?_,?_⟩
  · rw [hg];rfl
  · intro t;rw [hg];rfl

structure ResultAt (n A B : ℕ) (f : Vertex s → ℕ) (g : Edge s) (t : Bool) (d : ℕ) : Prop where
  divides : d ∣ f (mid g)
  dividesSmall : ∀ q : ℕ, q.Prime → (q=2 ∨ q ∣ n) → q ∣ f (mid g)/d
  center : (n*(f (mid g)/d)^2).divisors.card = n.divisors.card * A
  sides : (f (tip g t false)/d).divisors.card * (f (tip g t true)/d).divisors.card = B

lemma final_arithmetic {a b X C n D z V k : ℕ} (pd : 0 < D)
    (cnt : V*D = (a*k)*z) (first : a*z = n*(X*C)) (pad : X*C*k=b*D) :
    V = n*b := by
  apply Nat.eq_of_mul_eq_mul_right pd
  rw [cnt,mul_right_comm a k z,first,mul_assoc n, pad,mul_assoc]

open scoped Classical in
theorem match_at_position {q : Vertex s → ℕ} {g : Edge s} {f : Vertex s → ℕ}
    {m : Vertex s → ℕ} {j : Bool → Vertex s → ℕ} {D E A B X Y : ℕ}
    {C O : Vertex s → ℕ}
    (syst : Scheme n r p a x h win) (hn : 0 < n)
    (all : Primes (Sum.elim p q)) (big : ∀ v, n < q v)
    (prof : ∀ v, Profile r (Sum.elim p q) (fun i => Sum.elim a (isolated (padding m j)) i v) (f v))
    (dc : 0 < D) (de : 0 < E)
    (padded : ∀ v, X*C v*(2*m v+1)=A*D)
    (padded' : ∀ v w, Y*O v*O w*((j false v+1)*(j true w+1))=B*E)
    (pred : Predicted n p (fun i => (h g).factorization (p i)) a g (win g) (label g)
      D E (X*C (mid g)) (Y*O (tip g (win g) false)*O (tip g (win g) true)))
    (cm : (rest (Sum.elim p q) (f (mid g))).card = (label g).1.val)
    (co : (rest (Sum.elim p q) (f (tip g (win g) false))).card +
      (rest (Sum.elim p q) (f (tip g (win g) true))).card = endpointGuess (label g) (win g)) :
    ResultAt n A B f g (win g) (h g) := by
  obtain ⟨c,b,hc,ec,eb⟩ := pred
  have comb := hc.join (private_count hn big m j g (win g))
  obtain ⟨div,_,_,v,w⟩ := comb.realize all hn (syst.known.extend q)
    (syst.pos g) ((syst.support g).extend q) (joined_exp (syst.support g) all) prof
  rw [mul_one,cm] at v
  rw [mul_one,co] at w
  refine ⟨div,syst.divides_mid g (prof _).pos div
    (fun i => (prof (mid g)).fixed (.inl i)),?_,?_⟩
  · exact final_arithmetic dc v ec (padded _)
  · apply Nat.eq_of_mul_eq_mul_right de
    rw [w,mul_right_comm b,eb,padded']

theorem matched_translations
    (syst : Scheme n r p a x h win) (hn : 0 < n) (room : Room s r)
    (guess : GuessesAll label) (model : Normalized n p a h win label)
    {z : ℤ} (odd : Odd z) :
    ∃ A B : ℕ, (A:ℤ)-B = z ∧
      ∀ low : ℕ, ∃ (T : ℕ) (f : Vertex s → ℕ) (g : Edge s),
      low < T ∧ (∀ v, (f v:ℤ) = T+x v) ∧ ResultAt n A B f g (win g) (h g) := by
  classical
  obtain ⟨D,E,X,Y,C,O,d,e,u,v,ev,c,o,pred⟩ := model
  obtain ⟨A,B,m,j,eq,c₁,c₂⟩ := choose_padding c o d e u v ev odd
  obtain ⟨q,pr,big,_,chooseT⟩ := add_private syst.primes syst.cover syst.distinct
    room.vertices syst.feasible n (padding m j)
  refine ⟨A,B,eq,fun low => ?_⟩
  obtain ⟨T,f,ht,ready⟩ := chooseT low
  have prof := fun v => (ready v).2
  obtain ⟨g,cm,co⟩ := guess.match_at (a:=Sum.elim a (isolated (padding m j))) prof
  exact ⟨T,f,g,ht,fun v => (ready v).1,match_at_position (label:=label) syst hn pr big
    prof (d.positive (by decide)) (e.positive (by decide)) c₁ c₂ (pred g) cm (co _)⟩

end Twins

/-! ## 46. From the triple to consecutive factors -/

namespace Twins
open Finset

variable {n u : ℕ}

lemma consecutive_unit {q : ℕ} (pp : q.Prime) (pu : 1 ≤ u) (dv : q ∣ u) :
    ¬ q ∣ u-1 ∧ ¬ q ∣ u+1 := by
  constructor
  · intro h
    have z := Nat.dvd_sub dv h
    rw [show u-(u-1)=1 by omega] at z
    exact pp.not_dvd_one z
  · intro h
    have z := Nat.dvd_sub h dv
    rw [Nat.add_sub_cancel_left] at z
    exact pp.not_dvd_one z

lemma split_count (hu : 1 ≤ u)
    (small : ∀ q : ℕ, q.Prime → (q=2 ∨ q ∣ n) → q ∣ u) :
    (n*(u^2-1)).divisors.card =
      n.divisors.card * ((u-1).divisors.card * (u+1).divisors.card) := by
  have cop : (u-1).Coprime (u+1) := by
    apply Nat.coprime_of_dvd
    intro q pp d e
    have two := Nat.dvd_sub e d
    rw [show u+1-(u-1)=2 by omega] at two
    have eq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp two
    exact (consecutive_unit pp hu (small q pp (.inl eq))).1 d
  have cn : n.Coprime ((u-1)*(u+1)) := by
    apply Nat.coprime_of_dvd
    intro q pp d e
    have both := consecutive_unit pp hu (small q pp (.inr d))
    exact (pp.dvd_mul.mp e).elim both.1 both.2
  have id : u^2-1=(u-1)*(u+1) := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
    simp only [Nat.succ_sub_one]
    rw [show v.succ^2=v*(v.succ+1)+1 by simp only [Nat.succ_eq_add_one]; ring,Nat.add_sub_cancel]
  rw [id,cn.card_divisors_mul,cop.card_divisors_mul]

lemma translate_div {d x y z : ℕ} (pd : 0 < d) (div : d ∣ x)
    (left : y+d=x) (right : z=x+d) :
    y/d=x/d-1 ∧ z/d=x/d+1 := by
  have eq := Nat.mul_div_cancel' div
  have ge : 1 ≤ x/d := (Nat.le_div_iff_mul_le pd).mpr (by omega)
  have yl : d*(x/d-1)=y := by rw [Nat.mul_sub,eq,mul_one];omega
  have zr : d*(x/d+1)=z := by rw [mul_add,eq,mul_one];omega
  exact ⟨by rw [←yl,Nat.mul_div_cancel_left _ pd],
         by rw [←zr,Nat.mul_div_cancel_left _ pd]⟩

variable {s r : ℕ} {I : Type} [Fintype I] {p : I → ℕ}
  {a : I → Vertex s → ℕ} {x : Vertex s → ℤ} {h : Edge s → ℕ}
  {win : Edge s → Bool} {label : Edge s → Guess r}

def FixedDifference (n : ℕ) (z : ℤ) : Prop :=
  ∃ A B : ℕ, (A:ℤ)-B=z ∧ ∀ bound : ℕ, ∃ u : ℕ, bound+1 < u ∧
    (n*u^2).divisors.card = n.divisors.card*A ∧
    (n*(u^2-1)).divisors.card = n.divisors.card*B

theorem finish_scheme
    (syst : Scheme n r p a x h win) (hn : 0 < n) (room : Room s r)
    (guess : GuessesAll label) (model : Normalized n p a h win label)
    {z : ℤ} (odd : Odd z) : FixedDifference n z := by
  obtain ⟨A,B,eq,cof⟩ := matched_translations syst hn room guess model odd
  refine ⟨A,B,eq,fun bound => ?_⟩
  obtain ⟨T,f,g,large,coord,hit⟩ := cof (height x + (bound+1)*univ.sup h)
  let d := h g
  let m := f (mid g)
  have pd := syst.pos g
  have far : bound+1 < m/d := by
    by_contra! le
    have bd := Nat.mul_le_mul (le_sup (f:=h) (mem_univ g)) le
    change d*(f (mid g)/d) ≤ _ at bd
    rw [Nat.mul_div_cancel' hit.divides, mul_comm (univ.sup h)] at bd
    have size := ht_le x (mid g)
    have actual := coord (mid g)
    omega
  have left : f (tip g (win g) false)+h g = f (mid g) := by
    have eq := coord (tip g (win g) false)
    rw [syst.line] at eq
    simp only [sign,Bool.false_eq_true,if_false,neg_one_mul] at eq
    have actual := coord (mid g)
    omega
  have right : f (tip g (win g) true)=f (mid g)+h g := by
    have eq := coord (tip g (win g) true)
    rw [syst.line] at eq
    simp only [sign,if_true,one_mul] at eq
    have actual := coord (mid g)
    omega
  obtain ⟨le,ri⟩ := translate_div pd hit.divides left right
  have sides := hit.sides
  rw [le,ri] at sides
  refine ⟨m/d,far,hit.center,?_⟩
  rw [split_count (by omega : 1 ≤ m/d) hit.dividesSmall]
  exact congrArg (fun b => n.divisors.card*b) sides

lemma solution_from_fixed (h : ∀ n : ℕ, 1 ≤ n → FixedDifference n 1) :
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
      n.divisors.card+k.divisors.card=(n+k).divisors.card := by
  intro n hn
  obtain ⟨A,B,eq,all⟩ := h n hn
  obtain ⟨u,hu,center,ends⟩ := all 0
  have big : 2 ≤ u^2 := by nlinarith
  have id : n+n*(u^2-1)=n*u^2 := by
    rw [Nat.mul_sub,mul_one, Nat.add_sub_of_le (Nat.le_mul_of_pos_right n (by omega : 0 < u^2))]
  refine ⟨n*(u^2-1),Nat.mul_pos hn (by omega),?_⟩
  rw [id,center,ends,show A=B+1 by omega]
  ring

end Twins

/-! ## 47. Combining the families of primes -/

namespace Twins
open Finset

variable {s r n l P L : ℕ} {I : Type} [Fintype I]
    {q : Slot s L → ℕ} {p : I → ℕ} {d : I → Edge s → ℕ}
    {a : I → Vertex s → ℕ} {x : Vertex s → ℤ} {h : Edge s → ℕ}

def groupStep (P l L : ℕ) (d : I → Edge s → ℕ) (i : Group P l s L I) (g : Edge s) :=
  groupD P l L d g false i
def stepLength (l : ℕ) (h : Edge s → ℕ) (win : Edge s → Bool) (g : Edge s) :=
  len l (win g) * h g
def slotInput (l : ℕ) (mode : Slot s L → Mode) (j : Slot s L) :=
  slotsA l j (mode j)

structure Combined (n P l : ℕ) (q : Slot s L → ℕ) (p : I → ℕ)
    (d : I → Edge s → ℕ) (a : I → Vertex s → ℕ) (x : Vertex s → ℤ) (h : Edge s → ℕ) : Prop where
  pl : l.Prime
  hn : 0 < n
  high : 7 ≤ l
  lt : n < l
  lp : l ≤ P
  pq : ∀ j, P < q j
  pp : ∀ i, P < p i
  primes : Primes (groupP P l q p)
  distinct : Function.Injective x
  pos : ∀ g, 0 < h g
  line : ∀ e t b, x (tip e t b) = x (mid e) + side l t b * h e
  known : ∀ g, Known (groupP P l q p) (h g)
  val : ∀ g i, (h g).factorization (groupP P l q p i) = groupStep P l L d i g
  choose : ∀ mode, Feasible (groupP P l q p) (groupA P l n (slotInput l mode) a) x

omit [Fintype I] in
lemma covers_group (P l : ℕ) (q : Slot s L → ℕ) (p : I → ℕ) :
    Covers (groupP P l q p) P := by
  intro u pu hu
  obtain ⟨i,eq⟩ := cover_base P l u pu hu
  exact ⟨.inl (.inl i),eq⟩

namespace Combined
variable (z : Combined n P l q p d a x h)
include z

omit [Fintype I] in
lemma len_pos (t) : 0 < len l t := by
  cases t
  · exact Nat.zero_lt_one
  · exact z.pl.pos

omit [Fintype I] in
lemma far_off {k : ℕ} (t) (hk : P < k) : (len l t).factorization k = 0 := by
  have le : len l t ≤ l := by
    cases t
    · exact z.pl.pos
    · exact le_rfl
  exact large_off (z.len_pos t) ((le.trans z.lp).trans_lt hk)

omit [Fintype I] in
lemma full_val (win : Edge s → Bool) (g : Edge s) (i : Group P l s L I) :
    (stepLength l h win g).factorization (groupP P l q p i) = groupD P l L d g (win g) i := by
  rw [stepLength,Nat.factorization_mul (z.len_pos _).ne' (z.pos g).ne', Finsupp.add_apply,
    z.val]
  rcases i with (i|j)|u
  · change (len l (win g)).factorization (rootPrime i) + baseD false i = baseD (win g) i
    rw [base_length _ z.pl]
    rcases i with w|v <;> exact Nat.add_zero _
  · exact (congrArg (fun k => k + slotsD j g) (z.far_off (win g) (z.pq j))).trans (zero_add _)
  · exact (congrArg (fun k => k + d u g) (z.far_off (win g) (z.pp u))).trans (zero_add _)

omit [Fintype I] in
lemma full_support (win : Edge s → Bool) (g : Edge s) :
    Known (groupP P l q p) (stepLength l h win g) := by
  have hp := z.len_pos (win g)
  intro u hu
  have m := Nat.prime_of_mem_primeFactors hu
  have dvd := Nat.dvd_of_mem_primeFactors hu
  rcases m.dvd_mul.mp (show u ∣ len l (win g)*h g from dvd) with left|right
  · obtain ⟨i,e⟩ := base_len_support P z.pl (win g) u
      (Nat.mem_primeFactors.mpr ⟨m,left,hp.ne'⟩)
    exact ⟨.inl (.inl i),e⟩
  exact z.known g u (Nat.mem_primeFactors.mpr ⟨m,right,(z.pos _).ne'⟩)

omit [Fintype I] in
lemma scheme (cap : 2^r ≤ P) (win : Edge s → Bool) (mode : Slot s L → Mode) :
    Scheme n r (groupP P l q p) (groupA P l n (slotInput l mode) a)
      x (stepLength l h win) win := by
  have known : Known (groupP P l q p) n :=
    (small_known z.hn z.lt z.lp).lift (fun i => ⟨.inl (.inl (.inl i)),rfl⟩)
  refine ⟨z.primes,(covers_group P l q p).mono cap,known,z.distinct,z.choose mode,
    fun g => Nat.mul_pos (z.len_pos _) (z.pos g),z.full_support win,?_,?_⟩
  · intro g b
    rw [z.line,side,stepLength,Int.natCast_mul,mul_assoc]
  intro g u pu small
  have lt : u < l := by
    rcases small with rfl|dv
    · exact lt_of_lt_of_le (by decide : 2 < 7) z.high
    · exact (Nat.le_of_dvd z.hn dv).trans_lt z.lt
  have mem : u ∈ smallSet P l := mem_erase.mpr ⟨lt.ne,mem_band.mpr
    ⟨pu,pu.pos,lt.le.trans z.lp⟩⟩
  let i : Base P l := .inl ⟨u,mem⟩
  refine ⟨.inl (.inl i),rfl,?_,base_mid_positive g i⟩
  rw [z.full_val]
  rfl

end Combined
end Twins

/-! ## 48. Solving the simultaneous prescription -/

namespace Twins
open Finset

variable {s r n l P L : ℕ} {I : Type} [Fintype I]
    {q : Slot s L → ℕ} {p : I → ℕ} {d : I → Edge s → ℕ}
    {a : I → Vertex s → ℕ} {x : Vertex s → ℤ} {h : Edge s → ℕ}

/-- With the local choices in place, the mode assignments and the
private primes can be chosen in that order. -/
theorem Combined.solve (data : Combined n P l q p d a x h)
    (cap : 2^r ≤ P) (room : Room s r)
    (cost : 8*(Fintype.card I+colours r+1) ≤ L)
    {k : I → Edge s → Bool → ℕ} (good : ∀ i, Compatible (d i) (a i) (k i))
    {label : Edge s → Guess r} (guess : GuessesAll label)
    (bits : ∀ g t, ∑ i, k i g t = (parity (label g) t).toNat)
    {z : ℤ} (odd : Odd z) : FixedDifference n z := by
  have lp := data.lt.trans_le data.lp
  have high : 2 ≤ l := le_trans (by decide : 2 ≤ 7) data.high
  obtain ⟨win,mode,model⟩ := normalize_counts cost data.hn
    (fun i => lp.trans (data.pp i)) (fun j => lp.trans (data.pq j))
    high data.lt data.lp good label bits
  refine finish_scheme (data.scheme cap win mode) data.hn room guess ?_ odd
  let M := Fintype.card I
  let N := Fintype.card (Small P l)
  obtain ⟨dc,do',sc,so⟩ := fixed_support L M N
  have ev : Even (endScale L) := even_iff_two_dvd.mpr (dvd_pow_self _ (by omega : 2*L ≠ 0))
  have su := raw_support (l:=l) mode a
  refine ⟨coreCost L M,endCost L M,coreScale N L M,endScale L,
    coreRaw (slotInput l mode) a,endRaw (slotInput l mode) a,
    dc,do',sc,so,ev,fun v => (su v).1,fun v => (su v).2,?_⟩
  intro g
  have eq := funext (data.full_val win g)
  rw [eq]
  exact model g

end Twins

/-! ## 49. Reindexing the families -/

namespace Twins
open Finset

lemma primes_assoc {A B C : Type} {f : A → ℕ} {g : B → ℕ} {h : C → ℕ}
    (pr : Primes (Sum.elim (Sum.elim f g) h)) :
    Primes (Sum.elim f (Sum.elim g h)) := by
  let e := (Equiv.sumAssoc A B C).symm
  have eq : Sum.elim f (Sum.elim g h) = fun i => Sum.elim (Sum.elim f g) h (e i) := by
    funext i
    rcases i with a|b|c <;> rfl
  rw [eq]
  exact pr.part e.injective

variable {s r n l P L : ℕ} {I : Type} [Fintype I]
    {q : Slot s L → ℕ} {p : I → ℕ} {d : I → Edge s → ℕ}
    {a : I → Vertex s → ℕ} {x : Vertex s → ℤ} {h : Edge s → ℕ}

/-- Reindex the extra primes of h as low-level primes. The new denominator
has completely known support, hence there is no condition on future values
except the CRT levels and the final squarefree counts. -/
lemma append_free (pl : l.Prime) (hn : 0 < n) (high : 7 ≤ l) (lt : n < l)
    (big : 2*l+1 ≤ P) (pq : ∀ j, P < q j) (pp : ∀ i, P < p i)
    (pr : Primes (groupP P l q p))
    (fr : Frame r l (groupP P l q p) (groupStep P l L d) x h)
    (choose : ∀ mode, Feasible (groupP P l q p) (groupA P l n (slotInput l mode) a) x) :
    let J := FreeIndex (groupP P l q p) h
    Combined n P l q (Sum.elim p (freePrime (p:=groupP P l q p) (h:=h)))
      (Sum.elim d (fun w : J => concentrated w.1 1))
      (Sum.elim a (fun w : J => freeLevel w.1)) x h := by
  intro J
  have cover := covers_group P l q p
  have available := fr.free_placement (by omega) (cover.mono big)
  refine ⟨pl,hn,high,lt,by omega,pq,?_,primes_assoc (fr.extend pr),fr.distinct,
    fun g => (fr.levels g).pos,fr.line,?_,?_,?_⟩
  · rintro (i|w)
    · exact pp i
    · exact cover.free w
  · intro g u hu
    rcases fr.prime_support g hu with ⟨i,e⟩|⟨w,e⟩
    · rcases i with i|i
      · exact ⟨.inl i,e⟩
      · exact ⟨.inr (.inl i),e⟩
    · exact ⟨.inr (.inr w),e⟩
  · intro g i
    rcases i with i|i|w
    · exact (fr.levels g).fixed (.inl i)
    · exact (fr.levels g).fixed (.inr i)
    · exact fr.free_val g w
  intro mode i
  rcases i with i|i|w
  · exact choose mode (.inl i)
  · exact choose mode (.inr i)
  · exact available w

theorem solve_frame (pl : l.Prime) (hn : 0 < n) (high : 7 ≤ l) (lt : n < l)
    (big : 2*l+1 ≤ P) (pq : ∀ j, P < q j) (pp : ∀ i, P < p i)
    (pr : Primes (groupP P l q p))
    (fr : Frame r l (groupP P l q p) (groupStep P l L d) x h)
    (choose : ∀ mode, Feasible (groupP P l q p) (groupA P l n (slotInput l mode) a) x)
    (cap : 2^r ≤ P) (room : Room s r)
    (cost : 8*(Fintype.card I+Fintype.card (Edge s)*colours r+colours r+1) ≤ L)
    {k : I → Edge s → Bool → ℕ} (good : ∀ i, Compatible (d i) (a i) (k i))
    {label : Edge s → Guess r} (guess : GuessesAll label)
    (bits : ∀ g t, ∑ i, k i g t = (parity (label g) t).toNat)
    {z : ℤ} (odd : Odd z) : FixedDifference n z := by
  have data := append_free pl hn high lt big pq pp pr fr choose
  refine data.solve cap room ?_ (k:=Sum.elim k (fun _ _ _ => 0)) ?_ guess ?_ odd
  · rw [Fintype.card_sum]
    exact le_trans (by gcongr;exact fr.free_count) cost
  · rintro (i|w)
    · exact good i
    · exact compatible_free w.1
  · intro g t
    rw [Fintype.sum_sum_type]
    simpa using bits g t

end Twins

/-! ## 50. Choosing the steps and their signs -/

namespace Twins
open Finset

variable {s r n l P L : ℕ} {I : Type} [Fintype I]

lemma prime_bank (pl : l.Prime) (lp : l ≤ P) :
    ∃ (q : Slot s L → ℕ) (p : I → ℕ), (∀ j, P < q j) ∧ (∀ i, P < p i) ∧
      Primes (groupP P l q p) := by
  obtain ⟨q,hq,large⟩ := fresh (I:=Slot s L) P
  obtain ⟨p,hp,higher⟩ := fresh (I:=I) (P+univ.sup q)
  have above (i) : P < p i := by have := higher i;omega
  have mixed := (root_prime (P:=P) pl).join hq (fun i j =>
    ((base_small lp i).trans_lt (large j)).ne)
  refine ⟨q,p,large,above,mixed.join hp ?_⟩
  rintro (i|j) k
  · exact ((base_small lp i).trans_lt (above k)).ne
  · have b := le_sup (f:=q) (mem_univ j)
    have a := higher k
    change q j ≠ p k
    omega

def choices (P l n L : ℕ) (a : I → Vertex s → ℕ) (i : Group P l s L I) (c : Mode) :=
  groupA P l n (fun j => slotsA l j c) a i

lemma select_steps {q : Slot s L → ℕ} {p : I → ℕ}
    {d : I → Edge s → ℕ} {a : I → Vertex s → ℕ}
    (room : Room s r) (cap : 2^r ≤ P) (pl : l.Prime) (high : 7 ≤ l)
    (pr : Primes (groupP P l q p))
    (active : ∀ j, AtPrime l (q j) (slotsD j) (slotsA l j))
    (low : ∀ i, AtPrime l (p i) (d i) (fun _ => a i)) :
    ∃ x h, Frame r l (groupP P l q p) (groupStep P l L d) x h ∧
      ∀ mode, Feasible (groupP P l q p) (groupA P l n (slotInput l mode) a) x := by
  have data : ∀ i, AtPrime l (groupP P l q p i) (groupStep P l L d i)
      (choices P l n L a i) := by
    rintro ((i|j)|b)
    · rcases i with i|u
      · exact base_place pl high n (P:=P) (.inl i)
      · exact base_place pl high n (P:=P) (.inr u)
    · exact active j
    · exact low b
  obtain ⟨x,h,fr,ready⟩ := stage pr high room ((covers_group P l q p).mono cap) data
  refine ⟨x,h,fr,fun mode => ?_⟩
  let c : Group P l s L I → Mode := Sum.elim (Sum.elim (fun _ => (false,false)) mode)
    (fun _ => (false,false))
  rintro ((i|j)|b)
  · exact ready c (.inl (.inl i))
  · exact ready c (.inl (.inr j))
  · exact ready c (.inr b)

abbrev SignIndex (s : ℕ) := Edge s × Bool
def wants (label : Edge s → Guess r) (i : SignIndex s) := parity (label i.1) i.2
def signD (label : Edge s → Guess r) (i : SignIndex s) :=
  switchD i.1 i.2 (wants label i)
def signA (l : ℕ) (label : Edge s → Guess r) (i : SignIndex s) :=
  switchA l i.1 i.2 (wants label i)
def signBit (label : Edge s → Guess r) (i : SignIndex s) :=
  switchBit i.1 i.2 (wants label i)

lemma sign_sum (label : Edge s → Guess r) (g : Edge s) (t : Bool) :
    ∑ i, signBit label i g t = (parity (label g) t).toNat := by
  exact Fintype.sum_ite_eq' (g,t) (fun i => (wants label i).toNat)

end Twins

/-! ## 51. Odd differences and the OEIS conjecture -/

namespace Twins
open Finset

/-- Two fixed divisor counts with difference z times the number of
divisors of n. The arguments are n times two consecutive numbers,
with the greater of those two a square. The square root can be arbitrarily large. -/
theorem odd_shift (n : ℕ) (hn : 0 < n) (z : ℤ) (hz : Odd z) : FixedDifference n z := by
  classical
  obtain ⟨s,r,room⟩ := enough_room
  obtain ⟨label,guess⟩ := room.labels_exist
  obtain ⟨l,hl,pl⟩ := Nat.exists_infinite_primes (n+7)
  have lt : n < l := by omega
  have high : 7 ≤ l := by omega
  obtain ⟨U,sep⟩ := separation high s
  let exposure := fun i : SignIndex s => separationBound l (expose i.1 i.2 (wants label i))
  let P := 2^r + (2*l+1) + separationBound l U + univ.sup exposure
  let L := 8*(Fintype.card (SignIndex s) + Fintype.card (Edge s)*colours r + colours r + 1)
  have power : 0 < (2:ℕ)^r := by positivity
  have cap : 2^r ≤ P := by unfold P;omega
  have big : 2*l+1 ≤ P := by unfold P;omega
  have bound : separationBound l U ≤ P := by unfold P;omega
  have small (i) : exposure i ≤ P :=
    (le_sup (f:=exposure) (mem_univ i)).trans (Nat.le_add_left _ _)
  obtain ⟨q,p,pq,pp,pr⟩ := prime_bank (I:=SignIndex s) (s:=s) (L:=L)
    pl (by omega : l ≤ P)
  have act (j : Slot s L) : AtPrime l (q j) (slotsD j) (slotsA l j) :=
    active_prime sep (by omega) (pr.prime (.inl (.inr j)))
      (bound.trans_lt (pq j)) (big.trans_lt (pq j)) _ _
  have low (i : SignIndex s) :
      AtPrime l (p i) (signD label i) (fun _ => signA l label i) :=
    switch_prime sep (by omega) (pr.prime (.inr i)) (bound.trans_lt (pp i))
      (big.trans_lt (pp i)) _ _ _ ((small i).trans_lt (pp i))
  obtain ⟨x,h,fr,choose⟩ := select_steps (n:=n) room cap pl high pr act low
  have good (i : SignIndex s) : Compatible (signD label i) (signA l label i)
      (signBit label i) := compatible_switch (by omega) _ _ _
  exact solve_frame pl hn high lt big pq pp pr fr choose cap room le_rfl
    good (label:=label) guess (sign_sum label) hz

/-- OEIS A085044. -/
theorem all_shifts :
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
      n.divisors.card + k.divisors.card = (n+k).divisors.card :=
  solution_from_fixed fun n hn => odd_shift n hn 1 odd_one

end Twins

theorem OMA.solution : type_of% @OMA.S_oeis_a085044.main :=
  Twins.all_shifts
