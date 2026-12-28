import OMAStatements.S_oeis_a086550

-- Credit: @Cameron-Lyons

/-!
# Consecutive divisor counts

For each nonzero integer z there are fixed counts x,y differing by z
such that τ(k)=x and τ(k−1)=y for arbitrarily large k. See
LatticeCounts.signed_counts. Zero in A086550 is witnessed by k=3.

The even case uses the identity
  H(H−(R²+RS+S²))² − (RST)² = (H−R²)(H−S²)(H−T²)
with T=R+S. One sieve produces the rows and another controls all the
quadratic factors. On the finite set of rows and planes we predict
the necessary exponent corrections. Six applications of Cauchy–Schwarz
control the signs on a product of cubes. A pair of choices at 7 and an
auxiliary prime accommodate every positive power of two. See
LatticeCounts.all_families. The odd case uses overlapping triples from
Twins.odd_shift at shift 1. Both constructions use elementary sieves.

* OEIS A086550, https://oeis.org/A086550 . Conjecture of Amarnath Murthy.
  Lean statement by @JeremyDevs.
* Inspiration for common factors and finite predictions, Q.-Y. Zheng,
  https://hexagonmath.org/pdf/2612.04318v1 and
  https://hexagonmath.org/pdf/2612.03710v1 .
* The odd case and some common lemmas are from this contributor's
  proof of A085044, https://lefttosolve.com/r/154312 . Some sieve tools
  originated in the proof for A093493 part (2), https://lefttosolve.com/r/153965 .
* Earlier conditional approach, https://lefttosolve.com/r/153955 .
  This proof is independent of both reductions.
-/

/-! ## 1. Finite progressions and divisor bounds -/

namespace Twins
section
open Finset

theorem crt {I: Type} (s: Finset I) (modu a: I → ℕ)
   (pos: ∀ i ∈ s, 0 < modu i)
   (cop: ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (modu i).Coprime (modu j)) :
   ∃ r < ∏ i ∈ s, modu i, ∀ i ∈ s, r ≡ a i [MOD modu i] := by
 have pp: Set.Pairwise (↑s: Set I) (fun i j => (modu i).Coprime (modu j)) :=
   fun i hi j hj => cop i hi j hj
 have p0: ∀ i ∈ s, modu i ≠ 0 := fun i hi => (pos i hi).ne'
 exact ⟨(Nat.chineseRemainderOfFinset a modu s p0 pp).val,
   Nat.chineseRemainderOfFinset_lt_prod a modu p0 pp,
   (Nat.chineseRemainderOfFinset a modu s p0 pp).property⟩

theorem crt2 {d e: ℕ} (pd: 0 < d) (pe: 0 < e) (cop: d.Coprime e) (a b: ℕ) :
   ∃ r < d*e, r ≡ a [MOD d] ∧ r ≡ b [MOD e] :=
 ⟨(Nat.chineseRemainder cop a b).val,
   Nat.chineseRemainder_lt_mul cop a b pd.ne' pe.ne',
   (Nat.chineseRemainder cop a b).property⟩

lemma prod_dvd_of_all {I: Type} {s: Finset I} {f: I → ℕ} {b: ℕ}
   (cop: ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Coprime (f j))
   (all: ∀ i ∈ s, f i ∣ b): (∏ i ∈ s, f i) ∣ b := by
 classical
 induction s using Finset.induction with
 | empty => simp
 | @insert i s hi ih =>
   have rel: (f i).Coprime (∏ j ∈ s, f j) := Nat.Coprime.prod_right fun j hj =>
     cop i (mem_insert_self ..) j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
   rw [prod_insert hi]
   exact rel.mul_dvd_of_dvd_of_dvd (all i (mem_insert_self ..))
     (ih (fun j hj k hk => cop j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
         (fun j hj => all j (mem_insert_of_mem hj)))

end

section
open Finset

structure Sparse (W P B: ℕ) (f: ℕ → ℕ): Prop where
 pos: ∀ i < W, 0 < f i
 small: ∀ i < W, ∀ p: ℕ, p.Prime → p ≤ P → ¬ p ∣ f i
 bound: ∀ i < W, f i ≤ B * B
 spacing: ∀ i < W, ∀ j < W, ∀ d, d ∣ f i → d ∣ f j → i ≡ j [MOD d]

variable {W P B: ℕ} {f: ℕ → ℕ}

theorem Sparse.hit (h: Sparse W P B f) {d: ℕ} :
   #{i ∈ range W | d ∣ f i} ≤ W/d+1 := by
 have: #{i ∈ range W | d ∣ f i} ≤ #(range (W/d+1)) := by
   refine card_le_card_of_injOn (fun i => i / d) ?_ ?_
   · intro i hi
     obtain ⟨hi, _⟩ := mem_filter.mp hi
     exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hi).le))
   · intro i hi j hj heq
     obtain ⟨hi,di⟩ := mem_filter.mp hi
     obtain ⟨hj,dj⟩ := mem_filter.mp hj
     have mod: i%d=j%d := h.spacing i (mem_range.mp hi) j (mem_range.mp hj) d di dj
     change i / d = j / d at heq
     have e := Nat.div_add_mod i d
     rw [heq,mod,Nat.div_add_mod] at e
     exact e.symm
 rwa [card_range] at this

lemma div_square_step (W d: ℕ) (hd: 0 < d) :
   W/((d+1)*(d+1)) + W/(d+1) ≤ W/d := by
 apply (Nat.le_div_iff_mul_le hd).2
 let a := W/((d+1)*(d+1))
 let b := W/(d+1)
 have ha: a*((d+1)*(d+1)) ≤ W := Nat.div_mul_le_self _ _
 have hb: b*(d+1) ≤ W := Nat.div_mul_le_self _ _
 have hab: a*d ≤ b := by
   apply (Nat.le_div_iff_mul_le (Nat.succ_pos d)).2
   calc
     a*d*(d+1) ≤ a*((d+1)*(d+1)) := by rw [mul_assoc];gcongr;omega
     _ ≤ W := ha
 change (a+b)*d ≤ W
 nlinarith

lemma sum_square_tail (W P k: ℕ) (hp: 0 < P) :
   ∑ d ∈ Ico (P+1) (k+1), W/(d*d) ≤ W/P := by
 by_cases e: k < P
 · simp [Ico_eq_empty_of_le (by omega: k+1 ≤ P+1)]
 have hk: P ≤ k := by omega
 clear e
 have t: (∑ d ∈ Ico (P+1) (k+1), W/(d*d)) + W/k ≤ W/P := by
   induction k, hk using Nat.le_induction with
   | base => simp
   | succ k hk ih =>
     rw [sum_Ico_succ_top (by omega: P+1 ≤ k+1),add_assoc]
     exact (Nat.add_le_add_left (div_square_step W k (by omega)) _).trans ih
 exact (Nat.le_add_right _ _).trans t

end

section
open Finset

theorem small_divisor_bound {n B: ℕ} (hn: 0 < n) (hB: n ≤ B*B) :
   n.divisors.card ≤ 2 * #{d ∈ Ico 1 (B+1) | d ∣ n} := by
 let s := (Ico 1 (B+1)).filter fun d => d ∣ n
 have sub: n.divisors ⊆ s ∪ s.image (fun d => n / d) := by
   intro d hd
   have dvd := (Nat.mem_divisors.mp hd).1
   have pos := Nat.pos_of_dvd_of_pos dvd hn
   by_cases h: d ≤ B
   · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨pos,by omega⟩,dvd⟩)
   refine mem_union_right _ (mem_image.mpr ⟨n/d, ?_, Nat.div_div_self dvd hn.ne'⟩)
   have eq := Nat.mul_div_cancel' dvd
   have dm: n/d ∣ n := ⟨d,by rw [mul_comm,eq]⟩
   have dp := Nat.pos_of_dvd_of_pos dm hn
   have db: n/d < B+1 := Nat.div_lt_of_lt_mul (by nlinarith)
   exact mem_filter.mpr ⟨mem_Ico.mpr ⟨dp,db⟩,dm⟩
 calc
   _ ≤ _ := card_le_card sub
   _ ≤ s.card + (s.image (fun d => n / d)).card := card_union_le _ _
   _ ≤ s.card + s.card := Nat.add_le_add_left card_image_le _
   _ = _ := (two_mul _).symm

end

section
open Finset

lemma square_reciprocal {x: ℕ} (hx: 2 ≤ x) (s: Finset ℕ)
   (hs: ∀ p ∈ s, p.Prime ∧ x < p ∧ p ≤ x*x) :
   ∑ p ∈ s, 1 / (p:ℝ) ≤ 4 := by
 let n := x*x
 have pn: 0 < n := Nat.mul_pos (by omega) (by omega)
 have fact: (∏ p ∈ s, p^(n/p)) ∣ n.factorial := by
   apply prod_dvd_of_all
   · intro p hp q hq ne
     exact (((Nat.coprime_primes (hs p hp).1 (hs q hq).1).2 ne).pow_left _).pow_right _
   · intro p hp
     apply (Nat.Prime.pow_dvd_factorial_iff (hs p hp).1
       (show Nat.log p n < Nat.log p n + 2 by omega)).2
     simpa using (single_le_sum (f:=fun i => n/p^i) (fun i _ => Nat.zero_le _)
       (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp))
 have hsum: (∑ p ∈ s, n/p) ≤ 2*n := by
   apply (Nat.pow_le_pow_iff_right (by omega: 1 < x)).mp
   calc
     _ = ∏ p ∈ s, x^(n/p) := Finset.prod_pow_eq_pow_sum .. |>.symm
     _ ≤ ∏ p ∈ s, p^(n/p) :=
       prod_le_prod' (fun p hp => Nat.pow_le_pow_left (hs p hp).2.1.le _)
     _ ≤ n.factorial := Nat.le_of_dvd (Nat.factorial_pos _) fact
     _ ≤ n^n := Nat.factorial_le_pow _
     _ = _ := by rw [pow_mul x 2 n, sq]
 have one (p) (hp: p ∈ s): n * (1 / (p:ℝ)) ≤ 2 * ((n/p: ℕ):ℝ) := by
   have pos := (hs p hp).1.pos
   have a: 1 ≤ n / p := (Nat.le_div_iff_mul_le pos).2 (by simpa using (hs p hp).2.2)
   have b := (Nat.div_lt_iff_lt_mul pos).1 (Nat.lt_succ_self (n/p))
   have c: n ≤ 2*(n/p)*p := b.le.trans (Nat.mul_le_mul_right _ (by omega))
   rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
   exact_mod_cast c
 apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
 rw [mul_sum]
 refine (sum_le_sum one).trans ?_
 rw [← mul_sum, ← Nat.cast_sum]
 have hh: (↑(∑ p ∈ s, n/p):ℝ) ≤ 2*n := by exact_mod_cast hsum
 linarith

def peak (x j: ℕ): ℕ := x^(2^j)

lemma peak_step (x j: ℕ): peak x (j+1) = peak x j * peak x j := by
 rw [peak,peak,pow_succ 2,pow_mul,sq]

lemma peak_ge {x: ℕ} (hx: 0 < x) (j: ℕ): x ≤ peak x j := by
 exact (pow_one x).ge.trans (Nat.pow_le_pow_right hx (by positivity: 0 < 2^j))

lemma peak_join (x i j: ℕ): peak (peak x i) j = peak x (i+j) := by
 rw [peak,peak,peak,pow_add,pow_mul]

lemma across_squares {x: ℕ} (hx: 2 ≤ x) (j: ℕ) (s: Finset ℕ)
   (hs: ∀ p ∈ s, p.Prime ∧ x < p ∧ p ≤ peak x j) :
   ∑ p ∈ s, 1 / (p:ℝ) ≤ 4 * (j:ℝ) := by
 induction j generalizing s with
 | zero =>
   have hz: s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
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

end

section
open Finset

def sectionAt (W d a: ℕ) := {i ∈ range W | i ≡ a [MOD d]}

def Tracks (W P: ℕ) (f: ℕ → ℝ) (m err: ℝ): Prop :=
 ∀ d a: ℕ, 0 < d → d.Coprime P →
   |(∑ i ∈ sectionAt W d a, f i) - (W:ℝ) * m / d| ≤ err

lemma bare_track (W: ℕ): Tracks W 1 (fun _ => 1) 1 1 := by
 intro d a pd _
 let s := sectionAt W d a
 have lower: W/d ≤ s.card := by
   rw [← card_range (W/d)]
   apply card_le_card_of_injOn (fun j => d*j + a%d)
   · intro j hj
     have le: d*j+d ≤ W := by
       rw [← Nat.mul_succ]
       exact (Nat.mul_le_mul_left d (mem_range.mp hj)).trans (Nat.mul_div_le _ _)
     refine mem_filter.mpr ⟨mem_range.mpr (by dsimp; have := Nat.mod_lt a pd;omega),?_⟩
     show (d*j+a%d)%d = a%d
     simp [Nat.add_mod]
   · intro j _ k _ eq
     exact Nat.eq_of_mul_eq_mul_left pd (Nat.add_right_cancel eq)
 have upper: s.card ≤ W/d+1 := by
   rw [← card_range (W/d+1)]
   apply card_le_card_of_injOn (fun j => j/d)
   · intro j hj
     exact mem_range.mpr (Nat.lt_succ_of_le
       (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hj).1).le))
   · intro j hj k hk eq
     have same: j%d = k%d := (mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm
     change j/d=k/d at eq
     have a₁ := Nat.div_add_mod j d
     rw [eq,same,Nat.div_add_mod] at a₁
     exact a₁.symm
 have a₁: (s.card:ℝ)*d ≤ W+d := by
   exact_mod_cast ((Nat.mul_le_mul_right d upper).trans
     (by rw [add_mul,one_mul];exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _))
 have a₂: (W:ℝ) ≤ (s.card+1:ℝ)*d := by
   exact_mod_cast (((Nat.div_lt_iff_lt_mul pd).mp
     (Nat.lt_succ_of_le lower)).le)
 rw [sum_const,nsmul_eq_mul,mul_one,mul_one,abs_sub_le_iff]
 change (s.card:ℝ)-W/d ≤ 1 ∧ (W:ℝ)/d-s.card ≤ 1
 have dp: 0 < (d:ℝ) := by positivity
 constructor
 · rw [sub_le_comm, le_div_iff₀ dp]
   linarith
 · rw [sub_le_iff_le_add, div_le_iff₀ dp]
   linarith

def Packet (P: ℕ) (f: ℕ → ℝ) (m cost: ℝ): Prop :=
 ∀ ⦃W Q: ℕ⦄ ⦃g: ℕ → ℝ⦄ ⦃n e: ℝ⦄, P.Coprime Q → 0 ≤ e →
   Tracks W Q g n e → Tracks W (P*Q) (fun i => f i * g i) (m*n) (cost*e)

namespace Packet
variable {P Q: ℕ} {f g: ℕ → ℝ} {m n c d: ℝ}

lemma track (h: Packet P f m c) (W: ℕ): Tracks W P f m c := by
 simpa using h (Nat.coprime_one_right _) zero_le_one (bare_track W)

lemma one: Packet 1 (fun _ => 1) 1 1 := by
 intro W Q g n e cp pe hg
 simpa using hg

lemma zero (P: ℕ): Packet P (fun _ => 0) 0 0 := by
 intro W Q g n e cp pe hg d a pd cpd
 simp

lemma enlarge (h: Packet P f m c) (hp: P ∣ Q) (hc: c ≤ d) :
   Packet Q f m d := by
 intro W M u v e cp pe ht k a pk ck
 exact (h (cp.of_dvd_left hp) pe ht k a pk
   (ck.of_dvd_right (Nat.mul_dvd_mul_right hp M))).trans (mul_le_mul_of_nonneg_right hc pe)

lemma scale (h: Packet P f m c) (r: ℝ) :
   Packet P (fun i => r * f i) (r*m) (|r| * c) := by
 intro W Q g n e cp pe hg k a pk ck
 have step := mul_le_mul_of_nonneg_left (h cp pe hg k a pk ck) (abs_nonneg r)
 simp_rw [mul_assoc r, ← mul_sum]
 rw [show (W:ℝ) * (r * (m*n)) / k = r * (W * (m*n) / k) by ring, ← mul_sub, abs_mul,
   mul_assoc]
 exact step

lemma add (h: Packet P f m c) (j: Packet P g n d) :
   Packet P (fun i => f i + g i) (m+n) (c+d) := by
 intro W M u v e cp pe ht k a pk ck
 simp_rw [add_mul, sum_add_distrib, mul_add,add_div]
 rw [add_sub_add_comm]
 exact (abs_add_le _ _).trans (add_le_add (h cp pe ht k a pk ck) (j cp pe ht k a pk ck))

lemma sub (h: Packet P f m c) (j: Packet P g n d) :
   Packet P (fun i => f i - g i) (m-n) (c+d) := by
 intro W M u v e cp pe ht
 simpa only [neg_mul,one_mul,abs_neg,abs_one,sub_eq_add_neg] using h.add (j.scale (-1)) cp pe ht

lemma mul (h: Packet P f m c) (j: Packet Q g n d) (hp: P.Coprime Q) (bd: 0 ≤ d) :
   Packet (P*Q) (fun i => f i * g i) (m*n) (c*d) := by
 intro W M u v e cp pe ht
 have h₁ := j (cp.of_dvd_left (dvd_mul_left Q P)) pe ht
 have h₂ := h (hp.mul_right (cp.of_dvd_left (dvd_mul_right P Q))) (mul_nonneg bd pe) h₁
 simpa only [mul_assoc] using h₂

end Packet
end

/-! ## 2. Elementary sieve weights -/

section
open Finset

namespace Packet
variable {P: ℕ}

lemma sum {I: Type} {s: Finset I} {f: I → ℕ → ℝ} {m c: I → ℝ}
   (h: ∀ i ∈ s, Packet P (f i) (m i) (c i)) :
   Packet P (fun j => ∑ i ∈ s, f i j) (∑ i ∈ s, m i) (∑ i ∈ s, c i) := by
 classical
 induction s using Finset.induction with
 | empty =>
   simp only [sum_empty]
   exact zero P
 | @insert i s hi ih =>
   simp only [sum_insert hi]
   exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma prod {s: Finset ℕ} {f: ℕ → ℕ → ℝ} {m c: ℕ → ℝ}
   (pr: ∀ p ∈ s, p.Prime) (hc: ∀ p ∈ s, 0 ≤ c p)
   (h: ∀ p ∈ s, Packet p (f p) (m p) (c p)) :
   Packet (∏ p ∈ s, p) (fun j => ∏ p ∈ s, f p j) (∏ p ∈ s, m p) (∏ p ∈ s, c p) := by
 induction s using Finset.induction with
 | empty =>
   simp only [prod_empty]
   exact one
 | @insert p s hp ih =>
   have sp: ∀ q ∈ s, q.Prime := fun q hq => pr q (mem_insert_of_mem hq)
   have sc: ∀ q ∈ s, 0 ≤ c q := fun q hq => hc q (mem_insert_of_mem hq)
   have cp: p.Coprime (∏ q ∈ s, q) :=
     Nat.Coprime.prod_right fun q hq =>
       (Nat.coprime_primes (pr p (mem_insert_self ..)) (sp q hq)).2
         (by rintro rfl;contradiction)
   simp only [prod_insert hp]
   exact (h p (mem_insert_self ..)).mul (ih sp sc (fun q hq => h q (mem_insert_of_mem hq)))
     cp (prod_nonneg sc)

lemma residue {p: ℕ} (pp: 0 < p) (b: ℕ) :
   Packet p (fun i => if i ≡ b [MOD p] then 1 else 0) (1/(p:ℝ)) 1 := by
 intro W Q g n e cp pe ht d a pd cd
 have dp := cd.of_dvd_right (dvd_mul_right p Q)
 obtain ⟨r,_,hd,hp⟩ := crt2 pd pp dp a b
 have eq: (sectionAt W d a).filter (fun i => i ≡ b [MOD p]) = sectionAt W (d*p) r := by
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

def marked (p: ℕ) (s: Finset ℕ) (i: ℕ): ℝ := if i%p ∈ s then 1 else 0

lemma marked_packet {p: ℕ} (pp: 0 < p) (s: Finset ℕ)
   (h: ∀ i ∈ s, i < p) :
   Packet p (marked p s) ((s.card:ℝ)/p) (p:ℝ) := by
 have eq: marked p s = fun i => ∑ b ∈ s, if i ≡ b [MOD p] then (1:ℝ) else 0 := by
   funext i
   have same (b) (hb: b ∈ s): i ≡ b [MOD p] ↔ i%p=b := by
     change i%p=b%p ↔ _
     rw [Nat.mod_eq_of_lt (h b hb)]
   rw [sum_congr rfl (fun b hb => if_congr (same b hb) rfl rfl),sum_ite_eq]
   rfl
 have sz: s.card ≤ p := by
   simpa using card_le_card (show s ⊆ range p from fun i hi => mem_range.mpr (h i hi))
 rw [eq]
 have we: (s.card:ℝ)/p = ∑ _b ∈ s, 1/(p:ℝ) := by simp [div_eq_mul_inv]
 rw [we]
 exact (Packet.sum (s:=s) (c:=fun _ => (1:ℝ))
   (fun b _ => Packet.residue pp b)).enlarge (dvd_refl _) (by simp; exact sz)

end

section
open Finset

def expand (s: Finset ℕ) (k: ℕ) (u: ℕ → ℝ): ℝ :=
 ∑ t ∈ s.powerset, if t.card ≤ k then ∏ p ∈ t, u p else 0

lemma expand_zero (s: Finset ℕ) (u: ℕ → ℝ): expand s 0 u = 1 := by
 unfold expand
 simp only [Nat.le_zero,card_eq_zero]
 rw [sum_ite_eq']
 simp

lemma expand_step {s: Finset ℕ} {p: ℕ} (hp: p ∉ s) (k: ℕ) (u: ℕ → ℝ) :
   expand (insert p s) (k+1) u = expand s (k+1) u + u p * expand s k u := by
 unfold expand
 rw [sum_powerset_insert hp, mul_sum]
 congr 1
 refine sum_congr rfl ?_
 intro t ht
 have hn: p ∉ t := fun h => hp (mem_powerset.mp ht h)
 rw [card_insert_of_notMem hn,prod_insert hn, mul_ite,mul_zero]
 simp

lemma expand_le {s: Finset ℕ} {u: ℕ → ℝ} (k: ℕ)
   (hn: ∀ p ∈ s, 0 ≤ u p) :
   expand s k u ≤ ∏ p ∈ s, (1+u p) := by
 rw [prod_one_add]
 unfold expand
 refine sum_le_sum fun t ht => ?_
 split
 · exact le_rfl
 · exact prod_nonneg fun i hi => hn i (mem_powerset.mp ht hi)

lemma signed_remainder {s: Finset ℕ} {x: ℕ → ℝ} (hx: ∀ p ∈ s, x p ∈ Set.Icc 0 1)
   (k: ℕ) :
   let err := (-2:ℝ)^k * (expand s k (fun i => -x i) - ∏ p ∈ s, (1-x p))
   0 ≤ err ∧ err ≤ expand s k (fun i => 2*x i) := by
 induction s using Finset.induction generalizing k with
 | empty => simp [expand]
 | @insert p s hp ih =>
   have rest: ∀ q ∈ s, x q ∈ Set.Icc 0 1 := fun q hq => hx q (mem_insert_of_mem hq)
   have hx₀ := (hx p (mem_insert_self ..)).1
   have hx₁ := (hx p (mem_insert_self ..)).2
   cases k with
   | zero =>
     simp only [pow_zero,one_mul,expand_zero]
     have v: 0 ≤ ∏ i ∈ insert p s, (1-x i) :=
       prod_nonneg fun i hi => sub_nonneg.mpr (hx i hi).2
     have w: (∏ i ∈ insert p s, (1-x i)) ≤ 1 :=
       prod_le_one (fun i hi => sub_nonneg.mpr (hx i hi).2)
         (fun i hi => sub_le_self _ (hx i hi).1)
     exact ⟨sub_nonneg.mpr w,sub_le_self _ v⟩
   | succ k =>
     have a := ih rest (k+1)
     have b := ih rest k
     dsimp only at a b ⊢
     rw [expand_step hp,prod_insert hp,expand_step hp]
     have eq: (-2:ℝ)^(k+1) * (expand s (k+1) (fun i => -x i) +
         -x p * expand s k (fun i => -x i) - (1-x p)*(∏ i ∈ s, (1-x i))) =
       (-2:ℝ)^(k+1)*(expand s (k+1) (fun i => -x i) - ∏ i ∈ s, (1-x i)) +
       2*x p*((-2:ℝ)^k*(expand s k (fun i => -x i) - ∏ i ∈ s, (1-x i))) := by ring
     rw [eq]
     have nn: 0 ≤ 2*x p := by positivity
     exact ⟨add_nonneg a.1 (mul_nonneg nn b.1),add_le_add a.2
       (mul_le_mul_of_nonneg_left b.2 nn)⟩

def top (s: Finset ℕ) (k: ℕ) (x: ℕ → ℝ) := expand s k (fun i => -x i)
noncomputable def slack (s: Finset ℕ) (k: ℕ) (x: ℕ → ℝ) :=
 (1/(2:ℝ)^k) * expand s k (fun i => 2*x i)

lemma truncate_bounds {s: Finset ℕ} {x: ℕ → ℝ}
   (hx: ∀ p ∈ s, x p ∈ Set.Icc 0 1)
   {k: ℕ} (hk: Even k) :
   top s k x - slack s k x ≤ ∏ p ∈ s, (1-x p) ∧
     (∏ p ∈ s, (1-x p)) ≤ top s k x := by
 have rem := signed_remainder hx k
 dsimp only at rem
 rw [hk.neg_pow] at rem
 have pt: (0:ℝ) < 2^k := by positivity
 have low := nonneg_of_mul_nonneg_right rem.1 pt
 unfold top slack
 rw [one_div, inv_mul_eq_div]
 exact ⟨sub_le_comm.mpr ((le_div_iff₀ pt).mpr (by rw [mul_comm];exact rem.2)), sub_nonneg.mp low⟩

end

section
open Finset

lemma product_bound {s: Finset ℕ} {f: ℕ → ℝ} {n: ℕ}
   (nn: ∀ i ∈ s, 0 ≤ f i) (sum: ∑ i ∈ s, f i ≤ (n:ℝ)) :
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

def depthLimit (R j: ℕ) := 2*(32*R+j+3)

lemma top_weight {s: Finset ℕ} {u: ℕ → ℝ} {R j k: ℕ}
   (small: ∀ p ∈ s, 0 ≤ u p ∧ u p ≤ 1/2) (total: ∑ p ∈ s, u p ≤ 4*(R:ℝ))
   (hk: k = depthLimit R j) :
   1/(2:ℝ)^(16*R) ≤ top s k u ∧
   slack s k u ≤ 1/(2:ℝ)^(j+3)*top s k u := by
 have nn: ∀ p ∈ s, 0 ≤ 2*u p := fun p hp => mul_nonneg (by norm_num) (small p hp).1
 have dbl: ∑ p ∈ s, 2*u p ≤ (↑(8*R):ℝ) := by rw [← mul_sum];push_cast;linarith
 have eq: 2*(8*R) = 16*R := by ring
 have prod := product_bound nn dbl
 rw [eq] at prod
 have pos: 0 ≤ ∏ i ∈ s, (1-u i) :=
   prod_nonneg fun i hi => sub_nonneg.mpr (by linarith [(small i hi).2])
 have rev: 1 ≤ (∏ i ∈ s, (1-u i)) * 2^(16*R) := by
   refine le_trans ?_ (mul_le_mul_of_nonneg_left prod pos)
   rw [← prod_mul_distrib]
   refine one_le_prod ?_
   intro i hi
   obtain ⟨a,b⟩ := small i hi
   nlinarith
 have le: 1/(2:ℝ)^(16*R) ≤ top s k u := by
   refine ((div_le_iff₀ (by positivity: (0:ℝ)<2^(16*R))).mpr rev).trans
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

lemma rough_weight {z j B: ℕ} (hz: 2 ≤ z) (hb: B ≤ peak z j)
   (s: Finset ℕ)
   (hs: ∀ d ∈ s, Squarefree d ∧ d ≤ B ∧ ∀ p ∈ d.primeFactors, z < p) :
   ∑ d ∈ s, 1/(d:ℝ) ≤ (2:ℝ)^(8*j) := by
 let P := (Ioc z B).filter Nat.Prime
 have cond (p) (hp: p ∈ P): p.Prime ∧ z < p ∧ p ≤ peak z j := by
   obtain ⟨h,pr⟩ := mem_filter.mp hp
   exact ⟨pr,(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans hb⟩
 have sub: s.image Nat.primeFactors ⊆ P.powerset := by
   intro t ht
   obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
   apply mem_powerset.mpr
   intro p hp
   obtain ⟨sf,lim,rough⟩ := hs d hd
   exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨rough p hp,
     (Nat.le_of_dvd (Nat.pos_of_ne_zero sf.ne_zero) (Nat.dvd_of_mem_primeFactors hp)).trans lim⟩,
     Nat.prime_of_mem_primeFactors hp⟩
 have inject: Set.InjOn Nat.primeFactors s := by
   intro i hi j hj e
   exact (Nat.prod_primeFactors_of_squarefree (hs i hi).1).symm.trans
     (e ▸ Nat.prod_primeFactors_of_squarefree (hs j hj).1)
 have bd: ∑ i ∈ P, 1/(i:ℝ) ≤ (↑(4*j):ℝ) := by
   push_cast
   exact across_squares hz j P cond
 calc
   _ = ∑ t ∈ s.image Nat.primeFactors, ∏ p ∈ t, (1/(p:ℝ)) := by
     rw [sum_image inject]
     refine sum_congr rfl ?_
     intro d hd
     simp
     have key := congrArg (Nat.cast: ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree (hs d hd).1).symm
     rw [Nat.cast_prod] at key
     exact key
   _ ≤ ∑ t ∈ P.powerset, ∏ p ∈ t, (1/(p:ℝ)) :=
     sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => prod_nonneg (fun _ _ => by positivity))
   _ ≤ _ := by
     rw [← prod_one_add]
     simpa only [show 2*(4*j)=8*j by ring] using
       product_bound (fun i (_: i ∈ P) => by positivity) bd

end

section
open Finset

lemma expansion_cost {s: Finset ℕ} {z: ℕ} (hz: 2 ≤ z) (sz: s.card ≤ z)
   (k: ℕ) :
   expand s k (fun _ => 2*(z:ℝ)) ≤ (z:ℝ)^(3*k+2) := by
 have lower: (2:ℝ) ≤ z := by exact_mod_cast hz
 have pz: (0:ℝ) < z := by linarith
 have sum: (∑ _p ∈ s, 1/(z:ℝ)) ≤ (↑(1:ℕ):ℝ) := by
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
       have a: 2*(z:ℝ)*z ≤ (z:ℝ)^3 := by
         rw [pow_succ, sq]
         exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lower pz.le) pz.le
       exact (pow_le_pow_left₀ (by positivity) a _).trans
         (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) ht)
     · positivity
   _ ≤ (z:ℝ)^(3*k) * 2^(2*1) := mul_le_mul_of_nonneg_left prob (by positivity)
   _ ≤ _ := by
     rw [pow_add,mul_one]
     gcongr

variable {s: Finset ℕ} {f: ℕ → ℕ → ℝ} {x: ℕ → ℝ} {z: ℕ}

lemma expansion_packet (pr: ∀ p ∈ s, p.Prime)
   (hz: 2 ≤ z) (sz: s.card ≤ z)
   (h: ∀ p ∈ s, Packet p (f p) (x p) (2*(z:ℝ))) (k: ℕ) :
   Packet (∏ p ∈ s, p) (fun i => expand s k (fun p => f p i)) (expand s k x)
     ((z:ℝ)^(3*k+2)) := by
 let P := ∏ p ∈ s, p
 have sub (t: Finset ℕ) (ht: t ∈ s.powerset) :
     Packet P (fun i => if t.card ≤ k then ∏ p ∈ t, f p i else 0)
       (if t.card ≤ k then ∏ p ∈ t, x p else 0)
       (if t.card ≤ k then ∏ _p ∈ t, 2*(z:ℝ) else 0) := by
   by_cases a: t.card ≤ k
   · simp only [if_pos a]
     have st := mem_powerset.mp ht
     exact (Packet.prod (fun p hp => pr p (st hp)) (fun p _ => by positivity)
       (fun p hp => h p (st hp))).enlarge (Finset.prod_dvd_prod_of_subset t s (fun p => p) st) le_rfl
   · simp only [if_neg a]
     exact Packet.zero _
 exact (Packet.sum sub).enlarge (dvd_refl _) (expansion_cost hz sz k)

lemma truncation_packet (pr: ∀ p ∈ s, p.Prime)
   (hz: 2 ≤ z) (sz: s.card ≤ z)
   (h: ∀ p ∈ s, Packet p (f p) (x p) (p:ℝ)) (up: ∀ p ∈ s, p ≤ z) (k: ℕ) :
   Packet (∏ p ∈ s, p) (fun i => top s k (fun p => f p i)) (top s k x)
     ((z:ℝ)^(3*k+3)) ∧
   Packet (∏ p ∈ s, p) (fun i => top s k (fun p => f p i) - slack s k (fun p => f p i))
     (top s k x - slack s k x) ((z:ℝ)^(3*k+3)) := by
 have topP := expansion_packet (f:=fun p i => -f p i) (x:=fun p => -x p) pr hz sz
   (by
     intro p hp
     have pp: (p:ℝ) ≤ z := by exact_mod_cast up p hp
     simpa only [neg_mul,one_mul] using ((h p hp).scale (-1)).enlarge
       (dvd_refl p) (show |(-1:ℝ)| * p ≤ 2*z by rw [abs_neg,abs_one];linarith)) k
 have slackP := expansion_packet (f:=fun p i => 2*f p i) (x:=fun p => 2*x p) pr hz sz
   (by
     intro p hp
     have pp: (p:ℝ) ≤ z := by exact_mod_cast up p hp
     exact ((h p hp).scale 2).enlarge (dvd_refl p)
       (by rw [abs_of_pos (by norm_num: (0:ℝ) < 2)];gcongr)) k
 have cap: (z:ℝ)^(3*k+2) + |1/(2:ℝ)^k| * (z:ℝ)^(3*k+2) ≤ (z:ℝ)^(3*k+3) := by
   have a: |1/(2:ℝ)^k| ≤ 1 := by
     rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity),one_mul]
     exact one_le_pow₀ (by norm_num)
   have b: (2:ℝ) ≤ z := by exact_mod_cast hz
   rw [← one_add_mul, pow_succ' (z:ℝ) (3*k+2)]
   exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
 exact ⟨topP.enlarge (dvd_refl _) ((le_add_of_nonneg_right (by positivity)).trans cap),
   (topP.sub (slackP.scale (1/2^k))).enlarge (dvd_refl _) cap⟩

end

section
open Finset

def Brackets (P: ℕ) (f: ℕ → ℝ) (C D δ: ℝ): Prop :=
 ∃ (U L: ℕ → ℝ) (u l: ℝ),
   Packet P U u C ∧ Packet P L l C ∧
   D ≤ u ∧ 0 ≤ u ∧ u - l ≤ δ*u ∧
   ∀ i, 0 ≤ f i ∧ L i ≤ f i ∧ f i ≤ U i

namespace Brackets
variable {P Q: ℕ} {f g: ℕ → ℝ} {a b c d δ ε: ℝ}

lemma relax (h: Brackets P f a c δ) {a' c' δ': ℝ}
   (ha: a ≤ a') (hc: c' ≤ c) (hd: δ ≤ δ'): Brackets P f a' c' δ' := by
 obtain ⟨U,L,u,l,hi,lo,m,pos,gap,br⟩ := h
 exact ⟨U,L,u,l,hi.enlarge (dvd_refl _) ha,lo.enlarge (dvd_refl _) ha,hc.trans m,
   pos,gap.trans (mul_le_mul_of_nonneg_right hd pos),br⟩

lemma base: Brackets 1 (fun _ => 1) 1 1 0 :=
 ⟨_,_,_,_,Packet.one,Packet.one,le_rfl,zero_le_one,by norm_num,
   fun _ => ⟨zero_le_one,le_rfl,le_rfl⟩⟩

lemma join (h: Brackets P f a c δ) (k: Brackets Q g b d ε) (cp: P.Coprime Q)
   (na: 0 ≤ a) (nb: 0 ≤ b) (nd: 0 ≤ d) :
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

def clearWeight (s: Finset ℕ) (F: ℕ → Finset ℕ) (i: ℕ): ℝ :=
 ∏ p ∈ s, (1 - marked p (F p) i)

lemma clearWeight_eq {s: Finset ℕ} (F: ℕ → Finset ℕ) (i: ℕ) :
   clearWeight s F i = if ∀ p ∈ s, i%p ∉ F p then 1 else 0 := by
 unfold clearWeight
 split
 · rename_i h
   exact prod_eq_one fun p hp => by simp [marked,h p hp]
 · rename_i h
   push Not at h
   obtain ⟨p,hp,e⟩ := h
   exact prod_eq_zero hp (by simp [marked,e])

lemma block_brackets {R z: ℕ} (hz: 2 ≤ z) (hr: 2*R ≤ z) (j: ℕ)
   (s: Finset ℕ) (hs: ∀ p ∈ s, p.Prime ∧ z < p ∧ p ≤ z*z)
   (F: ℕ → Finset ℕ)
   (hh: ∀ p ∈ s, (F p).card ≤ R ∧ ∀ i ∈ F p, i < p) :
   Brackets (∏ p ∈ s, p) (clearWeight s F)
     ((↑(z*z):ℝ)^(3*depthLimit R j+3)) (1/2^(16*R)) (1/2^(j+3)) := by
 let f := fun p => marked p (F p)
 let x := fun p => ((F p).card:ℝ)/p
 let k := depthLimit R j
 have small (p) (hp: p ∈ s): 0 ≤ x p ∧ x p ≤ 1/2 := by
   have pp := (hs p hp).1.pos
   have h: 2*(F p).card ≤ p := by have := (hh p hp).1;have := (hs p hp).2.1;omega
   have re: 2*((F p).card:ℝ) ≤ p := by exact_mod_cast h
   unfold x
   exact ⟨by positivity,by rw [div_le_iff₀ (by positivity)];linarith⟩
 have total: ∑ p ∈ s, x p ≤ 4*(R:ℝ) := by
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
 have card: s.card ≤ z*z := by
   have sub: s ⊆ Icc 1 (z*z) := fun p hp =>
     mem_Icc.mpr ⟨(hs p hp).1.pos,(hs p hp).2.2⟩
   simpa [Nat.card_Icc] using card_le_card sub
 obtain ⟨hu,hl⟩ := truncation_packet (f:=f) (x:=x)
   (fun p hp => (hs p hp).1) (by nlinarith: 2 ≤ z*z) card
   (fun p hp => marked_packet (hs p hp).1.pos _ (hh p hp).2)
   (fun p hp => (hs p hp).2.2) k
 refine ⟨_,_,_,_,hu,hl,lo,le_trans (by positivity) lo,?_,?_⟩
 · rwa [sub_sub_cancel]
 intro i
 have bd (p: ℕ) (_: p ∈ s): f p i ∈ Set.Icc 0 1 := by
   unfold f marked
   split <;> simp
 have e: Even k := even_two_mul _
 exact ⟨prod_nonneg (fun p hp => sub_nonneg.mpr (bd p hp).2), truncate_bounds bd e⟩

end

/-! ## 3. Counting with several layers of primes -/

section
open Finset

def band (a b: ℕ) := (Ioc a b).filter Nat.Prime

lemma mem_band {a b p: ℕ}: p ∈ band a b ↔ p.Prime ∧ a < p ∧ p ≤ b := by
 simp [band,and_comm]

lemma adjacent {a b c: ℕ} (hab: a ≤ b) (hbc: b ≤ c) :
   band a c = band a b ∪ band b c ∧ Disjoint (band a b) (band b c) := by
 constructor
 · ext p
   rw [mem_union,mem_band,mem_band,mem_band]
   by_cases h: p.Prime
   · simp only [h,true_and];omega
   · simp [h]
 · exact disjoint_left.mpr fun p hp hq =>
     (mem_band.mp hq).2.1.not_ge (mem_band.mp hp).2.2

lemma band_coprime {a b c: ℕ} :
   (∏ p ∈ band a b, p).Coprime (∏ q ∈ band b c, q) := by
 refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
 have pp := mem_band.mp hp
 have pq := mem_band.mp hq
 exact (Nat.coprime_primes pp.1 pq.1).2 (pp.2.2.trans_lt pq.2.1).ne

def maxCost (R j: ℕ) := 1024*(R+j+1)

lemma cost_step {z R: ℕ} (hz: 2 ≤ z) (hr: 1 ≤ R) (j: ℕ) :
   3*((z:ℝ)^maxCost R (j+1) * (↑(z*z):ℝ)^(3*depthLimit R j+3))
   ≤ (↑(z*z):ℝ)^maxCost R j := by
 have a: 2 ≤ (z:ℝ) := by exact_mod_cast hz
 have b: 3 ≤ (z:ℝ)^2 := by nlinarith
 rw [Nat.cast_mul,←sq,←pow_mul,←pow_mul]
 refine (mul_le_mul_of_nonneg_right b (by positivity: (0:ℝ) ≤
   (z:ℝ)^maxCost R (j+1) * (z:ℝ)^(2*(3*depthLimit R j+3)))).trans ?_
 rw [←pow_add,←pow_add]
 apply pow_le_pow_right₀ (by linarith)
 unfold maxCost depthLimit
 omega

lemma inverse_split (n: ℕ) :
   1/(2:ℝ)^(n+3) + 1/2^(n+3) = 1/2^(n+2) := by
 rw [pow_succ (2:ℝ) (n+2)]
 field_simp
 ring

theorem sieve_brackets {R A: ℕ} (hr: 1 ≤ R) (ha: 2*R ≤ A)
   (N j: ℕ) (F: ℕ → Finset ℕ)
   (hh: ∀ p ∈ band A (peak A N), (F p).card ≤ R ∧ ∀ i ∈ F p, i < p) :
   Brackets (∏ p ∈ band A (peak A N), p) (clearWeight (band A (peak A N)) F)
     ((peak A N:ℝ)^maxCost R j) (1/2^(16*R*N)) (1/2^(j+2)) := by
 have hA: 2 ≤ A := by omega
 induction N generalizing j with
 | zero =>
   have e: band A (peak A 0) = ∅ := by simp [band,peak]
   rw [e,prod_empty,mul_zero,pow_zero,div_one]
   have f: clearWeight ∅ F = fun _ => 1 := by ext; simp [clearWeight]
   rw [f]
   have w: (1:ℝ) ≤ peak A 0 := by simpa [peak] using (show 1 ≤ A by omega)
   exact Brackets.base.relax (one_le_pow₀ w) le_rfl (by positivity)
 | succ N ih =>
   let z := peak A N
   have az: A ≤ z := peak_ge (by omega) _
   have hz: 2 ≤ z := by omega
   have zz: z ≤ z*z := Nat.le_mul_of_pos_left z (by omega)
   obtain ⟨eq,dis⟩ := adjacent az zz
   rw [peak_step] at hh ⊢
   rw [eq] at hh
   have low := ih (j+1) (fun p hp => hh p (mem_union_left _ hp))
   have high := block_brackets hz (ha.trans az) j (band z (z*z))
     (fun _ hp => mem_band.mp hp) F (fun p hp => hh p (mem_union_right _ hp))
   have joined := low.join high band_coprime (by positivity) (by positivity) (by positivity)
   have both: clearWeight (band A (z*z)) F = fun i =>
       clearWeight (band A z) F i * clearWeight (band z (z*z)) F i := by
     funext i
     unfold clearWeight
     rw [eq,prod_union dis]
   rw [both,eq,prod_union dis]
   refine joined.relax (cost_step hz hr j) ?_ ?_
   · rw [div_mul_div_comm,one_mul,←pow_add,mul_add,mul_one]
   · exact (inverse_split j).le

end

section
open Finset

def Sifted (W z: ℕ) (S: Finset ℕ) (u C: ℝ): Prop :=
 S ⊆ range W ∧ (W:ℝ)*u/2 ≤ S.card ∧
   ∀ d a: ℕ, 0 < d → (∀ p ∈ d.primeFactors, z < p) →
     (#{i ∈ S | i ≡ a [MOD d]}:ℝ) ≤ W*u/d+C

lemma sieve_counts {W z A: ℕ} {F: ℕ → Finset ℕ} {C D: ℝ}
   (h: Brackets (∏ p ∈ band A z, p) (clearWeight (band A z) F) C D (1/4))
   (budget: 4*C ≤ (W:ℝ)*D) :
   ∃ (S: Finset ℕ) (u: ℝ), D ≤ u ∧ Sifted W z S u C ∧
     ∀ i ∈ S, ∀ p ∈ band A z, i%p ∉ F p := by
 let t := band A z
 let S := {i ∈ range W | ∀ p ∈ t, i%p ∉ F p}
 obtain ⟨U,L,u,l,topP,lowP,du,pu,gap,br⟩ := h
 refine ⟨S,u,du,⟨filter_subset _ _,?_,?_⟩, fun i hi => (mem_filter.mp hi).2⟩
 · have card: (S.card:ℝ) = ∑ i ∈ range W, clearWeight t F i := by
     simp only [S,clearWeight_eq, ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
   have tr := (abs_sub_le_iff.mp (lowP.track W 1 0 (by decide) (Nat.coprime_one_left _))).2
   have eq: sectionAt W 1 0 = range W := by
     ext i
     simp [sectionAt,Nat.ModEq];omega
   rw [eq,Nat.cast_one,div_one] at tr
   rw [card]
   refine le_trans ?_ (sum_le_sum (s:=range W)
     (fun i _ => show L i ≤ clearWeight t F i from (br i).2.1))
   linarith [mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) W),
     mul_le_mul_of_nonneg_left du (Nat.cast_nonneg (α:=ℝ) W)]
 · intro d a pd hpf
   have cop: d.Coprime (∏ p ∈ t, p) := by
     apply Nat.Coprime.prod_right
     intro p hp
     have pp := mem_band.mp hp
     exact Nat.Coprime.symm (pp.1.coprime_iff_not_dvd.mpr fun hd =>
       (hpf p (Nat.mem_primeFactors.mpr ⟨pp.1,hd,pd.ne'⟩)).not_ge pp.2.2)
   have eq: {i ∈ S | i ≡ a [MOD d]} =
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

lemma model_lower {R A N: ℕ} (hr: 1 ≤ R) (base: 1024*R*2^(16*R) ≤ A) :
   (1024:ℝ)*R ≤ (peak A N:ℝ) * (1/2^(16*R*N)) := by
 have a: 0 < A := lt_of_lt_of_le (by positivity) base
 have top: 1024*R*2^(16*R*N) ≤ peak A N := by
   have h1: 1024*R ≤ A := (Nat.le_mul_of_pos_right _ (by positivity)).trans base
   have h2: 2^(16*R) ≤ A := (Nat.le_mul_of_pos_left _ (by positivity)).trans base
   rw [pow_mul]
   refine (Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 N)).trans ?_
   rw [←pow_succ']
   exact Nat.pow_le_pow_right a Nat.lt_two_pow_self
 rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
 exact_mod_cast top

lemma sift {R A N r z Y: ℕ} (hr: R = 2^r) (base: 1024*R*2^(16*R) ≤ A)
   (hz: z = peak A N) (hy: Y = peak z (r+12)) (F: ℕ → Finset ℕ)
   (hh: ∀ p ∈ band A z, (F p).card ≤ R ∧ ∀ i ∈ F p, i < p) :
   ∃ (S: Finset ℕ) (u: ℝ), 1024*R ≤ (z:ℝ)*u ∧ Sifted (Y^8) z S u Y ∧
     ∀ i ∈ S, ∀ p ∈ band A z, i%p ∉ F p := by
 have pr: 1 ≤ R := hr.symm ▸ (by positivity: 0 < 2^r)
 have a: 1024*R ≤ A := (Nat.le_mul_of_pos_right _ (by positivity)).trans base
 have pz: 2 ≤ z := hz.symm ▸ (show 2 ≤ peak A N from
   le_trans (by omega) (peak_ge (by omega) _))
 have zy: z ≤ Y := hy.symm ▸ peak_ge (by omega) _
 have exp: maxCost R 0 ≤ 2^(r+12) := by
   rw [maxCost,pow_add,←hr]
   norm_num
   omega
 have cost: (z:ℝ)^maxCost R 0 ≤ Y := by
   rw [hy,peak,Nat.cast_pow]
   exact pow_le_pow_right₀ (by exact_mod_cast (by omega: 1 ≤ z)) exp
 have br: Brackets (∏ p ∈ band A z, p) (clearWeight (band A z) F)
     (Y:ℝ) (1/2^(16*R*N)) (1/4) := by
   subst z
   exact (sieve_brackets pr (by omega) N 0 F hh).relax cost le_rfl (by norm_num)
 have ml: (1024:ℝ)*R ≤ z*(1/2^(16*R*N)) := by rw [hz];exact model_lower pr base
 have bu: 4*(Y:ℝ) ≤ (↑(Y^8):ℝ)*(1/2^(16*R*N)) := by
   have sz: 4 ≤ (1024:ℝ)*R := by
     have h: (1:ℝ) ≤ R := by exact_mod_cast pr
     linarith
   calc
     _ ≤ z*(1/2^(16*R*N))*(Y:ℝ) := mul_le_mul_of_nonneg_right (sz.trans ml) (by positivity)
     _ = (↑(z*Y):ℝ)*(1/2^(16*R*N)) := by push_cast;ring
     _ ≤ _ := by
       have cap: z*Y ≤ Y^8 := by
         refine (Nat.mul_le_mul_right _ zy).trans ?_
         rw [←sq]
         exact Nat.pow_le_pow_right (by omega) (by decide)
       exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity)
 obtain ⟨S,u,hu,hs,cut⟩ := sieve_counts br bu
 exact ⟨S,u,ml.trans (mul_le_mul_of_nonneg_left hu (by positivity)),hs,cut⟩

end

section
open Finset

theorem count_squarefree {n: ℕ} (hs: Squarefree n) :
   n.divisors.card = 2^n.primeFactors.card := by
 rw [Nat.card_divisors hs.ne_zero]
 calc
   _ = ∏ _p ∈ n.primeFactors, (2: ℕ) := by
     refine prod_congr rfl ?_
     intro p hp
     rw [Nat.factorization_eq_one_of_squarefree hs
       (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
   _ = _ := by rw [prod_const]

variable {W P B z: ℕ} {f: ℕ → ℕ} {S: Finset ℕ} {u C: ℝ}

lemma small_square_losses (h: Sparse W P B f) (hp: 0 < z)
   (hs: S ⊆ range W) (rough: ∀ i ∈ S, ∀ p ∈ (f i).primeFactors, z < p) :
   #{i ∈ S | ¬ Squarefree (f i)} ≤ W/z + B := by
 let bad (d: ℕ) := (range W).filter fun i => d*d ∣ f i
 have sub: {i ∈ S | ¬ Squarefree (f i)} ⊆ (Ico (z+1) (B+1)).biUnion bad := by
   intro i hi
   obtain ⟨hi,ns⟩ := mem_filter.mp hi
   have iw := mem_range.mp (hs hi)
   rw [Nat.squarefree_iff_prime_squarefree] at ns
   push Not at ns
   obtain ⟨p,pr,d⟩ := ns
   have pb: p*p ≤ B*B := (Nat.le_of_dvd (h.pos i iw) d).trans (h.bound i iw)
   have pl: z < p := rough i hi p (Nat.mem_primeFactors.mpr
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

lemma few_in_class (sifted: Sifted W z S u C) (h: Sparse W P B f)
   (nu: 0 ≤ u) (nc: 0 ≤ C) {d: ℕ} (pd: 0 < d) (hpf: ∀ p ∈ d.primeFactors, z < p) :
   (#{i ∈ S | d ∣ f i}:ℝ) ≤ (W:ℝ)*u/d + C := by
 by_cases ex: ∃ j ∈ S, d ∣ f j
 · obtain ⟨j,hj,dj⟩ := ex
   have sub: {i ∈ S | d ∣ f i} ⊆ {i ∈ S | i ≡ j [MOD d]} := by
     intro i hi
     obtain ⟨hi,di⟩ := mem_filter.mp hi
     exact mem_filter.mpr ⟨hi,h.spacing i (mem_range.mp (sifted.1 hi)) j
       (mem_range.mp (sifted.1 hj)) d di dj⟩
   exact le_trans (Nat.cast_le.mpr (card_le_card sub)) (sifted.2.2 d j pd hpf)
 · have e: {i ∈ S | d ∣ f i} = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
     ex ⟨i,mem_filter.mp hi⟩
   rw [e,card_empty,Nat.cast_zero]
   positivity

lemma sifted_divisors {j: ℕ} (sifted: Sifted W z S u C) (h: Sparse W P B f)
   (nu: 0 ≤ u) (nc: 0 ≤ C) (hz: 2 ≤ z) (hb: B ≤ peak z j)
   (rough: ∀ i ∈ S, ∀ p ∈ (f i).primeFactors, z < p)
   (T: Finset ℕ) (sub: T ⊆ S) (sf: ∀ i ∈ T, Squarefree (f i)) :
   (∑ i ∈ T, ((f i).divisors.card:ℝ)) ≤ 2*(W*u*2^(8*j)+(B:ℝ)*C) := by
 classical
 let D := {d ∈ Ico 1 (B+1) | Squarefree d ∧ ∀ p ∈ d.primeFactors, z < p}
 have ht (i) (hi: i ∈ T): (f i).divisors.card ≤ 2*#{d ∈ D | d ∣ f i} := by
   have iw := mem_range.mp (sifted.1 (sub hi))
   have pfi := h.pos i iw
   refine (small_divisor_bound pfi (h.bound i iw)).trans (Nat.mul_le_mul_left 2
     (card_le_card ?_))
   intro d hd
   obtain ⟨hd,dvd⟩ := mem_filter.mp hd
   exact mem_filter.mpr ⟨mem_filter.mpr ⟨hd,(sf i hi).squarefree_of_dvd dvd,
     fun p hp => rough i (sub hi) p (Nat.primeFactors_mono dvd pfi.ne' hp)⟩,dvd⟩
 have cost: ∑ d ∈ D, 1/(d:ℝ) ≤ (2:ℝ)^(8*j) := by
   refine rough_weight hz hb D ?_
   intro d hd
   obtain ⟨hd,sdf,hdp⟩ := mem_filter.mp hd
   exact ⟨sdf,Nat.le_of_lt_succ (mem_Ico.mp hd).2,hdp⟩
 have size: D.card ≤ B := by simpa [Nat.card_Ico] using
   (card_le_card (show D ⊆ Ico 1 (B+1) from filter_subset _ _))
 have count: ∑ i ∈ T, #{d ∈ D | d ∣ f i} ≤ ∑ d ∈ D, #{i ∈ S | d ∣ f i} := by
   have eq: ∑ i ∈ T, #{d ∈ D | d ∣ f i} = ∑ d ∈ D, #{i ∈ T | d ∣ f i} := by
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
     simp_rw [sum_add_distrib,sum_const,nsmul_eq_mul,show ∀ d: ℕ,
       (W:ℝ)*u/d = (W:ℝ)*u*(1/d) by intro d;ring]
     rw [←mul_sum]
     gcongr

end

section
open Finset

def colours (r: ℕ) := 16*(r+20)

lemma colour_room {r R: ℕ} (hr: R = 2^r) :
   64*(R:ℝ)*(2:ℝ)^(8*(r+15)) ≤ (2:ℝ)^colours r := by
 rw [hr,Nat.cast_pow,Nat.cast_ofNat,show (64:ℝ) = 2^6 by norm_num,←pow_add,←pow_add]
 exact pow_le_pow_right₀ (by norm_num) (by unfold colours;omega)

lemma losses_sum {Y W z r R a b: ℕ} {u: ℝ} (hr: R = 2^r)
   (hz: 2 ≤ z) (zy: z ≤ Y) (hw: W = Y^8) (lo: 1024*R ≤ (z:ℝ)*u)
   (sq: a ≤ W/z+Y^5)
   (many: (b:ℝ)*2^colours r ≤ 2*(W*u*2^(8*(r+15))+(↑(Y^5: ℕ):ℝ)*(Y:ℝ))) :
   8*(R:ℝ)*(↑a+↑b) ≤ (W:ℝ)*u := by
 have pr: (1:ℝ) ≤ R := by rw [hr,Nat.cast_pow,Nat.cast_ofNat];exact one_le_pow₀ (by norm_num)
 have pz: 0 < (z:ℝ) := by exact_mod_cast (by omega: 0 < z)
 have py: 1 ≤ (Y:ℝ) := by exact_mod_cast (by omega: 1 ≤ Y)
 have nu: 0 ≤ u := nonneg_of_mul_nonneg_right (le_trans (by positivity) lo) pz
 have one: ((↑(Y^5: ℕ):ℝ):ℝ) * Y ≤ (W:ℝ)/z := by
   rw [le_div_iff₀ pz]
   have bd: Y^5*Y*z ≤ W := by
     rw [hw,←pow_succ]
     exact (Nat.mul_le_mul_left _ zy).trans (by
       rw [← pow_succ]
       exact Nat.pow_le_pow_right (by omega) (by decide))
   exact_mod_cast bd
 have main: 1024*R*((W:ℝ)/z) ≤ (W:ℝ)*u := by
   rw [←mul_div_assoc,div_le_iff₀ pz]
   linarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) W)]
 have cheap: (W:ℝ)/z ≤ W*u := by
   exact (le_mul_of_one_le_left (by positivity) (by linarith: (1:ℝ) ≤ 1024*R)).trans main
 have small: (a:ℝ) ≤ 2*((W:ℝ)/z) := by
   have eq: (a:ℝ) ≤ ↑(W/z)+(↑(Y^5: ℕ):ℝ) := by exact_mod_cast sq
   have hd: (↑(W/z):ℝ) ≤ (W:ℝ)/z := (le_div_iff₀ pz).mpr (by exact_mod_cast Nat.div_mul_le_self W z)
   linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (Y^5)) py]
 have fa: 16*(R:ℝ)*a ≤ (W:ℝ)*u := by
   have lt: 0 ≤ (R:ℝ)*((W:ℝ)/z) := by positivity
   linarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) R)]
 have fb: 16*(R:ℝ)*b ≤ (W:ℝ)*u := by
   have high: ((↑(Y^5: ℕ):ℝ):ℝ)*Y ≤ W*u*2^(8*(r+15)) := (one.trans cheap).trans
     (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
   apply le_of_mul_le_mul_right _ (by positivity: (0:ℝ)<4*2^(8*(r+15)))
   linarith [mul_le_mul_of_nonneg_left (colour_room hr) (Nat.cast_nonneg (α:=ℝ) b)]
 linarith

def Ready (r n: ℕ) := Squarefree n ∧ n.primeFactors.card < colours r

set_option maxHeartbeats 430000 in
lemma vertex_losses {r R Y z P: ℕ} {S: Finset ℕ} {u: ℝ} {f: ℕ → ℕ}
   (hr: R = 2^r) (hz: 2 ≤ z) (hy: Y = peak z (r+12))
   (lo: 1024*R ≤ (z:ℝ)*u) (ht: Sifted (Y^8) z S u Y)
   (h: Sparse (Y^8) P (Y^5) f) (rough: ∀ i ∈ S, ∀ p ∈ (f i).primeFactors, z < p)
   [DecidablePred fun i => ¬ Ready r (f i)] :
   8*(R:ℝ)*#{i ∈ S | ¬ Ready r (f i)} ≤ (↑(Y^8: ℕ):ℝ)*u := by
 classical
 let T := {i ∈ S | Squarefree (f i) ∧ colours r ≤ (f i).primeFactors.card}
 let A := {i ∈ S | ¬ Squarefree (f i)}
 have zy: z ≤ Y := by rw [hy];exact peak_ge (by omega) _
 have pb: Y^5 ≤ peak z (r+15) := by
   rw [show r+15=r+12+3 by omega,←peak_join,←hy]
   exact Nat.pow_le_pow_right (by omega) (by decide: 5 ≤ 2^3)
 have nu: 0 ≤ u := nonneg_of_mul_nonneg_right (le_trans (by positivity) lo)
   (by exact_mod_cast (by omega: 0 < z))
 have count: (T.card:ℝ)*2^colours r ≤ 2*((↑(Y^8: ℕ):ℝ)*u*2^(8*(r+15))+(↑(Y^5: ℕ):ℝ)*(Y:ℝ)) := by
   have divs := sifted_divisors (j:=r+15) (W:=Y^8) (B:=Y^5) (C:=(Y:ℝ)) ht h nu
     (Nat.cast_nonneg Y) hz pb rough T (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2.1)
   refine le_trans ?_ divs
   rw [← nsmul_eq_mul, ← sum_const]
   refine sum_le_sum ?_
   intro i hi
   obtain ⟨_,sf,big⟩ := mem_filter.mp hi
   rw [count_squarefree sf,Nat.cast_pow,Nat.cast_ofNat]
   exact pow_le_pow_right₀ (by norm_num) big
 have sub: {i ∈ S | ¬ Ready r (f i)} ⊆ A ∪ T := by
   intro i hi
   obtain ⟨hi,nb⟩ := mem_filter.mp hi
   by_cases a: Squarefree (f i)
   · exact mem_union_right _ (mem_filter.mpr ⟨hi,a,le_of_not_gt (fun e => nb ⟨a,e⟩)⟩)
   · exact mem_union_left _ (mem_filter.mpr ⟨hi,a⟩)
 have cb := (card_le_card sub).trans (card_union_le A T)
 refine le_trans ?_ (losses_sum (W:=Y^8) (a:=A.card) (b:=T.card) hr hz zy rfl lo
   (small_square_losses h (by omega) ht.1 rough) count)
 have cm := Nat.cast_le (α:=ℝ) |>.mpr cb
 rw [Nat.cast_add] at cm
 exact mul_le_mul_of_nonneg_left cm (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

end

section
open Finset

variable {V: Type} [Fintype V] {W B A R r Y z N: ℕ} {F: V → ℕ → ℕ}

lemma forbidden_classes (sp: ∀ v, Sparse W A B (F v)) :
   ∃ G: ℕ → Finset ℕ, (∀ p: ℕ, p.Prime → (G p).card ≤ Fintype.card V ∧
     ∀ a ∈ G p, a < p) ∧ ∀ i < W, ∀ v, ∀ p ∈ (F v i).primeFactors, i%p ∈ G p := by
 classical
 let H := fun p v => ({i ∈ range W | p ∣ F v i}).image (fun i => i % p)
 refine ⟨fun p => univ.biUnion (H p),?_,?_⟩
 · intro p pp
   have one (v): (H p v).card ≤ 1 := by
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

lemma pick_joint {u: ℝ} {S: Finset ℕ}
   (hr: R = 2^r) (card: Fintype.card V ≤ R)
   (hz: 2 ≤ z) (hy: Y = peak z (r+12)) (lo: 1024*R ≤ (z:ℝ)*u)
   (ht: Sifted (Y^8) z S u Y) (sp: ∀ v, Sparse (Y^8) A (Y^5) (F v))
   (rough: ∀ v, ∀ i ∈ S, ∀ p ∈ (F v i).primeFactors, z < p) :
   ∃ i < Y^8, ∀ v, Ready r (F v i) := by
 classical
 let bad := fun v => {i ∈ S | ¬ Ready r (F v i)}
 let X := (↑(Y^8:ℕ):ℝ)*u
 have pR: (0:ℝ) < R := by rw [hr];positivity
 have pz: 0 < (z:ℝ) := by exact_mod_cast (by omega: 0 < z)
 have pu := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) lo) pz.le
 have py: 0 < Y := by rw [hy,peak]; positivity
 have px: 0 < X := by unfold X;positivity
 have bound (v): 8*(R:ℝ)*((bad v).card:ℝ) ≤ X :=
   vertex_losses hr hz hy lo ht (sp v) (rough v)
 by_contra! hn
 have sub: S ⊆ univ.biUnion bad := by
   intro i hi
   obtain ⟨v,hv⟩ := hn i (mem_range.mp (ht.1 hi))
   exact mem_biUnion.mpr ⟨v,mem_univ v,mem_filter.mpr ⟨hi,hv⟩⟩
 have total: (S.card:ℝ) ≤ ∑ v, ((bad v).card:ℝ) := by
   rw [← Nat.cast_sum]
   exact Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)
 have big: 8*R*(X/2) ≤ (R:ℝ)*X := by
   calc
     _ ≤ 8*R*∑ v, ((bad v).card:ℝ) :=
       mul_le_mul_of_nonneg_left (ht.2.1.trans total) (by positivity)
     _ = ∑ v, 8*(R:ℝ)*((bad v).card:ℝ) := mul_sum _ _ _
     _ ≤ ∑ _v: V, X := sum_le_sum (fun v _ => bound v)
     _ ≤ _ := by
       rw [sum_const,nsmul_eq_mul,card_univ]
       exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) px.le
 linarith [mul_pos pR px]

theorem simultaneous (hr: R = 2^r) (card: Fintype.card V ≤ R)
   (base: 1024*R*2^(16*R) ≤ A)
   (hz: z = peak A N) (hy: Y = peak z (r+12))
   (sp: ∀ v, Sparse (Y^8) A (Y^5) (F v)) :
   ∃ i < Y^8, ∀ v, Ready r (F v i) := by
 have a: 1024*R ≤ A := (Nat.le_mul_of_pos_right _ (by positivity)).trans base
 have pr: 0 < R := by rw [hr];positivity
 have big: 2 ≤ z := by rw [hz];exact le_trans (by omega) (peak_ge (by omega) N)
 obtain ⟨G,size,hit⟩ := forbidden_classes sp
 obtain ⟨S,u,lo,ht,hg⟩ := sift hr base hz hy G (fun p hp => by
   have h := size p (mem_band.mp hp).1
   exact ⟨h.1.trans card,h.2⟩)
 apply pick_joint hr card big hy lo ht sp
 intro v i hi p hp
 have iw := mem_range.mp (ht.1 hi)
 have pp := Nat.prime_of_mem_primeFactors hp
 have pa: A < p := lt_of_not_ge (fun le =>
   (sp v).small i iw p pp le (Nat.dvd_of_mem_primeFactors hp))
 exact lt_of_not_ge fun le => hg i hi p (mem_band.mpr ⟨pp,pa,le⟩) (hit i iw v p hp)

end

/-! ## 4. Prescribing valuations on affine forms -/

section
open Finset

def Level (p a: ℕ) (x: ℤ): Prop :=
 (p:ℤ)^a ∣ x ∧ ¬ (p:ℤ)^(a+1) ∣ x

namespace Level
variable {p a b n: ℕ} {x y: ℤ}

lemma iff_zero: Level p 0 x ↔ ¬ (p:ℤ) ∣ x := by simp [Level]

lemma of_eq (h: x = (p:ℤ)^a * y) (hp: 0 < p) (hy: ¬ (p:ℤ) ∣ y) :
   Level p a x := by
 rw [h]
 refine ⟨dvd_mul_right .., ?_⟩
 rw [pow_succ]
 rintro ⟨k,hk⟩
 rw [mul_assoc] at hk
 exact hy ⟨k,mul_left_cancel₀ (by positivity: (p:ℤ)^a ≠ 0) hk⟩

lemma pure (hp: p.Prime) (a: ℕ): Level p a ((p:ℤ)^a) := by
 exact of_eq (mul_one _).symm hp.pos (by
   have h: ¬ p ∣ 1 := hp.not_dvd_one
   exact_mod_cast h)

lemma transfer (hx: Level p a x) (e: y ≡ x [ZMOD (p:ℤ)^b]) (le: a < b) :
   Level p a y :=
 ⟨(Int.ModEq.of_dvd (pow_dvd_pow _ le.le) e).dvd_iff.mpr hx.1,
   fun h => hx.2 ((Int.ModEq.of_dvd (pow_dvd_pow _ le) e).dvd_iff.mp h)⟩

lemma exact_nat (hp: p.Prime) (hn: 0 < n) :
   Level p a (n:ℤ) ↔ n.factorization p = a := by
 unfold Level
 rw [← Int.natCast_pow, ← Int.natCast_pow,Int.natCast_dvd_natCast,Int.natCast_dvd_natCast,
   hp.pow_dvd_iff_le_factorization hn.ne', hp.pow_dvd_iff_le_factorization hn.ne']
 omega

lemma of_nat (hp: p.Prime) (hn: 0 < n): Level p (n.factorization p) (n:ℤ) :=
 (exact_nat hp hn).mpr rfl

lemma nonzero (h: Level p a x): x ≠ 0 :=
 fun e => h.2 (by rw [e];exact dvd_zero _)

end Level

structure Primes {I: Type} (p: I → ℕ): Prop where
 prime: ∀ i, (p i).Prime
 inj: Function.Injective p

namespace Primes
variable {I: Type} {p: I → ℕ} (h: Primes p)
include h

lemma pos (i: I): 0 < p i := (h.prime i).pos

lemma cop {i j: I} (ne: i ≠ j): (p i).Coprime (p j) :=
 (Nat.coprime_primes (h.prime i) (h.prime j)).mpr (fun e => ne (h.inj e))

variable [Fintype I]

lemma prod_pos (b: I → ℕ): 0 < ∏ i, p i ^ b i :=
 Finset.prod_pos (fun _ _ => pow_pos (h.pos _) _)

lemma locate {q: ℕ} (hq: q.Prime) {b: I → ℕ} (d: q ∣ ∏ i, p i ^ b i) :
   ∃ i, q = p i := by
 obtain ⟨i,_,dvd⟩ := (hq.prime.dvd_finsetProd_iff _).mp d
 exact ⟨i,(Nat.prime_dvd_prime_iff_eq hq (h.prime i)).mp (hq.dvd_of_dvd_pow dvd)⟩

lemma prod_level (b: I → ℕ) (i: I) :
   (∏ j, p j ^ b j).factorization (p i) = b i := by
 classical
 rw [Nat.factorization_prod_apply (fun j _ => (pow_pos (h.pos j) (b j)).ne'),
   sum_eq_single i]
 · exact Nat.factorization_pow_self (h.prime i)
 · intro j _ ne
   apply Nat.factorization_eq_zero_of_not_dvd
   exact (h.prime i).coprime_iff_not_dvd.mp ((h.cop ne.symm).pow_right _)
 · simp

lemma place (b: I → ℕ) (res: I → ℤ) :
   ∃ a: ℕ, ∀ i, (a:ℤ) ≡ res i [ZMOD (p i:ℤ)^b i] := by
 let M (i) := p i ^ b i
 let v i := (res i % (M i:ℤ)).toNat
 obtain ⟨a,_,ha⟩ := crt univ M v (fun i _ => pow_pos (h.pos i) _)
   (fun i _ j _ ne => ((h.cop ne).pow_left _).pow_right _)
 refine ⟨a,fun i => ?_⟩
 rw [←Int.natCast_pow]
 apply (Int.natCast_modEq_iff.mpr (ha i (mem_univ i))).trans
 have nn: (M i:ℤ) ≠ 0 := by exact_mod_cast (pow_pos (h.pos i) (b i)).ne'
 unfold v
 rw [Int.toNat_of_nonneg (Int.emod_nonneg _ nn)]
 exact Int.mod_modEq _ _

end Primes
end

section
open Finset

variable {V I: Type} [Fintype I] {p: I → ℕ} {n r: ℕ} {a: I → ℕ}

def rest (p: I → ℕ) (n: ℕ): Finset ℕ :=
 n.primeFactors \ (univ.image p)

lemma mem_rest {q: ℕ}: q ∈ rest p n ↔ q ∈ n.primeFactors ∧ ∀ i, q ≠ p i := by
 simp [rest,eq_comm]

structure Profile (r: ℕ) (p: I → ℕ) (a: I → ℕ) (n: ℕ): Prop where
 pos: 0 < n
 fixed: ∀ i, n.factorization (p i) = a i
 single: ∀ q ∈ rest p n, n.factorization q = 1
 few: (rest p n).card < colours r

lemma Profile.outside (h: Profile r p a n) {q: ℕ}
   (off: ∀ i, q ≠ p i) (pr: q.Prime) :
   n.factorization q = if q ∈ rest p n then 1 else 0 := by
 split
 · rename_i hp;exact h.single _ hp
 · rename_i hp
   exact Nat.factorization_eq_zero_of_not_dvd (fun d =>
     hp (mem_rest.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,d,h.pos.ne'⟩,off⟩))

lemma Profile.shrink {J: Type} [Fintype J] {u: I ⊕ J → ℕ} {x: I ⊕ J → ℕ}
   (h: Profile r u x n) (low: ∀ i, u (.inl i) = p i)
   (la: ∀ i, x (.inl i) = a i) (zer: ∀ j, x (.inr j) = 0)
   (pr: Primes u): Profile r p a n := by
 have sub: rest p n ⊆ rest u n := by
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

lemma fixed_product_div (pr: Primes p) (pn: 0 < n)
   (fixed: ∀ i, n.factorization (p i) = a i) :
   (∏ i, p i ^ a i) ∣ n := by
 apply prod_dvd_of_all
 · intro i _ j _ ne
   exact ((pr.cop ne).pow_left _).pow_right _
 · intro i _
   exact ((pr.prime i).pow_dvd_iff_le_factorization pn.ne').mpr (fixed i).ge

lemma residual_coprime (pr: Primes p) (pn: 0 < n)
   (fixed: ∀ i, n.factorization (p i) = a i) (b: I → ℕ) :
   (n / (∏ i, p i ^ a i)).Coprime (∏ i, p i ^ b i) := by
 have dv := fixed_product_div pr pn fixed
 have pos := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dv) pn
 apply Nat.coprime_of_dvd
 intro q pq dq dm
 obtain ⟨i,rfl⟩ := pr.locate pq dm
 have lv := (pq.pow_dvd_iff_le_factorization (k:=1) pos.ne').mp (by simpa)
 rw [Nat.factorization_div dv,Finsupp.tsub_apply,pr.prod_level,fixed] at lv
 omega

lemma profile_of_ready (pr: Primes p) (pn: 0 < n)
   (fixed: ∀ i, n.factorization (p i) = a i)
   (ready: Ready r (n / (∏ i, p i ^ a i))) :
   Profile r p a n := by
 let d := ∏ i, p i ^ a i
 have dv := fixed_product_div pr pn fixed
 have pos := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dv) pn
 have eq (q) (hq: q ∈ rest p n): (n/d).factorization q = n.factorization q := by
   obtain ⟨hq,off⟩ := mem_rest.mp hq
   have nd: ¬ q ∣ d := by
     intro dd
     obtain ⟨i,e⟩ := pr.locate (Nat.prime_of_mem_primeFactors hq) dd
     exact off i e
   rw [Nat.factorization_div dv,Finsupp.tsub_apply,Nat.factorization_eq_zero_of_not_dvd nd,
     Nat.sub_zero]
 have sub: rest p n ⊆ (n/d).primeFactors := by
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

end

section
open Finset

variable {V I: Type} [Fintype V] [Fintype I] {p: I → ℕ} {A R r: ℕ}

def Feasible (p: I → ℕ) (a: I → V → ℕ) (x: V → ℤ): Prop :=
 ∀ i, ∃ t: ℤ, ∀ v, Level (p i) (a i v) (t+x v)

lemma shift_progression (pr: Primes p) {a: I → V → ℕ} {x: V → ℤ}
   (res: I → ℤ) (extra: I → ℕ)
   (localLevel: ∀ i v, Level (p i) (a i v) (res i+x v)) (low: ℕ) :
   ∃ (t: ℕ) (n: V → ℕ) (b: I → ℕ),
   low < t ∧ (∀ v, 0 < n v ∧ (n v:ℤ) = t+x v) ∧ (∀ i, 0 < b i) ∧
     (∀ j: ℕ, ∀ i, (↑(t+(∏ k, p k ^ b k)*j): ℤ) ≡ res i [ZMOD (p i:ℤ)^extra i]) ∧
     ∀ v j i, (n v + (∏ k, p k ^ b k)*j).factorization (p i) = a i v := by
 classical
 let b := fun i => univ.sup (a i) + extra i + 1
 have lt (i v): a i v < b i := Nat.lt_succ_of_le
   ((le_sup (f:=a i) (mem_univ v)).trans (Nat.le_add_right _ _))
 let M := ∏ i, p i ^ b i
 obtain ⟨z,hz⟩ := pr.place b res
 let bound := low + univ.sup (fun v => (x v).natAbs) + 1
 let t := z+M*bound
 have tb: bound ≤ t := (Nat.le_mul_of_pos_left bound (pr.prod_pos b)).trans
   (Nat.le_add_left _ _)
 let n := fun v => ((t:ℤ)+x v).toNat
 have nv (v): 0 < n v ∧ (n v:ℤ) = t+x v := by
   have le: (x v).natAbs ≤ univ.sup (fun w => (x w).natAbs) :=
     le_sup (f:=fun w => (x w).natAbs) (mem_univ v)
   unfold bound at tb
   unfold n
   omega
 have locks (j: ℕ) (i): (↑(t+M*j):ℤ) ≡ res i [ZMOD (p i:ℤ)^b i] := by
   have hd: p i ^ b i ∣ M := dvd_prod_of_mem _ (mem_univ i)
   have hc: (t + M*j) ≡ z [MOD p i ^ b i] := by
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
 have ne: 0 < n v + M*j := Nat.add_pos_left (nv v).1 _
 apply (Level.exact_nat (pr.prime i) ne).mp
 apply (localLevel i v).transfer _ (lt i v)
 have e := (locks j i).add_right (x v)
 rw [Int.natCast_add] at e
 rw [Int.natCast_add,(nv v).2,add_right_comm]
 exact e

lemma affine_profile (pr: Primes p)
   (base: 1024*R*2^(16*R) ≤ A) (cover: ∀ q: ℕ, q.Prime → q ≤ A → ∃ i, q = p i)
   (hr: R = 2^r) (card: Fintype.card V ≤ R)
   (x: V → ℤ) (a: I → V → ℕ) (res: I → ℤ) (extra: I → ℕ)
   (localLevel: ∀ i v, Level (p i) (a i v) (res i+x v)) (low: ℕ) :
   ∃ (t: ℕ) (f: V → ℕ), low < t ∧ (∀ i, (t:ℤ) ≡ res i [ZMOD (p i:ℤ)^extra i]) ∧
     ∀ v, (f v:ℤ) = t+x v ∧ Profile r p (fun i => a i v) (f v) := by
 obtain ⟨t,n,b,tb,nv,pb,locks,fixed⟩ := shift_progression pr res extra localLevel low
 let M := ∏ k, p k ^ b k
 let N := M + univ.sup n
 let z := peak A N
 let Y := peak z (r+12)
 let F := fun v j => n v + M*j
 let fac := fun v => ∏ i, p i ^ a i v
 let g := fun v j => F v j / fac v
 have bigA: 2 ≤ A := by
   have one: 0 < R := by rw [hr];positivity
   have le := (Nat.le_mul_of_pos_right _ (by positivity: 0 < 2^(16*R))).trans base
   omega
 have nz: N ≤ z := (Nat.lt_two_pow_self (n:=N)).le.trans
   ((Nat.pow_le_pow_left bigA N).trans (Nat.pow_le_pow_right
     (by omega: 0 < A) Nat.lt_two_pow_self.le))
 have zy: z ≤ Y := peak_ge (lt_of_lt_of_le (by omega: 0 < A) (peak_ge (by omega) _)) _
 have py: 1 ≤ Y := ((show 1 ≤ A by omega).trans (peak_ge (by omega) N)).trans zy
 have pf (v j): 0 < F v j := Nat.add_pos_left (nv v).1 _
 have div (v j): fac v ∣ F v j := fixed_product_div pr (pf v j) (fixed v j)
 have cp (v j): (g v j).Coprime M := residual_coprime pr (pf v j) (fixed v j) b
 have sp (v): Sparse (Y^8) A (Y^5) (g v) := by
   constructor
   · intro i _
     exact Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (div v i)) (pf v i)
   · intro i _ q pq qa d
     obtain ⟨k,rfl⟩ := cover q pq qa
     exact pq.coprime_iff_not_dvd.mp ((cp v i).of_dvd_left d) (dvd_trans
       (dvd_pow_self _ (pb k).ne') (dvd_prod_of_mem (fun j => p j ^ b j) (mem_univ k)))
   · intro i hi
     have yn := nz.trans zy
     have nn: n v ≤ univ.sup n := le_sup (f:=n) (mem_univ v)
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
     have ri: d ∣ F v i := dvd_trans di (Nat.div_dvd_of_dvd (div v i))
     have rj: d ∣ F v j := dvd_trans dj (Nat.div_dvd_of_dvd (div v j))
     have e: F v i ≡ F v j [MOD d] := (Nat.modEq_zero_iff_dvd.mpr ri).trans
       (Nat.modEq_zero_iff_dvd.mpr rj).symm
     exact Nat.ModEq.cancel_left_of_coprime ((cp v i).of_dvd_left di).gcd_eq_one
       (Nat.ModEq.add_left_cancel' (n v) e)
 obtain ⟨j,_,all⟩ := simultaneous (N:=N) hr card base rfl rfl sp
 refine ⟨t+M*j,fun v => F v j,by omega,locks j,fun v => ⟨?_,?_⟩⟩
 · unfold F
   rw [Int.natCast_add,(nv v).2,Int.natCast_add,add_right_comm]
 · exact profile_of_ready pr (pf v j) (fixed v j) (all v)

end

section
open Finset

variable {I J: Type} {p: I → ℕ} {q: J → ℕ}

lemma Primes.join (hp: Primes p) (hq: Primes q) (ne: ∀ i j, p i ≠ q j) :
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

lemma Primes.part {K: Type} (hp: Primes p) {f: K → I} (inj: Function.Injective f) :
   Primes (fun k => p (f k)) := ⟨fun _ => hp.prime _, hp.inj.comp inj⟩

theorem fresh [Fintype I] (L: ℕ) :
   ∃ p: I → ℕ, Primes p ∧ ∀ i, L < p i := by
 classical
 have hi: {q: ℕ | q.Prime ∧ L < q}.Infinite := by
   intro fin
   obtain ⟨n,hn⟩ := fin.bddAbove
   obtain ⟨q,b,pr⟩ := Nat.exists_infinite_primes (n+L+1)
   have le := hn (show q ∈ {q: ℕ | q.Prime ∧ L < q} from ⟨pr,by omega⟩)
   omega
 let e := hi.natEmbedding
 let g := (Fintype.equivFin I).toEmbedding.trans Fin.valEmbedding
 refine ⟨fun i => (e (g i)).val,⟨fun i => (e (g i)).property.1,?_⟩,
   fun i => (e (g i)).property.2⟩
 intro i j h
 exact g.injective (e.injective (Subtype.ext h))

lemma avoid_offsets [Fintype I] {p: ℕ} (size: Fintype.card I < p) (x: I → ℤ) :
   ∃ t: ℤ, ∀ i, Level p 0 (t+x i) := by
 classical
 have pp: 0 < (p:ℤ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) size)
 let bad := fun i => ((-x i) % (p:ℤ)).toNat
 obtain ⟨a,ha,hd⟩ := exists_mem_notMem_of_card_lt_card
   (show #(univ.image bad) < #(range p) by
     rw [card_range];exact card_image_le.trans_lt (by simpa using size))
 have av := mem_range.mp ha
 refine ⟨a,fun i => Level.iff_zero.mpr ?_⟩
 intro dv
 have eq: -x i ≡ (a:ℤ) [ZMOD p] := by
   rw [Int.modEq_iff_dvd,sub_neg_eq_add]
   exact dv
 apply hd
 refine mem_image.mpr ⟨i,mem_univ i,?_⟩
 change -x i % (p:ℤ) = (a:ℤ) % p at eq
 unfold bad
 rw [eq,Int.emod_eq_of_lt (by omega) (by omega)]
 omega

variable {V: Type} [Fintype V] [Fintype I] {R r: ℕ}

theorem prescribe_fixed (pr: Primes p)
   (hr: R = 2^r) (card: Fintype.card V ≤ R)
   (cover: ∀ q: ℕ, q.Prime → q ≤ R → ∃ i, q = p i)
   (x: V → ℤ) (a: I → V → ℕ) (res: I → ℤ) (extra: I → ℕ)
   (loc: ∀ i v, Level (p i) (a i v) (res i+x v)) (low lim: ℕ) :
   ∃ (t: ℕ) (f: V → ℕ), low < t ∧ (∀ i, (t:ℤ) ≡ res i [ZMOD (p i:ℤ)^extra i]) ∧
     ∀ v, (f v:ℤ) = t+x v ∧ Profile r p (fun i => a i v) (f v) ∧
       ∀ q ∈ rest p (f v), lim < q := by
 classical
 let A := 1024*R*2^(16*R)+lim
 let S := (band 0 A) \ univ.image p
 let q := fun j: ↥S => j.val
 have qp (j: ↥S): (q j).Prime := (mem_band.mp (mem_sdiff.mp j.property).1).1
 have ne (i) (j: ↥S): p i ≠ q j := fun e =>
   (mem_sdiff.mp j.property).2 (mem_image.mpr ⟨i,mem_univ i,e⟩)
 have pq := pr.join (show Primes q from ⟨qp,Subtype.val_injective⟩) ne
 let b: I ⊕ ↥S → V → ℕ := Sum.elim a (fun _ v => 0)
 have all (k: ℕ) (pk: k.Prime) (lk: k ≤ A): ∃ i, k = Sum.elim p q i := by
   by_cases old: k ∈ univ.image p
   · obtain ⟨i,_,eq⟩ := mem_image.mp old
     exact ⟨.inl i,eq.symm⟩
   · have e: k ∈ S := mem_sdiff.mpr ⟨mem_band.mpr ⟨pk,pk.pos,lk⟩,old⟩
     exact ⟨.inr ⟨k,e⟩,rfl⟩
 have ok (j: ↥S): ∃ t: ℤ, ∀ v, Level (q j) 0 (t+x v) := by
   have size: R < q j := lt_of_not_ge fun le => by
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
   have eq: (f v).factorization (q j) = 0 := (hf v).2.fixed (.inr j)
   have lv: 1 ≤ (f v).factorization (q j) := ((qp j).pow_dvd_iff_le_factorization
     (hf v).2.pos.ne').mp (by rw [pow_one];exact Nat.dvd_of_mem_primeFactors mem)
   omega

theorem prescribe (pr: Primes p)
   (hr: R = 2^r) (card: Fintype.card V ≤ R)
   (cover: ∀ q: ℕ, q.Prime → q ≤ R → ∃ i, q = p i)
   (x: V → ℤ) (a: I → V → ℕ) (feas: Feasible p a x) (low lim: ℕ) :
   ∃ (t: ℕ) (f: V → ℕ), low < t ∧
     ∀ v, (f v:ℤ) = t+x v ∧ Profile r p (fun i => a i v) (f v) ∧
       ∀ q ∈ rest p (f v), lim < q := by
 choose res loc using feas
 obtain ⟨t,f,ht,_,done⟩ := prescribe_fixed pr hr card cover x a res (fun _ => 0) loc low lim
 exact ⟨t,f,ht,done⟩

end
end Twins

/-! ## 5. Two choices of exponent at 7 -/

namespace LatticeCounts
section

def auxLevel (h: ℕ) (mode: Bool): ℕ := (if mode then 2^h else 2^(h+1)) - 1

def sevenG (mode: Bool): ℕ := if mode then 4 else 3

def sevenRow (primitive: Bool): ℕ := if primitive then 0 else 2

def sevenWeight (mode primitive: Bool): ℕ :=
 if primitive then (if mode then 3 else 5) else 1

def oneCost (primitive: Bool): ℕ := if primitive then 1 else 0
def twoCost (mode primitive: Bool): ℕ := if primitive && !mode then 1 else 0

theorem seven_identity (h: ℕ) (mode primitive: Bool) :
   (auxLevel h mode + 1) *
       (mode.toNat + 2 * (sevenG mode + 4 - 3 * sevenRow primitive) + 1) =
     2^(h+1) * 3 * sevenWeight mode primitive := by
 have a: 0 < 2^h := by positivity
 have b: 0 < 2^(h+1) := by positivity
 cases mode <;> cases primitive <;>
   norm_num [auxLevel,sevenWeight,sevenG,sevenRow,Nat.sub_add_cancel a,Nat.sub_add_cancel b,
     pow_succ] <;> omega

theorem seven_cost (mode primitive: Bool) :
   sevenWeight mode primitive * 3^(twoCost mode primitive) =
   3^(oneCost primitive) * 5^(twoCost mode primitive) := by
 cases mode <;> cases primitive <;> decide

theorem seven_levels (mode primitive: Bool) :
   4 < mode.toNat + 2 * sevenG mode ∧
   2 * sevenRow primitive < mode.toNat + 2 * sevenG mode ∧
   3 * sevenRow primitive ≤ sevenG mode + 4 := by
 cases mode <;> cases primitive <;> decide

end

/-! ## 6. Square factors and divisors of quadratic values -/

section
open Finset

variable {D b k x y p q: ℕ}

def OnBranch (D b k x p: ℕ): Prop := D*x^2 = k*p^2 + b

lemma det_identity (u: OnBranch D b k x p) (v: OnBranch D b k y q) :
   k*(x*q)^2 + b*x^2 = k*(y*p)^2 + b*y^2 := by
 calc
   _ = (k*q^2+b)*x^2 := by ring
   _ = (k*p^2+b)*y^2 := by
     rw [← show D*y^2 = _ from v,← show D*x^2 = _ from u];ring
   _ = _ := by ring

lemma det_lt (hb: 0 < b) (u: OnBranch D b k x p)
   (v: OnBranch D b k y q) (lt: x < y): y*p < x*q := by
 apply lt_of_not_ge
 intro le
 have ha := Nat.mul_le_mul_left k (Nat.pow_le_pow_left le 2)
 have h1 := Nat.mul_lt_mul_of_pos_left (show x^2 < y^2 by nlinarith) hb
 exact (Nat.add_lt_add_of_le_of_lt ha h1).ne (det_identity u v)

lemma det_bound (pd: 0 < D) (pk: 0 < k) (px: 0 < x) (sb: 2*b ≤ x^2)
   (u: OnBranch D b k x p) (v: OnBranch D b k y q)
   (lo: x ≤ y) (hi: y ≤ 2*x): x*q - y*p ≤ 4*b := by
 have xk: x ≤ 2*k*p := by
   have one: x^2 ≤ D*x^2 := Nat.le_mul_of_pos_left _ pd
   have two: x^2 ≤ 2*k*p^2 := by unfold OnBranch at u;linarith
   have three: x^2 ≤ (2*k*p)^2 := two.trans (by
     rw [mul_pow]
     exact Nat.mul_le_mul_right _ (by nlinarith))
   exact (Nat.pow_le_pow_iff_left (by decide: 2 ≠ 0)).mp three
 by_cases le: x*q ≤ y*p
 · omega
 let a := x*q - y*p
 have eq: x*q = a + y*p := (Nat.sub_add_cancel (by omega: y*p ≤ x*q)).symm
 have det := det_identity u v
 rw [eq] at det
 have step: a*(y*(2*k*p)) ≤ b*y^2 := by
   nlinarith only [det,Nat.zero_le (k*a^2),Nat.zero_le (b*x^2)]
 apply le_of_mul_le_mul_right _ (show 0 < y*x from Nat.mul_pos (px.trans_le lo) px)
 calc
   _ ≤ a*(y*(2*k*p)) := Nat.mul_le_mul_left a (Nat.mul_le_mul_left y xk)
   _ ≤ b*y^2 := step
   _ = b*(y*y) := by rw [sq]
   _ ≤ b*(y*(2*x)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left y hi)
   _ ≤ _ := by nlinarith only [Nat.zero_le (b*y*x)]

lemma det_inj {z r: ℕ} (px: 0 < x) (hb: 0 < b) (pk: 0 < k)
   (u: OnBranch D b k x p) (v: OnBranch D b k y q) (w: OnBranch D b k z r)
   (lo: x ≤ y) (lt: y < z): x*q - y*p < x*r - z*p := by
 have ge: y*p ≤ x*q := by
   rcases lo.eq_or_lt with e|l
   · subst y
     have h := det_identity u v
     have same := mul_left_cancel₀ pk.ne' (Nat.add_right_cancel h)
     exact (Nat.pow_le_pow_iff_left (by decide: 2 ≠ 0)).mp same.ge
   · exact (det_lt hb u v l).le
 have h := Nat.mul_lt_mul_of_pos_left (det_lt hb v w lt) px
 have step: y*(x*q+z*p) < y*(x*r+y*p) := by
   obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le lt.le
   subst z
   linarith only [h,Nat.mul_le_mul_left c ge]
 have := lt_of_mul_lt_mul_left step (Nat.zero_le y)
 omega

end

section
open Finset

variable {D b k W Y: ℕ} {x f: ℕ → ℕ}

lemma branch_size (pd: 0 < D) (pb: 0 < b) (pk: 0 < k)
   (s: Finset ℕ) (hp: ∀ i ∈ s, ∃ p, OnBranch D b k (x i) p)
   (inc: StrictMono x) (big: ∀ i ∈ s, 0 < x i ∧ 2*b ≤ x i ^ 2)
   (ratio: ∀ i ∈ s, ∀ j ∈ s, x j ≤ 2*x i) :
   s.card ≤ 4*b+1 := by
 classical
 rcases s.eq_empty_or_nonempty with e|ex
 · simp [e]
 let m := s.min' ex
 have hm: m ∈ s := min'_mem s ex
 choose! p hp using hp
 let det := fun i => x m * p i - x i * p m
 have mi (i) (hi: i ∈ s): x m ≤ x i := inc.monotone (min'_le s _ hi)
 have mono: StrictMonoOn det (↑s: Set ℕ) := by
   intro i hi j hj hij
   exact det_inj (big m hm).1 pb pk (hp _ hm) (hp i hi) (hp j hj) (mi i hi) (inc hij)
 rw [←card_range (4*b+1)]
 refine card_le_card_of_injOn det ?_ mono.injOn
 intro i hi
 exact mem_range.mpr (Nat.lt_succ_of_le (det_bound pd pk (big _ hm).1 (big _ hm).2
   (hp _ hm) (hp _ hi) (mi _ hi) (ratio _ hm _ hi)))

def raw (D b x: ℕ) := if b = 0 then x else D*x^2 - b

structure Window (W Y D b: ℕ) (x f: ℕ → ℕ): Prop where
 positive: 0 < D
 tiny: 4*b + 1 ≤ Y
 inc: StrictMono x
 big: ∀ i < W, 0 < x i ∧ 2*b ≤ x i ^ 2
 ratio: ∀ i < W, ∀ j < W, x j ≤ 2*x i
 top: ∀ i < W, x i ≤ Y^9 ∧ D*x i^2 ≤ Y^18
 pos: ∀ i < W, 0 < f i
 div: ∀ i < W, f i ∣ raw D b (x i)

lemma Window.fit (h: Window W Y D b x f) {i: ℕ} (hi: i < W) :
   b < D*x i^2 := by
 have pos := (h.big i hi).1
 have lower := Nat.le_mul_of_pos_left (x i ^2) h.positive
 have pp: 0 < x i ^ 2 := by positivity
 have := (h.big i hi).2
 omega

lemma Window.large (h: Window W Y D b x f) :
   ∃ L: Finset ℕ, L.card ≤ Y^7 ∧
     ∀ i < W, ∀ p: ℕ, Y^6 < p → p*p ∣ f i → i ∈ L := by
 classical
 have py: 1 ≤ Y := by have := h.tiny;omega
 by_cases bz: b = 0
 · subst b
   refine ⟨∅,by simp,?_⟩
   intro i hi p hp dvd
   have dd: p*p ∣ x i := by simpa [raw] using dvd_trans dvd (h.div i hi)
   have q := (Nat.le_of_dvd (h.big i hi).1 dd).trans (h.top i hi).1
   have a := Nat.pow_le_pow_right py (by decide: 9 ≤ 6+6)
   rw [pow_add] at a
   exact ((q.trans a).not_gt (Nat.mul_self_lt_mul_self hp)).elim
 let S := fun a => {i ∈ range W | ∃ p, OnBranch D b a (x i) p}
 refine ⟨(Ico 1 (Y^6+1)).biUnion S,?_,?_⟩
 · have one (a) (ha: a ∈ Ico 1 (Y^6+1)): (S a).card ≤ Y := by
     have sub (i) (hi: i ∈ S a) := mem_range.mp (mem_filter.mp hi).1
     exact (branch_size h.positive (Nat.pos_of_ne_zero bz) (mem_Ico.mp ha).1
       (S a) (fun i hi => (mem_filter.mp hi).2) h.inc
       (fun i hi => h.big i (sub _ hi)) (fun i hi j hj =>
         h.ratio _ (sub _ hi) _ (sub _ hj))).trans h.tiny
   refine card_biUnion_le.trans ((sum_le_sum one).trans ?_)
   simp [Nat.card_Ico,pow_succ Y 6]
 intro i hi p hp dvd
 have dd: p*p ∣ D*x i^2 - b := by simpa [raw,bz] using dvd_trans dvd (h.div i hi)
 obtain ⟨a,ha⟩ := dd
 have pa: 0 < a := Nat.pos_of_ne_zero (by
   intro e
   rw [e,mul_zero] at ha
   exact (Nat.sub_pos_of_lt (h.fit hi)).ne' ha)
 have cap: a ≤ Y^6 := by
   apply le_of_mul_le_mul_right _ (show 0 < Y^6*Y^6 by positivity)
   calc
     _ ≤ a*(p*p) := Nat.mul_le_mul_left _ (Nat.mul_self_le_mul_self hp.le)
     _ = D*x i^2 - b := by rw [mul_comm,←ha]
     _ ≤ Y^18 := (Nat.sub_le ..).trans (h.top i hi).2
     _ = _ := by rw [←pow_add,←pow_add]
 refine mem_biUnion.mpr ⟨a,mem_Ico.mpr ⟨pa,by omega⟩,mem_filter.mpr ⟨mem_range.mpr hi,p,?_⟩⟩
 unfold OnBranch
 rw [sq p,mul_comm a,←ha,Nat.sub_add_cancel (h.fit hi).le]

end

section
open Finset Twins

def classes (W d: ℕ) (f: ℕ → ℕ): Finset ℕ :=
 ({i ∈ range W | d ∣ f i}).image (fun i => i % d)

variable {W d p a b: ℕ} {f: ℕ → ℕ}

lemma classes.mem {i: ℕ} (hi: i < W) (dv: d ∣ f i): i % d ∈ classes W d f :=
 mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,dv⟩,rfl⟩

lemma classes.lt (pd: 0 < d) {i: ℕ} (hi: i ∈ classes W d f): i < d := by
 obtain ⟨i,_,rfl⟩ := mem_image.mp hi
 exact Nat.mod_lt _ pd

lemma classes.down (le: p ∣ d) {i: ℕ} (hi: i ∈ classes W d f): i%p ∈ classes W p f := by
 obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
 obtain ⟨hw,dv⟩ := mem_filter.mp hj
 rw [show j%d%p = j%p from (Nat.mod_modEq j d).of_dvd le]
 exact classes.mem (mem_range.mp hw) (dvd_trans le dv)

lemma agree_mod {d: ℕ} (sf: Squarefree d)
   (h: ∀ p ∈ d.primeFactors, a ≡ b [MOD p]): a ≡ b [MOD d] := by
 wlog le: a ≤ b generalizing a b
 · exact (this (fun p hp => (h p hp).symm) (by omega)).symm
 rw [Nat.modEq_iff_dvd' le,←Nat.prod_primeFactors_of_squarefree sf]
 refine prod_dvd_of_all ?_ (fun p hp => (Nat.modEq_iff_dvd' le).mp (h p hp))
 intro p hp q hq ne
 exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
   (Nat.prime_of_mem_primeFactors hq)).mpr ne

lemma classes.bound (sf: Squarefree d) (atprimes: ∀ p ∈ d.primeFactors,
   (classes W p f).card ≤ 2): (classes W d f).card ≤ 2^d.primeFactors.card := by
 let π: ↥(classes W d f) → ((p: ↥d.primeFactors) → ↥(classes W p f)) :=
   fun i p => ⟨i.val%p.val,classes.down (Nat.dvd_of_mem_primeFactors p.property) i.property⟩
 have inj: Function.Injective π := by
   intro i j e
   have pos := Nat.pos_of_ne_zero sf.ne_zero
   refine Subtype.ext (Nat.ModEq.eq_of_lt_of_lt ?_
     (classes.lt pos i.property) (classes.lt pos j.property))
   exact agree_mod sf (fun p hp => congrArg Subtype.val (congrFun e ⟨p,hp⟩))
 have lim := Fintype.card_le_of_injective π inj
 rw [Fintype.card_coe,Fintype.card_pi] at lim
 refine lim.trans (le_trans (b:=∏ _p: ↥d.primeFactors, (2:ℕ)) ?_ ?_)
 · apply prod_le_prod'
   intro q _
   rw [Fintype.card_coe]
   exact atprimes q q.property
 · simp

lemma two_roots (pp: p.Prime) (odd: ¬ p ∣ 2) (pa: ¬ p ∣ a)
   (eq: a^2 ≡ b^2 [MOD p^d]): a ≡ b [MOD p^d] ∨ p^d ∣ a + b := by
 have one {u v: ℕ} (uv: u ≤ v) (e: u^2 ≡ v^2 [MOD p^d]) (nz: ¬ p ∣ u) :
     u ≡ v [MOD p^d] ∨ p^d ∣ v+u := by
   have h := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left uv 2)).mp e
   rw [Nat.sq_sub_sq] at h
   by_cases t: p ∣ v + u
   · have n: ¬p ∣ v-u := by
       intro g
       have dv: p ∣ 2*u := by
         rw [show 2*u = (v+u)-(v-u) by omega]
         exact Nat.dvd_sub t g
       exact (pp.dvd_or_dvd dv).elim odd nz
     exact Or.inr (((pp.coprime_iff_not_dvd.mpr n).pow_left d).dvd_of_dvd_mul_right h)
   · exact Or.inl ((Nat.modEq_iff_dvd' uv).mpr
       (((pp.coprime_iff_not_dvd.mpr t).pow_left d).dvd_of_dvd_mul_left h))
 rcases le_total a b with le|le
 · rw [add_comm a b]
   exact one le eq pa
 by_cases dz: d = 0
 · subst d
   right
   simp
 have pb: ¬ p ∣ b := by
   intro hb
   exact pa (pp.dvd_of_dvd_pow ((eq.dvd_iff (dvd_pow_self _ dz)).mpr (dvd_pow hb (by decide: 2 ≠ 0))))
 exact (one le eq.symm pb).imp Nat.ModEq.symm id

end

section
open Finset Twins

variable {W d p a b Y D: ℕ} {f x: ℕ → ℕ}

lemma classes.at_most_two
   (lift: ∀ i < W, ∀ j < W, x i ≡ x j [MOD d] → i ≡ j [MOD d])
   (choices: ∀ i < W, d ∣ f i → ∀ j < W, d ∣ f j →
     x i ≡ x j [MOD d] ∨ d ∣ x i + x j): (classes W d f).card ≤ 2 := by
 let S := classes W d f
 rcases S.eq_empty_or_nonempty with no|yes
 · change S.card ≤ 2
   simp [no]
 obtain ⟨r,hr⟩ := yes
 obtain ⟨i,ih,rfl⟩ := mem_image.mp hr
 obtain ⟨hi,di⟩ := mem_filter.mp ih
 have alt {j} (hj: j < W) (dj: d ∣ f j) (ne: j%d ≠ i%d): x i + x j ≡ 0 [MOD d] := by
   apply Nat.modEq_zero_iff_dvd.mpr
   exact (choices i (mem_range.mp hi) di j hj dj).resolve_left fun c =>
     ne (lift j hj i (mem_range.mp hi) c.symm)
 have two: (S.erase (i%d)).card ≤ 1 := by
   refine card_le_one.mpr ?_
   intro u hu v hv
   obtain ⟨nu,hu⟩ := mem_erase.mp hu
   obtain ⟨nv,hv⟩ := mem_erase.mp hv
   obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
   obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
   obtain ⟨hj,dj⟩ := mem_filter.mp hj
   obtain ⟨hk,dk⟩ := mem_filter.mp hk
   have jw := mem_range.mp hj
   have kw := mem_range.mp hk
   exact lift j jw k kw (Nat.ModEq.add_left_cancel' (x i)
     ((alt jw dj nu).trans (alt kw dk nv).symm))
 rw [card_erase_of_mem (show i%d ∈ S from classes.mem (mem_range.mp hi) di)] at two
 change S.card ≤ 2
 omega

lemma Window.roots (h: Window W Y D b x f) (pr: p.Prime) (odd: ¬p ∣ 2)
   (unitD: ¬p ∣ D) (unitB: b ≠ 0 → ¬p ∣ b) (a: ℕ) (pa: a ≠ 0)
   (lift: ∀ i < W, ∀ j < W, x i ≡ x j [MOD p^a] → i ≡ j [MOD p^a]) :
   (classes W (p^a) f).card ≤ 2 := by
 apply classes.at_most_two lift
 intro i hi di j hj dj
 have u := dvd_trans di (h.div i hi)
 have v := dvd_trans dj (h.div j hj)
 by_cases bz: b = 0
 · simp only [raw,bz,if_true] at u v
   exact Or.inl ((Nat.modEq_zero_iff_dvd.mpr u).trans (Nat.modEq_zero_iff_dvd.mpr v).symm)
 simp only [raw,if_neg bz] at u v
 have fi := (Nat.modEq_iff_dvd' (h.fit hi).le).mpr u
 have fj := (Nat.modEq_iff_dvd' (h.fit hj).le).mpr v
 have ni: ¬ p ∣ x i := by
   intro dv
   exact unitB bz ((fi.dvd_iff (dvd_pow_self _ pa)).mpr
     (dvd_mul_of_dvd_right (dvd_pow dv (by decide: 2 ≠ 0)) _))
 exact two_roots pr odd ni
   (Nat.ModEq.cancel_left_of_coprime ((pr.coprime_iff_not_dvd.mpr unitD).pow_left a).gcd_eq_one
     (fi.symm.trans fj))

lemma single_class_count (W d a: ℕ) :
   #{i ∈ range W | i ≡ a [MOD d]} ≤ W/d+1 := by
 rw [←card_range (W/d+1)]
 refine card_le_card_of_injOn (fun i => i / d) ?_ ?_
 · intro i hi
   exact mem_range.mpr (Nat.lt_succ_of_le
     (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
 intro i hi j hj e
 have md: i%d = j%d := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
 change i / d = j / d at e
 have h := Nat.div_add_mod i d
 rw [md,e,Nat.div_add_mod] at h
 exact h.symm

lemma classes.cover {S: Finset ℕ} (hw: S ⊆ range W) (d: ℕ) (f: ℕ → ℕ) :
   {i ∈ S | d ∣ f i} ⊆ (classes W d f).biUnion
     (fun a => {i ∈ S | i ≡ a [MOD d]}) := by
 intro i hi
 obtain ⟨hi,dv⟩ := mem_filter.mp hi
 exact mem_biUnion.mpr ⟨i%d,classes.mem (mem_range.mp (hw hi)) dv,
   mem_filter.mpr ⟨hi,(Nat.mod_modEq ..).symm⟩⟩

lemma classes.hit (h: (classes W d f).card ≤ 2) :
   #{i ∈ range W | d ∣ f i} ≤ 2*(W/d+1) := by
 calc
   _ ≤ _ := (card_le_card (classes.cover (Subset.refl (range W)) d f)).trans card_biUnion_le
   _ ≤ ∑ _a ∈ classes W d f, (W/d+1) :=
     sum_le_sum (fun a _ => single_class_count W d a)
   _ ≤ _ := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ h

end

section
open Finset Twins

lemma short_group {n B t: ℕ} (pn: 0 < n) (hb: n ≤ B^6)
   (large: 6*t ≤ n.primeFactors.card) :
   ∃ s: Finset ℕ, s ⊆ n.primeFactors ∧ s.card = t ∧ ∏ p ∈ s, p ≤ B := by
 classical
 obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
   (show Fintype.card (Fin 6 × Fin t) ≤ Fintype.card ↥n.primeFactors by simpa using large)
 let f := fun a => (i a).val
 have inj: Function.Injective f := fun _ _ e => i.injective (Subtype.ext e)
 have dv: (∏ a, f a) ∣ n := by
   rw [←prod_image (f:=fun p: ℕ => p) (g:=f) inj.injOn]
   exact dvd_trans (prod_dvd_prod_of_subset _ n.primeFactors id
     (image_subset_iff.mpr fun a _ => (i a).property)) (Nat.prod_primeFactors_dvd n)
 have total := (Nat.le_of_dvd pn dv).trans hb
 rw [Fintype.prod_prod_type] at total
 have ex: ∃ j, (∏ k, f (j,k)) ≤ B := by
   by_contra! gt
   have lim: (B+1)^6 ≤ B^6 := by
     refine le_trans (b:=∏ _j: Fin 6, (B+1)) (by simp) ?_
     exact (prod_le_prod' (fun (j: Fin 6) _ => show B+1 ≤ (∏ k, f (j,k)) from gt j)).trans total
   have := (Nat.pow_le_pow_iff_left (by decide: 6 ≠ 0)).mp lim
   omega
 obtain ⟨j,jh⟩ := ex
 let g := fun k => f (j,k)
 have gi: Function.Injective g := fun _ _ e => (Prod.mk.inj (inj e)).2
 refine ⟨univ.image g,image_subset_iff.mpr (fun k _ => (i (j,k)).property),?_,?_⟩
 · rw [card_image_of_injective _ gi,card_univ,Fintype.card_fin]
 · rw [prod_image gi.injOn]
   exact jh

lemma many_short {n B t: ℕ} (pn: 0 < n) (hb: n ≤ B^6)
   (large: 6*t ≤ n.primeFactors.card) :
   2^t ≤ #{d ∈ Ico 1 (B+1) | d ∣ n} := by
 obtain ⟨s,sub,sz,lim⟩ := short_group pn hb large
 have div (a: Finset ℕ) (ha: a ⊆ s) :
     (∏ p ∈ a, p) ∣ n := dvd_trans (prod_dvd_prod_of_subset _ _ id (ha.trans sub))
       (Nat.prod_primeFactors_dvd n)
 have inv (a: Finset ℕ) (ha: a ∈ s.powerset): (∏ p ∈ a, p).primeFactors = a :=
   Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (sub (mem_powerset.mp ha hp))
 rw [←sz,←card_powerset]
 apply card_le_card_of_injOn (fun a => ∏ p ∈ a, p)
 · intro a ha
   have dvd := div a (mem_powerset.mp ha)
   have le := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (div s (Subset.refl _)) pn)
     (prod_dvd_prod_of_subset a s id (mem_powerset.mp ha))
   exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos dvd pn,
     Nat.lt_succ_of_le (le.trans lim)⟩,dvd⟩
 · intro a ha b hb e
   exact (inv a ha).symm.trans ((congrArg Nat.primeFactors e).trans (inv b hb))

lemma two_weight {z j B: ℕ} (hz: 2 ≤ z) (hb: B ≤ peak z j)
   (s: Finset ℕ)
   (hs: ∀ d ∈ s, Squarefree d ∧ d ≤ B ∧ ∀ p ∈ d.primeFactors, z < p) :
   ∑ d ∈ s, (2:ℝ)^d.primeFactors.card/d ≤ (2:ℝ)^(16*j) := by
 let P := (Ioc z B).filter Nat.Prime
 have cond (p) (hp: p ∈ P): p.Prime ∧ z < p ∧ p ≤ peak z j := by
   obtain ⟨h,pr⟩ := mem_filter.mp hp
   exact ⟨pr,(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans hb⟩
 have sub: s.image Nat.primeFactors ⊆ P.powerset := by
   intro t ht
   obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
   apply mem_powerset.mpr
   intro p hp
   obtain ⟨sf,lim,rough⟩ := hs d hd
   exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨rough p hp,
     (Nat.le_of_dvd (Nat.pos_of_ne_zero sf.ne_zero) (Nat.dvd_of_mem_primeFactors hp)).trans lim⟩,
     Nat.prime_of_mem_primeFactors hp⟩
 have inject: Set.InjOn Nat.primeFactors s := by
   intro i hi j hj e
   exact (Nat.prod_primeFactors_of_squarefree (hs i hi).1).symm.trans
     (e ▸ Nat.prod_primeFactors_of_squarefree (hs j hj).1)
 have bd: ∑ i ∈ P, 2/(i:ℝ) ≤ (↑(8*j):ℝ) := by
   simp_rw [show ∀ i: ℕ, (2:ℝ)/i=2*(1/i) by intro i;ring,←mul_sum]
   push_cast
   linarith [across_squares hz j P cond]
 calc
   _ = ∑ t ∈ s.image Nat.primeFactors, ∏ p ∈ t, (2/(p:ℝ)) := by
     rw [sum_image inject]
     refine sum_congr rfl ?_
     intro d hd
     rw [prod_div_distrib,prod_const]
     have key := congrArg (Nat.cast: ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree (hs d hd).1).symm
     rw [Nat.cast_prod] at key
     rw [key]
   _ ≤ ∑ t ∈ P.powerset, ∏ p ∈ t, (2/(p:ℝ)) :=
     sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => prod_nonneg (fun _ _ => by positivity))
   _ ≤ _ := by
     rw [← prod_one_add]
     simpa only [show 2*(8*j)=16*j by ring] using
       product_bound (fun i (_: i ∈ P) => by positivity) bd

end

section
open Finset Twins

structure Thin (Y A: ℕ) (f: ℕ → ℕ): Prop where
 pos: ∀ i < Y^8, 0 < f i
 small: ∀ i < Y^8, ∀ p: ℕ, p.Prime → p ≤ A → ¬p ∣ f i
 bound: ∀ i < Y^8, f i ≤ (Y^3)^6
 roots: ∀ p: ℕ, p.Prime → ∀ a: ℕ, a ≠ 0 → (classes (Y^8) (p^a) f).card ≤ 2
 large: ∃ L: Finset ℕ, L.card ≤ Y^7 ∧
   ∀ i < Y^8, ∀ p: ℕ, Y^6 < p → p*p ∣ f i → i ∈ L

variable {Y A z: ℕ} {f x: ℕ → ℕ} {u: ℝ} {S: Finset ℕ}

lemma Window.thin {D b: ℕ} (h: Window (Y^8) Y D b x f)
   (small: ∀ i < Y^8, ∀ p: ℕ, p.Prime → p ≤ A → ¬p ∣ f i)
   (good: ∀ p: ℕ, p.Prime → A < p → ¬p ∣ 2 ∧ ¬p ∣ D ∧ (b ≠ 0 → ¬p ∣ b) ∧
     ∀ a: ℕ, ∀ i < Y^8, ∀ j < Y^8, x i ≡ x j [MOD p^a] → i ≡ j [MOD p^a]) :
   Thin Y A f := by
 refine ⟨h.pos,small,?_,?_,h.large⟩
 · intro i hi
   have py: 0 < Y := by have := h.tiny;omega
   rw [←pow_mul]
   refine (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (dvd_refl _) (show 0 < raw D b (x i) by
     unfold raw
     split
     · exact (h.big i hi).1
     · exact Nat.sub_pos_of_lt (h.fit hi))) (h.div i hi)).trans ?_
   unfold raw
   split
   · exact (h.top i hi).1.trans (Nat.pow_le_pow_right py (by decide))
   · exact (Nat.sub_le ..).trans (h.top i hi).2
 intro p pp a pa
 by_cases ap: A < p
 · obtain ⟨o,u,v,l⟩ := good p pp ap
   exact h.roots pp o u v a pa (l a)
 have e: classes (Y^8) (p^a) f = ∅ := by
   apply eq_empty_iff_forall_notMem.mpr
   intro j hj
   obtain ⟨i,hi,_⟩ := mem_image.mp hj
   obtain ⟨hi,dv⟩ := mem_filter.mp hi
   exact small i (mem_range.mp hi) p pp (by omega) (dvd_trans (dvd_pow_self p pa) dv)
 rw [e,card_empty]
 exact Nat.zero_le _

lemma Thin.squares (h: Thin Y A f) (hz: 0 < z) (hs: S ⊆ range (Y^8))
   (rough: ∀ i ∈ S, ∀ p ∈ (f i).primeFactors, z < p) :
   #{i ∈ S | ¬ Squarefree (f i)} ≤ 2*(Y^8/z + Y^6) + Y^7 := by
 obtain ⟨L,lim,covers⟩ := h.large
 let P := (Ico (z+1) (Y^6+1)).filter Nat.Prime
 let bad := fun p => {i ∈ range (Y^8) | p*p ∣ f i}
 have sub: {i ∈ S | ¬ Squarefree (f i)} ⊆ (P.biUnion bad) ∪ L := by
   intro i hi
   obtain ⟨hi,ns⟩ := mem_filter.mp hi
   have iw := mem_range.mp (hs hi)
   rw [Nat.squarefree_iff_prime_squarefree] at ns
   push Not at ns
   obtain ⟨p,pr,dv⟩ := ns
   by_cases l: Y^6 < p
   · exact mem_union_right _ (covers i iw p l dv)
   have zp := rough i hi p (Nat.mem_primeFactors.mpr ⟨pr,
     dvd_trans (dvd_mul_right p p) dv,(h.pos i iw).ne'⟩)
   exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_filter.mpr
     ⟨mem_Ico.mpr ⟨zp,by omega⟩,pr⟩,mem_filter.mpr ⟨hs hi,dv⟩⟩)
 refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add ?_ lim))
 calc
   _ ≤ _ := card_biUnion_le
   _ ≤ ∑ p ∈ P, 2*(Y^8/(p*p)+1) := by
     apply sum_le_sum
     intro p hp
     apply classes.hit
     rw [←sq]
     exact h.roots _ (mem_filter.mp hp).2 2 (by decide)
   _ ≤ ∑ p ∈ Ico (z+1) (Y^6+1), 2*(Y^8/(p*p)+1) :=
     sum_le_sum_of_subset (filter_subset _ _)
   _ ≤ _ := by
     rw [←mul_sum,sum_add_distrib]
     exact Nat.mul_le_mul_left _ (Nat.add_le_add (sum_square_tail _ _ _ hz)
       (by simp [Nat.card_Ico]))

lemma Thin.few (h: Thin Y A f) (hs: Sifted (Y^8) z S u Y)
   {d: ℕ} (sf: Squarefree d) (hpf: ∀ p ∈ d.primeFactors, z < p) (nu: 0 ≤ u) :
   (#{i ∈ S | d ∣ f i}:ℝ) ≤ (2:ℝ)^d.primeFactors.card *
     ((↑(Y^8:ℕ):ℝ)*u/d + Y) := by
 have bound := classes.bound (W:=Y^8) (f:=f) sf (fun p hp => by
   simpa using h.roots p (Nat.prime_of_mem_primeFactors hp) 1 (by decide))
 let L := classes (Y^8) d f
 have q := (card_le_card (classes.cover hs.1 d f)).trans card_biUnion_le
 refine (Nat.cast_le.mpr q).trans ?_
 rw [Nat.cast_sum]
 calc
   _ ≤ ∑ _a ∈ L, ((↑(Y^8:ℕ):ℝ)*u/d+Y) :=
     sum_le_sum fun a _ => hs.2.2 d a (Nat.pos_of_ne_zero sf.ne_zero) hpf
   _ ≤ _ := by
     rw [sum_const,nsmul_eq_mul]
     apply mul_le_mul_of_nonneg_right _ (by positivity)
     exact_mod_cast bound

end

section
open Finset Twins

variable {Y A z t j: ℕ} {f: ℕ → ℕ} {u: ℝ} {S: Finset ℕ}

lemma Thin.numerous (h: Thin Y A f) (hs: Sifted (Y^8) z S u Y)
   (nu: 0 ≤ u) (hz: 2 ≤ z) (pb: Y^3 ≤ peak z j)
   (rough: ∀ i ∈ S, ∀ p ∈ (f i).primeFactors, z < p)
   (T: Finset ℕ) (sub: T ⊆ S)
   (many: ∀ i ∈ T, Squarefree (f i) ∧ 6*t ≤ (f i).primeFactors.card) :
   (T.card:ℝ)*2^t ≤ (↑(Y^8:ℕ):ℝ)*u*2^(16*j)+(↑(Y^7:ℕ):ℝ) := by
 classical
 let D := {d ∈ Ico 1 (Y^3+1) | Squarefree d ∧ ∀ p ∈ d.primeFactors, z < p}
 have ht (i) (hi: i ∈ T): 2^t ≤ #{d ∈ D | d ∣ f i} := by
   have iw := mem_range.mp (hs.1 (sub hi))
   have pi := h.pos i iw
   refine (many_short pi (h.bound i iw) (many i hi).2).trans (card_le_card ?_)
   intro d hd
   obtain ⟨hd,dvd⟩ := mem_filter.mp hd
   exact mem_filter.mpr ⟨mem_filter.mpr ⟨hd,(many i hi).1.squarefree_of_dvd dvd,
     fun p hp => rough i (sub hi) p (Nat.primeFactors_mono dvd pi.ne' hp)⟩,dvd⟩
 have data (d) (hd: d ∈ D): Squarefree d ∧ d ≤ Y^3 ∧ ∀ p ∈ d.primeFactors, z < p := by
   obtain ⟨hd,sdf,hdp⟩ := mem_filter.mp hd
   exact ⟨sdf,Nat.le_of_lt_succ (mem_Ico.mp hd).2,hdp⟩
 have cost := two_weight hz pb D data
 have size: D.card ≤ Y^3 := by simpa [Nat.card_Ico] using
   (card_le_card (show D ⊆ Ico 1 (Y^3+1) from filter_subset _ _))
 have count: T.card * 2^t ≤ ∑ d ∈ D, #{i ∈ S | d ∣ f i} := by
   calc
     _ = ∑ _i ∈ T, 2^t := by simp
     _ ≤ ∑ i ∈ T, #{d ∈ D | d ∣ f i} := sum_le_sum ht
     _ = ∑ d ∈ D, #{i ∈ T | d ∣ f i} := by
       simp only [card_filter]
       rw [sum_comm]
     _ ≤ _ := sum_le_sum fun d _ => card_le_card (filter_subset_filter _ sub)
 have rem: ∑ d ∈ D, (2:ℝ)^d.primeFactors.card * Y ≤ (↑(Y^7:ℕ):ℝ) := by
   have bound (d) (hd: d ∈ D): 2^d.primeFactors.card ≤ Y^3 := by
     have le := prod_le_prod' (s:=d.primeFactors) (f:=fun _ => 2) (g:=id)
       (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
     rw [prod_const] at le
     exact le.trans ((Nat.prod_primeFactors_of_squarefree (data d hd).1).le.trans
       (data d hd).2.1)
   have v: ∑ d ∈ D, 2^d.primeFactors.card * Y ≤ Y^7 := by
     refine (sum_le_sum (fun d hd => Nat.mul_le_mul_right Y (bound d hd))).trans ?_
     rw [sum_const,smul_eq_mul]
     exact (Nat.mul_le_mul_right _ size).trans (by rw [←mul_assoc,←pow_add,←pow_succ])
   exact_mod_cast v
 calc
   _ ≤ ∑ d ∈ D, (#{i ∈ S | d ∣ f i}:ℝ) := by exact_mod_cast count
   _ ≤ ∑ d ∈ D, (2:ℝ)^d.primeFactors.card * ((↑(Y^8:ℕ):ℝ)*u/d+Y) :=
     sum_le_sum fun d hd => h.few hs (data d hd).1 (data d hd).2.2 nu
   _ ≤ _ := by
     simp_rw [mul_add,sum_add_distrib,show ∀ d: ℕ,
       (2:ℝ)^d.primeFactors.card * ((↑(Y^8:ℕ):ℝ)*u/d) =
       (↑(Y^8:ℕ):ℝ)*u*(2^d.primeFactors.card/d) by intro d;ring]
     rw [←mul_sum]
     exact add_le_add (mul_le_mul_of_nonneg_left cost (by positivity)) rem

end

section
open Finset Twins

def budget (r: ℕ) := 16*r+300
lemma budget_eq (r: ℕ): colours (budget r) = 256*(r+20) := by unfold colours budget;omega

lemma ample {r R: ℕ} (hr: R = 2^r) :
   64*(R:ℝ)*(2:ℝ)^(16*(r+14)) ≤ (2:ℝ)^(32*(r+20)) := by
 rw [hr,Nat.cast_pow,Nat.cast_ofNat,show (64:ℝ) = 2^6 by norm_num,←pow_add,←pow_add]
 exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma finish_many {X E R b K L: ℝ}
   (pr: 0 ≤ R) (pb: 0 ≤ b) (pk: 0 < K) (cap: 64*R*K ≤ L)
   (many: b*L ≤ X*K+E) (small: E ≤ X*K): 16*R*b ≤ X := by
 apply le_of_mul_le_mul_right _ (by positivity: (0:ℝ)<2*K)
 linarith [mul_le_mul_of_nonneg_left cap pb,show 0 ≤ R*b*K by positivity]

lemma joint_losses {Y z r R a b: ℕ} {u: ℝ} (hr: R = 2^r)
   (hz: 2 ≤ z) (zy: z ≤ Y) (lo: 1024*R ≤ (z:ℝ)*u)
   (sq: a ≤ 2*(Y^8/z+Y^6)+Y^7)
   (many: (b:ℝ)*2^(32*(r+20)) ≤ (↑(Y^8:ℕ):ℝ)*u*2^(16*(r+14))+(↑(Y^7:ℕ):ℝ)) :
   8*(R:ℝ)*(↑a+↑b) ≤ (↑(Y^8:ℕ):ℝ)*u := by
 have pr: (1:ℝ) ≤ R := by rw [hr,Nat.cast_pow,Nat.cast_ofNat];exact one_le_pow₀ (by norm_num)
 have pz: 0 < (z:ℝ) := by exact_mod_cast (by omega: 0 < z)
 have nu: 0 ≤ u := nonneg_of_mul_nonneg_right (le_trans (by positivity) lo) pz
 let W := Y^8
 have one: (↑(Y^7:ℕ):ℝ) ≤ (W:ℝ)/z := by
   rw [le_div_iff₀ pz]
   have bd: Y^7*z ≤ W := (Nat.mul_le_mul_left _ zy).trans (by rw [← pow_succ])
   exact_mod_cast bd
 have main: 1024*R*((W:ℝ)/z) ≤ (W:ℝ)*u := by
   rw [←mul_div_assoc,div_le_iff₀ pz]
   linarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) W)]
 have cheap: (W:ℝ)/z ≤ W*u := by
   exact (le_mul_of_one_le_left (by positivity) (by linarith: (1:ℝ) ≤ 1024*R)).trans main
 have small: (a:ℝ) ≤ 5*((W:ℝ)/z) := by
   have eq: (a:ℝ) ≤ 2*((↑(W/z):ℝ)+(↑(Y^6: ℕ):ℝ))+(↑(Y^7:ℕ):ℝ) := by exact_mod_cast sq
   have hd: (↑(W/z):ℝ) ≤ (W:ℝ)/z := (le_div_iff₀ pz).mpr (by exact_mod_cast Nat.div_mul_le_self W z)
   have le: (↑(Y^6:ℕ):ℝ) ≤ (↑(Y^7:ℕ):ℝ) := by
     exact_mod_cast Nat.pow_le_pow_right (by omega: 0 < Y) (by decide: 6 ≤ 7)
   linarith
 have fa: 16*(R:ℝ)*a ≤ (W:ℝ)*u := by
   have lt: 0 ≤ (R:ℝ)*((W:ℝ)/z) := by positivity
   linarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) R)]
 have fb: 16*(R:ℝ)*b ≤ (W:ℝ)*u := by
   have high: (↑(Y^7:ℕ):ℝ) ≤ W*u*2^(16*(r+14)) := (one.trans cheap).trans
     (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
   change (b:ℝ)*_ ≤ (W:ℝ)*u*_+_ at many
   exact finish_many (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (ample hr) many high
 change _ ≤ (W:ℝ)*u
 linarith

set_option maxHeartbeats 480000 in
lemma Thin.losses {r R Y z A: ℕ} {S: Finset ℕ} {u: ℝ} {f: ℕ → ℕ}
   (hr: R = 2^r) (hz: 2 ≤ z) (hy: Y = peak z (r+12))
   (lo: 1024*R ≤ (z:ℝ)*u) (ht: Sifted (Y^8) z S u Y)
   (h: Thin Y A f) (rough: ∀ i ∈ S, ∀ p ∈ (f i).primeFactors, z < p)
   [DecidablePred fun i => ¬ Ready (budget r) (f i)] :
   8*(R:ℝ)*#{i ∈ S | ¬ Ready (budget r) (f i)} ≤ (↑(Y^8: ℕ):ℝ)*u := by
 classical
 let T := {i ∈ S | Squarefree (f i) ∧ colours (budget r) ≤ (f i).primeFactors.card}
 let B := {i ∈ S | ¬ Squarefree (f i)}
 have zy: z ≤ Y := by rw [hy];exact peak_ge (by omega) _
 have pb: Y^3 ≤ peak z (r+14) := by
   rw [show r+14=r+12+2 by omega,←peak_join,←hy]
   exact Nat.pow_le_pow_right (by omega) (by decide: 3 ≤ 2^2)
 have nu: 0 ≤ u := nonneg_of_mul_nonneg_right (le_trans (by positivity) lo)
   (by exact_mod_cast (by omega: 0 < z))
 have count := h.numerous (t:=32*(r+20)) ht nu hz pb rough T (filter_subset _ _) (by
   intro i hi
   obtain ⟨_,sf,bd⟩ := mem_filter.mp hi
   rw [budget_eq] at bd
   exact ⟨sf,le_trans (show 6*(32*(r+20)) ≤ 256*(r+20) by
     rw [←mul_assoc];exact Nat.mul_le_mul_right _ (by decide)) bd⟩)
 have sub: {i ∈ S | ¬ Ready (budget r) (f i)} ⊆ B ∪ T := by
   intro i hi
   obtain ⟨hi,nb⟩ := mem_filter.mp hi
   by_cases a: Squarefree (f i)
   · exact mem_union_right _ (mem_filter.mpr ⟨hi,a,le_of_not_gt (fun e => nb ⟨a,e⟩)⟩)
   · exact mem_union_left _ (mem_filter.mpr ⟨hi,a⟩)
 have cb := (card_le_card sub).trans (card_union_le B T)
 refine le_trans ?_ (joint_losses (a:=B.card) (b:=T.card) hr hz zy lo
   (h.squares (by omega) ht.1 rough) count)
 have cm := Nat.cast_le (α:=ℝ) |>.mpr cb
 rw [Nat.cast_add] at cm
 exact mul_le_mul_of_nonneg_left cm (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

end

/-! ## 7. Simultaneous quadratic sieve -/

section
open Finset Twins

variable {V: Type} [Fintype V] {A R r Y z N: ℕ} {F: V → ℕ → ℕ}

lemma forbidden (sp: ∀ v, Thin Y A (F v)) :
   ∃ G: ℕ → Finset ℕ, (∀ p: ℕ, p.Prime → (G p).card ≤ 2 * Fintype.card V ∧
     ∀ a ∈ G p, a < p) ∧ ∀ i < Y^8, ∀ v, ∀ p ∈ (F v i).primeFactors, i%p ∈ G p := by
 classical
 let H := fun p v => classes (Y^8) p (F v)
 refine ⟨fun p => univ.biUnion (H p),?_,?_⟩
 · intro p pp
   have one (v): (H p v).card ≤ 2 := by simpa [H] using (sp v).roots p pp 1 (by decide)
   constructor
   · exact card_biUnion_le.trans ((sum_le_sum (fun v _ => one v)).trans (by simp [mul_comm]))
   · intro a ha
     obtain ⟨v,_,h⟩ := mem_biUnion.mp ha
     exact classes.lt pp.pos h
 intro i hi v p hp
 exact mem_biUnion.mpr ⟨v,mem_univ v,classes.mem hi (Nat.dvd_of_mem_primeFactors hp)⟩

lemma pick_joint {u: ℝ} {S: Finset ℕ}
   (hr: R = 2^r) (card: Fintype.card V ≤ R)
   (hz: 2 ≤ z) (hy: Y = peak z (r+12)) (lo: 1024*R ≤ (z:ℝ)*u)
   (ht: Sifted (Y^8) z S u Y) (sp: ∀ v, Thin Y A (F v))
   (rough: ∀ v, ∀ i ∈ S, ∀ p ∈ (F v i).primeFactors, z < p) :
   ∃ i < Y^8, ∀ v, Ready (budget r) (F v i) := by
 classical
 let bad := fun v => {i ∈ S | ¬ Ready (budget r) (F v i)}
 let X := (↑(Y^8:ℕ):ℝ)*u
 have pR: (0:ℝ) < R := by rw [hr];positivity
 have pz: 0 < (z:ℝ) := by exact_mod_cast (by omega: 0 < z)
 have pu := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) lo) pz.le
 have py: 0 < Y := by rw [hy,peak]; positivity
 have px: 0 < X := by unfold X;positivity
 have bound (v): 8*(R:ℝ)*((bad v).card:ℝ) ≤ X :=
   Thin.losses hr hz hy lo ht (sp v) (rough v)
 by_contra! hn
 have sub: S ⊆ univ.biUnion bad := by
   intro i hi
   obtain ⟨v,hv⟩ := hn i (mem_range.mp (ht.1 hi))
   exact mem_biUnion.mpr ⟨v,mem_univ v,mem_filter.mpr ⟨hi,hv⟩⟩
 have total: (S.card:ℝ) ≤ ∑ v, ((bad v).card:ℝ) := by
   rw [← Nat.cast_sum]
   exact Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)
 have big: 8*R*(X/2) ≤ (R:ℝ)*X := by
   calc
     _ ≤ 8*R*∑ v, ((bad v).card:ℝ) :=
       mul_le_mul_of_nonneg_left (ht.2.1.trans total) (by positivity)
     _ = ∑ v, 8*(R:ℝ)*((bad v).card:ℝ) := mul_sum _ _ _
     _ ≤ ∑ _v: V, X := sum_le_sum (fun v _ => bound v)
     _ ≤ _ := by
       rw [sum_const,nsmul_eq_mul,card_univ]
       exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) px.le
 linarith [mul_pos pR px]

theorem sieve_quadratics (hr: R = 2^r) (card: 2 * Fintype.card V ≤ R)
   (base: 1024*R*2^(16*R) ≤ A)
   (hz: z = peak A N) (hy: Y = peak z (r+12))
   (sp: ∀ v, Thin Y A (F v)) :
   ∃ i < Y^8, ∀ v, Ready (budget r) (F v i) := by
 have a: 1024*R ≤ A := (Nat.le_mul_of_pos_right _ (by positivity)).trans base
 have pr: 0 < R := by rw [hr];positivity
 have big: 2 ≤ z := by rw [hz];exact le_trans (by omega) (peak_ge (by omega) N)
 obtain ⟨G,size,hit⟩ := forbidden sp
 obtain ⟨S,u,lo,ht,hg⟩ := sift hr base hz hy G (fun p hp => by
   have h := size p (mem_band.mp hp).1
   exact ⟨h.1.trans card,h.2⟩)
 apply pick_joint hr (le_trans (by omega) card) big hy lo ht sp
 intro v i hi p hp
 have iw := mem_range.mp (ht.1 hi)
 have pp := Nat.prime_of_mem_primeFactors hp
 have pa: A < p := lt_of_not_ge (fun le =>
   (sp v).small i iw p pp le (Nat.dvd_of_mem_primeFactors hp))
 exact lt_of_not_ge fun le => hg i hi p (mem_band.mpr ⟨pp,pa,le⟩) (hit i iw v p hp)

end

section
open Finset Twins

def form (D b: ℕ) (x: ℤ): ℤ := if b = 0 then x else (D:ℤ)*x^2-b
variable {D b y: ℕ}

lemma raw_eq (h: b < D*y^2): (raw D b y: ℤ) = form D b y := by
 unfold raw form
 split
 · rfl
 · rw [Int.natCast_sub h.le,Int.natCast_mul,Int.natCast_pow]

lemma form_congr {x z m: ℤ} (e: x ≡ z [ZMOD m]) :
   form D b x ≡ form D b z [ZMOD m] := by
 unfold form
 split
 · exact e
 · exact ((e.pow 2).mul_left _).sub_right _

lemma raw_pos (h: b < D*y^2) (p: 0 < y): 0 < raw D b y := by
 unfold raw
 split
 · exact p
 · exact Nat.sub_pos_of_lt h

variable {V I: Type} [Fintype V] [Fintype I] {p: I → ℕ}

lemma progression (pr: Primes p) (e: I → ℕ) (res: I → ℤ) (low: ℕ) :
   ∃ n: ℕ, low < n ∧ ∀ j: ℕ, ∀ i, (↑(n+(∏ k, p k ^ e k)*j): ℤ) ≡
     res i [ZMOD (p i:ℤ)^e i] := by
 let M := ∏ k, p k ^ e k
 obtain ⟨z,hz⟩ := pr.place e res
 refine ⟨z+M*(low+1),?_,?_⟩
 · have := Nat.le_mul_of_pos_left (low+1) (pr.prod_pos e)
   unfold M
   omega
 intro j i
 have hd: p i ^ e i ∣ M := dvd_prod_of_mem _ (mem_univ i)
 have hc: (z+M*(low+1)+M*j) ≡ z [MOD p i ^ e i] := by
   rw [add_assoc]
   exact (Nat.ModEq.refl z).add
     (Nat.modEq_zero_iff_dvd.mpr (dvd_add (dvd_mul_of_dvd_left hd _)
       (dvd_mul_of_dvd_left hd _)))
 have hcz := Int.natCast_modEq_iff.mpr hc
 rw [Int.natCast_pow] at hcz
 exact hcz.trans (hz i)

lemma enough_peak {r A: ℕ} (ha: 2 ≤ A) (low: ℕ) :
   ∃ N Y, Y = peak (peak A N) (r+12) ∧ low ≤ Y := by
 have lo: low ≤ peak A low := (Nat.lt_two_pow_self (n:=low)).le.trans
   ((Nat.pow_le_pow_left ha low).trans (Nat.pow_le_pow_right
     (by omega: 0 < A) Nat.lt_two_pow_self.le))
 exact ⟨low,_,rfl,lo.trans (peak_ge (lt_of_lt_of_le (by omega: 0 < A) (peak_ge (by omega) _)) _)⟩

lemma locks {b: V → ℕ} {a: I → V → ℕ} {res: I → ℤ}
   (pd: 0 < D) (pr: Primes p) (points: ∀ i v, Level (p i) (a i v) (form D (b v) (res i)))
   (low: ℕ) :
   ∃ (n: ℕ) (e: I → ℕ), low < n ∧ (∀ v, 4*b v + 1 ≤ n) ∧
     ∀ v j, 0 < raw D (b v) (n + (∏ i, p i ^ e i)*j) ∧
     ∀ i, (raw D (b v) (n + (∏ i, p i ^ e i)*j)).factorization (p i) = a i v := by
 let e := fun i => univ.sup (a i) + 1
 obtain ⟨n,hn,hnj⟩ := progression pr e res (low + 4*univ.sup b)
 have hb (v): 4*b v+1 ≤ n := by have := le_sup (f:=b) (mem_univ v);omega
 refine ⟨n,e,by omega,hb,?_⟩
 intro v j
 let x := n + (∏ i, p i ^ e i)*j
 have bx: 4*b v + 1 ≤ x := (hb v).trans (Nat.le_add_right _ _)
 have fit: b v < D*x^2 := lt_of_lt_of_le (by nlinarith: b v < x^2)
   (Nat.le_mul_of_pos_left _ pd)
 have pos := raw_pos fit (by omega)
 refine ⟨pos,fun i => (Level.exact_nat (pr.prime i) pos).mp ?_⟩
 rw [raw_eq fit]
 exact (points i v).transfer (form_congr (hnj j i)) (Nat.lt_succ_of_le
   (le_sup (f:=a i) (mem_univ v)))

end

section
open Finset Twins

variable {D Y n M b: ℕ}

def late (n M Y i: ℕ) := n+M*(Y^8+i)

lemma late_mono (n Y: ℕ) (p: 0 < M): StrictMono (late n M Y) :=
 fun _ _ le => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left le _) p) _

lemma late_low (n M Y i: ℕ): n ≤ late n M Y i := Nat.le_add_right _ _

lemma late_bounds {j: ℕ} (cap: n+2*M+D*(n+2*M)^2 ≤ Y)
   (py: 0 < Y) (hj: j < Y^8) :
   late n M Y j ≤ Y^9 ∧ D*late n M Y j ^2 ≤ Y^18 := by
 have h: late n M Y j ≤ (n+2*M)*Y^8 := by
   calc
     _ ≤ n*Y^8+M*(Y^8+Y^8) := Nat.add_le_add
       (Nat.le_mul_of_pos_right n (by positivity)) (Nat.mul_le_mul_left _ (by omega))
     _ = _ := by ring
 constructor
 · exact h.trans ((Nat.mul_le_mul_right _ (by omega: n+2*M ≤ Y)).trans (by rw [←pow_succ']))
 · calc
     _ ≤ D*((n+2*M)*Y^8)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
     _ = D*(n+2*M)^2*Y^16 := by ring
     _ ≤ Y*Y^16 := Nat.mul_le_mul_right _ (by omega)
     _ ≤ _ := by rw [←pow_succ']; exact Nat.pow_le_pow_right py (by decide)

lemma late_window {f: ℕ → ℕ} (pd: 0 < D) (pm: 0 < M)
   (cap: n+2*M+D*(n+2*M)^2 ≤ Y) (hb: 4*b+1 ≤ n)
   (pos: ∀ i, 0 < f i) (dv: ∀ i, f i ∣ raw D b (late n M Y i)) :
   Window (Y^8) Y D b (late n M Y) f := by
 refine ⟨pd,by omega,late_mono n Y pm,?_,?_,fun _ hi =>
   late_bounds cap (by omega) hi,fun i _ => pos i,fun i _ => dv i⟩
 · intro i _
   have := late_low n M Y i
   exact ⟨by omega,by nlinarith⟩
 intro i _ j hj
 unfold late
 have hh := Nat.mul_le_mul_left M (show Y^8+j ≤ (Y^8+i)+(Y^8+i) by omega)
 rw [Nat.mul_add M (Y^8+i)] at hh
 omega

lemma late_mod {p a i j: ℕ} (unitM: p.Coprime M)
   (e: late n M Y i ≡ late n M Y j [MOD p^a]): i ≡ j [MOD p^a] :=
 Nat.ModEq.add_left_cancel' (Y^8) (Nat.ModEq.cancel_left_of_coprime
   (unitM.pow_left a).gcd_eq_one (Nat.ModEq.add_left_cancel' n e))

end

section
open Finset Twins

variable {V I: Type} [Fintype V] [Fintype I] {p: I → ℕ}
   {A D r n b: ℕ} {a e: I → ℕ}

lemma residual_thin {Y: ℕ} (pd: 0 < D) (pr: Primes p)
   (upper: ∀ i, p i ≤ A)
   (cover: ∀ q: ℕ, q.Prime → q ≤ A → ∃ i, q = p i)
   (big: 2 + D + b ≤ A) (cap: n+2*(∏ i, p i ^ e i)+D*(n+2*(∏ i, p i ^ e i))^2 ≤ Y)
   (hb: 4*b+1 ≤ n)
   (all: ∀ j, 0 < raw D b (n+(∏ i, p i ^ e i)*j) ∧
     ∀ i, (raw D b (n+(∏ i, p i ^ e i)*j)).factorization (p i) = a i) :
   Thin Y A (fun j => raw D b (late n (∏ i, p i ^ e i) Y j) / (∏ i, p i ^ a i)) := by
 let M := ∏ i, p i ^ e i
 let Q := ∏ i, p i ^ a i
 let F := fun j => raw D b (late n M Y j)
 have pos (j): 0 < F j := (all (Y^8+j)).1
 have fix (j): ∀ i, (F j).factorization (p i) = a i := (all (Y^8+j)).2
 have div (j): Q ∣ F j := fixed_product_div pr (pos j) (fix j)
 have dv (j): F j/Q ∣ F j := Nat.div_dvd_of_dvd (div j)
 have h := late_window (f:=fun j => F j / Q) pd (pr.prod_pos e) cap hb
   (fun j => Nat.pos_of_dvd_of_pos (dv j) (pos j)) dv
 refine h.thin ?_ ?_
 · intro j _ q pq qa dq
   obtain ⟨i,rfl⟩ := cover q pq qa
   have cp := residual_coprime pr (pos j) (fix j) (fun _ => 1)
   exact pq.coprime_iff_not_dvd.mp (cp.of_dvd_left dq)
     (dvd_trans (dvd_pow_self _ (by decide: 1 ≠ 0))
       (dvd_prod_of_mem _ (mem_univ i)))
 intro q pq qa
 by_cases bad: q ∣ M
 · obtain ⟨i,he⟩ := pr.locate pq bad
   subst q
   exact (qa.not_ge (upper i)).elim
 have um: q.Coprime M := pq.coprime_iff_not_dvd.mpr bad
 refine ⟨fun h => ?_,fun h => ?_,fun bn h => ?_,fun a _ _ _ _ => late_mod um⟩
 · have := Nat.le_of_dvd (by decide) h
   omega
 · have := Nat.le_of_dvd pd h
   omega
 · have := Nat.le_of_dvd (Nat.pos_of_ne_zero bn) h
   omega

theorem prescribed_quadratics {B: V → ℕ} {lev: I → V → ℕ} {res: I → ℤ}
   (pd: 0 < D) (pr: Primes p)
   (base: 1024*2^r*2^(16*2^r) ≤ A)
   (upper: ∀ i, p i ≤ A)
   (cover: ∀ q: ℕ, q.Prime → q ≤ A → ∃ i, q = p i)
   (big: ∀ v, 2 + D + B v ≤ A)
   (card: 2 * Fintype.card V ≤ 2^r)
   (points: ∀ i v, Level (p i) (lev i v) (form D (B v) (res i)))
   (low: ℕ) :
   ∃ y: ℕ, low < y ∧ ∀ v, B v < D*y^2 ∧
     Profile (budget r) p (fun i => lev i v) (raw D (B v) y) := by
 obtain ⟨n,e,hn,hb,all⟩ := locks pd pr points low
 let M := ∏ i, p i ^ e i
 have ha: 2 ≤ A := by
   have u := (Nat.le_mul_of_pos_right _ (by positivity: 0 < (2:ℕ)^(16*2^r))).trans base
   have: 0 < 2^r := by positivity
   omega
 obtain ⟨N,Y,hy,cap⟩ := enough_peak (r:=r) ha (n+2*M+D*(n+2*M)^2)
 let F := fun v j => raw D (B v) (late n M Y j) / (∏ i, p i ^ lev i v)
 have sp (v): Thin Y A (F v) := residual_thin pd pr upper cover (big v) cap (hb v) (all v)
 obtain ⟨j,_,ok⟩ := sieve_quadratics (N:=N) rfl card base rfl hy sp
 refine ⟨late n M Y j,hn.trans_le (late_low ..),?_⟩
 intro v
 have h := all v (Y^8+j)
 refine ⟨?_,profile_of_ready pr h.1 h.2 (ok v)⟩
 have := (hb v).trans (late_low n M Y j)
 exact lt_of_lt_of_le (by nlinarith: B v < (late n M Y j)^2)
   (Nat.le_mul_of_pos_left _ pd)

end
end LatticeCounts

/-! ## 8. Residual factors and divisors of quotients -/

namespace Twins
section
open Finset

lemma divisors_on {n: ℕ} {S: Finset ℕ} (h: n ≠ 0) (hs: n.primeFactors ⊆ S) :
   n.divisors.card = ∏ p ∈ S, (n.factorization p + 1) := by
 rw [Nat.card_divisors h]
 refine prod_subset hs ?_
 intro p _ hp
 have hz: n.factorization p = 0 := by
   rw [Nat.factorization_eq_zero_iff]
   by_contra! q
   exact hp (Nat.mem_primeFactors.mpr ⟨q.1,q.2.1,h⟩)
 simp [hz]

variable {I: Type} [Fintype I] {p: I → ℕ} {r n d x: ℕ} {a: I → ℕ}

def Known (p: I → ℕ) (n: ℕ): Prop :=
 ∀ q ∈ n.primeFactors, ∃ i, q = p i

omit [Fintype I] in
lemma Known.one (p: I → ℕ): Known p 1 := by simp [Known]

omit [Fintype I] in
lemma Known.lift {J: Type} (h: Known p n) {q: J → ℕ} (embed: ∀ i, ∃ j, p i = q j) :
   Known q n := by
 intro k hk
 obtain ⟨i,rfl⟩ := h k hk
 exact embed i

omit [Fintype I] in
lemma Known.off (h: Known p n) {q: ℕ} (hne: ∀ i, q ≠ p i): n.factorization q = 0 := by
 rw [Nat.factorization_eq_zero_iff]
 by_contra! key
 exact (not_exists.mpr hne) (h q (Nat.mem_primeFactors.mpr ⟨key.1,key.2.1,key.2.2⟩))

lemma Known.card (h: Known p n) (pr: Primes p) (hn: 0 < n) :
   n.divisors.card = ∏ i, (n.factorization (p i)+1) := by
 have sub: n.primeFactors ⊆ univ.image p := by
   intro q hq
   obtain ⟨i,rfl⟩ := h q hq
   exact mem_image_of_mem p (mem_univ i)
 rw [divisors_on hn.ne' sub,prod_image pr.inj.injOn]

lemma known_divides (kd: Known p d) (hd: 0 < d) (hx: 0 < x)
   (le: ∀ i, d.factorization (p i) ≤ x.factorization (p i)): d ∣ x := by
 apply (Nat.factorization_le_iff_dvd hd.ne' hx.ne').mp
 apply Finsupp.le_def.mpr
 intro q
 by_cases haveq: ∃ i, q = p i
 · obtain ⟨i,rfl⟩ := haveq
   exact le i
 rw [kd.off (not_exists.mp haveq)]
 exact Nat.zero_le _

def localCount (m k d a: ℕ): ℕ := m+k*(a-d)+1

lemma count_quotient (pr: Primes p) (prof: Profile r p a x)
   (hn: 0 < n) (kn: Known p n) (kd: Known p d)
   (dvd: d ∣ x) (k: ℕ) :
   (n*(x/d)^k).divisors.card =
     (∏ i, localCount (n.factorization (p i)) k (d.factorization (p i)) (a i)) *
       (k+1)^(rest p x).card := by
 let M := n*(x/d)^k
 have pc := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dvd) prof.pos
 have pm: 0 < M := Nat.mul_pos hn (pow_pos pc k)
 have levels (q): M.factorization q =
     n.factorization q + k*(x.factorization q - d.factorization q) := by
   unfold M
   rw [Nat.factorization_mul hn.ne' (pow_pos pc k).ne',Nat.factorization_pow,
     Nat.factorization_div dvd,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.tsub_apply,
     smul_eq_mul]
 have sub: M.primeFactors ⊆ univ.image p ∪ rest p x := by
   intro q hq
   by_cases hit: ∃ i, q = p i
   · obtain ⟨i,rfl⟩ := hit
     exact mem_union_left _ (mem_image_of_mem p (mem_univ i))
   have off := not_exists.mp hit
   apply mem_union_right
   rw [mem_rest]
   refine ⟨?_,off⟩
   have pp := Nat.prime_of_mem_primeFactors hq
   have dv := pp.dvd_mul.mp (show q ∣ n*(x/d)^k from Nat.dvd_of_mem_primeFactors hq)
   have dn: ¬ q ∣ n := fun e => hit (kn q (Nat.mem_primeFactors.mpr ⟨pp,e,hn.ne'⟩))
   exact Nat.mem_primeFactors.mpr ⟨pp,dvd_trans (pp.dvd_of_dvd_pow (dv.resolve_left dn))
     (Nat.div_dvd_of_dvd dvd),prof.pos.ne'⟩
 have dis: Disjoint (univ.image p) (rest p x) := by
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

end
end Twins

namespace LatticeCounts
section
open Finset Twins

lemma rule_two {s: Finset ℕ} {p: ℕ} (range': s ⊆ range p)
   (test: ∀ a ∈ s, ∀ b ∈ s, a ≡ b [MOD p] ∨ p ∣ a+b): s.card ≤ 2 := by
 rcases s.eq_empty_or_nonempty with e|⟨i,hi⟩
 · simp [e]
 have alt {a: ℕ} (ha: a ∈ s.erase i): i+a ≡ 0 [MOD p] := by
   obtain ⟨ne,ha⟩ := mem_erase.mp ha
   exact Nat.modEq_zero_iff_dvd.mpr ((test i hi a ha).resolve_left fun e =>
     ne (e.eq_of_lt_of_lt (mem_range.mp (range' hi)) (mem_range.mp (range' ha))).symm)
 have l: (s.erase i).card ≤ 1 := by
   refine card_le_one.mpr ?_
   intro a ha b hb
   exact (Nat.ModEq.add_left_cancel' i ((alt ha).trans (alt hb).symm)).eq_of_lt_of_lt
     (mem_range.mp (range' (mem_erase.mp ha).2)) (mem_range.mp (range' (mem_erase.mp hb).2))
 rw [card_erase_of_mem hi] at l
 omega

lemma form_hit {D b n q: ℕ} (bn: b ≠ 0) :
   (q:ℤ) ∣ form D b n ↔ b ≡ D*n^2 [MOD q] := by
 simp only [form, if_neg bn,Nat.modEq_iff_dvd,Int.natCast_mul,Int.natCast_pow]

lemma targets_small {p D: ℕ} (pr: p.Prime) (odd: ¬p ∣ 2) (nd: ¬p ∣ D) (c: ℕ) :
   #{i ∈ range p | (p:ℤ) ∣ form D c (i:ℕ)} ≤ 2 := by
 refine rule_two (filter_subset _ _) ?_
 intro i hi j hj
 have u := (mem_filter.mp hi).2
 have v := (mem_filter.mp hj).2
 by_cases e: c = 0
 · simp only [e,form,if_true,Int.natCast_dvd_natCast] at u v
   exact Or.inl ((Nat.modEq_zero_iff_dvd.mpr u).trans (Nat.modEq_zero_iff_dvd.mpr v).symm)
 have eq := Nat.ModEq.cancel_left_of_coprime (pr.coprime_iff_not_dvd.mpr nd).gcd_eq_one
   (((form_hit e).mp u).symm.trans ((form_hit e).mp v))
 by_cases pi: p ∣ i
 · have pj := pr.dvd_of_dvd_pow ((eq.dvd_iff (dvd_refl _)).mp
     (dvd_pow pi (by decide: 2 ≠ 0)))
   exact Or.inr (dvd_add pi pj)
 simpa only [pow_one] using two_roots (b:=j) (d:=1) pr odd pi (by simpa using eq)

lemma avoid_targets {V: Type} [Fintype V] {p D: ℕ} (pr: p.Prime) (odd: ¬p ∣ 2)
   (nd: ¬p ∣ D) (b: V → ℕ) (size: 2*Fintype.card V < p) :
   ∃ t: ℤ, ∀ v, Level p 0 (form D (b v) t) := by
 classical
 let bad := fun v => {i ∈ range p | (p:ℤ) ∣ form D (b v) (i:ℕ)}
 have bd: (univ.biUnion bad).card < (range p).card := by
   rw [card_range]
   exact lt_of_le_of_lt (card_biUnion_le.trans ((sum_le_sum
     (fun v _ => targets_small pr odd nd (b v))).trans (by simp [mul_comm]))) size
 obtain ⟨i,hi,good⟩ := exists_mem_notMem_of_card_lt_card bd
 exact ⟨i,fun v => Level.iff_zero.mpr (fun dv => good
   (mem_biUnion.mpr ⟨v,mem_univ v,mem_filter.mpr ⟨hi,dv⟩⟩))⟩

end

section
open Finset Twins

variable {V I: Type} [Fintype V] [Fintype I] {p: I → ℕ} {D r y: ℕ}

lemma divides_raw {b q: ℕ} (fit: b < D*y^2) (dvd: q ∣ raw D b y) :
   b ≡ D*y^2 [MOD q] := by
 by_cases e: b = 0
 · simp only [raw,e,if_true] at dvd
   rw [e]
   exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_pow dvd (by decide: 2 ≠ 0)) D)).symm
 simp only [raw,if_neg e] at dvd
 exact (Nat.modEq_iff_dvd' fit.le).mpr dvd

structure Prepared (r D: ℕ) (p: I → ℕ) (B: V → ℕ) (lev: I → V → ℕ) (y: ℕ): Prop where
 fit: ∀ v, B v < D*y^2
 profile: ∀ v, Profile (budget r) p (fun i => lev i v) (raw D (B v) y)
 disjoint: ∀ v w, B v ≠ B w →
   Disjoint (rest p (raw D (B v) y)) (rest p (raw D (B w) y))

theorem final_sieve (pd: 0 < D) (pr: Primes p) (kd: Known p D)
   (card: 2*Fintype.card V ≤ 2^r) (positive: 2 ≤ 2^r)
   (cover: ∀ q: ℕ, q.Prime → q ≤ 2^r → ∃ i, q = p i)
   (B: V → ℕ) (lev: I → V → ℕ)
   (feas: ∀ i, ∃ t, ∀ v, Level (p i) (lev i v) (form D (B v) t)) (low: ℕ) :
   ∃ y, low < y ∧ Prepared r D p B lev y := by
 classical
 choose res loc using feas
 let A := 1024*2^r*2^(16*2^r)+(2+D+univ.sup B+univ.sup p)
 have large (v): 2+D+B v ≤ A := by
   have := le_sup (f:=B) (mem_univ v)
   unfold A;omega
 let S := (band 0 A) \ univ.image p
 let q := fun j: ↥S => j.val
 have qp (j: ↥S): (q j).Prime := (mem_band.mp (mem_sdiff.mp j.property).1).1
 have ne (i) (j: ↥S): p i ≠ q j := fun e =>
   (mem_sdiff.mp j.property).2 (mem_image.mpr ⟨i,mem_univ i,e⟩)
 have pq := pr.join (show Primes q from ⟨qp,Subtype.val_injective⟩) ne
 let b: I ⊕ ↥S → V → ℕ := Sum.elim lev (fun _ v => 0)
 have all (k: ℕ) (pk: k.Prime) (lk: k ≤ A): ∃ i, k = Sum.elim p q i := by
   by_cases old: k ∈ univ.image p
   · obtain ⟨i,_,eq⟩ := mem_image.mp old
     exact ⟨.inl i,eq.symm⟩
   · have e: k ∈ S := mem_sdiff.mpr ⟨mem_band.mpr ⟨pk,pk.pos,lk⟩,old⟩
     exact ⟨.inr ⟨k,e⟩,rfl⟩
 have ok (j: ↥S): ∃ t, ∀ v, Level (q j) 0 (form D (B v) t) := by
   have above: 2^r < q j := lt_of_not_ge fun le => by
     obtain ⟨i,e⟩ := cover (q j) (qp j) le
     exact ne i j e.symm
   have odd: ¬q j ∣ 2 := fun dv => above.not_ge ((Nat.le_of_dvd (by decide) dv).trans positive)
   have unit: ¬q j ∣ D := fun dv => by
     obtain ⟨i,e⟩ := kd _ (Nat.mem_primeFactors.mpr ⟨qp j,dv,pd.ne'⟩)
     exact ne i j e.symm
   exact avoid_targets (qp j) odd unit B (card.trans_lt above)
 choose res' loc' using ok
 have upper: ∀ a, Sum.elim p q a ≤ A := by
   rintro (i|j)
   · change p i ≤ A
     have := le_sup (f:=p) (mem_univ i)
     unfold A;omega
   · exact (mem_band.mp (mem_sdiff.mp j.property).1).2.2
 obtain ⟨y,lt,hf⟩ := prescribed_quadratics (res:=Sum.elim res res') (lev:=b) pd pq
   (Nat.le_add_right ..) upper all large card (by
     rintro (i|j)
     · exact loc i
     · exact loc' j) low
 have high (v) (k) (hk: k ∈ rest p (raw D (B v) y)): B v < k := by
   obtain ⟨mem,off⟩ := mem_rest.mp hk
   have pk := Nat.prime_of_mem_primeFactors mem
   by_contra! le
   obtain ⟨i,rfl⟩ := all k pk (le.trans ((Nat.le_add_left ..).trans (large v)))
   cases i with
   | inl i => exact off i rfl
   | inr j =>
     have eq: (raw D (B v) y).factorization (q j) = 0 := (hf v).2.fixed (.inr j)
     have lv: 1 ≤ (raw D (B v) y).factorization (q j) := ((qp j).pow_dvd_iff_le_factorization
       (hf v).2.pos.ne').mp (by rw [pow_one];exact Nat.dvd_of_mem_primeFactors mem)
     omega
 refine ⟨y,lt,fun v => (hf v).1,fun v => (hf v).2.shrink (fun _ => rfl)
   (fun _ => rfl) (fun _ => rfl) pq,?_⟩
 intro v w ne
 refine disjoint_left.mpr fun k hv hw => ?_
 have xv := divides_raw (hf v).1 (Nat.dvd_of_mem_primeFactors (mem_rest.mp hv).1)
 have xw := divides_raw (hf w).1 (Nat.dvd_of_mem_primeFactors (mem_rest.mp hw).1)
 exact ne ((xv.trans xw.symm).eq_of_lt_of_lt (high v k hv) (high w k hw))

end

/-! ## 9. From a triple of rows to consecutive numbers -/

section
open Finset Twins

variable {I: Type} [Fintype I] {p: I → ℕ} {r s x y: ℕ} {a b: I → ℕ}

lemma rest_mul (px: 0 < x) (py: 0 < y): rest p (x*y) = rest p x ∪ rest p y := by
 ext q
 simp only [rest,Nat.primeFactors_mul px.ne' py.ne',mem_sdiff,mem_union]
 tauto

lemma rest_known (hx: Known p x): rest p x = ∅ := by
 apply eq_empty_iff_forall_notMem.mpr
 intro q hq
 obtain ⟨mem,off⟩ := mem_rest.mp hq
 exact (not_exists.mpr off) (hx q mem)

lemma profile_mul (hx: Profile r p a x) (hy: Profile s p b y)
   (dis: Disjoint (rest p x) (rest p y)) :
   Profile (r+s+20) p (fun i => a i + b i) (x*y) := by
 have eq := rest_mul (p:=p) hx.pos hy.pos
 have mul (q): (x*y).factorization q = x.factorization q + y.factorization q := by
   rw [Nat.factorization_mul hx.pos.ne' hy.pos.ne',Finsupp.add_apply]
 refine ⟨Nat.mul_pos hx.pos hy.pos,fun i => by rw [mul,hx.fixed,hy.fixed],?_,?_⟩
 · intro q hq
   obtain ⟨mem,off⟩ := mem_rest.mp hq
   have pq := Nat.prime_of_mem_primeFactors mem
   rw [eq,mem_union] at hq
   rw [mul,hx.outside off pq,hy.outside off pq]
   rcases hq with h|h
   · simp [h,disjoint_left.mp dis h]
   · simp [h,disjoint_right.mp dis h]
 · rw [eq,card_union_of_disjoint dis]
   have ha := hx.few
   have hb := hy.few
   unfold colours at *
   omega

lemma profile_left_known (hx: Known p x) (px: 0 < x) (hy: Profile r p b y) :
   Profile r p (fun i => x.factorization (p i) + b i) (x*y) := by
 have eq: rest p (x*y) = rest p y := by rw [rest_mul px hy.pos,rest_known hx,empty_union]
 have mul (q): (x*y).factorization q = x.factorization q + y.factorization q := by
   rw [Nat.factorization_mul px.ne' hy.pos.ne',Finsupp.add_apply]
 refine ⟨Nat.mul_pos px hy.pos,fun i => by rw [mul,hy.fixed],?_,by rw [eq];exact hy.few⟩
 intro q hq
 rw [eq] at hq
 rw [mul,hx.off (mem_rest.mp hq).2,hy.single _ hq,zero_add]

omit [Fintype I] in
lemma product_known (hx: Known p x) (hy: Known p y) (px: 0 < x) (py: 0 < y) :
   Known p (x*y) := by
 intro q hq
 rw [Nat.primeFactors_mul px.ne' py.ne',mem_union] at hq
 exact hq.elim (hx q) (hy q)

omit [Fintype I] in
lemma known_power (hx: Known p x) (k: ℕ): Known p (x^k) := by
 intro q hq
 obtain ⟨pq,dv,nz⟩ := Nat.mem_primeFactors.mp hq
 by_cases h: x = 0
 · cases k with
   | zero => exact (pq.not_dvd_one (by simpa using dv)).elim
   | succ k => exact (nz (by simp [h])).elim
 exact hx q (Nat.mem_primeFactors.mpr ⟨pq,pq.dvd_of_dvd_pow dv,h⟩)

end

section
open Finset Twins

structure Net (P J V: Type) where
 fst: P → J → V
 snd: P → J → V
 add: P → J → V

abbrev Site (P V: Type) := Option (P ⊕ V)
abbrev hub {P V: Type} (a: P): Site P V := some (.inl a)
abbrev rim {P V: Type} (v: V): Site P V := some (.inr v)

variable {P J V: Type} (N: Net P J V)

def Net.total (f: V → ℕ) (a: P) (j: J) :=
 f (N.fst a j)+f (N.snd a j)+f (N.add a j)

def Net.times (f: V → ℕ) (a: P) (j: J) :=
 f (N.fst a j)*f (N.snd a j)*f (N.add a j)

structure Shape (N: Net P J V) where
 row: V → ℤ
 norm: P → ℕ
 nz: ∀ v, row v ≠ 0
 pn: ∀ a, 0 < norm a
 sum: ∀ a j, row (N.add a j) = row (N.fst a j) + row (N.snd a j)
 eq: ∀ a j, (norm a:ℤ) = row (N.fst a j)^2 +
   row (N.fst a j)*row (N.snd a j)+row (N.snd a j)^2
 unique: Function.Injective (fun v => (row v).natAbs^2)
 distinct: Function.Injective norm
 apart: ∀ a v, norm a ≠ (row v).natAbs^2
 fs: ∀ a j, N.fst a j ≠ N.snd a j
 fa: ∀ a j, N.fst a j ≠ N.add a j
 sa: ∀ a j, N.snd a j ≠ N.add a j

namespace Shape
variable {N} (s: Shape N)

def val (v: V) := (s.row v).natAbs

def target: Site P V → ℕ
 | none => 0
 | some (.inl a) => s.norm a
 | some (.inr v) => s.val v ^2

def den (a: P) (j: J) := N.times s.val a j

lemma pos (v: V): 0 < s.val v := Int.natAbs_pos.mpr (s.nz v)

lemma den_pos (a: P) (j: J): 0 < s.den a j :=
 Nat.mul_pos (Nat.mul_pos (s.pos _) (s.pos _)) (s.pos _)

lemma inject: Function.Injective s.target := by
 rintro (_|(a|v)) (_|(b|w)) h
 · rfl
 · exact ((s.pn b).ne h).elim
 · exact ((pow_pos (s.pos w) 2).ne h).elim
 · exact ((s.pn a).ne' h).elim
 · rw [s.distinct h]
 · exact (s.apart a w h).elim
 · exact ((pow_pos (s.pos v) 2).ne' h).elim
 · exact (s.apart b v h.symm).elim
 · rw [s.unique h]

lemma val_sq (v: V): ((s.val v:ℤ))^2 = s.row v ^2 := by
 rw [val,Int.natCast_natAbs,sq_abs]

lemma cubic (a: P) (j: J) (z: ℤ) :
   z*(z-s.norm a)^2 =
   (z-(s.val (N.fst a j):ℤ)^2)*(z-(s.val (N.snd a j):ℤ)^2)*
     (z-(s.val (N.add a j):ℤ)^2) + (s.den a j:ℤ)^2 := by
 rw [den,Net.times,Int.natCast_mul,Int.natCast_mul,mul_pow,mul_pow,
   s.val_sq,s.val_sq,s.val_sq,s.sum,s.eq a j]
 ring

end Shape
end

section
open Finset Twins

namespace Shape
variable {P J V: Type} {N: Net P J V} (s: Shape N)
 {C G y: ℕ}

def central (C G y: ℕ) (a: P) :=
 G*(y*raw (C*G^2) (s.norm a) y)

def edges (C G y: ℕ) (a: P) (j: J) :=
 N.times (fun v => raw (C*G^2) (s.val v ^2) y) a j

lemma clear_identity (a: P) (j: J)
   (large: ∀ v, s.target v < C*G^2*y^2) :
   C*(s.central C G y a)^2 = s.edges C G y a j + (s.den a j)^2 := by
 apply Nat.cast_injective (R:=ℤ)
 unfold central edges Net.times
 rw [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.natCast_mul,
   Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.natCast_pow]
 have hn: (raw (C*G^2) (s.norm a) y:ℤ) = (↑(C*G^2*y^2):ℤ)-s.norm a := by
   rw [raw_eq (show s.norm a < C*G^2*y^2 from large (hub a))]
   simp [form,(s.pn a).ne']
 have hr (v: V): (raw (C*G^2) (s.val v ^2) y:ℤ) =
     (↑(C*G^2*y^2):ℤ)-(s.val v:ℤ)^2 := by
   rw [raw_eq (show s.val v^2 < C*G^2*y^2 from large (rim v))]
   simp [form,(s.pos v).ne']
 rw [hn,hr,hr,hr,←s.cubic]
 push_cast
 ring

lemma consecutive (a: P) (j: J) (c: 0 < C)
   (large: ∀ v, s.target v < C*G^2*y^2) (d: s.den a j ∣ s.central C G y a)
   (bound: s.den a j * y ≤ s.central C G y a) :
   let k := C*(s.central C G y a / s.den a j)^2
   y ≤ k ∧ k-1 = s.edges C G y a j / s.den a j ^ 2 := by
 let m := s.central C G y a / s.den a j
 have val: s.den a j * m = s.central C G y a := Nat.mul_div_cancel' d
 have ym: y ≤ m := (Nat.le_div_iff_mul_le (s.den_pos a j)).mpr (by rwa [mul_comm])
 have lower: y ≤ C*m^2 :=
   ym.trans ((by nlinarith: m ≤ m^2).trans (Nat.le_mul_of_pos_left _ c))
 refine ⟨lower,?_⟩
 have h := s.clear_identity a j large
 rw [←val,mul_pow] at h
 have e: s.edges C G y a j = s.den a j ^ 2 * (C*m^2-1) := by
   rw [Nat.mul_sub_left_distrib,mul_one]
   exact (Nat.sub_eq_of_eq_add (by rw [← h];ring: s.den a j ^ 2 * (C*m^2) =
     s.edges C G y a j + s.den a j^2)).symm
 rw [e,Nat.mul_div_cancel_left _ (pow_pos (s.den_pos a j) 2)]

end Shape
end

section
open Finset Twins

structure Spec (P V: Type) where
 c: ℕ
 g: ℕ
 row: V → ℕ
 lev: Site P V → ℕ

variable {P J V I: Type} {N: Net P J V}

namespace Spec
variable (L: Spec P V) (N: Net P J V)

def root (a: P) := L.g + (L.lev none + L.lev (hub a))
def out (a: P) (j: J) := N.total (fun v => L.lev (rim v)) a j

structure Fits (a: P) (j: J): Prop where
 inside: N.total L.row a j ≤ L.g + L.lev (hub a)
 outside: 2 * N.total L.row a j ≤ L.out N a j

def center (a: P) (j: J) := localCount L.c 2 (N.total L.row a j) (L.root a)
def outer (a: P) (j: J) := L.out N a j - 2 * N.total L.row a j + 1

end Spec

variable [Fintype I] {p: I → ℕ} {C G r y: ℕ} {s: Shape N} {L: I → Spec P V}

structure Located (s: Shape N) (C G: ℕ) (p: I → ℕ) (L: I → Spec P V): Prop where
 pr: Primes p
 pc: 0 < C
 pg: 0 < G
 kc: Known p C
 kg: Known p G
 kv: ∀ v, Known p (s.val v)
 lc: ∀ i, C.factorization (p i) = (L i).c
 lg: ∀ i, G.factorization (p i) = (L i).g
 lv: ∀ i v, (s.val v).factorization (p i) = (L i).row v

omit [Fintype I] in
lemma Located.den_known (h: Located s C G p L) (a: P) (j: J): Known p (s.den a j) :=
 product_known (product_known (h.kv _) (h.kv _) (s.pos _) (s.pos _))
   (h.kv _) (Nat.mul_pos (s.pos _) (s.pos _)) (s.pos _)

omit [Fintype I] in
lemma Located.den_exp (h: Located s C G p L) (a: P) (j: J) (i: I) :
   (s.den a j).factorization (p i) = N.total (L i).row a j := by
 rw [Shape.den,Net.times,Nat.factorization_mul (Nat.mul_pos (s.pos _) (s.pos _)).ne'
   (s.pos _).ne',Nat.factorization_mul (s.pos _).ne' (s.pos _).ne',
   Finsupp.add_apply,Finsupp.add_apply,h.lv,h.lv,h.lv]
 rfl

def multiplicity (s: Shape N) (p: I → ℕ) (C G y: ℕ) (x: Site P V) :=
 (rest p (raw (C*G^2) (s.target x) y)).card

def innerExtra (s: Shape N) (p: I → ℕ) (C G y: ℕ) (a: P) :=
 multiplicity s p C G y none + multiplicity s p C G y (hub a)
def outerExtra (s: Shape N) (p: I → ℕ) (C G y: ℕ) (v: V) :=
 multiplicity s p C G y (rim v)

abbrev Done (s: Shape N) (p: I → ℕ) (L: I → Spec P V) (r C G y: ℕ) :=
 Prepared r (C*G^2) p s.target (fun i => (L i).lev) y

lemma Done.few (h: Done s p L r C G y) (v: Site P V) :
   multiplicity s p C G y v < colours (budget r) := (h.profile v).few

lemma Done.hub (h: Done s p L r C G y) (a: P) :
   Profile (budget r) p (fun i => (L i).lev (LatticeCounts.hub a))
     (raw (C*G^2) (s.norm a) y) := h.profile (LatticeCounts.hub a)

lemma Done.rim (h: Done s p L r C G y) (v: V) :
   Profile (budget r) p (fun i => (L i).lev (LatticeCounts.rim v))
     (raw (C*G^2) (s.val v^2) y) := h.profile (LatticeCounts.rim v)

lemma Done.yp (h: Done s p L r C G y) :
   Profile (budget r) p (fun i => (L i).lev none) y := by
 simpa only [Shape.target,raw,if_true] using h.profile none

end

section
open Finset Twins

variable {P J V I: Type} {N: Net P J V} [Fintype I]
 {p: I → ℕ} {C G r y: ℕ} {s: Shape N} {L: I → Spec P V}
 {a: P} {j: J}

lemma Done.separate (h: Done s p L r C G y) (a: P) :
   Disjoint (rest p y) (rest p (raw (C*G^2) (s.norm a) y)) := by
 have d := h.disjoint none (LatticeCounts.hub a) (s.pn a).ne
 have e: raw (C*G^2) (s.target none) y = y := by simp [Shape.target,raw]
 rw [e] at d
 exact d

lemma inner_profile (loc: Located s C G p L) (h: Done s p L r C G y) (a: P) :
   Profile (budget r+budget r+20) p (fun i => (L i).root a) (s.central C G y a) := by
 have prof := profile_left_known loc.kg loc.pg (profile_mul h.yp (h.hub a) (h.separate a))
 simp_rw [loc.lg] at prof
 exact prof

lemma inner_rest (loc: Located s C G p L) (h: Done s p L r C G y) (a: P) :
   (rest p (s.central C G y a)).card = innerExtra s p C G y a := by
 rw [Shape.central,rest_mul loc.pg (Nat.mul_pos h.yp.pos (h.hub a).pos),
   rest_known loc.kg,empty_union,rest_mul h.yp.pos (h.hub a).pos,
   card_union_of_disjoint (h.separate a)]
 have e: raw (C*G^2) (s.target none) y = y := by simp [Shape.target,raw]
 unfold innerExtra multiplicity
 rw [e]
 rfl

lemma inner_integral (loc: Located s C G p L) (h: Done s p L r C G y)
   (fit: ∀ i, (L i).Fits N a j) :
   s.den a j ∣ s.central C G y a ∧ s.den a j * y ≤ s.central C G y a := by
 have ph := (h.hub a).pos
 have pos := Nat.mul_pos loc.pg ph
 have dv: s.den a j ∣ G * raw (C*G^2) (s.norm a) y := by
   apply known_divides (loc.den_known a j) (s.den_pos a j) pos
   intro i
   rw [loc.den_exp,Nat.factorization_mul loc.pg.ne' ph.ne',Finsupp.add_apply,
     loc.lg,(h.hub a).fixed]
   exact (fit i).inside
 rw [Shape.central,mul_left_comm,mul_comm y]
 exact ⟨dvd_mul_of_dvd_left dv _,Nat.mul_le_mul_right y (Nat.le_of_dvd pos dv)⟩

lemma inner_count (loc: Located s C G p L) (h: Done s p L r C G y)
   (fit: ∀ i, (L i).Fits N a j) :
   (C * (s.central C G y a / s.den a j)^2).divisors.card =
     (∏ i, (L i).center N a j) * 3 ^ innerExtra s p C G y a := by
 rw [count_quotient loc.pr (inner_profile loc h a) loc.pc loc.kc
   (loc.den_known a j) (inner_integral loc h fit).1 2, inner_rest loc h]
 simp_rw [loc.lc,loc.den_exp]
 rfl

end

section
open Finset Twins

variable {P J V I: Type} {N: Net P J V} [Fintype I]
 {p: I → ℕ} {C G r y: ℕ} {s: Shape N} {L: I → Spec P V}
 {a: P} {j: J}

lemma apart_rows (h: Done s p L r C G y) {u v: V} (ne: u ≠ v) :
   Disjoint (rest p (raw (C*G^2) (s.val u^2) y))
     (rest p (raw (C*G^2) (s.val v^2) y)) :=
 h.disjoint (rim u) (rim v) (fun q => ne (s.unique q))

lemma outer_profile (h: Done s p L r C G y) (a: P) (j: J) :
   Profile (budget r+budget r+20+budget r+20) p
     (fun i => (L i).out N a j) (s.edges C G y a j) := by
 have h₁ := profile_mul (h.rim (N.fst a j)) (h.rim (N.snd a j)) (apart_rows h (s.fs a j))
 refine profile_mul h₁ (h.rim (N.add a j)) ?_
 rw [rest_mul (h.rim _).pos (h.rim _).pos]
 exact disjoint_union_left.mpr ⟨apart_rows h (s.fa a j),apart_rows h (s.sa a j)⟩

lemma outer_rest (h: Done s p L r C G y) (a: P) (j: J) :
   (rest p (s.edges C G y a j)).card = N.total (outerExtra s p C G y) a j := by
 have pos₁ := (h.rim (N.fst a j)).pos
 have pos₂ := (h.rim (N.snd a j)).pos
 have pos₃ := (h.rim (N.add a j)).pos
 rw [Shape.edges,Net.times,rest_mul (Nat.mul_pos pos₁ pos₂) pos₃,rest_mul pos₁ pos₂,
   card_union_of_disjoint (disjoint_union_left.mpr
     ⟨apart_rows h (s.fa a j),apart_rows h (s.sa a j)⟩),
   card_union_of_disjoint (apart_rows h (s.fs a j))]
 rfl

omit [Fintype I] in
lemma den_square (loc: Located s C G p L) (a: P) (j: J) (i: I) :
   (s.den a j^2).factorization (p i) = 2*N.total (L i).row a j := by
 rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,loc.den_exp]

lemma outer_count (loc: Located s C G p L) (h: Done s p L r C G y)
   (fit: ∀ i, (L i).Fits N a j) :
   (s.edges C G y a j / s.den a j ^ 2).divisors.card =
     (∏ i, (L i).outer N a j) * 2 ^ N.total (outerExtra s p C G y) a j := by
 have prof := outer_profile h a j
 have kd := known_power (loc.den_known a j) 2
 have dv: s.den a j ^ 2 ∣ s.edges C G y a j := by
   apply known_divides kd (pow_pos (s.den_pos a j) 2) prof.pos
   intro i
   rw [den_square loc,prof.fixed]
   exact (fit i).outside
 have eq := count_quotient loc.pr prof (by decide: 0 < 1) (Known.one _) kd dv 1
 simp only [den_square loc,pow_one,one_mul,localCount,Nat.factorization_one,Finsupp.zero_apply,
   zero_add,outer_rest h] at eq
 exact eq

theorem realize (loc: Located s C G p L) (h: Done s p L r C G y)
   (fit: ∀ i, (L i).Fits N a j) :
   ∃ k: ℕ, y ≤ k ∧
     k.divisors.card = (∏ i, (L i).center N a j) * 3 ^ innerExtra s p C G y a ∧
     (k-1).divisors.card = (∏ i, (L i).outer N a j) *
       2 ^ N.total (outerExtra s p C G y) a j := by
 obtain ⟨dv,le⟩ := inner_integral loc h fit
 obtain ⟨big,eq⟩ := s.consecutive a j loc.pc h.fit dv le
 exact ⟨_,big,inner_count loc h fit,by rw [eq,outer_count loc h fit]⟩

end

/-! ## 10. Prime powers for adjusting the two counts -/

section
open Twins

variable {p: ℕ} {x b D: ℤ}

lemma solve_unit (pp: p.Prime) (nd: ¬(p:ℤ) ∣ D) (b: ℤ) :
   ∃ t: ℤ, D*t ≡ b [ZMOD p] := by
 have: Fact p.Prime := ⟨pp⟩
 have d: (D: ZMod p) ≠ 0 := by
   intro e
   apply nd
   rw [←Int.modEq_zero_iff_dvd,←ZMod.intCast_eq_intCast_iff]
   simpa using e
 let t := (b: ZMod p) / D
 refine ⟨t.val,?_⟩
 rw [←ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
 exact mul_div_cancel₀ _ d

lemma lift_simple (pp: p.Prime) (root: (p:ℤ) ∣ D*x^2-b)
   (unit: ¬(p:ℤ) ∣ 2*D*x) {a: ℕ} (pa: 0 < a) :
   ∃ y: ℤ, y ≡ x [ZMOD p] ∧ (p:ℤ)^a ∣ D*y^2-b := by
 induction a,pa using Nat.le_induction with
 | base => exact ⟨x,Int.ModEq.refl _,by simpa using root⟩
 | succ a ha ih =>
   obtain ⟨y,eq,k,hk⟩ := ih
   have dy: ¬ (p:ℤ) ∣ 2*D*y := fun t => unit ((eq.mul_left (2*D)).dvd_iff.mp t)
   obtain ⟨t,ht⟩ := solve_unit pp dy (-k)
   obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp ht
   obtain ⟨v,hv⟩ := dvd_pow_self (p:ℤ) (by omega: a ≠ 0)
   refine ⟨y+(p:ℤ)^a*t,?_,⟨D*v*t^2-u,?_⟩⟩
   · refine Int.ModEq.trans ?_ eq
     simpa only [add_zero] using (Int.ModEq.refl y).add
       (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self (p:ℤ) (by omega: a ≠ 0)) t))
   rw [pow_succ (p:ℤ) a]
   linear_combination hk - (p:ℤ)^a * hu + D * (p:ℤ)^a * t^2 * hv

lemma exact_simple (pp: p.Prime) (root: (p:ℤ) ∣ D*x^2-b)
   (unit: ¬(p:ℤ) ∣ 2*D*x) {a: ℕ} (pa: 0 < a) :
   ∃ y: ℤ, y ≡ x [ZMOD p] ∧ Level p a (D*y^2-b) := by
 obtain ⟨y,eq,dy⟩ := lift_simple pp root unit (Nat.succ_pos a)
 have near: y+(p:ℤ)^a ≡ y [ZMOD p] := by
   simpa only [add_zero] using (Int.ModEq.refl y).add
     (Int.modEq_zero_iff_dvd.mpr (dvd_pow_self (p:ℤ) pa.ne'))
 obtain ⟨k,hk⟩ := dy
 refine ⟨_,near.trans eq,Level.of_eq
   (y:=(p:ℤ)*k+2*D*y+D*(p:ℤ)^a) ?_ pp.pos ?_⟩
 · rw [pow_succ (p:ℤ) a] at hk
   linear_combination hk
 intro dvd
 have last := dvd_mul_of_dvd_right (dvd_pow_self (p:ℤ) pa.ne') D
 rw [dvd_add_left last,dvd_add_right (dvd_mul_right (p:ℤ) k)] at dvd
 exact unit ((eq.mul_left (2*D)).dvd_iff.mp dvd)

end

section
open Finset Twins

variable {D b q: ℕ} {x: ℤ}

lemma prime_for (pd: 0 < D) (pb: 0 < b) (n: ℕ) :
   ∃ q: ℕ, q.Prime ∧ n < q ∧ ∃ x: ℤ, (q:ℤ) ∣ (D:ℤ)*x^2-b := by
 let t := (n+3).factorial
 have h: 3 ≤ t := by
   have := Nat.factorial_le (show 3 ≤ n+3 by omega)
   exact (show 3 ≤ Nat.factorial 3 by decide).trans this
 have big: 2 < D*b*t^2 :=
   lt_of_lt_of_le (by nlinarith: 2 < t^2) (Nat.le_mul_of_pos_left _ (Nat.mul_pos pd pb))
 obtain ⟨q,pq,dv⟩ := Nat.exists_prime_and_dvd (by omega: D*b*t^2-1 ≠ 1)
 refine ⟨q,pq,?_,(b:ℤ)*t,?_⟩
 · by_contra! le
   have hh: q ∣ t := Nat.dvd_factorial pq.pos (by omega)
   have dv' := dvd_mul_of_dvd_right (dvd_pow hh (by decide: 2 ≠ 0)) (D*b)
   have hk := Nat.dvd_sub dv' dv
   rw [show D*b*t^2-(D*b*t^2-1) = 1 by omega] at hk
   exact pq.not_dvd_one hk
 have hd := Int.natCast_dvd_natCast.mpr dv
 rw [Int.natCast_sub (by omega),Int.natCast_one] at hd
 push_cast at hd
 rw [show (D:ℤ)*(b*t:ℤ)^2-b = (b:ℤ)*(D*b*(t:ℤ)^2-1) by ring]
 exact dvd_mul_of_dvd_right hd _

lemma target_mod (dv: (q:ℤ) ∣ form D b x): (b:ℤ) ≡ (D:ℤ)*x^2 [ZMOD q] := by
 rw [Int.modEq_iff_dvd]
 by_cases h: b = 0
 · subst b
   simp only [form,if_true] at dv
   rw [Int.natCast_zero,sub_zero]
   exact dvd_mul_of_dvd_right (dvd_pow dv (by decide: 2 ≠ 0)) _
 · simpa only [form,if_neg h] using dv

lemma small_does_not_divide {x q: ℕ} (px: 0 < x) (lt: x < q) :
   ¬(q:ℤ) ∣ (x:ℤ) := fun h => lt.not_ge (Nat.le_of_dvd px (Int.natCast_dvd_natCast.mp h))

lemma simple_at (pq: q.Prime) (odd: 2 < q) (dd: 0 < D) (ds: D < q)
   (bb: 0 < b) (bs: b < q) (root: (q:ℤ) ∣ (D:ℤ)*x^2-b) :
   ¬ (q:ℤ) ∣ 2*(D:ℤ)*x := by
 have pp := Nat.prime_iff_prime_int.mp pq
 have nd := small_does_not_divide dd ds
 have no: ¬(q:ℤ) ∣ 2 := by simpa using small_does_not_divide (by decide: 0 < 2) odd
 intro dv
 have a := (pp.dvd_or_dvd dv).resolve_left fun d => (pp.dvd_or_dvd d).elim no nd
 have hit := dvd_mul_of_dvd_right (dvd_pow a (by decide: 2 ≠ 0)) (D:ℤ)
 exact small_does_not_divide bb bs ((dvd_sub_right hit).mp root)

theorem assign {T: Type} [Fintype T] (A: T → ℕ → Prop)
   (inf: ∀ i (n: ℕ), ∃ q, Nat.Prime q ∧ n < q ∧ A i q) :
   ∃ f: T → ℕ, Primes f ∧ ∀ i, A i (f i) := by
 classical
 suffices ∀ s: Finset T, ∃ f: T → ℕ, Set.InjOn f s ∧ ∀ i ∈ s, (f i).Prime ∧ A i (f i) by
   obtain ⟨f,inj,ok⟩ := this univ
   exact ⟨f,⟨fun i => (ok i (mem_univ _)).1,fun _ _ e =>
     inj (mem_univ _) (mem_univ _) e⟩,fun i => (ok i (mem_univ _)).2⟩
 intro s
 induction s using Finset.induction with
 | empty => exact ⟨fun _ => 0,by simp⟩
 | @insert i s hi ih =>
   obtain ⟨f,inj,hf⟩ := ih
   obtain ⟨q,pp,large,hq⟩ := inf i (s.sup f)
   let g := fun a => if a = i then q else f a
   have old (a) (ha: a ∈ s): g a = f a := if_neg (show a ≠ i from fun e => hi (e ▸ ha))
   have first: g i = q := if_pos rfl
   have ne (a) (ha: a ∈ s): g a ≠ g i := by
     rw [old a ha,first]
     exact ((le_sup ha).trans_lt large).ne
   refine ⟨g,?_,?_⟩
   · intro a ha b hb e
     rcases mem_insert.mp ha with ea|h₁ <;> rcases mem_insert.mp hb with eb|h₂
     · exact ea.trans eb.symm
     · exact (ne _ h₂ (e.symm.trans (congrArg g ea))).elim
     · exact (ne _ h₁ (e.trans (congrArg g eb))).elim
     · rw [old a h₁,old b h₂] at e
       exact inj h₁ h₂ e
   · intro a ha
     rcases mem_insert.mp ha with rfl|ha
     · rw [first];exact ⟨pp,hq⟩
     · rw [old _ ha];exact hf _ ha

end

section
open Finset Twins
variable {T: Type} [Fintype T] {D q: ℕ}

lemma point_power (pd: 0 < D) (b a n: ℕ) (pa: 0 < a) :
   ∃ q: ℕ, q.Prime ∧ n < q ∧ ∃ y: ℤ, Level q a (form D b y) := by
 by_cases bz: b = 0
 · obtain ⟨q,l,pp⟩ := Nat.exists_infinite_primes (n+1)
   exact ⟨q,pp,l,(q:ℤ)^a,by simpa [form,bz] using Level.pure pp a⟩
 obtain ⟨q,pp,lt,x,dv⟩ := prime_for pd (Nat.pos_of_ne_zero bz) (n+2+D+b)
 have u := simple_at pp (by omega) pd (by omega) (Nat.pos_of_ne_zero bz) (by omega) dv
 obtain ⟨y,_,lev⟩ := exact_simple pp dv u pa
 exact ⟨q,pp,by omega,y,by simpa [form,bz] using lev⟩

lemma private_power [DecidableEq T] {B: T → ℕ}
   (pd: 0 < D) (inj: Function.Injective B) (v: T) (a n: ℕ) :
   ∃ q: ℕ, q.Prime ∧ n < q ∧ ∃ y: ℤ, ∀ w, Level q
     (if w = v then a else 0) (form D (B w) y) := by
 by_cases az: a = 0
 · obtain ⟨q,l,pp⟩ := Nat.exists_infinite_primes (n+3+D+2*Fintype.card T)
   obtain ⟨y,hy⟩ := avoid_targets pp (fun dv => by have := Nat.le_of_dvd (by decide) dv;omega)
     (fun dv => by have := Nat.le_of_dvd pd dv;omega) B (by omega)
   exact ⟨q,pp,by omega,y,fun w => by simpa [az] using hy w⟩
 obtain ⟨q,pp,lt,y,lev⟩ := point_power pd (B v) a (n+univ.sup B) (Nat.pos_of_ne_zero az)
 have high (w): B w < q := lt_of_le_of_lt
   ((le_sup (f:=B) (mem_univ w)).trans (Nat.le_add_left _ _)) lt
 refine ⟨q,pp,by omega,y,?_⟩
 intro w
 split
 · rename_i hw
   subst w
   exact lev
 rename_i ne
 apply Level.iff_zero.mpr
 intro dw
 have dv := dvd_trans (dvd_pow_self (q:ℤ) az) lev.1
 exact ne (inj ((Int.natCast_modEq_iff.mp
   ((target_mod dw).trans (target_mod dv).symm)).eq_of_lt_of_lt (high w) (high v)))

lemma add_powers {I: Type} [Fintype I] [DecidableEq T]
   {p: I → ℕ} {B: T → ℕ} (pd: 0 < D) (inj: Function.Injective B)
   (pr: Primes p) (t: T → ℕ) :
   ∃ q: T → ℕ, Primes (Sum.elim p q) ∧
     ∀ v, ∃ y: ℤ, ∀ w, Level (q v) (if w = v then t v else 0) (form D (B w) y) := by
 let A := fun v k => univ.sup p < k ∧
   ∃ y: ℤ, ∀ w, Level k (if w = v then t v else 0) (form D (B w) y)
 have inf (v) (n: ℕ): ∃ q, Nat.Prime q ∧ n < q ∧ A v q := by
   obtain ⟨q,pp,lt,ok⟩ := private_power pd inj v (t v) (n+univ.sup p)
   exact ⟨q,pp,by omega,by omega,ok⟩
 obtain ⟨q,pq,good⟩ := assign A inf
 exact ⟨q,pr.join pq (fun i v => ((le_sup (f:=p) (mem_univ i)).trans_lt (good v).1).ne),
   fun v => (good v).2⟩

end

/-! ## 11. Exact counts for all planes -/

section
open Finset Twins

variable {P J V I: Type} {N: Net P J V} [Fintype I]
 {p: I → ℕ} {C G r y: ℕ} {s: Shape N} {L: I → Spec P V}
 {a: P} {j: J}

def middle (N: Net P J V) (L: I → Spec P V) (a: P) (j: J) :=
 ∏ i, (L i).center N a j

def ends (N: Net P J V) (L: I → Spec P V) (a: P) (j: J) :=
 ∏ i, (L i).outer N a j

def limit (r: ℕ) := colours (budget r)

structure Table (r: ℕ) (s: Shape N) (C G: ℕ) (p: I → ℕ) (L: I → Spec P V)
  : Prop extends Located s C G p L where
 small: ∀ q: ℕ, q.Prime → q ≤ 2^r → ∃ i, q = p i
 ready: ∀ i, ∃ t, ∀ v, Level (p i) ((L i).lev v) (form (C*G^2) (s.target v) t)
 fits: ∀ a j i, (L i).Fits N a j

def predicts (N: Net P J V) (r X Y: ℕ) (cc oo: P → J → ℕ): Prop :=
 ∀ u: P → ℕ, (∀ a, u a < 2*limit r) →
 ∀ b: V → ℕ, (∀ v, b v < limit r) →
 ∃ a j, cc a j * 3^(u a) = X ∧ oo a j * 2^(N.total b a j) = Y

def Abundant (X Y: ℕ): Prop :=
 ∀ n: ℕ, ∃ k: ℕ, n < k ∧ k.divisors.card = X ∧ (k-1).divisors.card = Y

def Enough (P V: Type) [Fintype P] [Fintype V] (r: ℕ) :=
 2*Fintype.card (Site P V) ≤ 2^r

theorem Table.obtain_counts [Fintype P] [Fintype V] {X Y: ℕ}
   (t: Table r s C G p L) (cap: Enough P V r)
   (all: predicts N r X Y (middle N L) (ends N L)) :
   Abundant X Y := by
 classical
 intro n
 have d := product_known t.kc (known_power t.kg 2) t.pc (pow_pos t.pg 2)
 have two: 2 ≤ 2^r := le_trans (by
   have := Fintype.card_pos (α:=Site P V)
   omega) cap
 obtain ⟨y,ny,h⟩ := final_sieve (Nat.mul_pos t.pc (pow_pos t.pg 2)) t.pr d cap two
   t.small s.target (fun i => (L i).lev) t.ready n
 have ok: Done s p L r C G y := h
 have me (a: P): innerExtra s p C G y a < 2*limit r := by
   rw [innerExtra,two_mul]
   exact Nat.add_lt_add (ok.few none) (ok.few (hub a))
 obtain ⟨a,j,c,o⟩ := all _ me (outerExtra s p C G y) (fun v => ok.few (rim v))
 obtain ⟨k,le,ic,oc⟩ := realize t.toLocated ok (t.fits a j)
 exact ⟨k,ny.trans_le le,ic.trans c,oc.trans o⟩

end

section
open Finset Twins

variable {P J V I: Type} {N: Net P J V} [Fintype I]
 {p: I → ℕ} {C G r y: ℕ} {s: Shape N} {L: I → Spec P V}
 {a: P} {j: J}

variable [DecidableEq (Site P V)]

def plusOne (v: Site P V) (a: ℕ): Spec P V where
 c := 0
 g := 0
 row := fun _ => 0
 lev := fun w => if w = v then a else 0

def augment (L: I → Spec P V) (t: Site P V → ℕ): I ⊕ Site P V → Spec P V :=
 Sum.elim L (fun v => plusOne v (t v))

lemma plus_fits (N: Net P J V) (v: Site P V) (e: ℕ) (a: P) (j: J) :
   (plusOne v e).Fits N a j := by
 constructor
 · simp [Net.total,plusOne]
 · simp [Net.total,plusOne]

lemma Table.augmentable [Fintype P] [Fintype V] (tab: Table r s C G p L)
   (t: Site P V → ℕ): ∃ q: Site P V → ℕ,
     Table r s C G (Sum.elim p q) (augment L t) := by
 have pd := Nat.mul_pos tab.pc (pow_pos tab.pg 2)
 obtain ⟨q,pr,ok⟩ := add_powers pd s.inject tab.pr t
 let f := Sum.elim p q
 have lift (i): ∃ k, p i = f k := ⟨.inl i,rfl⟩
 have z (v: Site P V) (i: I): q v ≠ p i :=
   fun he => Sum.inr_ne_inl (pr.inj (show f (.inr v) = f (.inl i) from he))
 have placed: Located s C G f (augment L t) := by
   refine ⟨pr,tab.pc,tab.pg,tab.kc.lift lift,tab.kg.lift lift,
     fun v => (tab.kv v).lift lift,?_,?_,?_⟩
   · rintro (i|v)
     · exact tab.lc i
     · exact tab.kc.off (z v)
   · rintro (i|v)
     · exact tab.lg i
     · exact tab.kg.off (z v)
   · rintro (i|v) w
     · exact tab.lv i w
     · exact (tab.kv w).off (z v)
 refine ⟨q,placed,?_,?_,?_⟩
 · intro l pl ll
   obtain ⟨i,e⟩ := tab.small l pl ll
   exact ⟨.inl i,e⟩
 · rintro (i|v)
   · exact tab.ready i
   · exact ok v
 · rintro x k (i|v)
   · exact tab.fits x k i
   · exact plus_fits N v (t v) x k

def factor (t: Site P V → ℕ) (k: ℕ) (u v: Site P V) :=
 k * ((plusOne v (t v)).lev u) + 1

lemma one_factor [Fintype P] [Fintype V] (t: Site P V → ℕ) (k: ℕ) (u: Site P V) :
   (∏ v, factor t k u v) = k*t u+1 := by
 rw [prod_eq_single u]
 · simp [factor,plusOne]
 · intro v _ ne
   simp [factor,plusOne,Ne.symm ne]
 · simp

end

section
open Finset Twins

variable {P J V I: Type} {N: Net P J V} [Fintype I]
 {p: I → ℕ} {C G r y: ℕ} {s: Shape N} {L: I → Spec P V}
 {a: P} {j: J}

variable [DecidableEq (Site P V)] (t: Site P V → ℕ)

lemma at_center (N: Net P J V) (a: P) (j: J) (v: Site P V) :
   (plusOne v (t v)).center N a j =
     factor t 2 none v * factor t 2 (hub a) v := by
 by_cases h: (none: Site P V) = v
 · subst v
   simp [Spec.center,localCount,Spec.root,Net.total,plusOne,factor,hub]
 · simp [Spec.center,localCount,Spec.root,Net.total,plusOne,factor,h]

lemma at_edges (s: Shape N) (a: P) (j: J) (v: Site P V) :
   (plusOne v (t v)).outer N a j =
     factor t 1 (rim (N.fst a j)) v * factor t 1 (rim (N.snd a j)) v *
       factor t 1 (rim (N.add a j)) v := by
 by_cases e: rim (N.fst a j) = v
 · subst v
   simp [factor,Spec.outer,Spec.out,Net.total,plusOne,rim,(s.fs a j).symm,(s.fa a j).symm]
 by_cases z: rim (N.snd a j) = v
 · subst v
   simp [factor,Spec.outer,Spec.out,Net.total,plusOne,rim,s.fs,(s.sa a j).symm]
 simp [factor,Spec.outer,Spec.out,Net.total,plusOne,e,z]

variable [Fintype P] [Fintype V]

def extraCenter (t: Site P V → ℕ) (a: P) :=
 (2*t none+1)*(2*t (hub a)+1)
def extraEnds (N: Net P J V) (t: Site P V → ℕ) (a: P) (j: J) :=
 N.times (fun v => t (rim v)+1) a j

lemma middle_aug (N: Net P J V) (L: I → Spec P V) (a: P) (j: J) :
   middle N (augment L t) a j = middle N L a j * extraCenter t a := by
 rw [middle,Fintype.prod_sum_type]
 change middle N L a j * (∏ v, (plusOne v (t v)).center N a j) = _
 simp_rw [at_center t,prod_mul_distrib,one_factor]
 rfl

lemma ends_aug (s: Shape N) (L: I → Spec P V) (a: P) (j: J) :
   ends N (augment L t) a j = ends N L a j * extraEnds N t a j := by
 rw [ends,Fintype.prod_sum_type]
 change ends N L a j * (∏ v, (plusOne v (t v)).outer N a j) = _
 simp_rw [at_edges t s,prod_mul_distrib,one_factor,one_mul]
 rfl

theorem Table.counts {X Y: ℕ} (tab: Table r s C G p L) (cap: Enough P V r)
   (all: predicts N r X Y (fun a j => middle N L a j * extraCenter t a)
     (fun a j => ends N L a j * extraEnds N t a j)) :
   Abundant X Y := by
 obtain ⟨_,t'⟩ := tab.augmentable t
 apply t'.obtain_counts cap
 have c := funext fun a => funext fun j => middle_aug t N L a j
 have o := funext fun a => funext fun j => ends_aug t s L a j
 rwa [c,o]

end

/-! ## 12. Prescribing a signed difference -/

section
open Finset

def Smooth (b x: ℕ): Prop := ∃ k: ℕ, x ∣ b^k

namespace Smooth
variable {b c x y: ℕ}

lemma one (b: ℕ): Smooth b 1 := ⟨0,one_dvd _⟩

lemma mul (hx: Smooth b x) (hy: Smooth b y): Smooth b (x*y) := by
 obtain ⟨k,l⟩ := hx
 obtain ⟨j,r⟩ := hy
 exact ⟨k+j,by rw [pow_add];exact mul_dvd_mul l r⟩

lemma pow (hx: Smooth b x) (e: ℕ): Smooth b (x^e) := by
 obtain ⟨k,l⟩ := hx
 exact ⟨k*e,by rw [pow_mul];exact pow_dvd_pow_of_dvd l _⟩

lemma prod {I: Type} {S: Finset I} {f: I → ℕ} (h: ∀ i ∈ S, Smooth b (f i)) :
   Smooth b (∏ i ∈ S, f i) := by
 classical
 induction S using Finset.induction with
 | empty => simp only [prod_empty];exact one b
 | @insert i s ne ih =>
   rw [prod_insert ne]
   exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma positive (hx: Smooth b x) (hb: 0 < b): 0 < x := by
 obtain ⟨k,l⟩ := hx
 exact Nat.pos_of_dvd_of_pos l (pow_pos hb _)

lemma coprime (hx: Smooth b x) (hy: Smooth c y) (h: b.Coprime c) :
   x.Coprime y := by
 obtain ⟨k,l⟩ := hx
 obtain ⟨j,r⟩ := hy
 exact ((((h.pow_left k).pow_right j).of_dvd_left l).of_dvd_right r)

end Smooth

abbrev InsideOnly := Smooth 2145
abbrev OutsideOnly := Smooth 14

lemma three_in: InsideOnly 3 := ⟨1,by decide⟩
lemma five_in: InsideOnly 5 := ⟨1,by decide⟩
lemma eleven_in: InsideOnly 11 := ⟨1,by decide⟩
lemma thirteen_in: InsideOnly 13 := ⟨1,by decide⟩
lemma two_out: OutsideOnly 2 := ⟨1,by decide⟩
lemma seven_out: OutsideOnly 7 := ⟨1,by decide⟩

lemma positive_linear {A B: ℕ} (pA: 0 < A) (pB: 0 < B) (cp: A.Coprime B)
   (eb: Even B) {r: ℤ} (hr: Odd r) :
   ∃ a b: ℕ, Odd a ∧ 0 < b ∧ (A:ℤ)*a - (B:ℤ)*b = r := by
 have id := Nat.gcd_eq_gcd_ab A B
 rw [cp.gcd_eq_one,Nat.cast_one] at id
 let x := A.gcdA B*r
 let y := -(A.gcdB B*r)
 have lin: (A:ℤ)*x-(B:ℤ)*y = r := by
   unfold x y
   linarith [congrArg (fun z => z*r) id]
 let k := |x| + |y| + 1
 have kx: -x < k := by unfold k;linarith [neg_le_abs x,abs_nonneg y]
 have ky: -y < k := by unfold k;linarith [neg_le_abs y,abs_nonneg x]
 have pk: 0 < k := by unfold k;positivity
 have ax: 0 < x + (B:ℤ)*k := by
   have a: (1:ℤ) ≤ B := by omega
   linarith [le_mul_of_one_le_left pk.le a]
 have byy: 0 < y + (A:ℤ)*k := by
   have a: (1:ℤ) ≤ A := by omega
   linarith [le_mul_of_one_le_left pk.le a]
 let a := (x + B*k).toNat
 let b := (y + A*k).toNat
 have eq: (A:ℤ)*a - (B:ℤ)*b = r := by
   unfold a b
   rw [Int.toNat_of_nonneg ax.le, Int.toNat_of_nonneg byy.le]
   linarith
 refine ⟨a,b,?_,by unfold b;omega,eq⟩
 by_contra bad
 have ev := (Int.even_coe_nat a).mpr (Nat.not_odd_iff_even.mp bad)
 have er := (ev.mul_left (A:ℤ)).sub (((Int.even_coe_nat B).mpr eb).mul_right (b:ℤ))
 rw [eq] at er
 exact Int.not_even_iff_odd.mpr hr er

def PairFamily (h: ℕ): Prop :=
 ∃ A B: ℕ, InsideOnly A ∧ OutsideOnly B ∧ Even B ∧
   ∀ a b: ℕ, Odd a → 0 < b → Abundant (2^(h+1)*A*a) (2^(h+1)*B*b)

def Fixed (z: ℤ): Prop :=
 ∃ x y: ℕ, (x:ℤ)-y=z ∧ Abundant x y

lemma PairFamily.signed {h: ℕ} (data: PairFamily h) {z: ℤ} (hz: Odd z) :
   Fixed (2^(h+1)*z) := by
 obtain ⟨A,B,ha,hb,ev,all⟩ := data
 obtain ⟨a,b,odd,pb,eq⟩ := positive_linear (ha.positive (by decide))
   (hb.positive (by decide)) (ha.coprime hb (by decide)) ev hz
 refine ⟨_,_,?_,all a b odd pb⟩
 push_cast
 rw [←eq]
 ring

end

section
open Finset Twins

variable {P J V I: Type} {N: Net P J V} [Fintype I]
 {p: I → ℕ} {C G r y: ℕ} {s: Shape N} {L: I → Spec P V}
 {a: P} {j: J}

variable {h d: ℕ} {first: V → Bool} {ξ: P → ℕ} {δ: P → J → ℕ}

def Roles (N: Net P J V) (first: V → Bool): Prop :=
 ∀ a j, first (N.fst a j) = true ∧ first (N.snd a j) = false ∧ first (N.add a j) = false

def Matches (N: Net P J V) (r M: ℕ) (w k δ: P → J → ℕ): Prop :=
 ∀ u: P → ℕ, (∀ a, u a < 2*limit r) →
 ∀ b: V → ℕ, (∀ v, b v < limit r) →
 ∃ a j, w a j = M+u a ∧ 2*k a j = δ a j + N.total b a j

structure Alignment (N: Net P J V) (L: I → Spec P V) (r h: ℕ) where
 A: ℕ
 F: ℕ
 d: ℕ
 M: ℕ
 β: V → ℕ
 ξ: P → ℕ
 δ: P → J → ℕ
 w: P → J → ℕ
 k: P → J → ℕ
 inward: InsideOnly A
 odd: Odd F
 outward: ∀ v, OutsideOnly (β v)
 cap: ∀ a, ξ a ≤ d
 hit: Matches N r M w k δ
 mid: ∀ a j, middle N L a j * F * 3^(w a j) = 2^(h+1)*A*3^(ξ a)
 side: ∀ a j, ends N L a j * 2^(2*k a j) = 2^(δ a j)*N.times β a j

variable [Fintype P] [Fintype V]

lemma Table.factors {X Y F: ℕ} {B: V → ℕ} {A: P → ℕ}
   (tab: Table r s C G p L) (cap: Enough P V r)
   (z: Odd F) (o: ∀ a, Odd (A a)) (g: ∀ v, 0 < B v)
   (all: predicts N r X Y (fun a j => middle N L a j * (F*A a))
     (fun a j => ends N L a j * N.times B a j)) :
   Abundant X Y := by
 classical
 obtain ⟨f,hf⟩ := z
 choose e he using o
 let t: Site P V → ℕ := fun x => Option.elim x f (Sum.elim e (fun v => B v-1))
 refine tab.counts (t:=t) cap ?_
 have eq (a): extraCenter t a = F*A a := by
   change (2*f+1)*(2*e a+1) = F*A a
   rw [hf,he a]
 have h (a j): extraEnds N t a j = N.times B a j := by
   have aux: (fun v => t (rim v)+1) = B :=
     funext fun v => Nat.sub_add_cancel (g v)
   rw [extraEnds,aux]
 simp_rw [eq,h]
 exact all

namespace Alignment
omit [Fintype P]

variable (D: Alignment N L r h)

def scale (D: Alignment N L r h) := ∏ v, D.β v

lemma smooth: OutsideOnly D.scale := Smooth.prod (fun v _ => D.outward v)

lemma pad (v: V): D.β v ∣ D.scale := dvd_prod_of_mem D.β (mem_univ v)

def allowance (first: V → Bool) (b: ℕ) (v: V) :=
 D.scale / D.β v * (if first v then 2^(h+1)*2*b else 1)

lemma allowance_pos {b: ℕ} (pb: 0 < b) (v: V): 0 < D.allowance first b v := by
 have div := Nat.div_dvd_of_dvd (D.pad v)
 have pos := Nat.pos_of_dvd_of_pos div (D.smooth.positive (by decide))
 unfold allowance
 split <;> positivity

lemma allowance_total (roles: Roles N first) (b: ℕ) (a: P) (j: J) :
   N.times D.β a j * N.times (D.allowance first b) a j =
     2^(h+1)*(2*D.scale^3)*b := by
 obtain ⟨x,y,z⟩ := roles a j
 have fix (v): D.β v * (D.scale / D.β v) = D.scale := Nat.mul_div_cancel' (D.pad v)
 let u := N.fst a j
 let v := N.snd a j
 let w := N.add a j
 simp only [Net.times,allowance,x,y,z,if_true,Bool.false_eq_true,if_false]
 trans 2^(h+1)*(2*((D.β u * (D.scale/D.β u)) * (D.β v * (D.scale/D.β v)) *
   (D.β w * (D.scale/D.β w))))*b
 · unfold u v w;ring
 · rw [fix,fix,fix];ring

end Alignment
end

section
open Finset Twins

variable {P J V I: Type} {N: Net P J V} [Fintype I]
 {p: I → ℕ} {C G r y: ℕ} {s: Shape N} {L: I → Spec P V}
 {a: P} {j: J}
variable {h: ℕ} {first: V → Bool}

namespace Alignment
variable (E: Alignment N L r h)

def pay (a: P) := 3^(E.d-E.ξ a) * 3^E.M

lemma mid_value (a: P) (j: J) (u m: ℕ) (eq: E.w a j = E.M + u) :
   middle N L a j * (E.F*m*E.pay a) * 3^u = 2^(h+1)*(E.A*3^E.d)*m := by
 calc
   _ = (middle N L a j * E.F * 3^(E.w a j)) * 3^(E.d-E.ξ a)*m := by
     rw [eq,pow_add,pay]
     ring
   _ = _ := by
     rw [E.mid, mul_assoc (2^(h+1)*E.A) (3^(E.ξ a)), ←pow_add,Nat.add_sub_of_le (E.cap a)]
     ring

variable [Fintype V]

lemma side_value (roles: Roles N first) (a: P) (j: J) (n z: ℕ)
   (eq: 2*E.k a j = E.δ a j+z) :
   ends N L a j * N.times (E.allowance first n) a j * 2^z =
     2^(h+1)*(2*E.scale^3)*n := by
 apply mul_left_cancel₀ (by positivity: (2:ℕ)^(E.δ a j) ≠ 0)
 calc
   _ = ends N L a j * 2^(2*E.k a j) * N.times (E.allowance first n) a j := by
     rw [eq,pow_add]
     ring
   _ = _ := by rw [E.side,mul_assoc,E.allowance_total roles]

theorem finish [Fintype P] (roles: Roles N first) (tab: Table r s C G p L)
   (cap: Enough P V r) (E: Alignment N L r h): PairFamily h := by
 classical
 refine ⟨E.A*3^E.d,2*E.scale^3,E.inward.mul (three_in.pow _),
   two_out.mul (E.smooth.pow _),even_two.mul_right _,?_⟩
 intro a b ha hb
 have payOdd (x: P): Odd (E.pay x) := by
   have o: Odd (3:ℕ) := by decide
   exact o.pow.mul o.pow
 refine tab.factors cap (E.odd.mul ha) payOdd (E.allowance_pos (first:=first) hb) ?_
 intro u hu v hv
 obtain ⟨x,j,m,w⟩ := E.hit u hu v hv
 exact ⟨x,j,E.mid_value x j _ a m,E.side_value roles x j b _ w⟩

end Alignment
end

section
open Finset Twins

variable {P J V I: Type} {N: Net P J V} [Fintype I]
 {p: I → ℕ} {C G r y: ℕ} {s: Shape N} {L: I → Spec P V}
 {a: P} {j: J}

structure Valid (s: Shape N) (C q: ℕ) (L: Spec P V): Prop where
 lc: C.factorization q = L.c
 lv: ∀ v, (s.val v).factorization q = L.row v
 fits: ∀ a j, L.Fits N a j
 ready: ∀ G: ℕ, 0 < G → G.factorization q = L.g →
   ∃ t, ∀ v, Level q (L.lev v) (form (C*G^2) (s.target v) t)

def ValidSet (s: Shape N) (C: ℕ) (p: I → ℕ) (L: I → Spec P V): Prop :=
 ∀ i, Valid s C (p i) (L i)

omit [Fintype I] in
lemma ValidSet.append {K: Type} {q: K → ℕ} {U: K → Spec P V}
   (h: ValidSet s C p L) (f: ValidSet s C q U) :
   ValidSet s C (Sum.elim p q) (Sum.elim L U) := by
 rintro (i|k)
 · exact h i
 · exact f k

lemma middle_append {K: Type} [Fintype K] (N: Net P J V)
   (X: I → Spec P V) (Y: K → Spec P V) (a: P) (j: J) :
   middle N (Sum.elim X Y) a j = middle N X a j * middle N Y a j := by
 rw [middle,Fintype.prod_sum_type]
 rfl

lemma ends_append {K: Type} [Fintype K] (N: Net P J V)
   (X: I → Spec P V) (Y: K → Spec P V) (a: P) (j: J) :
   ends N (Sum.elim X Y) a j = ends N X a j * ends N Y a j := by
 rw [ends,Fintype.prod_sum_type]
 rfl

def Covers (p: I → ℕ) (r: ℕ) := ∀ q: ℕ, q.Prime → q ≤ 2^r → ∃ i, q = p i

lemma ValidSet.assemble (h: ValidSet s C p L) (pr: Primes p) (pc: 0 < C)
   (kc: Known p C) (kv: ∀ v, Known p (s.val v)) (small: Covers p r) :
   ∃ G, Table r s C G p L := by
 let g := fun i => (L i).g
 let G := ∏ i, p i ^ g i
 have known: Known p G := fun q hq => pr.locate (Nat.prime_of_mem_primeFactors hq)
   (Nat.dvd_of_mem_primeFactors hq)
 have pg := pr.prod_pos g
 exact ⟨G,⟨pr,pc,pg,kc,known,kv,fun i => (h i).lc,pr.prod_level g,fun i => (h i).lv⟩,
   small,fun i => (h i).ready G pg (pr.prod_level g i),fun a j i => (h i).fits a j⟩

lemma ValidSet.family [Fintype P] [Fintype V] {h: ℕ} {first: V → Bool}
   (good: ValidSet s C p L) (pr: Primes p) (pc: 0 < C)
   (kc: Known p C) (kv: ∀ v, Known p (s.val v)) (small: Covers p r)
   (cap: Enough P V r) (role: Roles N first) (E: Alignment N L r h): PairFamily h := by
 obtain ⟨_,tab⟩ := good.assemble pr pc kc kv small
 exact E.finish role tab cap

end

/-! ## 13. Contributions of ordinary and exceptional primes -/

section
open Finset Twins

variable {P J V: Type} {N: Net P J V} {s: Shape N}
   {q c g C D x: ℕ}

def levels (z: ℕ) (f: P → ℕ) (d: V → ℕ): Site P V → ℕ :=
 fun v => Option.elim v z (Sum.elim f d)

lemma absent_level (pp: q.Prime) (hx: 0 < x) (hz: x.factorization q = 0) :
   ¬q ∣ x := by
 intro dv
 have := (pp.pow_dvd_iff_le_factorization (k:=1) hx.ne').mp (by simpa using dv)
 omega

lemma neg_level {a: ℕ} {z: ℤ} (h: Level q a z): Level q a (-z) := by
 simpa only [Level,dvd_neg] using h

lemma hit_large {n a: ℕ} (pp: q.Prime) (pd: 0 < D) (pn: 0 < n)
   (nx: n.factorization q = a) (lt: a < D.factorization q) (y: ℤ) :
   Level q a (form D n y) := by
 have h := neg_level ((Level.exact_nat pp pn).mpr nx)
 have dv := (pp.pow_dvd_iff_le_factorization pd.ne').mpr
   (show a+1 ≤ D.factorization q from lt)
 have d: (q:ℤ)^(a+1) ∣ (D:ℤ) := by exact_mod_cast dv
 rw [form,if_neg pn.ne',sub_eq_add_neg]
 apply h.transfer _ (by omega: a < a+1)
 simpa only [zero_add] using (Int.modEq_zero_iff_dvd.mpr
   (dvd_mul_of_dvd_left d (y^2))).add (Int.ModEq.refl (-(n:ℤ)))

lemma one_level (pp: q.Prime): Level q 0 (1:ℤ) := by simpa using Level.pure pp 0

def dense (c g η: ℕ) (z: V → ℕ): Spec P V :=
 ⟨c,g,z,levels 0 (fun _ => η) (fun v => 2*z v)⟩

lemma dense_fits {η: ℕ} {z: V → ℕ} {a: P} {j: J}
   (fit: N.total z a j ≤ g + η): (dense c g η z).Fits N a j := by
 constructor
 · exact fit
 · simp only [Spec.out,Net.total,dense,levels,rim,Option.elim_some,Sum.elim_inr]
   omega

lemma dense_outer (N: Net P J V) (c g η: ℕ) (z: V → ℕ) (a: P) (j: J) :
   (dense c g η z).outer N a j = 1 := by
 simp only [Spec.outer,Spec.out,Net.total,dense,levels,rim,Option.elim_some,Sum.elim_inr]
 omega

lemma dense_center (N: Net P J V) (c g η: ℕ) (z: V → ℕ) (a: P) (j: J) :
   (dense c g η z).center N a j = c + 2*(g+η-N.total z a j)+1 := by
 simp [dense,Spec.center,Spec.root,localCount,levels,hub]

lemma dense_valid {η: ℕ} {z: V → ℕ} (pp: q.Prime) (pc: 0 < C)
   (hc: C.factorization q = c) (hr: ∀ v, (s.val v).factorization q = z v)
   (hn: ∀ a, (s.norm a).factorization q = η)
   (tn: η < c+2*g) (tr: ∀ v, 2*z v < c+2*g)
   (fit: ∀ a j, N.total z a j ≤ g + η) :
   Valid s C q (dense c g η z) := by
 refine ⟨hc,hr,fun a j => dense_fits (fit a j),?_⟩
 intro G pg hg
 change G.factorization q = g at hg
 have pd := Nat.mul_pos pc (pow_pos pg 2)
 have d: (C*G^2).factorization q = c+2*g := by
   rw [Nat.factorization_mul pc.ne' (pow_pos pg 2).ne',Finsupp.add_apply,
     Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hc,hg]
 refine ⟨1,?_⟩
 rintro (_|(a|v))
 · exact one_level pp
 · exact hit_large pp pd (s.pn a) (hn a) (tn.trans_le d.ge) _
 · have h: (s.val v ^2).factorization q = 2*z v := by
     rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hr]
   exact hit_large pp pd (pow_pos (s.pos v) 2) h ((tr v).trans_le d.ge) _

end

section
open Finset Twins

variable {P J V: Type} {N: Net P J V} {s: Shape N}
   {q g C G x: ℕ}

lemma level_one_split (pp: q.Prime) (px: 0 < x) (ex: x.factorization q = 1) :
   ∃ z: ℕ, x = q*z ∧ 0 < z ∧ ¬ q ∣ z := by
 have dv := (pp.pow_dvd_iff_le_factorization (k:=1) px.ne').mpr ex.ge
 rw [pow_one] at dv
 obtain ⟨z,rfl⟩ := dv
 refine ⟨z,rfl,Nat.pos_of_mul_pos_left px,?_⟩
 intro dz
 have e := (pp.pow_dvd_iff_le_factorization (k:=2) px.ne').mp
   (by rw [sq];exact mul_dvd_mul (dvd_refl _) dz)
 omega

lemma exact_outer_two (pp: q.Prime) (large: 4 < q)
   (pc: 0 < C) (pg: 0 < G) (px: 0 < x) (ec: C.factorization q = 0)
   (eg: G.factorization q = 1) (ex: x.factorization q = 1) :
   ∃ t: ℤ, Level q 0 t ∧ Level q 2 (form (C*G^2) (x^2) t) := by
 obtain ⟨u,rfl,_,nu⟩ := level_one_split pp pg eg
 obtain ⟨v,rfl,pv,_⟩ := level_one_split pp px ex
 let B: Bool → ℕ := fun i => if i then v^2 else 0
 have nd: ¬ q ∣ C*u^2 := fun h =>
   nu (pp.dvd_of_dvd_pow ((pp.dvd_or_dvd h).resolve_left (absent_level pp pc ec)))
 obtain ⟨t,ht⟩ := avoid_targets pp (fun d => by have := Nat.le_of_dvd (by decide) d;omega)
   nd B (by simpa using large)
 have hi: Level q 0 ((↑(C*u^2):ℤ)*t^2-↑(v^2:ℕ)) := by
   simpa [B,form,pv.ne'] using ht true
 refine ⟨t,ht false,Level.of_eq ?_ pp.pos (Level.iff_zero.mp hi)⟩
 rw [form,if_neg (pow_pos px 2).ne']
 push_cast
 ring

def spike [DecidableEq V] (v: V) (w: V): ℕ := if w = v then 1 else 0

lemma on_three {u v w z: V} [DecidableEq V] (uv: u ≠ v) (uw: u ≠ w) (vw: v ≠ w) :
   spike z u + spike z v + spike z w ≤ 1 := by
 unfold spike
 split_ifs <;> first | omega | grind

lemma single_valid [DecidableEq V] {v: V}
   (pp: q.Prime) (large: 4 < q) (pc: 0 < C) (ec: C.factorization q = 0)
   (hr: ∀ w, (s.val w).factorization q = spike v w)
   (hn: ∀ a, (s.norm a).factorization q = 0) (pg: 0 < g) :
   Valid s C q (dense 0 g 0 (spike v)) := by
 have fit (a: P) (j: J): N.total (spike v) a j ≤ g+0 :=
   le_trans (on_three (s.fs a j) (s.fa a j) (s.sa a j)) (by omega)
 by_cases e: g = 1
 · subst g
   refine ⟨ec,hr,fun a j => dense_fits (fit a j),?_⟩
   intro G gp ge
   change G.factorization q = 1 at ge
   obtain ⟨t,unit,hit⟩ := exact_outer_two pp large pc gp (s.pos v) ec ge
     (by rw [hr];simp [spike])
   have pd := Nat.mul_pos pc (pow_pos gp 2)
   have pos: 0 < (C*G^2).factorization q := by
     rw [Nat.factorization_mul pc.ne' (pow_pos gp 2).ne',Finsupp.add_apply,
       Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,ec,ge]
     decide
   refine ⟨t,?_⟩
   rintro (_|(a|w))
   · exact unit
   · exact hit_large pp pd (s.pn a) (hn a) pos t
   · change Level q (2*spike v w) (form _ (s.val w ^2) t)
     by_cases eq: w = v
     · subst w;simpa [spike] using hit
     rw [spike,if_neg eq,mul_zero]
     apply hit_large pp pd (pow_pos (s.pos w) 2) _ pos
     rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hr,spike,if_neg eq,mul_zero]
 exact dense_valid pp pc ec hr hn (by omega) (fun w => by
   unfold spike;split <;> omega) fit

end

section
open Finset Twins

variable {P J V: Type} {N: Net P J V} {s: Shape N}
   {q c C: ℕ}

def emptySpec (c: ℕ): Spec P V := dense c 0 0 (fun _ => 0)

lemma empty_center (N: Net P J V) (a: P) (j: J) :
   (emptySpec c).center N a j = c+1 := by
 simp [emptySpec,dense_center,Net.total]

lemma empty_outer (N: Net P J V) (a: P) (j: J) :
   (emptySpec c).outer N a j = 1 := dense_outer ..

lemma empty_valid [Fintype P] [Fintype V] (pp: q.Prime) (pc: 0 < C)
   (large: 2*Fintype.card (Site P V) < q) (hc: C.factorization q = c)
   (hr: ∀ v, (s.val v).factorization q = 0)
   (hn: ∀ a, (s.norm a).factorization q = 0) :
   Valid s C q (emptySpec c) := by
 have fit (a: P) (j: J): N.total (fun _ => 0) a j ≤ 0+0 := le_rfl
 by_cases e: c = 0
 · rw [e] at hc ⊢
   refine ⟨hc,hr,fun a j => dense_fits (fit a j),?_⟩
   intro G pg eg
   have nd: ¬q ∣ C*G^2 := fun h =>
     absent_level pp pg eg (pp.dvd_of_dvd_pow
       ((pp.dvd_or_dvd h).resolve_left (absent_level pp pc hc)))
   have size := Fintype.card_pos (α:=Site P V)
   obtain ⟨t,ht⟩ := avoid_targets pp
     (fun dv => by have := Nat.le_of_dvd (by decide) dv;omega) nd s.target large
   refine ⟨t,?_⟩
   rintro (_|(a|v))
   · exact ht none
   · exact ht (hub a)
   · exact ht (rim v)
 exact dense_valid pp pc hc hr hn (by omega) (fun _ => by omega) fit

def coeff (h ℓ: ℕ) (mode: Bool) := 7^mode.toNat * ℓ^(auxLevel h mode)
lemma coeff_pos {ℓ: ℕ} (pl: ℓ.Prime) (h: ℕ) (mode: Bool) :
   0 < coeff h ℓ mode := Nat.mul_pos (by positivity) (pow_pos pl.pos _)

lemma coeff_known {I: Type} {p: I → ℕ} (h ℓ: ℕ) (mode: Bool)
   (pl: ℓ.Prime) (s7: ∃ i, 7 = p i) (sl: ∃ i, ℓ = p i) :
   Known p (coeff h ℓ mode) := by
 have known {u} (pr: Nat.Prime u) (hit: ∃ i, u = p i): Known p u := by
   intro q hq
   rw [(Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) pr).mp
     (Nat.dvd_of_mem_primeFactors hq)]
   exact hit
 exact product_known (known_power (known (by decide) s7) _)
   (known_power (known pl sl) _) (by positivity) (pow_pos pl.pos _)

lemma coeff_val {ℓ: ℕ} (pl: ℓ.Prime) (h: ℕ) (mode: Bool) (q: ℕ) :
   (coeff h ℓ mode).factorization q =
     (if q=7 then mode.toNat else 0) + (if q=ℓ then auxLevel h mode else 0) := by
 rw [coeff,Nat.factorization_mul (by positivity) (pow_pos pl.pos _).ne',
   Finsupp.add_apply]
 have eq {p: ℕ} (pp: p.Prime) (k: ℕ) :
     (p^k).factorization q = if q=p then k else 0 := by
   split
   · rename_i e
     subst q
     exact Nat.factorization_pow_self pp
   rename_i ne
   rw [Nat.factorization_pow,Finsupp.smul_apply,pp.factorization,Finsupp.single_apply,
     if_neg (Ne.symm ne),smul_zero]
 rw [eq (by decide: Nat.Prime 7),eq pl]

end

section
open Finset Twins

variable {P J V: Type} {N: Net P J V} {s: Shape N}
   {q c h ℓ C: ℕ} {m: Bool}

structure Marking (N: Net P J V) where
 first: V → Bool
 prim: V → Bool
 kind: J → Bool
 roles: Roles N first
 agree: ∀ a j, prim (N.fst a j) = kind j ∧ prim (N.snd a j) = kind j ∧
   prim (N.add a j) = kind j

namespace Marking
variable (F: Marking N)

def marked (v: V) := F.first v && F.prim v
def atSeven (m: Bool): Spec P V :=
 dense m.toNat (sevenG m) 4 (fun v => sevenRow (F.prim v))

lemma totals (a: P) (j: J): N.total (fun v => sevenRow (F.prim v)) a j =
   3*sevenRow (F.kind j) := by
 obtain ⟨e,f,g⟩ := F.agree a j
 rw [Net.total,e,f,g]
 omega

lemma seven_ok (pc: 0 < C) (hc: C.factorization 7 = m.toNat)
   (hr: ∀ v, (s.val v).factorization 7 = sevenRow (F.prim v))
   (hn: ∀ a, (s.norm a).factorization 7 = 4) :
   Valid s C 7 (F.atSeven m) := by
 apply dense_valid (by decide) pc hc hr hn (seven_levels m true).1
   (fun v => (seven_levels m (F.prim v)).2.1)
 intro a j
 rw [F.totals]
 exact (seven_levels m (F.kind j)).2.2

def unitSeven (mode: Bool): Unit → Spec P V := fun _ => F.atSeven mode

def specials (h: ℕ) (mode: Bool): Unit ⊕ Unit → Spec P V :=
 Sum.elim (F.unitSeven mode) (fun _ => emptySpec (auxLevel h mode))

lemma special_middle (h: ℕ) (mode: Bool) (a: P) (j: J) :
   middle N (F.specials h mode) a j =
     2^(h+1) * 3 * sevenWeight mode (F.kind j) := by
 rw [specials,middle_append]
 simp only [middle,Fintype.prod_unique,unitSeven,atSeven,dense_center,F.totals,empty_center]
 rw [mul_comm]
 exact seven_identity h mode (F.kind j)

lemma special_ends (h: ℕ) (mode: Bool) (a: P) (j: J) :
   ends N (F.specials h mode) a j = 1 := by
 rw [specials,ends_append]
 simp only [ends,Fintype.prod_unique,unitSeven,atSeven,dense_outer,empty_outer,mul_one]

lemma weigh (m: Bool) (a: P) (j: J) :
   N.times (fun v => sevenWeight m (F.marked v)) a j = sevenWeight m (F.kind j) := by
 obtain ⟨x,y,z⟩ := F.roles a j
 simp [Net.times,marked,x,y,z,(F.agree a j).1,sevenWeight]

end Marking

def specialPrimes (ℓ: ℕ): Unit ⊕ Unit → ℕ := Sum.elim (fun _ => 7) (fun _ => ℓ)

structure Exceptional (s: Shape N) (F: Marking N) (ℓ: ℕ): Prop where
 aux: ℓ.Prime
 ne: 7 ≠ ℓ
 sevRows: ∀ v, (s.val v).factorization 7 = sevenRow (F.prim v)
 sevNorms: ∀ a, (s.norm a).factorization 7 = 4
 auxRows: ∀ v, (s.val v).factorization ℓ = 0
 auxNorms: ∀ a, (s.norm a).factorization ℓ = 0

theorem Exceptional.valid [Fintype P] [Fintype V] {F: Marking N} (e: Exceptional s F ℓ)
   (size: 2*Fintype.card (Site P V) < ℓ) (h: ℕ) (m: Bool) :
   ValidSet s (coeff h ℓ m) (specialPrimes ℓ) (F.specials h m) := by
 apply ValidSet.append
 · intro _
   apply F.seven_ok (coeff_pos e.aux h m) _ e.sevRows e.sevNorms
   simp [coeff_val e.aux,e.ne]
 · intro _
   apply empty_valid e.aux (coeff_pos e.aux h m) size _ e.auxRows e.auxNorms
   simp [coeff_val e.aux,e.ne.symm]

end

section
open Finset Twins

variable {P J V I: Type} {N: Net P J V} {s: Shape N}
   {C q: ℕ} {z: V → ℕ} {g η: ℕ}

structure Ordinary (s: Shape N) (q η: ℕ) (z: V → ℕ): Prop where
 prime: q.Prime
 row: ∀ v, (s.val v).factorization q = z v
 norm: ∀ a, (s.norm a).factorization q = η
 small: ∀ v, z v ≤ 1
 sparse: ∀ a j, N.total z a j ≤ 1
 absent: η ≠ 0 → ∀ v, z v = 0

structure RegularAt (η g: ℕ): Prop where
 high: η < 2*g
 lower: 2 ≤ g
 special: η = 0 → g = 2
 sm: InsideOnly (2*(g+η)+1)

lemma regular_choice (η: ℕ): ∃ g, RegularAt η g := by
 by_cases e: η = 0
 · subst η
   exact ⟨2,⟨by decide,by decide,fun _ => rfl,five_in⟩⟩
 let n := 4*η+6
 obtain ⟨x,hx⟩ := (show Odd (3:ℕ) by decide).pow (n:=n)
 have big := (Nat.lt_two_pow_self (n:=n)).trans_le
   (Nat.pow_le_pow_left (by decide: 2 ≤ 3) n)
 have ge: 2*η+3 ≤ x := by rw [hx] at big;unfold n at big;omega
 refine ⟨x-η,?_,?_,?_,?_⟩
 · omega
 · omega
 · exact fun h => (e h).elim
 · rw [show 2*(x-η+η)+1=3^n by omega]
   exact three_in.pow n

lemma Ordinary.valid (o: Ordinary s q η z) (p: 0 < C) (e: C.factorization q = 0)
   (u: RegularAt η g): Valid s C q (dense 0 g η z) := by
 exact dense_valid o.prime p e o.row o.norm (by simpa using u.high) (by
   intro v;have := u.lower;have := o.small v;omega) (by
   intro a j;have := u.lower;have := o.sparse a j;omega)

lemma Ordinary.count (o: Ordinary s q η z) (u: RegularAt η g) (a: P) (j: J) :
   (dense 0 g η z).center N a j * 5^(N.total z a j) =
     (2*(g+η)+1) * 3^(N.total z a j) := by
 rw [dense_center,zero_add]
 have l := o.sparse a j
 by_cases h: N.total z a j = 0
 · simp [h]
 have n: η = 0 := by
   by_contra ne
   apply h
   simp [Net.total,o.absent ne]
 rw [show N.total z a j = 1 by omega,u.special n,n]
 rfl

structure Regular (I V: Type) where
 eta: I → ℕ
 z: I → V → ℕ

namespace Regular
variable (U: Regular I V) (g: I → ℕ)

def specs (P: Type) (U: Regular I V) (g: I → ℕ) (i: I): Spec P V :=
 dense 0 (g i) (U.eta i) (U.z i)

variable [Fintype I]
def factor: ℕ := ∏ i, (2*(g i+U.eta i)+1)
def occ (v: V) := ∑ i, U.z i v

lemma sums (a: P) (j: J): (∑ i, N.total (U.z i) a j) = N.total U.occ a j := by
 simp only [Net.total,occ,sum_add_distrib]

lemma all {p: I → ℕ} (o: ∀ i, Ordinary s (p i) (U.eta i) (U.z i))
   (pc: 0 < C) (off: ∀ i, C.factorization (p i) = 0) :
   ∃ g, ValidSet s C p (specs P U g) ∧ InsideOnly (U.factor g) ∧
     ∀ a j, middle N (specs P U g) a j * 5^(N.total U.occ a j) =
       U.factor g * 3^(N.total U.occ a j) ∧ ends N (specs P U g) a j = 1 := by
 choose g hg using fun i => regular_choice (U.eta i)
 refine ⟨g,fun i => (o i).valid pc (off i) (hg i),
   Smooth.prod (fun i _ => (hg i).sm),?_⟩
 intro a j
 constructor
 · rw [← U.sums a j,←prod_pow_eq_pow_sum,←prod_pow_eq_pow_sum,
     middle,factor,←prod_mul_distrib,←prod_mul_distrib]
   exact prod_congr rfl fun i _ => (o i).count (hg i) a j
 · simp [ends,specs,dense_outer]

end Regular
end

/-! ## 14. Correcting the contribution at an individual row -/

section
open Finset Twins

def up (g: ℕ) := 2*(g-1)+1
def down (g: ℕ) := 2*g+1

def allowed (g: ℕ): Prop := 0 < g ∧ InsideOnly (down g)

abbrev Pack (X Y L: ℕ) := Fin X ⊕ Fin Y ⊕ Fin L × Fin 3

def packing (X Y L: ℕ): Pack X Y L → ℕ :=
 Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2) (fun j => 5+j.2.val))

lemma pack_card (X Y L: ℕ): Fintype.card (Pack X Y L) = X+Y+3*L := by
 simp [Pack]
 omega

lemma pack_allowed (X Y L: ℕ) (i: Pack X Y L): allowed (packing X Y L i) := by
 rcases i with _|_|⟨_,j⟩
 · exact ⟨(by decide: 0 < 1),three_in⟩
 · exact ⟨(by decide: 0 < 2),five_in⟩
 fin_cases j
 · exact ⟨(by decide: 0 < 5),eleven_in⟩
 · exact ⟨(by decide: 0 < 6),thirteen_in⟩
 · exact ⟨(by decide: 0 < 7),three_in.mul five_in⟩

lemma pack_prod (X Y L: ℕ) (f: ℕ → ℕ) :
   (∏ i, f (packing X Y L i)) = (f 1)^X * ((f 2)^Y * (f 5*f 6*f 7)^L) := by
 rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type]
 have tri: (∏ j: Fin 3, f (5+j.val)) = f 5*f 6*f 7 := by
   rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
   simp [mul_assoc]
 simp only [packing,Sum.elim_inl,Sum.elim_inr,tri,prod_const,card_univ,Fintype.card_fin]

theorem blocks {T: Type} [Fintype T] {X Y L: ℕ}
   (size: Fintype.card T = X+Y+3*L) :
   ∃ g: T → ℕ, (∀ i, allowed (g i)) ∧
     (∏ i, up (g i)) = 3^Y * ((3*429)^L) ∧
     (∏ i, down (g i)) = 3^X * (5^Y * ((5*429)^L)) := by
 let e: T ≃ Pack X Y L := Fintype.equivOfCardEq (size.trans (pack_card X Y L).symm)
 refine ⟨fun i => packing X Y L (e i),fun i => pack_allowed ..,?_,?_⟩
 · rw [e.prod_comp (fun i => up (packing X Y L i)),pack_prod,
     show up 1 = 1 by decide,one_pow,one_mul]
   rfl
 · rw [e.prod_comp (fun i => down (packing X Y L i)),pack_prod]
   rfl

lemma matched_powers {m z: Bool} {D s A B L: ℕ} (eq: D = B+L+s) :
   (3^(twoCost m z+B) * (3*429)^L * 3^s) * sevenWeight m z * 5^D * 3^A =
     3^(oneCost z+A) * (5^(twoCost m z+B) * (5*429)^L) * 5^s * 3^D := by
 subst D
 simp only [pow_add,mul_pow]
 calc
   _ = (sevenWeight m z * 3^(twoCost m z)) * (3^B * 3^L * 429^L * 3^s * (5^B * 5^L * 5^s) * 3^A) := by ring
   _ = _ := by rw [seven_cost];ring

end

section
open Finset

def bit (n: ℕ) (mode marked: Bool) :=
 (n + oneCost marked + twoCost mode marked) % 2

lemma bit_lt (n: ℕ) (m z: Bool): bit n m z < 2 := Nat.mod_lt _ (by decide)

lemma bit_base (n: ℕ) (m: Bool): bit n m false = n%2 := by
 cases m <;> simp [bit,oneCost,twoCost]

lemma bits_opposite (n: ℕ): bit n true true + bit n false true = 1 := by
 simp [bit,oneCost,twoCost]

def width (d: ℕ) := 2*d+2

def charge (d n j: ℕ) (mode marked: Bool) :=
 width d + bit n mode marked + 2*j

structure Supplies (D d J r s ρ: ℕ): Prop where
 left: 2*D ≤ r
 right: r ≤ 2*D+J
 cube: ρ ≤ d
 room: 20*(d+J+s+1) ≤ D

lemma supply_count {D d J r s ρ: ℕ} (en: Supplies D d J r s ρ)
   {j: ℕ} (bd: j ≤ J+2) (m z: Bool) :
   ∃ A B L: ℕ, r = (oneCost z+A)+(twoCost m z+B)+3*L ∧
     D = B+L+s ∧ A+ρ = charge d (r+s+ρ+D) j m z := by
 let w := charge d (r+s+ρ+D) j m z
 let A := w-ρ
 let L := (r+s-(oneCost z+A+twoCost m z+D))/2
 let B := D-(L+s)
 have u: oneCost z ≤ 1 := by cases z <;> decide
 have v: twoCost m z ≤ 1 := by cases m <;> cases z <;> decide
 obtain ⟨a,b,c,e⟩ := en
 exact ⟨A,B,L,by unfold B L A w charge width bit;omega,
   by unfold B L A w charge width bit;omega,by unfold A w charge width bit;omega⟩

structure Allocation {T: Type} [Fintype T] (g: T → ℕ)
   (D s ρ w: ℕ) (m z: Bool): Prop where
 ok: ∀ i, allowed (g i)
 balance: ((∏ i, up (g i)) * 3^s) * sevenWeight m z * 5^D * 3^w =
   ((∏ i, down (g i)) * 5^s) * 3^D * 3^ρ

lemma allocation {T: Type} [Fintype T] {D d J s ρ: ℕ}
   (en: Supplies D d J (Fintype.card T) s ρ)
   {j: ℕ} (bd: j ≤ J+2) (m z: Bool) :
   ∃ g: T → ℕ, Allocation g D s ρ
     (charge d (Fintype.card T+s+ρ+D) j m z) m z := by
 obtain ⟨A,B,L,size,ds,wt⟩ := supply_count en bd m z
 obtain ⟨g,ok,u,v⟩ := blocks size
 refine ⟨g,ok,?_⟩
 rw [u,v,←wt,pow_add 3 A ρ,←mul_assoc _ (3^A) (3^ρ)]
 exact congrArg (fun x => x*3^ρ) (matched_powers (m:=m) (z:=z) (A:=A) ds)

end

section
open Finset

namespace Net
variable {P J V I: Type} (N: Net P J V) (a: P) (j: J)

lemma times_mul (f g: V → ℕ) :
   N.times (fun v => f v * g v) a j = N.times f a j * N.times g a j := by
 unfold times
 ring

lemma times_pow (k: ℕ) (f: V → ℕ) :
   N.times (fun v => k ^ f v) a j = k ^ N.total f a j := by
 simp only [times,total,pow_add]

lemma total_constant (k: ℕ): N.total (fun _ => k) a j = 3*k := by unfold total;ring

lemma prod_times [Fintype I] (f: I → V → ℕ) :
   ∏ i, N.times (f i) a j = N.times (fun v => ∏ i, f i v) a j := by
 simp only [times,prod_mul_distrib]

lemma times_pos (f: V → ℕ) (hf: ∀ v, 0 < f v) :
   0 < N.times f a j := Nat.mul_pos (Nat.mul_pos (hf _) (hf _)) (hf _)

end Net

variable {P J V: Type} {N: Net P J V} {F: Marking N}
   {T: V → Type} [∀ v, Fintype (T v)] {G: ∀ v, T v → ℕ}

def num (G: ∀ v, T v → ℕ) (v: V) := ∏ i, up (G v i)
def denom (G: ∀ v, T v → ℕ) (v: V) := ∏ i, down (G v i)

lemma three_allocations {D: ℕ} {s ρ w: V → ℕ} {m: Bool}
   (al: ∀ v, Allocation (G v) D (s v) (ρ v) (w v) m (F.marked v)) (a: P) (j: J) :
   (N.times (num G) a j * 3^(N.total s a j)) * sevenWeight m (F.kind j) *
     5^(3*D) * 3^(N.total w a j) =
   (N.times (denom G) a j * 5^(N.total s a j)) * 3^(3*D) * 3^(N.total ρ a j) := by
 have h := congrArg (fun f => N.times f a j) (funext fun v => (al v).balance)
 simp only [N.times_mul,N.times_pow,F.weigh,N.total_constant] at h
 exact h

end

section
open Finset Twins

variable {P J V: Type} {N: Net P J V} {s: Shape N}
   {T: V → Type} [∀ v, Fintype (T v)] {C: ℕ}
   [DecidableEq V]

def personal (P: Type) (G: ∀ v, T v → ℕ) (i: Σ v, T v): Spec P V :=
 dense 0 (G i.1 i.2) 0 (spike i.1)

lemma personal_eq (s: Shape N) (a: P) (j: J) (v: V) (g: ℕ) :
   (dense 0 g 0 (spike v)).center N a j * (down g)^(N.total (spike v) a j) =
     down g * (up g)^(N.total (spike v) a j) := by
 have le: N.total (spike v) a j ≤ 1 := on_three (s.fs a j) (s.fa a j) (s.sa a j)
 rw [dense_center]
 by_cases aux: N.total (spike v) a j = 0
 · simp [aux,down]
 · rw [show N.total (spike v) a j = 1 by omega]
   simp [up,mul_comm]

variable [Fintype V]

lemma all_powers (Z: ∀ v, T v → ℕ) (N: Net P J V) (a: P) (j: J) :
   (∏ i: Σ v, T v, Z i.1 i.2 ^ N.total (spike i.1) a j) =
     N.times (fun v => ∏ k, Z v k) a j := by
 let Y := fun (i: Σ v, T v) (v: V) => Z i.1 i.2 ^ spike i.1 v
 have one (v): (∏ i: Σ v, T v, Y i v) = ∏ k, Z v k := by
   rw [Fintype.prod_sigma,prod_eq_single v]
   · simp [Y,spike]
   · intro w _ ne
     simp [Y,spike,ne.symm]
   · simp
 calc
   _ = ∏ i: Σ v, T v, N.times (Y i) a j :=
     prod_congr rfl fun _ _ => (N.times_pow ..).symm
   _ = _ := by rw [N.prod_times];simp_rw [one]

def fullBase (G: ∀ v, T v → ℕ) := ∏ i: Σ v, T v, down (G i.1 i.2)

theorem personal_all (s: Shape N) (G: ∀ v, T v → ℕ) (a: P) (j: J) :
   middle N (personal P G) a j * N.times (denom G) a j =
     fullBase G * N.times (num G) a j := by
 unfold middle fullBase denom num
 rw [←all_powers,←all_powers,←prod_mul_distrib,←prod_mul_distrib]
 exact prod_congr rfl fun i _ => personal_eq s a j i.1 (G i.1 i.2)

lemma personal_ends (N: Net P J V) (G: ∀ v, T v → ℕ) (a: P) (j: J) :
   ends N (personal P G) a j = 1 := by simp [ends,personal,dense_outer]

structure PrivateRows (s: Shape N) (q: (Σ v, T v) → ℕ): Prop where
 prime: ∀ i, (q i).Prime
 big: ∀ i, 4 < q i
 row: ∀ i v, (s.val v).factorization (q i) = spike i.1 v
 norm: ∀ i a, (s.norm a).factorization (q i) = 0

lemma personal_valid {q: (Σ v, T v) → ℕ} (pr: PrivateRows s q)
   (pc: 0 < C) (off: ∀ i, C.factorization (q i) = 0)
   {G: ∀ v, T v → ℕ} (ok: ∀ v i, allowed (G v i)) :
   ValidSet s C q (personal P G) ∧ InsideOnly (fullBase G) := by
 exact ⟨fun i => single_valid (pr.prime i) (pr.big i) pc (off i) (pr.row i) (pr.norm i)
   (ok i.1 i.2).1,Smooth.prod fun i _ => (ok i.1 i.2).2⟩

end

section

lemma fold_central {u v d n A B T m S h a b w ρ: ℕ}
   (dd: 0 < d) (ord: u*5^a = A*3^a)
   (pri: v*d = B*n) (bal: n*3^a*m*5^b*3^w = d*5^a*3^b*3^ρ)
   (spec: S = 2^(h+1)*3*m) (base: T = 3*A*B*3^b) :
   S*u*v*5^b*3^w = 2^(h+1)*T*3^ρ := by
 rw [spec,base]
 apply mul_right_cancel₀ (by positivity: d*5^a ≠ 0)
 calc
   _ = 2^(h+1)*3*(u*5^a)*(v*d)*m*5^b*3^w := by ring
   _ = 2^(h+1)*3*A*B*(n*3^a*m*5^b*3^w) := by rw [ord,pri];ring
   _ = _ := by rw [bal];ring

lemma fold_cube {S C F h A w ρ ξ: ℕ}
   (sp: S*F*3^w = 2^(h+1)*A*3^ρ) (cube: C*3^ρ = 3^ξ) :
   S*C*F*3^w = 2^(h+1)*A*3^ξ := by
 calc
   _ = S*F*3^w*C := by ring
   _ = _ := by rw [sp,←cube];ring

end

section
open Finset Twins

variable {P J V I: Type} {N: Net P J V} {s: Shape N} {F: Marking N}
   [Fintype I] [Fintype V] [Fintype P] [DecidableEq V]
   {T: V → Type} [∀ v, Fintype (T v)] {p: I → ℕ} {q: (Σ v, T v) → ℕ}
   {U: Regular I V} {D d r ℓ: ℕ} {ρ: V → ℕ}

abbrev CoreIndex (I: Type) (T: V → Type) := ((Unit ⊕ Unit) ⊕ I) ⊕ (Σ v, T v)
def corePrimes (ℓ: ℕ) (p: I → ℕ) (q: (Σ v, T v) → ℕ): CoreIndex I T → ℕ :=
 Sum.elim (Sum.elim (specialPrimes ℓ) p) q

def sizes (T: V → Type) [∀ v, Fintype (T v)] (U: Regular I V) (ρ: V → ℕ) (D: ℕ)
   (v: V) := Fintype.card (T v)+U.occ v+ρ v+D

def fees (F: Marking N) (d: ℕ) (t x: V → ℕ) (m: Bool) (v: V) :=
 charge d (t v) (x v) m (F.marked v)

structure Inputs (s: Shape N) (F: Marking N) (ℓ: ℕ)
   (p: I → ℕ) (q: (Σ v, T v) → ℕ) (U: Regular I V) (ρ: V → ℕ) (D d r: ℕ): Prop where
 ex: Exceptional s F ℓ
 big: 2*Fintype.card (Site P V) < ℓ
 ord: ∀ i, Ordinary s (p i) (U.eta i) (U.z i)
 row: PrivateRows s q
 supply: ∀ v, Supplies D d (limit r) (Fintype.card (T v)) (U.occ v) (ρ v)

omit [Fintype I] [Fintype V] [Fintype P] [DecidableEq V] in
lemma coeff_off {q: ℕ} (pl: ℓ.Prime) (h: ℕ) (m: Bool) (q7: q ≠ 7) (ql: q ≠ ℓ) :
   (coeff h ℓ m).factorization q = 0 := by simp [coeff_val pl,q7,ql]

theorem Inputs.tune (input: Inputs s F ℓ p q U ρ D d r)
   (pr: Primes (corePrimes ℓ p q)) (h: ℕ) (m: Bool)
   (x: V → ℕ) (bx: ∀ v, x v ≤ limit r+2) :
   ∃ (W: CoreIndex I T → Spec P V) (A: ℕ),
     ValidSet s (coeff h ℓ m) (corePrimes ℓ p q) W ∧ InsideOnly A ∧
     ∀ a j, middle N W a j * 5^(3*D) *
         3^(N.total (fees F d (sizes T U ρ D) x m) a j) =
       2^(h+1)*A*3^(N.total ρ a j) ∧ ends N W a j = 1 := by
 let C := coeff h ℓ m
 have pc: 0 < C := coeff_pos input.ex.aux h m
 have z1 (i: I): C.factorization (p i) = 0 := by
   apply coeff_off input.ex.aux h m
   · intro e
     have := pr.inj (a₁:=.inl (.inr i)) (a₂:=.inl (.inl (.inl ()))) e
     cases this
   · intro e
     have := pr.inj (a₁:=.inl (.inr i)) (a₂:=.inl (.inl (.inr ()))) e
     cases this
 have z2 (i: Σ v, T v): C.factorization (q i) = 0 := by
   apply coeff_off input.ex.aux h m
   · intro e
     have := pr.inj (a₁:=.inr i) (a₂:=.inl (.inl (.inl ()))) e
     cases this
   · intro e
     have := pr.inj (a₁:=.inr i) (a₂:=.inl (.inl (.inr ()))) e
     cases this
 obtain ⟨g,hg,mg,eg⟩ := U.all input.ord pc z1
 let w := fees F d (sizes T U ρ D) x m
 have chooseG (v: V) := allocation (input.supply v) (bx v) m (F.marked v)
 choose G ha using chooseG
 have al (v): Allocation (G v) D (U.occ v) (ρ v) (w v) m (F.marked v) := ha v
 obtain ⟨hp,mp⟩ := personal_valid input.row pc z2 (G:=G) fun v => (al v).ok
 have special := input.ex.valid input.big h m
 refine ⟨_,3*U.factor g*fullBase G * 3^(3*D),(special.append hg).append hp,
   ((three_in.mul mg).mul mp).mul (three_in.pow _),?_⟩
 intro a j
 obtain ⟨eo,oe⟩ := eg a j
 constructor
 · rw [middle_append,middle_append]
   have pd: 0 < N.times (denom G) a j := N.times_pos a j _ fun v =>
     prod_pos (fun _ _ => Nat.succ_pos _)
   exact fold_central pd eo (personal_all s G a j) (three_allocations al a j)
     (F.special_middle h m a j) rfl
 · rw [ends_append,ends_append,F.special_ends,oe,personal_ends,one_mul,one_mul]

end

/-! ## 15. The primes encoding signs -/

section
open Twins

variable {q ℓ D G: ℕ}

structure Friendly (q ℓ: ℕ): Prop where
 prime: q.Prime
 big: 7 < q
 root: ∃ x: ℤ, (q:ℤ) ∣ 7*x^2-1
 congr: ℓ ≡ 1 [MOD q]

lemma Friendly.ne (f: Friendly q ℓ): q ≠ ℓ := by
 intro e
 have := (f.congr.dvd_iff (dvd_refl _)).mp (show q ∣ ℓ by rw [e])
 exact f.prime.not_dvd_one this

lemma Friendly.coeff_zero (f: Friendly q ℓ) (pl: ℓ.Prime) (h: ℕ) (m: Bool) :
   (coeff h ℓ m).factorization q = 0 :=
 coeff_off pl h m f.big.ne' f.ne

lemma Friendly.base (f: Friendly q ℓ) (h: ℕ) (m: Bool) :
   ∃ x: ℤ, (coeff h ℓ m:ℤ) * x^2 ≡ 1 [ZMOD q] := by
 have l: (ℓ:ℤ)^auxLevel h m ≡ 1 [ZMOD q] := by
   have e := (Int.natCast_modEq_iff.mpr f.congr).pow (auxLevel h m)
   simpa only [Int.natCast_one,one_pow] using e
 have c: (coeff h ℓ m:ℤ) ≡ 7^m.toNat [ZMOD q] := by
   rw [coeff,Int.natCast_mul,Int.natCast_pow,Int.natCast_pow,Nat.cast_ofNat]
   simpa only [mul_one] using l.mul_left ((7:ℤ)^m.toNat)
 cases m
 · exact ⟨1,by simpa using c⟩
 obtain ⟨x,e⟩ := f.root
 refine ⟨x,(c.mul_right _).trans ?_⟩
 simp only [Bool.toNat_true,pow_one]
 exact (Int.modEq_iff_dvd.mpr e).symm

lemma lift_to_one (pp: q.Prime) (odd: 2 < q) (x: ℤ)
   (eq: (D:ℤ)*x^2 ≡ 1 [ZMOD q]) {a: ℕ} (pa: 0 < a) :
   ∃ t, Level q 0 t ∧ (D:ℤ)*t^2 ≡ 1 [ZMOD (q:ℤ)^a] := by
 have unit: ¬(q:ℤ) ∣ (D:ℤ)*x^2 := fun e =>
   small_does_not_divide (by decide: 0 < 1) (by omega: 1 < q) (by simpa using eq.dvd_iff.mp e)
 have px: ¬(q:ℤ) ∣ x := fun e =>
   unit (dvd_mul_of_dvd_right (dvd_pow e (by decide: 2 ≠ 0)) _)
 have der: ¬(q:ℤ) ∣ 2*(D:ℤ)*x := by
   have pr := Nat.prime_iff_prime_int.mp pp
   intro e
   have dx := (pr.dvd_or_dvd e).resolve_right px
   have d := (pr.dvd_or_dvd dx).resolve_left (show ¬ (q:ℤ) ∣ 2 by
     simpa using small_does_not_divide (by decide: 0 < 2) odd)
   exact unit (dvd_mul_of_dvd_left d _)
 obtain ⟨t,ht,e⟩ := lift_simple pp (Int.modEq_iff_dvd.mp eq.symm) der pa
 exact ⟨t,Level.iff_zero.mpr (fun d => px (ht.dvd_iff.mp d)), (Int.modEq_iff_dvd.mpr e).symm⟩

lemma Friendly.prescribe (f: Friendly q ℓ) (h: ℕ) (m: Bool)
   (pg: 0 < G) (ge: G.factorization q = 0) {a: ℕ} (pa: 0 < a) :
   ∃ t, Level q 0 t ∧ (↑(coeff h ℓ m*G^2):ℤ)*t^2 ≡ 1 [ZMOD (q:ℤ)^a] := by
 have nd: ¬(q:ℤ) ∣ (G:ℤ) := by exact_mod_cast absent_level f.prime pg ge
 obtain ⟨x,ex⟩ := f.base h m
 obtain ⟨y,ey⟩ := solve_unit f.prime nd x
 apply lift_to_one f.prime (lt_trans (by decide: 2 < 7) f.big) y _ pa
 rw [Int.natCast_mul,Int.natCast_pow,mul_assoc,←mul_pow]
 exact ((ey.pow 2).mul_left _).trans ex

end

section
open Finset Twins

variable {P J V: Type} {N: Net P J V} {s: Shape N} {q ℓ: ℕ}
   {z d: V → ℕ} {e: P → ℕ}

def active (z: V → ℕ) (e: P → ℕ) (d: V → ℕ): Spec P V :=
 ⟨0,0,z,levels 0 e d⟩

structure AtOne (s: Shape N) (q: ℕ) (z: V → ℕ) (e: P → ℕ) (d: V → ℕ): Prop where
 row: ∀ v, (s.val v).factorization q = z v
 inner: ∀ a, e a < 8 ∧ Level q (e a) (1-(s.norm a:ℤ))
 outer: ∀ v, d v < 8 ∧ Level q (d v) (1-(s.row v)^2)

lemma AtOne.valid (info: AtOne s q z e d) (f: Friendly q ℓ) (pl: ℓ.Prime)
   (fit: ∀ a j, (active z e d).Fits N a j) (h: ℕ) (m: Bool) :
   Valid s (coeff h ℓ m) q (active z e d) := by
 refine ⟨f.coeff_zero pl h m,info.row,fit,?_⟩
 intro G pg ge
 obtain ⟨t,nt,rt⟩ := f.prescribe h m pg ge (by decide: 0 < 8)
 refine ⟨t,?_⟩
 rintro (_|(a|v))
 · exact nt
 · have hi := info.inner a
   change Level q (e a) (form _ (s.norm a) t)
   rw [form,if_neg (s.pn a).ne']
   exact hi.2.transfer (rt.sub_right _) hi.1
 · have hi := info.outer v
   change Level q (d v) (form _ (s.val v^2) t)
   rw [form,if_neg (pow_pos (s.pos v) 2).ne',Int.natCast_pow,s.val_sq]
   exact hi.2.transfer (rt.sub_right _) hi.1

lemma active_fit {a: P} {j: J} (inward: N.total z a j ≤ e a)
   (outward: 2*N.total z a j ≤ N.total d a j): (active z e d).Fits N a j :=
 ⟨by simpa [active,levels,hub] using inward, outward⟩

lemma active_center (a: P) (j: J) :
   (active z e d).center N a j = 2*(e a-N.total z a j)+1 := by
 simp [active,Spec.center,localCount,Spec.root,levels,hub]

lemma active_outer (a: P) (j: J) :
   (active z e d).outer N a j = N.total d a j - 2*N.total z a j + 1 := rfl

end

section
open Finset Twins

variable {P J V K: Type} {N: Net P J V} {s: Shape N}
   {q: K → ℕ} {ℓ: ℕ}

structure SignData (P J V K: Type) where
 z: K → V → ℕ
 e: K → P → ℕ
 d: K → V → ℕ
 bitCount: K → P → J → ℕ

structure SignTests (s: Shape N) (ℓ: ℕ) (q: K → ℕ) (U: SignData P J V K): Prop where
 sq: ∀ i, Friendly (q i) ℓ
 localInfo: ∀ i, AtOne s (q i) (U.z i) (U.e i) (U.d i)
 small: ∀ i v, U.z i v ≤ 1
 cap: ∀ i a, U.e i a ≤ 1
 bound: ∀ i a j, U.bitCount i a j ≤ 2
 ineq: ∀ i a j, N.total (U.z i) a j ≤ U.e i a
 div: ∀ i a j, 2*N.total (U.z i) a j ≤ N.total (U.d i) a j
 power: ∀ i a j, N.total (U.d i) a j - 2*N.total (U.z i) a j + 1 = 2^(U.bitCount i a j)

namespace SignData
variable (U: SignData P J V K)

def specs (i: K) := active (U.z i) (U.e i) (U.d i)

variable [Fintype K]

def shifts (v: V) := ∑ i, U.z i v
def cost (a: P) := ∑ i, U.e i a
def outer (a: P) (j: J) := ∑ i, U.bitCount i a j

end SignData

namespace SignTests
variable {U: SignData P J V K} (ok: SignTests s ℓ q U)
include ok

lemma valid (pl: ℓ.Prime) (h: ℕ) (m: Bool) :
   ValidSet s (coeff h ℓ m) q U.specs := fun i =>
 (ok.localInfo i).valid (ok.sq i) pl
   (fun a j => active_fit (ok.ineq i a j) (ok.div i a j)) h m

lemma each (i: K) (a: P) (j: J) :
   (U.specs i).center N a j * 3^(N.total (U.z i) a j) = 3^(U.e i a) := by
 rw [SignData.specs,active_center]
 have c := ok.cap i a
 have b := ok.ineq i a j
 rcases (show U.e i a = 0 ∨ U.e i a = 1 by omega) with e|e
 · rw [e,show N.total (U.z i) a j = 0 by omega]
   rfl
 · rcases (show N.total (U.z i) a j = 0 ∨ N.total (U.z i) a j = 1 by omega) with r|r <;>
     rw [e,r] <;> rfl

variable [Fintype K]

lemma shift_bound (v: V): U.shifts v ≤ Fintype.card K := by
 exact (sum_le_sum (s:=univ) (fun i _ => ok.small i v)).trans (by simp)

lemma cost_bound (a: P): U.cost a ≤ Fintype.card K := by
 exact (sum_le_sum (s:=univ) (fun i _ => ok.cap i a)).trans (by simp)

theorem totals (a: P) (j: J) :
   middle N U.specs a j * 3^(N.total U.shifts a j) = 3^(U.cost a) ∧
   ends N U.specs a j = 2^(U.outer a j) := by
 have eq: N.total U.shifts a j = ∑ i, N.total (U.z i) a j := by
   simp only [Net.total,SignData.shifts,sum_add_distrib]
 constructor
 · rw [middle,eq,SignData.cost,←prod_pow_eq_pow_sum,←prod_pow_eq_pow_sum,←prod_mul_distrib]
   exact prod_congr rfl fun i _ => ok.each i a j
 · rw [ends,SignData.outer,←prod_pow_eq_pow_sum]
   exact prod_congr rfl fun i _ => ok.power i a j

end SignTests
end

/-! ## 16. Correction at a single ordered pair -/

section
open Finset Twins

variable {P J V: Type} {N: Net P J V} {s: Shape N} {q ℓ: ℕ}

structure Simple (N: Net P J V): Prop where
 fs: ∀ a j b k, N.fst a j ≠ N.snd b k
 fa: ∀ a j b k, N.fst a j ≠ N.add b k
 sa: ∀ a j b k, N.snd a j ≠ N.add b k
 joint: ∀ a j b k, N.fst a j = N.fst b k → N.snd a j = N.snd b k → (a,j) = (b,k)

variable [DecidableEq V]

def raised (N: Net P J V) (u: P × J) (v: V) :=
 if v = N.fst u.1 u.2 then 6 else if v = N.snd u.1 u.2 then 7 else 0

structure Reserved (s: Shape N) (ℓ q: ℕ) (u: P × J): Prop where
 friendly: Friendly q ℓ
 row: ∀ v, (s.val v).factorization q = 0
 norm: ∀ a, (s.norm a).factorization q = 0
 activated: AtOne s q (fun _ => 0) (fun _ => 0) (raised N u)

def correction (N: Net P J V) (u: P × J) (on': Bool): Spec P V :=
 if on' then active (fun _ => 0) (fun _ => 0) (raised N u) else emptySpec 0

def bonus (N: Net P J V) (u: P × J) (on': Bool) (v: V) :=
 if on' then raised N u v + 1 else 1

lemma bonus_support (u: P × J) (on': Bool) (v: V): OutsideOnly (bonus N u on' v) := by
 unfold bonus raised
 split_ifs <;> first | exact seven_out | exact two_out.pow 3 | exact Smooth.one _

lemma Reserved.valid [Fintype P] [Fintype V] {u: P × J} (h: Reserved s ℓ q u)
   (size: 2*Fintype.card (Site P V) < q)
   (pl: ℓ.Prime) (k: ℕ) (m on': Bool) :
   Valid s (coeff k ℓ m) q (correction N u on') := by
 unfold correction
 split
 · exact h.activated.valid h.friendly pl (fun a j => active_fit le_rfl (Nat.zero_le _)) k m
 exact empty_valid h.friendly.prime (coeff_pos pl k m) size (h.friendly.coeff_zero pl k m)
   h.row h.norm

lemma correction_center (u: P × J) (a: P) (j: J) (on': Bool) :
   (correction N u on').center N a j = 1 := by
 cases on' <;> simp [correction,active_center,empty_center,Net.total]

variable [DecidableEq P] [DecidableEq J]

def cut (u: P × J) (on': Bool) (a: P) (j: J) :=
 if u = (a,j) ∧ on' then 2 else 0

lemma correction_outer (z: Simple N) (u: P × J) (a: P) (j: J) (on': Bool) :
   (correction N u on').outer N a j * 2^(cut u on' a j) =
     N.times (bonus N u on') a j := by
 rcases u with ⟨b,k⟩
 cases on'
 · simp [correction,empty_outer,cut,Net.times,bonus]
 simp only [correction,if_true,active_outer,Net.times,bonus,cut,and_true,
   Net.total,raised,if_neg (z.fs a j b k),if_neg (z.fs b k a j).symm,
   if_neg (z.fa b k a j).symm,if_neg (z.sa b k a j).symm]
 by_cases e: (b,k)=(a,j)
 · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
   simp
 rw [if_neg e]
 by_cases x: N.fst a j = N.fst b k
 · have y: N.snd a j ≠ N.snd b k := fun he => e (z.joint a j b k x he).symm
   rw [if_pos x,if_neg y]
   rfl
 rw [if_neg x]
 split <;> rfl

end

section
open Finset Twins

variable {P J V: Type} {N: Net P J V} {s: Shape N} {L ℓ: ℕ}

abbrev Slots (P J: Type) (L: ℕ) := (P × J) × Fin L

def enabled (k: P → J → ℕ) (i: Slots P J L) :=
 decide (i.2.val < k i.1.1 i.1.2)

variable [DecidableEq V] [Fintype P] [Fintype J]

def effect (N: Net P J V) (k: P → J → ℕ) (i: Slots P J L) :=
 correction N i.1 (enabled k i)

def rawEnd (N: Net P J V) (L: ℕ) (k: P → J → ℕ) (v: V) :=
 ∏ i: Slots P J L, bonus N i.1 (enabled k i) v

lemma rawEnd_ok (N: Net P J V) (L: ℕ) (k: P → J → ℕ) (v: V) :
   OutsideOnly (rawEnd N L k v) := Smooth.prod fun _ _ => bonus_support ..

lemma enabled_count [DecidableEq P] [DecidableEq J]
   (k: P → J → ℕ) (a: P) (j: J) (bound: k a j ≤ L) :
   (∑ i: Slots P J L, cut i.1 (enabled k i) a j) = 2*k a j := by
 rw [Fintype.sum_prod_type,sum_eq_single (a,j)]
 · simp only [cut,enabled,decide_eq_true_eq,true_and]
   rw [Fin.sum_univ_eq_sum_range (fun x => if x < k a j then 2 else 0) L,←sum_filter]
   have eq: {x ∈ range L | x < k a j} = range (k a j) := by ext x;simp;omega
   rw [eq,sum_const,card_range,smul_eq_mul,mul_comm]
 · intro u _ ne
   simp [cut,ne]
 · simp

lemma effect_counts (simple: Simple N) (k: P → J → ℕ) (a: P) (j: J)
   (bound: k a j ≤ L) :
   middle N (effect (L:=L) N k) a j = 1 ∧
   ends N (effect (L:=L) N k) a j * 2^(2*k a j) = N.times (rawEnd N L k) a j := by
 classical
 constructor
 · simp [middle,effect,correction_center]
 rw [ends,←enabled_count k a j bound,←prod_pow_eq_pow_sum,←prod_mul_distrib]
 let T := fun (i: Slots P J L) => bonus N i.1 (enabled k i)
 refine Eq.trans ?_ (N.prod_times a j T)
 exact prod_congr rfl fun i _ => correction_outer simple _ a j _

variable [Fintype V]

structure Stock (s: Shape N) (ℓ: ℕ) (q: Slots P J L → ℕ): Prop where
 big: ∀ i, 2*Fintype.card (Site P V) < q i
 set: ∀ i, Reserved s ℓ (q i) i.1

omit [Fintype J] in
lemma Stock.valid {q: Slots P J L → ℕ} (z: Stock s ℓ q) (pl: ℓ.Prime)
   (h: ℕ) (m: Bool) (k: P → J → ℕ) :
   ValidSet s (coeff h ℓ m) q (effect N k) := fun i =>
 (z.set i).valid (z.big i) pl h m (enabled k i)

end

/-! ## 17. The arithmetic conclusion -/

section
open Finset Twins

def reserve (d r: ℕ) := 2*d+3*limit r+1
def margin (d: ℕ) := 3*width d+4

def Play {P J V: Type} {N: Net P J V} (F: Marking N) (d r: ℕ) (δ: P → J → ℕ): Prop :=
 ∀ t: V → ℕ, ∃ (m: Bool) (x: V → ℕ) (k: P → J → ℕ),
   (∀ v, x v ≤ limit r+2) ∧ (∀ a j, k a j ≤ reserve d r) ∧
   Matches N r (margin d) (N.total (fees F d t x m)) k δ

variable {P J V I: Type} {N: Net P J V} {s: Shape N} {F: Marking N}
   [Fintype I] [Fintype V] [Fintype P] [DecidableEq V]
   {T: V → Type} [∀ v, Fintype (T v)] {p: I → ℕ} {q: (Σ v, T v) → ℕ}
   {U: Regular I V} {D d r ℓ: ℕ} {ρ: V → ℕ}
variable {K: Type} [Fintype K] [Fintype J] {Z: SignData P J V K}
   {Q: K → ℕ} {W: Slots P J (reserve d r) → ℕ}

def allPrimes (ℓ: ℕ) (p: I → ℕ) (q: (Σ v, T v) → ℕ) (Q: K → ℕ)
   (W: Slots P J (reserve d r) → ℕ) :=
 Sum.elim (Sum.elim (corePrimes ℓ p q) Q) W

structure System (s: Shape N) (F: Marking N) (ℓ: ℕ)
   (p: I → ℕ) (q: (Σ v, T v) → ℕ) (Q: K → ℕ) (U: Regular I V) (Z: SignData P J V K)
   (D d r: ℕ) (W: Slots P J (reserve d r) → ℕ): Prop where
 size: Enough P V r
 count: Fintype.card K ≤ d
 simple: Simple N
 inputs: Inputs s F ℓ p q U Z.shifts D d r
 cube: SignTests s ℓ Q Z
 stock: Stock s ℓ W
 primes: Primes (allPrimes ℓ p q Q W)
 cover: Covers (allPrimes ℓ p q Q W) r
 known: ∀ v, Known (allPrimes ℓ p q Q W) (s.val v)

omit [Fintype J] in
lemma System.first (H: System s F ℓ p q Q U Z D d r W) :
   Primes (corePrimes ℓ p q) := by
 exact H.primes.part (f:=fun k => Sum.inl (Sum.inl k))
   (fun _ _ e => Sum.inl.inj (Sum.inl.inj e))

omit [Fintype J] in
lemma System.knows (H: System s F ℓ p q Q U Z D d r W) (h: ℕ) (m: Bool) :
   Known (allPrimes ℓ p q Q W) (coeff h ℓ m) := by
 apply coeff_known h ℓ m H.inputs.ex.aux
 · exact ⟨.inl (.inl (.inl (.inl (.inl ())))),rfl⟩
 · exact ⟨.inl (.inl (.inl (.inl (.inr ())))),rfl⟩

theorem System.all_even (H: System s F ℓ p q Q U Z D d r W) (hit: Play F d r Z.outer)
   (h: ℕ): PairFamily h := by
 classical
 let t := sizes T U Z.shifts D
 obtain ⟨m,x,k,bx,bk,wins⟩ := hit t
 obtain ⟨R,A,good,sm,counts⟩ := H.inputs.tune H.first h m x bx
 have pl := H.inputs.ex.aux
 have branches := (good.append (H.cube.valid pl h m)).append (H.stock.valid pl h m k)
 let w := N.total (fees F d t x m)
 have cost (a): Z.cost a ≤ d := (H.cube.cost_bound a).trans H.count
 apply branches.family H.primes (coeff_pos pl h m) (H.knows h m) H.known H.cover H.size F.roles
 refine ⟨A,5^(3*D),d,margin d,rawEnd N (reserve d r) k,Z.cost,Z.outer,w,k,sm,
   (show Odd (5:ℕ) by decide).pow,rawEnd_ok N _ k,cost,wins,?_,?_⟩
 · intro a j
   rw [middle_append,middle_append,(effect_counts H.simple k a j (bk a j)).1,mul_one]
   exact fold_cube (counts a j).1 (H.cube.totals a j).1
 · intro a j
   rw [ends_append,ends_append,(counts a j).2,one_mul,(H.cube.totals a j).2,mul_assoc,
     (effect_counts H.simple k a j (bk a j)).2]

end

/-! ## 18. Finite predictions -/

section
open Finset

private lemma twoTerms (b r: ℕ) :
   b^(r+1)+(r+1)*b^r ≤ (b+1)^(r+1) := by
 induction r with
 | zero => simp
 | succ r ih =>
   calc
     _ ≤ (b^(r+1)+(r+1)*b^r)*(b+1) := by
       simp only [pow_succ]
       nlinarith [Nat.zero_le ((r+1)*b^r)]
     _ ≤ (b+1)^(r+1+1) := by rw [pow_succ (b+1) (r+1)]; gcongr

private lemma dropOne (s: ℕ) (hs: 0 < s): 2 * (s-1)^s ≤ s^s := by
 obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
 change 2 * b^(b+1) ≤ (b+1)^(b+1)
 have h := twoTerms b b
 rw [pow_succ b b] at h ⊢
 nlinarith [Nat.zero_le (b^b)]

lemma loss_power {a b k m: ℕ} (hk: 0 < k) (la: a < 2^b) (room: k*b ≤ m) :
   a*(k-1)^m < k^m := by
 obtain ⟨r,he⟩ := Nat.exists_eq_add_of_le room
 by_cases h: k = 1
 · subst k
   by_cases z: m = 0
   · have e: b = 0 := by omega
     simp [e] at la
     simpa [z] using la
   simp [z]
 have pk: 0 < k-1 := by omega
 calc
   _ < 2^b*(k-1)^m := Nat.mul_lt_mul_of_pos_right la (by positivity)
   _ = (2*(k-1)^k)^b * (k-1)^r := by
     rw [he,pow_add (k-1) (k*b) r,pow_mul (k-1) k b,mul_pow,mul_assoc]
   _ ≤ (k^k)^b*k^r := Nat.mul_le_mul (Nat.pow_le_pow_left (dropOne k hk) _)
     (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
   _ = k^m := by rw [he,pow_add k (k*b) r,pow_mul k k b]

lemma partial_cover {C E: Type} [Fintype C] [Fintype E] {k b: ℕ}
   (hk: 0 < k) (card: Fintype.card C < 2^b)
   (S: C → Finset E) (f: C → E → Fin k)
   (room: ∀ c, k*b ≤ (S c).card) :
   ∃ g: E → Fin k, ∀ c, ∃ e ∈ S c, g e = f c e := by
 classical
 by_cases ec: Nonempty C
 swap
 · exact ⟨fun _ => ⟨0,hk⟩,fun c => (ec ⟨c⟩).elim⟩
 let miss (c: C) (e: E) (v: Fin k) := e ∈ S c → v ≠ f c e
 let Away (c: C) (e: E) := {v: Fin k // miss c e v}
 let Bad := (c: C) × ((e: E) → Away c e)
 let proj: Bad → (E → Fin k) := fun z e => (z.2 e).val
 by_contra! h
 have surj: Function.Surjective proj := by
   intro g
   obtain ⟨a,hg⟩ := h g
   exact ⟨⟨a,fun e => ⟨g e,hg e⟩⟩,rfl⟩
 have one (c: C): Fintype.card C * (∏ e, Fintype.card (Away c e)) < k^Fintype.card E := by
   have eq (e: E): Fintype.card (Away c e) = if e ∈ S c then k-1 else k := by
     unfold Away miss
     split
     · rename_i he
       simp only [he,true_implies]
       rw [Fintype.card_subtype_compl (fun v => v=f c e), Fintype.card_subtype_eq,
         Fintype.card_fin]
     · rename_i he
       simp [he]
   simp_rw [eq]
   rw [← prod_filter_mul_prod_filter_not univ (fun i => i ∈ S c)]
   have filt: univ.filter (fun e => e ∈ S c) = S c := by ext;simp
   rw [filt,prod_congr (rfl: S c = S c)
     (g:=fun _ => k-1) (fun e he => if_pos he),
     prod_congr (s₁:=univ.filter (fun e => e ∉ S c)) rfl
       (g:=fun _ => k) (fun e he => if_neg (mem_filter.mp he).2),
     prod_const,prod_const,←mul_assoc]
   have split := card_filter_add_card_filter_not (s:=univ) (fun e => e ∈ S c)
   rw [filt,card_univ] at split
   rw [←split,pow_add]
   exact Nat.mul_lt_mul_of_pos_right (loss_power hk card (room c)) (by positivity)
 have small := sum_lt_sum_of_nonempty (univ_nonempty (α:=C)) (fun c _ => one c)
 rw [←mul_sum,sum_const,card_univ,smul_eq_mul] at small
 have cmp := lt_of_mul_lt_mul_left small (Nat.zero_le _)
 have bound := Fintype.card_le_of_surjective proj surj
 change Fintype.card (E → Fin k) ≤ Fintype.card Bad at bound
 unfold Bad at bound
 rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_sigma] at bound
 simp_rw [Fintype.card_pi] at bound
 exact cmp.not_ge bound

end

section
open Finset

theorem many_hits {C E: Type} [Fintype C] [Fintype E] [DecidableEq E] {k B a: ℕ}
   (hk: 0 < k) (card: Fintype.card C * B < 2^a)
   (S: C → Finset E) (f: C → E → Fin k)
   (room: ∀ c, B*(k*a) ≤ (S c).card) :
   ∃ g: E → Fin k, ∀ c, B ≤ #{e ∈ S c | g e = f c e} := by
 classical
 let emb (c: C): (Fin B × Fin (k*a)) ↪ ↥(S c) :=
   (Function.Embedding.nonempty_of_card_le (by simpa using room c)).some
 let u (c: C) (b: Fin B) (i: Fin (k*a)) := (emb c (b,i)).val
 have inj (c b): Function.Injective (u c b) := fun _ _ e =>
   (Prod.mk.inj ((emb c).injective (Subtype.ext e))).2
 let H := fun z: C × Fin B => univ.image (u z.1 z.2)
 have space (z): k*a ≤ (H z).card := by
   unfold H
   rw [card_image_of_injective _ (inj ..),card_univ,Fintype.card_fin]
 obtain ⟨g,hg⟩ := partial_cover hk (by simpa using card: Fintype.card (C × Fin B) < 2^a)
   H (fun z => f z.1) space
 refine ⟨g,?_⟩
 intro c
 have existsHit (b: Fin B): ∃ i, g (u c b i) = f c (u c b i) := by
   obtain ⟨e,he,eq⟩ := hg (c,b)
   obtain ⟨i,_,rfl⟩ := mem_image.mp he
   exact ⟨i,eq⟩
 choose w hw using existsHit
 rw [← Fintype.card_fin B,← card_univ]
 refine card_le_card_of_injOn (fun b => u c b (w b)) ?_ ?_
 · intro b _
   exact mem_filter.mpr ⟨(emb c (b,w b)).property,hw b⟩
 intro b _ d _ h
 exact (Prod.mk.inj ((emb c).injective (Subtype.ext h))).1

end

section
open Finset

variable {P J V: Type} {N: Net P J V} {F: Marking N}
   [Fintype P] [Fintype J] [Fintype V] {r d B: ℕ}

structure Space (F: Marking N) (d r B: ℕ): Prop where
 trace: ∃ tag: V → J, ∀ a j, tag (N.fst a j) = j
 balance: ∀ m: Bool, Fintype.card J ≤ 2*#{j | F.kind j = m}
 pt: Fintype.card P ≤ 2^r
 pu: 2*limit r ≤ 2^r
 pb: B ≤ 2^r
 room: 4*(B*((limit r+3)*(3*r+1))) ≤ Fintype.card J
 room': 8*(reserve d r * (2*limit r*(Fintype.card P+Fintype.card V)+1)) ≤
   Fintype.card P*B

def localBit (F: Marking N) (t: V → ℕ) (m: Bool) (v: V) :=
 bit (t v) m (F.marked v)

def bits (F: Marking N) (t: V → ℕ) (m: Bool) (a: P) (j: J) :=
 N.total (localBit F t m) a j

omit [Fintype P] [Fintype J] [Fintype V] in
lemma bits_le (t: V → ℕ) (m: Bool) (a: P) (j: J) :
   bits F t m a j ≤ 3 := by
 have b (v: V): localBit F t m v < 2 := bit_lt ..
 unfold bits Net.total
 have x := b (N.fst a j)
 have y := b (N.snd a j)
 have z := b (N.add a j)
 omega

omit [Fintype P] [Fintype J] [Fintype V] in
lemma flip_iff (t: V → ℕ) (a: P) (j: J) :
   bits F t false a j % 2 = bits F t true a j % 2 ↔ F.kind j = false := by
 obtain ⟨x,y,z⟩ := F.roles a j
 have eq := (F.agree a j).1
 simp only [bits,Net.total,localBit,Marking.marked,x,y,z,eq,Bool.true_and,Bool.false_and,
   bit_base]
 cases e: F.kind j
 · simp [bit_base]
 · have := bits_opposite (t (N.fst a j))
   simp only [Bool.true_eq_false,iff_false]
   omega

def candidates (F: Marking N) (t: V → ℕ) (m: Bool) (a: P) (u: ℕ): Finset J :=
 {j | bits F t m a j % 2 = u % 2}

def Good (F: Marking N) (t: V → ℕ) (m: Bool) (a: P) :=
 ∀ u, Fintype.card J ≤ 4*(candidates F t m a u).card

omit [Fintype P] [Fintype V] in
lemma good_some (bal: ∀ m: Bool, Fintype.card J ≤ 2*#{j | F.kind j = m})
   (t: V → ℕ) (a: P): Good F t false a ∨ Good F t true a := by
 classical
 by_contra! h
 obtain ⟨x,y⟩ := h
 unfold Good at x y
 push Not at x y
 obtain ⟨u,hu⟩ := x
 obtain ⟨v,hv⟩ := y
 let m := decide (u%2 = v%2)
 have sub: ({j | F.kind j = m}: Finset J) ⊆ candidates F t false a u ∪ candidates F t true a v := by
   intro j hj
   have e := (mem_filter.mp hj).2
   have test := flip_iff (F:=F) t a j
   rw [e] at test
   simp only [candidates,mem_union,mem_filter,mem_univ,true_and]
   unfold m at test
   simp only [decide_eq_false_iff_not] at test
   omega
 have le := (card_le_card sub).trans (card_union_le ..)
 have := bal m
 omega

omit [Fintype V] in
lemma choose_mode (bal: ∀ m: Bool, Fintype.card J ≤ 2*#{j | F.kind j = m})
   (t: V → ℕ) :
   ∃ (m: Bool) (S: Finset P), Fintype.card P ≤ 2*S.card ∧ ∀ a ∈ S, Good F t m a := by
 classical
 let good: Bool → Finset P := fun m => {a | Good F t m a}
 have sub: univ ⊆ good false ∪ good true := by
   intro a _
   simpa [good] using good_some bal t a
 have l := (card_le_card sub).trans (card_union_le ..)
 rw [card_univ] at l
 rcases le_total (good false).card (good true).card with le|le
 · exact ⟨true,good true,by omega,fun _ h => (mem_filter.mp h).2⟩
 exact ⟨false,good false,by omega,fun _ h => (mem_filter.mp h).2⟩

end

section
open Finset

variable {P J V: Type} {N: Net P J V} {F: Marking N}
   [Fintype P] [Fintype J] [Fintype V] {r d B: ℕ}
variable {m: Bool} {t x: V → ℕ}

def weight (F: Marking N) (t x: V → ℕ) (m: Bool) (a: P) (j: J) :=
 bits F t m a j + 2 * x (N.fst a j)

def Rich (F: Marking N) (t x: V → ℕ) (m: Bool) (r B: ℕ) (a: P) :=
 ∀ u < 2*limit r, B ≤ #{j | weight F t x m a j = u+4}

omit [Fintype P] [Fintype V] [Fintype J] in
lemma weight_in_charge (off: ∀ v, F.first v = false → x v = 0) (a: P) (j: J)
   {u: ℕ} (eq: weight F t x m a j = u+4) :
   N.total (fees F d t x m) a j = margin d + u := by
 obtain ⟨_,f,g⟩ := F.roles a j
 simp only [Net.total,fees,charge,off _ f,off _ g,margin]
 unfold weight bits Net.total localBit at eq
 omega

omit [Fintype P] [Fintype J] [Fintype V] in
lemma pick_amount (t: V → ℕ) (m: Bool) (a: P) (u: Fin (2*limit r)) (j: J) :
   ∃ w: Fin (limit r+3), bits F t m a j % 2 = u.val%2 →
       bits F t m a j + 2*w.val = u.val+4 := by
 have l := bits_le (F:=F) t m a j
 have top := u.isLt
 exact ⟨⟨(u.val+4-bits F t m a j)/2,by omega⟩,by dsimp;omega⟩

theorem Space.rich (cap: Space F d r B) (t: V → ℕ) :
   ∃ (m: Bool) (x: V → ℕ) (S: Finset P), (∀ v, x v ≤ limit r+2) ∧
     (∀ v, F.first v = false → x v = 0) ∧ Fintype.card P ≤ 2*S.card ∧
     ∀ a ∈ S, Rich F t x m r B a := by
 classical
 obtain ⟨tag,htag⟩ := cap.trace
 obtain ⟨m,S,hs,good⟩ := choose_mode cap.balance t
 let C := ↥S × Fin (2*limit r)
 have small: Fintype.card C * B < 2^(r+r+r+1) := by
   have le: S.card ≤ 2^r := (card_le_univ _).trans cap.pt
   rw [pow_add _ (r+r+r) 1,pow_add _ (r+r) r,pow_add _ r r]
   dsimp [C]
   rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
   exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul le cap.pu) cap.pb)
     (by have h: 0 < 2^r*2^r*2^r := by positivity
         omega)
 let eligible := fun c: C => candidates F t m c.1.val c.2.val
 have enough (c): B*((limit r+3)*(r+r+r+1)) ≤ (eligible c).card := by
   have l := good c.1 c.1.property c.2
   rw [show r+r+r+1=3*r+1 by omega]
   exact le_of_mul_le_mul_left (cap.room.trans l) (by decide: 0 < 4)
 choose want hw using fun (c: C) j => pick_amount (F:=F) t m c.1.val c.2 j
 obtain ⟨g,hg⟩ := many_hits (by omega: 0 < limit r+3) small eligible want enough
 let x := fun v => if F.first v then (g (tag v)).val else 0
 refine ⟨m,x,S,?_,fun v h => if_neg (by simp [h]),hs,?_⟩
 · intro v
   unfold x
   split
   · exact Nat.le_of_lt_succ (g (tag v)).isLt
   · exact Nat.zero_le _
 intro a ha u hu
 let c: C := (⟨a,ha⟩,⟨u,hu⟩)
 refine (hg c).trans (card_le_card ?_)
 intro j hj
 obtain ⟨hj,eq⟩ := mem_filter.mp hj
 have y := hw c j (mem_filter.mp hj).2
 refine mem_filter.mpr ⟨mem_univ _,?_⟩
 rw [weight,show x (N.fst a j) = (g j).val by simp [x,(F.roles a j).1,htag],eq]
 exact y

end

section
open Finset

variable {P J V: Type} {N: Net P J V} {F: Marking N}
   [Fintype P] [Fintype J] [Fintype V] {r d B: ℕ}

def sign (n: ℕ): ℝ := (-1)^n

lemma sign_abs (n: ℕ): |sign n| = 1 := by simp [sign]

lemma sign_add (a b: ℕ): sign (a+b) = sign a * sign b := pow_add ..

def totalSign (N: Net P J V) (δ: P → J → ℕ) (b: V → ℕ) (a: P) (j: J) :=
 δ a j + N.total b a j

def windowed (N: Net P J V) (δ: P → J → ℕ) (l: P → ℝ) (f g h: V → ℝ)
   (a: P) (j: J) :=
 l a * sign (δ a j) * f (N.fst a j) * g (N.snd a j) * h (N.add a j)

def bounded {X: Type} (f: X → ℝ): Prop := ∀ x, |f x| ≤ 1

abbrev Channel (r: ℕ) := Fin (2*limit r) × Fin 2 × Fin 2

def Mix (N: Net P J V) (δ: P → J → ℕ) (r B: ℕ): Prop :=
 ∀ l f g h, bounded l → bounded f → bounded g → bounded h →
 4*(Fintype.card (Channel r):ℝ)*|∑ a, ∑ j, windowed N δ l f g h a j| ≤
   (Fintype.card P:ℝ)*B

def layer [DecidableEq P] (S: Finset P) (u: P → ℕ) (c: Channel r) (a: P): ℝ :=
 if a ∈ S ∧ u a = c.1.val then 1 else 0

def lead (z x b: V → ℕ) (c: Channel r) (v: V): ℝ :=
 if z v+2*x v+c.2.1.val+c.2.2.val = c.1.val+4 then sign (b v) else 0

def piece (z b: V → ℕ) (i: Fin 2) (v: V): ℝ :=
 if z v = i.val then sign (b v) else 0

omit [Fintype P] in
lemma layer_le [DecidableEq P] (S: Finset P) (u: P → ℕ) (c: Channel r) :
   bounded (layer S u c) := by
 intro x
 unfold layer
 split <;> simp

omit [Fintype V] in
lemma lead_le (z x b: V → ℕ) (c: Channel r): bounded (lead z x b c) := by
 intro v
 unfold lead
 split <;> simp [sign_abs]

omit [Fintype V] in
lemma piece_le (z b: V → ℕ) (i: Fin 2): bounded (piece z b i) := by
 intro v
 unfold piece
 split <;> simp [sign_abs]

variable [DecidableEq P]

def onChannel (N: Net P J V) (δ: P → J → ℕ) (S: Finset P) (u: P → ℕ)
   (z x b: V → ℕ) (c: Channel r) (a: P) (j: J) :=
 windowed N δ (layer S u c) (lead z x b c) (piece z b c.2.1) (piece z b c.2.2) a j

omit [Fintype J] [Fintype P] [Fintype V] in
lemma channel_identity (F: Marking N) (δ: P → J → ℕ) (S: Finset P) (u: P → ℕ)
   (t x b: V → ℕ) (m: Bool) (hu: ∀ a, u a < 2*limit r) (a: P) (j: J) :
   (∑ c: Channel r, onChannel N δ S u (localBit F t m) x b c a j) =
     if a ∈ S ∧ weight F t x m a j = u a+4 then sign (totalSign N δ b a j) else 0 := by
 let z := localBit F t m
 let c₀: Channel r := (⟨u a,hu a⟩,⟨z (N.snd a j),bit_lt ..⟩,⟨z (N.add a j),bit_lt ..⟩)
 rw [sum_eq_single c₀]
 · have eq: z (N.fst a j) + 2*x (N.fst a j) + z (N.snd a j) + z (N.add a j) =
       weight F t x m a j := by
     change _ = (z (N.fst a j) + z (N.snd a j) + z (N.add a j)) + 2*x (N.fst a j)
     ring
   change onChannel N δ S u z x b c₀ a j = _
   simp only [onChannel,windowed,layer,lead,piece,c₀,eq,and_true,if_true]
   by_cases p: a ∈ S <;> by_cases w: weight F t x m a j = u a+4 <;>
     simp [p,w,totalSign,Net.total,sign_add,mul_assoc]
 · intro c _ ne
   change onChannel N δ S u z x b c a j = 0
   unfold onChannel windowed layer piece
   by_cases h: a ∈ S ∧ u a = c.1.val
   swap
   · simp [h]
   by_cases s: z (N.snd a j) = c.2.1.val
   swap
   · simp [s]
   by_cases t': z (N.add a j) = c.2.2.val
   · exact (ne (Prod.ext (Fin.ext h.2.symm) (Prod.ext (Fin.ext s.symm) (Fin.ext t'.symm)))).elim
   simp [t']
 · simp

end

section
open Finset

variable {P J V: Type} {N: Net P J V} {F: Marking N}
   [Fintype P] [Fintype J] [Fintype V] {r d B: ℕ}
variable [DecidableEq P] {δ: P → J → ℕ}

def wins (F: Marking N) (m: Bool) (S: Finset P) (t x: V → ℕ) (u: P → ℕ) :
   Finset (P × J) := {e | e.1 ∈ S ∧ weight F t x m e.1 e.2 = u e.1 + 4}

omit [Fintype V] in
lemma count_wins {m: Bool} {t x: V → ℕ} {S: Finset P}
   (many: Fintype.card P ≤ 2*S.card)
   (rich: ∀ a ∈ S, Rich F t x m r B a)
   (u: P → ℕ) (hu: ∀ a, u a < 2*limit r) :
   Fintype.card P * B ≤ 2*(wins F m S t x u).card := by
 have n: (wins F m S t x u).card =
     ∑ a ∈ S, #{j | weight F t x m a j = u a + 4} := by
   rw [wins,card_filter,Fintype.sum_prod_type]
   calc
     _ = ∑ a, if a ∈ S then #{j | weight F t x m a j = u a + 4} else 0 := by
       refine sum_congr rfl ?_
       intro a _
       by_cases e: a ∈ S <;> simp [e]
     _ = _ := by rw [←sum_filter];simp
 rw [n]
 have le := sum_le_sum fun a ha => rich a ha (u a) (hu a)
 rw [sum_const,smul_eq_mul] at le
 exact (Nat.mul_le_mul_right B many).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ le)

omit [Fintype V] in
lemma sum_channels (mix: Mix N δ r B) (F: Marking N) (m: Bool)
   (S: Finset P) (t x b: V → ℕ) (u: P → ℕ) (hu: ∀ a, u a < 2*limit r) :
   4*|∑ e ∈ wins F m S t x u, sign (totalSign N δ b e.1 e.2)| ≤ (Fintype.card P:ℝ)*B := by
 let z := localBit F t m
 let X (c: Channel r) := ∑ a, ∑ j, onChannel N δ S u z x b c a j
 have id: ∑ e ∈ wins F m S t x u, sign (totalSign N δ b e.1 e.2) =
     ∑ c: Channel r, X c := by
   rw [wins,sum_filter,Fintype.sum_prod_type]
   unfold X
   rw [sum_comm (s:=univ) (t:=univ) (f:=fun (c: Channel r) (a: P) =>
     ∑ j, onChannel N δ S u z x b c a j)]
   refine sum_congr rfl ?_
   intro a _
   rw [sum_comm]
   exact sum_congr rfl fun j _ => (channel_identity F δ S u t x b m hu a j).symm
 have le (c: Channel r): 4*(Fintype.card (Channel r):ℝ)*|X c| ≤ (Fintype.card P:ℝ)*B :=
   mix _ _ _ _ (layer_le S u c) (lead_le z x b c) (piece_le z b _) (piece_le z b _)
 have pos: 0 < Fintype.card (Channel r) := by
   simp only [Channel,Fintype.card_prod,Fintype.card_fin,limit,budget_eq]
   positivity
 rw [id]
 apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pos: (0:ℝ) < Fintype.card (Channel r))
 calc
   _ = 4*(Fintype.card (Channel r):ℝ)*|∑ c: Channel r, X c| := by ring
   _ ≤ 4*(Fintype.card (Channel r):ℝ)*(∑ c: Channel r, |X c|) :=
     mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
   _ ≤ _ := by
     rw [mul_sum]
     simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun c _ => le c)

end

section
open Finset

lemma even_count {E: Type} (S: Finset E) (c: E → ℕ) :
   2*(#{e ∈ S | Even (c e)}:ℝ) = (S.card:ℝ) + ∑ e ∈ S, sign (c e) := by
 calc
   _ = ∑ e ∈ S, if Even (c e) then (2:ℝ) else 0 := by
     rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
   _ = ∑ e ∈ S, (1+sign (c e)) := by
     refine sum_congr rfl ?_
     intro e _
     by_cases h: Even (c e)
     · rw [if_pos h,sign,h.neg_one_pow];norm_num
     rw [if_neg h,sign,(Nat.not_even_iff_odd.mp h).neg_one_pow];norm_num
   _ = _ := by rw [sum_add_distrib];simp

variable {P J V: Type} {N: Net P J V} {F: Marking N}
   [Fintype P] [Fintype J] [Fintype V] {r d B: ℕ}
variable [DecidableEq P] {δ: P → J → ℕ}

def usable (F: Marking N) (δ: P → J → ℕ) (m: Bool) (S: Finset P) (t x: V → ℕ)
   (u: P → ℕ) (b: V → ℕ) :=
 {e ∈ wins F m S t x u | Even (totalSign N δ b e.1 e.2)}

omit [Fintype V] in
lemma count_usable {m: Bool} {t x: V → ℕ} {S: Finset P}
   (mix: Mix N δ r B) (many: Fintype.card P ≤ 2*S.card)
   (rich: ∀ a ∈ S, Rich F t x m r B a)
   (u: P → ℕ) (hu: ∀ a, u a < 2*limit r) (b: V → ℕ) :
   Fintype.card P * B ≤ 8*(usable F δ m S t x u b).card := by
 have lo: (Fintype.card P:ℝ)*B ≤ 2*(wins F m S t x u).card := by
   exact_mod_cast count_wins many rich u hu
 have hi := sum_channels mix F m S t x b u hu
 have eq: 2*((usable F δ m S t x u b).card:ℝ) = ((wins F m S t x u).card:ℝ)
     + ∑ e ∈ wins F m S t x u, sign (totalSign N δ b e.1 e.2) :=
   even_count (wins F m S t x u) (fun e => totalSign N δ b e.1 e.2)
 have g := neg_le_abs (∑ e ∈ wins F m S t x u, sign (totalSign N δ b e.1 e.2))
 have l: (Fintype.card P:ℝ)*B ≤ 8*(usable F δ m S t x u b).card := by linarith
 exact_mod_cast l

abbrev InputsFor (P V: Type) (r: ℕ) :=
 (P → Fin (2*limit r)) × (V → Fin (limit r))

lemma context_card (P V: Type) [DecidableEq P] [DecidableEq V] [Fintype P] [Fintype V] (r: ℕ) :
   Fintype.card (InputsFor P V r) <
     2^(2*limit r*(Fintype.card P+Fintype.card V)+1) := by
 simp only [InputsFor,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
 let t := 2*limit r
 calc
   _ ≤ t^Fintype.card P * t^Fintype.card V :=
     Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold t;omega) _)
   _ = _ := (pow_add t ..).symm
   _ ≤ (2^t)^(Fintype.card P+Fintype.card V) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
   _ < _ := by rw [←pow_mul];exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end

section
open Finset

variable {P J V: Type} {N: Net P J V} {F: Marking N}
   [Fintype P] [Fintype J] [Fintype V] {r d B: ℕ}
variable {δ: P → J → ℕ}

omit [Fintype P] [Fintype J] [Fintype V] in
lemma can_target {b: V → ℕ} (de: ∀ a j, δ a j ≤ 2*d)
   (hb: ∀ v, b v < limit r) (e: P × J) :
   ∃ k: Fin (reserve d r), Even (totalSign N δ b e.1 e.2) →
     2*k.val = totalSign N δ b e.1 e.2 := by
 have bound: totalSign N δ b e.1 e.2 < reserve d r := by
   have := de e.1 e.2
   have x := hb (N.fst e.1 e.2)
   have y := hb (N.snd e.1 e.2)
   have z := hb (N.add e.1 e.2)
   unfold totalSign Net.total reserve
   omega
 refine ⟨⟨_,(Nat.div_le_self (totalSign N δ b e.1 e.2) 2).trans_lt bound⟩,?_⟩
 intro ev
 exact Nat.mul_div_cancel' (even_iff_two_dvd.mp ev)

theorem prediction (space: Space F d r B) (mix: Mix N δ r B)
   (de: ∀ a j, δ a j ≤ 2*d): Play F d r δ := by
 classical
 intro t
 obtain ⟨m,x,S,bx,off,many,rich⟩ := space.rich t
 let u := fun (c: InputsFor P V r) a => (c.1 a).val
 let b := fun (c: InputsFor P V r) v => (c.2 v).val
 let choices := fun c => usable F δ m S t x (u c) (b c)
 have room (c): reserve d r * (2*limit r*(Fintype.card P+Fintype.card V)+1) ≤
     (choices c).card := by
   have n := count_usable mix many rich (u c) (fun a => (c.1 a).isLt) (b c)
   exact le_of_mul_le_mul_left (space.room'.trans n) (by decide: 0 < 8)
 choose goal eq using fun (c: InputsFor P V r) e =>
   can_target (N:=N) (b:=b c) de (fun v => (c.2 v).isLt) e
 obtain ⟨k,hk⟩ := partial_cover (by unfold reserve;omega) (context_card P V r)
   choices goal room
 refine ⟨m,x,fun a j => (k (a,j)).val,bx,fun a j => (k (a,j)).isLt.le,?_⟩
 intro uu hu bb hb
 let c: InputsFor P V r := (fun a => ⟨uu a,hu a⟩,fun v => ⟨bb v,hb v⟩)
 obtain ⟨⟨a,j⟩,he,match'⟩ := hk c
 obtain ⟨hw,hp⟩ := mem_filter.mp he
 have middle := (mem_filter.mp hw).2.2
 refine ⟨a,j,weight_in_charge off a j middle,?_⟩
 dsimp only
 rw [match']
 exact eq c (a,j) hp

end

/-! ## 19. Averages on the Boolean cube -/

section
open Finset

noncomputable def av {X: Type} [Fintype X] (f: X → ℝ): ℝ := univ.expect f

variable {X Y I: Type} [Fintype X] [Fintype Y]

lemma av_sum (f: X → ℝ): av f = (∑ x, f x) / Fintype.card X :=
 expect_eq_sum_div_card _ _

lemma av_eq {f g: X → ℝ} (h: ∀ x, f x = g x): av f = av g := congrArg av (funext h)

lemma av_equiv (e: X ≃ Y) (f: X → ℝ) (g: Y → ℝ)
   (h: ∀ x, f x = g (e x)): av f = av g := Fintype.expect_equiv e f g h

lemma av_const [Nonempty X] (a: ℝ): av (fun _: X => a) = a := Fintype.expect_const a

lemma av_mono {f g: X → ℝ} (h: ∀ x, f x ≤ g x): av f ≤ av g :=
 expect_le_expect (fun x _ => h x)

lemma av_bound [Nonempty X] {f: X → ℝ} {a: ℝ} (h: ∀ x, f x ≤ a): av f ≤ a :=
 (av_mono (g:=fun _ => a) h).trans_eq (av_const a)

lemma av_abs (f: X → ℝ): |av f| ≤ av (fun x => |f x|) := abs_expect_le _ _

lemma av_times (f: X → ℝ) (a: ℝ): av (fun x => f x * a) = av f * a :=
 (expect_mul _ _ _).symm

lemma times_av (a: ℝ) (f: X → ℝ): av (fun x => a * f x) = a * av f := by
 simp_rw [mul_comm a, av_times]

lemma av_plus (f g: X → ℝ): av (fun x => f x + g x) = av f + av g :=
 expect_add_distrib _ _ _

lemma av_swap (f: X → Y → ℝ) :
   av (fun x => av (f x)) = av (fun y => av (fun x => f x y)) := expect_comm _ _ _

lemma av_comm_sum (f: X → I → ℝ) (s: Finset I) :
   av (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, av (fun x => f x i) :=
 expect_sum_comm _ _ _

lemma av_pair (f: X × Y → ℝ) :
   av f = av (fun x => av (fun y => f (x,y))) := by
 simp only [av_sum,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
 rw [div_div, mul_comm]

lemma av_factor [Fintype I] [DecidableEq I] (f: I → X → ℝ) :
   av (fun x: I → X => ∏ i, f i (x i)) = ∏ i, av (f i) := by
 simp only [av_sum,prod_div_distrib,Fintype.prod_sum,prod_const,card_univ,
   Fintype.card_fun,Nat.cast_pow]

lemma av_sq [Nonempty X] (f: X → ℝ): av f ^ 2 ≤ av (fun x => f x ^ 2) := by
 have h := expect_mul_sq_le_sq_mul_sq univ f (fun _ => 1)
 simpa [av,Fintype.expect_const] using h

lemma av_square (f: X → ℝ) :
   av f ^ 2 = av (fun p: X × X => f p.1 * f p.2) := by
 rw [av_pair]
 simp only [times_av,av_times,sq]

end

section
open Finset Function

variable {I X: Type} [DecidableEq I] [Fintype I] [Fintype X] [Nonempty X]

def exchange (i: I) (p: (I → X) × X) := (update p.1 i p.2, p.1 i)

omit [Fintype I] [Fintype X] [Nonempty X] in
lemma twice (i: I): Involutive (exchange (X:=X) i) := by
 rintro ⟨x,t⟩
 simp [exchange]

lemma av_refresh (i: I) (f: (I → X) → ℝ) :
   av f = av (fun p => av (fun t => f (update p i t))) := by
 let e := (twice (X:=X) i).toPerm
 have h := av_equiv e (fun p => f (update p.1 i p.2)) (fun p => f p.1) (fun _ => rfl)
 rw [av_pair,av_pair (fun p => f p.1)] at h
 simpa only [av_const] using h.symm

omit [Fintype I] [Fintype X] [Nonempty X] in
lemma mul_contract {a b: ℝ} (h: |a| ≤ 1): (a*b)^2 ≤ b^2 := by
 simpa [mul_pow] using mul_le_mul_of_nonneg_right
   (show a^2 ≤ 1 by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) h 2) (sq_nonneg b)

lemma sq_contract (i: I) (f g: (I → X × X) → ℝ)
   (h: ∀ p, ∃ a: ℝ, ∃ u: X → ℝ, |a| ≤ 1 ∧
     (∀ z, f (update p i z) = a * u z.1) ∧
     (∀ z, g (update p i z) = u z.1 * u z.2)) :
   av f ^ 2 ≤ av g := by
 rw [av_refresh i f,av_refresh i g]
 apply (av_sq _).trans
 apply av_mono
 intro p
 obtain ⟨a,u,ha,hf,hg⟩ := h p
 simp only [hf,hg,← av_square]
 apply le_trans _ (by exact le_refl _)
 rw [av_pair]
 simp only [av_const,times_av]
 exact mul_contract ha

end

section
open Finset Function

variable {I X: Type} [DecidableEq I] [Fintype I] [Fintype X] [Nonempty X]

section
omit [Fintype I] [Fintype X] [Nonempty X]

lemma double_prod {M: Type} [CommMonoid M] {s: Finset I} {i: I} (hi: i ∉ s)
   (f: Finset I → M) :
   ∏ t ∈ (insert i s).powerset, f t =
   (∏ t ∈ s.powerset, f t) * ∏ t ∈ s.powerset, f (insert i t) := by
 rw [powerset_insert,prod_union, prod_image]
 · intro u hu v hv e
   have eq := congrArg (fun t: Finset I => t.erase i) e
   simpa only [erase_insert (notMem_mono (mem_powerset.mp hu) hi),
     erase_insert (notMem_mono (mem_powerset.mp hv) hi)] using eq
 · rw [disjoint_left]
   intro u hu hv
   obtain ⟨v,_,rfl⟩ := mem_image.mp hv
   exact hi (mem_powerset.mp hu (mem_insert_self ..))

def corner (p: I → X × X) (s: Finset I) (i: I) :=
 if i ∈ s then (p i).2 else (p i).1

lemma corner_fst {s: Finset I} {i: I} (hi: i ∉ s) (p: I → X × X) (z: X × X) :
   corner (update p i z) s = update (corner p s) i z.1 := by
 funext j
 by_cases e: j = i
 · subst j; simp [corner,hi]
 · simp [corner,e]

lemma corner_snd (s: Finset I) (i: I) (p: I → X × X) (z: X × X) :
   corner (update p i z) (insert i s) = update (corner p s) i z.2 := by
 funext j
 by_cases e: j = i
 · subst j; simp [corner]
 · simp [corner,e]

def Blind (H: I → (I → X) → ℝ): Prop :=
 ∀ i x t, H i (update x i t) = H i x

end

noncomputable def face (F: (I → X) → ℝ) (H: I → (I → X) → ℝ)
   (s: Finset I) (x: I → X) := F x * ∏ i ∈ univ \ s, H i x

noncomputable def box (F: (I → X) → ℝ) (H: I → (I → X) → ℝ)
   (s: Finset I) (p: I → X × X) := ∏ t ∈ s.powerset, face F H s (corner p t)

omit [Fintype X] [Nonempty X] in
lemma face_split (F: (I → X) → ℝ) (H: I → (I → X) → ℝ) {s: Finset I} {i: I}
   (hi: i ∉ s) (x: I → X): face F H s x = H i x * face F H (insert i s) x := by
 unfold face
 have he: i ∈ univ \ s := by simp [hi]
 rw [sdiff_insert,mul_left_comm (H i x),mul_prod_erase _ (fun j => H j x) he]

end

section
open Finset Function

variable {I X: Type} [DecidableEq I] [Fintype I] [Fintype X] [Nonempty X]
variable (F: (I → X) → ℝ) (H: I → (I → X) → ℝ)

lemma box_step (bh: ∀ i, bounded (H i)) (miss: Blind H)
   {s: Finset I} {i: I} (hi: i ∉ s) :
   av (box F H s) ^ 2 ≤ av (box F H (insert i s)) := by
 apply sq_contract i
 intro p
 refine ⟨∏ t ∈ s.powerset, H i (corner p t),
   fun x => ∏ t ∈ s.powerset, face F H (insert i s) (update (corner p t) i x),?_,?_,?_⟩
 · rw [abs_prod]
   exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => bh i _)
 · intro z
   unfold box
   rw [← prod_mul_distrib]
   apply prod_congr rfl
   intro t ht
   rw [corner_fst (notMem_mono (mem_powerset.mp ht) hi),face_split F H hi,miss i]
 · intro z
   unfold box
   rw [double_prod hi]
   congr 1
   · apply prod_congr rfl
     intro t ht
     rw [corner_fst (notMem_mono (mem_powerset.mp ht) hi)]
   · simp only [corner_snd]

lemma box_start :
   av (box F H ∅) = av (fun x => F x * ∏ i, H i x) := by
 let e := Equiv.arrowProdEquivProdArrow I (fun _ => X) (fun _ => X)
 let g := fun p: (I → X) × (I → X) => F p.1 * ∏ i, H i p.1
 rw [av_equiv e _ g, av_pair]
 · simp only [g,av_const]
 · intro p
   have c: corner p ∅ = fun i => (p i).1 := by funext i; simp [corner]
   simp [box,face,c,g,e,Equiv.arrowProdEquivProdArrow]

lemma box_power (bh: ∀ i, bounded (H i)) (miss: Blind H) (s: Finset I) :
   av (fun x => F x * ∏ i, H i x) ^ (2^s.card) ≤ av (box F H s) := by
 induction s using Finset.induction_on with
 | empty => simp [box_start]
 | @insert i s hi ih =>
   rw [card_insert_of_notMem hi,pow_succ,pow_mul]
   apply le_trans _ (box_step F H bh miss hi)
   by_cases hs: s = ∅
   · subst s
     simp [box_start]
   · apply pow_le_pow_left₀ _ ih
     exact (show Even (2^s.card) from Even.pow_of_ne_zero (by decide)
       (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hs))).pow_nonneg _

theorem box_cs [Nonempty I] (bh: ∀ i, bounded (H i)) (miss: Blind H) :
   |av (fun x => F x * ∏ i, H i x)| ^ (2^Fintype.card I) ≤
     av (fun p: I → X × X => ∏ s: Finset I, F (corner p s))
   := by
 have t := box_power F H bh miss univ
 unfold box at t
 simp only [card_univ,face,powerset_univ,sdiff_self,Finset.bot_eq_empty,prod_empty,mul_one] at t
 rw [← abs_pow]
 exact (abs_of_nonneg ((show Even (2^Fintype.card I) from
   Even.pow_of_ne_zero (by decide) (Fintype.card_ne_zero)).pow_nonneg _)).le.trans t

end

section
open Finset

variable {I: Type} [DecidableEq I] [Fintype I]

def changed (b: Bool × Bool): ℝ := if b.1 = b.2 then 0 else 1

lemma changed_mean: av changed = 1/2 := by
 norm_num [av_sum,Fintype.card_prod,Fintype.sum_prod_type,Fintype.sum_bool,changed]

lemma full_cube (p: I → Bool × Bool) (h: ∀ i, (p i).1 ≠ (p i).2) :
   Function.Bijective (corner p) := by
 have inj: Function.Injective (corner p) := by
   intro s t he
   ext i
   have e := congrFun he i
   by_cases hs: i ∈ s <;> by_cases ht: i ∈ t <;> simp [corner,hs,ht] at e ⊢
   · exact h i e.symm
   · exact h i e
 exact (Fintype.bijective_iff_injective_and_card _).mpr
   ⟨inj,by simp [Fintype.card_finset]⟩

lemma folded_cube (p: I → Bool × Bool) {i: I} (h: (p i).1 = (p i).2)
   (f: (I → Bool) → ℝ) (unit: ∀ x, |f x| = 1) :
   ∏ s: Finset I, f (corner p s) = 1 := by
 let u := (univ: Finset I).erase i
 have join: insert i u = univ := insert_erase (mem_univ _)
 have hh: i ∉ u := notMem_erase _ _
 have eq (s: Finset I): corner p (insert i s) = corner p s := by
   funext j
   by_cases e: j = i
   · subst j; simp [corner,h]
   · simp [corner,e]
 rw [← powerset_univ,← join,double_prod hh,← prod_mul_distrib]
 apply prod_eq_one
 intro s _
 rw [eq,← sq,← sq_abs,unit,one_pow]

lemma bit_prod (p: I → Bool × Bool) (f: (I → Bool) → ℝ)
   (unit: ∀ x, |f x| = 1) :
   ∏ s: Finset I, f (corner p s) =
     1 + ((∏ x, f x) - 1) * ∏ i, changed (p i) := by
 by_cases h: ∀ i, (p i).1 ≠ (p i).2
 · let e := Equiv.ofBijective (corner p) (full_cube p h)
   rw [Fintype.prod_equiv e (fun s => f (corner p s)) f (fun _ => rfl)]
   simp [changed,h]
 · push Not at h
   obtain ⟨i,h⟩ := h
   rw [folded_cube p h f unit,prod_eq_zero (mem_univ i) (by simp [changed,h]),mul_zero,add_zero]

lemma bit_mean (f: (I → Bool) → ℝ) (unit: ∀ x, |f x| = 1) :
   av (fun p: I → Bool × Bool => ∏ s: Finset I, f (corner p s)) =
     1 + ((∏ x, f x) - 1) * (1/2) ^ Fintype.card I := by
 simp_rw [fun p => bit_prod p f unit]
 rw [av_plus,av_const,times_av,av_factor (fun _: I => changed)]
 simp [changed_mean]

end

section
open Finset

variable {I K: Type} [DecidableEq I] [Fintype I] [DecidableEq K] [Fintype K]

def pairedFlip (I K: Type) :
   (I → (K → Bool) × (K → Bool)) ≃ (K → I → Bool × Bool) where
 toFun p k i := ((p i).1 k,(p i).2 k)
 invFun q i := (fun k => (q k i).1,fun k => (q k i).2)
 left_inv _ := rfl
 right_inv _ := rfl

noncomputable def grid (f: K → (I → Bool) → ℝ) (x: I → K → Bool) :=
 ∏ k, f k (fun i => x i k)

lemma grid_mean (f: K → (I → Bool) → ℝ) (unit: ∀ k x, |f k x| = 1) :
   av (fun p: I → (K → Bool) × (K → Bool) => ∏ s: Finset I, grid f (corner p s)) =
   ∏ k, (1 + ((∏ x, f k x) - 1) * (1/2) ^ Fintype.card I) := by
 let g := fun k (q: I → Bool × Bool) => ∏ s: Finset I, f k (corner q s)
 rw [av_equiv (pairedFlip I K) _ (fun q => ∏ k, g k (q k)),av_factor g]
 · exact prod_congr rfl (fun k _ => bit_mean (f k) (unit k))
 · intro p
   unfold grid
   rw [prod_comm]
   apply prod_congr rfl
   intro k _
   apply prod_congr rfl
   intro s _
   congr 1
   funext i
   by_cases h: i ∈ s <;> simp [corner,pairedFlip,h]

noncomputable def decay (a b: Bool): ℝ := if a = b then 1 else 31/32

noncomputable def overlap (a b: K → Bool): ℝ := ∏ k, decay (a k) (b k)

lemma grid_bound [Nonempty I] (size: Fintype.card I = 6) (a b: K → Bool)
   (f: K → (I → Bool) → ℝ) (unit: ∀ k x, |f k x| = 1)
   (parity: ∀ k, ∏ x, f k x = if a k = b k then 1 else -1)
   (H: I → (I → K → Bool) → ℝ) (bh: ∀ i, bounded (H i)) (miss: Blind H) :
   |av (fun x => grid f x * ∏ i, H i x)| ^ 64 ≤ overlap a b := by
 have h := box_cs (grid f) H bh miss
 rw [grid_mean f unit,size] at h
 apply h.trans_eq
 apply prod_congr rfl
 intro k _
 rw [parity]
 by_cases e: a k = b k <;> norm_num [decay,e]

end

section
open Finset

lemma partial_sum {A B: Type} [Fintype A] [Fintype B] (e: A ↪ B) (f: B → ℝ)
   (h: ∀ b, 0 ≤ f b): ∑ a, f (e a) ≤ ∑ b, f b := by
 classical
 rw [← sum_image e.injective.injOn]
 exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => h b)

variable {K J: Type} [DecidableEq K] [Fintype K] [Fintype J] {d: ℕ}

omit [DecidableEq K] in
lemma overlap_nn (a b: K → Bool): 0 ≤ overlap a b := by
 apply prod_nonneg
 intro k _
 unfold decay
 split <;> norm_num

lemma overlap_sum (a: K → Bool) :
   ∑ z: (K → Bool) × Bool, overlap a z.1 =
     2 * 2 ^ Fintype.card K * (63/64: ℝ) ^ Fintype.card K := by
 have hb (i: K): ∑ b, decay (a i) b = 2 * (63/64) := by
   rw [Fintype.sum_bool]
   cases a i <;> norm_num [decay]
 have hz: ∑ u, overlap a u = (2 * (63/64)) ^ Fintype.card K := by
   unfold overlap
   rw [← Fintype.prod_sum (fun i => decay (a i))]
   simp only [hb,prod_const,card_univ]
 rw [Fintype.sum_prod_type]
 simp only [Fintype.sum_bool,sum_add_distrib,hz,mul_pow]
 ring

lemma overlap_bound (size: Fintype.card K = d) (e: J ↪ (K → Bool) × Bool)
   {b: ℕ} (dec: (b:ℝ)^64 * (63/64)^d ≤ 1) (a: K → Bool) :
   ∑ j, (2 + (b:ℝ)^64 * overlap a (e j).1) ≤ 6 * 2^d := by
 apply (partial_sum e (fun z => 2 + (b:ℝ)^64 * overlap a z.1)
   (fun z => add_nonneg (by norm_num) (mul_nonneg (by positivity) (overlap_nn _ _)))).trans
 rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,
   Fintype.card_fun,Fintype.card_bool,← mul_sum,overlap_sum,size]
 push_cast
 linarith only [mul_le_mul_of_nonneg_left dec (show (0:ℝ) ≤ 2*2^d by positivity)]

lemma total_bound (size: Fintype.card K = d) (e: J ↪ (K → Bool) × Bool)
   {b: ℕ} (dec: (b:ℝ)^64 * (63/64)^d ≤ 1)
   (f: J → J → ℝ) (one: ∀ i j, (b:ℝ) * f i j ≤
     2 + (b:ℝ)^64 * overlap (e i).1 (e j).1) :
   (b:ℝ) * ∑ i, ∑ j, f i j ≤ 12 * ((2:ℝ)^d)^2 := by
 have hj := Fintype.card_le_of_injective e e.injective
 rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,size] at hj
 have hj': (Fintype.card J:ℝ) ≤ 2^d * 2 := by exact_mod_cast hj
 rw [mul_sum]
 apply le_trans (b:=∑ _: J, (6:ℝ) * 2^d)
 · apply sum_le_sum
   intro i _
   rw [mul_sum]
   exact (sum_le_sum (fun j _ => one i j)).trans (overlap_bound size e dec (e i).1)
 · rw [sum_const,card_univ,nsmul_eq_mul]
   linarith only [mul_le_mul_of_nonneg_right hj' (show (0:ℝ) ≤ 6*2^d by positivity)]

end

section
open Finset

variable {P J V: Type} [Fintype P] [Nonempty P] [Fintype J]

noncomputable def score (N: Net P J V) (δ: P → J → ℕ) (f g h: V → ℝ) (a: P) (j: J) :=
 sign (δ a j) * f (N.fst a j) * g (N.snd a j) * h (N.add a j)

noncomputable def crossAv (s: P → J → ℝ) (i j: J) := av (fun a => s a i * s a j)

lemma energy (s: P → J → ℝ) (l: P → ℝ) (hl: bounded l) :
   |av (fun a => l a * ∑ j, s a j)| ^ 2 ≤ ∑ i, ∑ j, crossAv s i j := by
 rw [sq_abs]
 apply (av_sq _).trans
 apply (av_mono (fun a => mul_contract (b:=∑ j, s a j) (hl a))).trans_eq
 simp only [sq,sum_mul_sum,av_comm_sum,crossAv]

def widthCost (r: ℕ) := 4 * ((limit r+3)*(3*r+1))
def amp (r: ℕ) := 4 * Fintype.card (Channel r)

structure Rates (d r B b: ℕ): Prop where
 pos: 0 < b
 cut: 2^d ≤ 2 * widthCost r * B
 scale: 48 * (amp r)^2 * (widthCost r)^2 ≤ b
 dec: (b:ℝ)^64 * (63/64)^d ≤ 1

variable {K: Type} [DecidableEq K] [Fintype K] {d r B b: ℕ}

omit [DecidableEq K] [Fintype K] [Fintype P] [Nonempty P] [Fintype J] in
lemma Rates.bound (hr: Rates d r B b) (x: ℝ) (hx: (b:ℝ)*x^2 ≤ 12*((2:ℝ)^d)^2) :
   (amp r:ℝ)*x ≤ B := by
 have H: (48:ℝ)*amp r^2*widthCost r^2 ≤ (b:ℝ) := by exact_mod_cast hr.scale
 have C: (2:ℝ)^d ≤ 2 * widthCost r * B := by exact_mod_cast hr.cut
 have p: (0:ℝ) < b := by exact_mod_cast hr.pos
 apply le_of_sq_le_sq _ (by positivity)
 apply le_of_mul_le_mul_left _ p
 calc
   _ = (amp r:ℝ)^2 * ((b:ℝ)*x^2) := by ring
   _ ≤ (amp r:ℝ)^2 * (12*(2 * (widthCost r:ℝ) * B)^2) :=
     mul_le_mul_of_nonneg_left (hx.trans (by gcongr)) (sq_nonneg _)
   _ = 48*(amp r:ℝ)^2*widthCost r^2*(B:ℝ)^2 := by ring
   _ ≤ _ := mul_le_mul_of_nonneg_right H (sq_nonneg _)

lemma mixing {N: Net P J V} {δ: P → J → ℕ} (size: Fintype.card K = d)
   (e: J ↪ (K → Bool) × Bool) (hr: Rates d r B b)
   (hp: ∀ f g h, bounded f → bounded g → bounded h → ∀ i j,
     (b:ℝ) * crossAv (score N δ f g h) i j ≤ 2 + (b:ℝ)^64 * overlap (e i).1 (e j).1) :
   Mix N δ r B := by
 intro l f g h hl hf hg hh
 let s := score N δ f g h
 have t := hr.bound _ ((mul_le_mul_of_nonneg_left (energy s l hl)
   (Nat.cast_nonneg b)).trans (total_bound size e hr.dec _ (hp f g h hf hg hh)))
 have pa: (0:ℝ) < Fintype.card P := by positivity
 rw [av_sum,abs_div,abs_of_pos pa,← mul_div_assoc,div_le_iff₀ pa] at t
 have eq (a): ∑ j, windowed N δ l f g h a j = l a * ∑ j, s a j := by
   simp only [s,score,windowed,mul_sum,mul_assoc]
 simp only [eq]
 rw [mul_comm (Fintype.card P:ℝ)]
 simpa only [amp,Nat.cast_mul,Nat.cast_ofNat] using t

end

section
open Finset

lemma slide_forward (A t: ℕ) (f: ℤ → ℝ) (hf: bounded f) :
   |(∑ n: Fin A, f n.val) - ∑ n: Fin A, f (n.val + (t:ℤ))| ≤ 2*t := by
 let g := fun n: ℕ => f n
 have eq := sum_range_add g A t
 rw [Nat.add_comm A t,sum_range_add g t A] at eq
 have swap: (∑ n: Fin A, f n.val) - ∑ n: Fin A, f (n.val + (t:ℤ)) =
     ∑ n ∈ range t, (g n-g (A+n)) := by
   rw [Fin.sum_univ_eq_sum_range (fun n => f n) A,
     Fin.sum_univ_eq_sum_range (fun n => f (n+(t:ℤ))) A,sum_sub_distrib]
   have he (n: ℕ): f (n+(t:ℤ)) = g (t+n) := by simp [g,add_comm]
   simp_rw [he]
   exact sub_eq_sub_iff_add_eq_add.mpr eq.symm
 rw [swap]
 apply (abs_sum_le_sum_abs _ _).trans
 apply le_trans (b:=∑ _ ∈ range t, (2:ℝ))
 · apply sum_le_sum
   intro n _
   exact (abs_sub _ _).trans ((add_le_add (hf _) (hf _)).trans (by norm_num))
 · simp [mul_comm]

lemma slide (A: ℕ) (t: ℤ) (f: ℤ → ℝ) (hf: bounded f) :
   |(∑ n: Fin A, f n.val) - ∑ n: Fin A, f (n.val + t)| ≤ 2*t.natAbs := by
 rcases le_total 0 t with hp|hn
 · simpa only [Int.natAbs_of_nonneg hp] using slide_forward A t.natAbs f hf
 · have h := slide_forward A (-t).natAbs (fun z => f (z+t)) (fun _ => hf _)
   rw [abs_sub_comm]
   rw [Int.natAbs_of_nonneg (neg_nonneg.mpr hn)] at h
   simpa only [add_assoc,
     neg_add_cancel,add_zero,Int.natAbs_neg] using h

lemma slide_mean (A: ℕ) (t: ℤ) (f: ℤ → ℝ) (hf: bounded f) :
   av (fun n: Fin A => f n.val) ≤ av (fun n: Fin A => f (n.val + t)) +
     2*t.natAbs / (A:ℝ) := by
 rw [av_sum,av_sum,Fintype.card_fin,← add_div]
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg A)
 rw [add_comm,← sub_le_iff_le_add]
 exact (le_abs_self _).trans (slide A t f hf)

end

section
open Finset

abbrev Pt := ℤ × ℤ
abbrev Lift (A: ℕ) := Fin A × Fin A

def coord (a: Pt) (W: ℕ) (z: Pt): Pt := a + (W:ℤ) • z

def liftPt {A: ℕ} (n: Lift A): Pt := (n.1.val,n.2.val)

def FitsBox (T: ℕ) (z: Pt): Prop := |z.1| ≤ (T:ℤ) ∧ |z.2| ≤ (T:ℤ)

lemma av_pad {X: Type} [Fintype X] [Nonempty X] {f g: X → ℝ} {r: ℝ}
   (h: ∀ x, f x ≤ g x + r): av f ≤ av g + r := by
 apply (av_mono (g:=fun x => g x + r) h).trans_eq
 rw [av_plus,av_const]

lemma slide_two {A: ℕ} [NeZero A] (t: Pt) (f: Pt → ℝ) (hf: bounded f) :
   av (fun n: Lift A => f (liftPt n)) ≤ av (fun n: Lift A => f (liftPt n + t)) +
   (2*t.1.natAbs / (A:ℝ) + 2*t.2.natAbs / (A:ℝ)) := by
 rw [av_pair,av_pair (fun n: Lift A => f (liftPt n + t)),add_comm (2*(t.1.natAbs:ℝ)/A),
   ← add_assoc]
 let g := fun x: ℤ => av (fun y: Fin A => f (x,y.val))
 have bg: bounded g := fun x => (av_abs _).trans (av_bound fun _ => hf _)
 apply (slide_mean A t.1 g bg).trans
 apply add_le_add_left
 apply av_pad
 intro n
 exact slide_mean A t.2 (fun y => f (n.val+t.1,y)) (fun _ => hf _)

lemma lift_error {A b T: ℕ} [NeZero A] (room: b*(4*T) ≤ A)
   (t: Pt) (ht: FitsBox T t) (f: Pt → ℝ) (hf: bounded f) :
   (b:ℝ) * av (fun n: Lift A => f (liftPt n)) ≤
     (b:ℝ) * av (fun n: Lift A => f (liftPt n + t)) + 1 := by
 apply (mul_le_mul_of_nonneg_left (slide_two t f hf) (Nat.cast_nonneg b)).trans
 rw [mul_add,← add_div,← mul_div_assoc]
 apply add_le_add_right
 rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne A): (0:ℝ)<A),one_mul]
 have e: t.1.natAbs ≤ T ∧ t.2.natAbs ≤ T := by
   simpa only [← Int.natCast_natAbs,Int.ofNat_le] using (show _ ∧ _ from ht)
 exact_mod_cast (Nat.mul_le_mul_left b (show 2*t.1.natAbs+2*t.2.natAbs ≤ 4*T by omega)).trans room

end

/-! ## 20. Six directions and the lifted planes -/

section
open Finset

abbrev Role := Fin 3
abbrev Axis := Bool × Role
abbrev Bits := Axis → Bool
abbrev Cube (K: Type) := K → Bits
abbrev Strings (K: Type) := Axis → K → Bool
abbrev Planes (K: Type) (A: ℕ) := Cube K × Lift A

lemma axis_card: Fintype.card Axis = 6 := by simp [Axis,Role]

def turn (b: Bool) (i: Axis): Axis := (if b then !i.1 else i.1,i.2)

lemma turn_twice (b: Bool): Function.Involutive (turn b) := by
 rintro ⟨t,i⟩
 cases b <;> simp [turn]

def flipBits (b: Bool) (t: Bits): Bits := fun i => t (turn b i)

lemma flip_twice (b: Bool): Function.Involutive (flipBits b) := by
 intro t
 funext i
 exact congrArg t (turn_twice b i)

variable {K: Type} (a b: K → Bool)

def interleave (c y: Cube K): Cube K :=
 fun k => if a k = b k then c k else flipBits (a k) (y k)

def riffle (p: Cube K × Cube K) := (interleave a b p.1 p.2,interleave a b p.2 p.1)

lemma riffle_twice: Function.Involutive (riffle a b) := by
 rintro ⟨c,y⟩
 apply Prod.ext <;> funext k <;> by_cases h: a k = b k <;>
   simp [riffle,interleave,h,flip_twice (a k) (c k),flip_twice (a k) (y k)]

def woven (c: Cube K) (x: Strings K) := interleave a b c (fun k i => x i k)

variable [DecidableEq K] [Fintype K]

lemma av_woven (f: Cube K → ℝ) :
   av f = av (fun c => av (fun x => f (woven a b c x))) := by
 have e := av_equiv (riffle_twice a b).toPerm
   (fun p => f (interleave a b p.1 p.2)) (fun p => f p.1) (fun _ => rfl)
 rw [av_pair,av_pair (fun p => f p.1)] at e
 simp only [av_const] at e
 rw [← e]
 apply av_eq
 intro c
 let r: Cube K ≃ Strings K := ⟨fun y i k => y k i,fun x k i => x i k,
   fun _ => rfl,fun _ => rfl⟩
 exact av_equiv r _ _ (fun _ => rfl)

end

section
open Finset

variable {K: Type} [Fintype K] [DecidableEq K] {A b: ℕ} [NeZero A]

lemma one_power (x: ℝ) (hb: 0 < b) {z: ℝ} (h: |x|^64 ≤ z) :
   (b:ℝ)*x ≤ 1 + (b:ℝ)^64*z := by
 have t: (0:ℝ) < b := by exact_mod_cast hb
 have m: ((b:ℝ)*x)^64 ≤ (b:ℝ)^64*z := by
   rw [mul_pow]
   apply mul_le_mul_of_nonneg_left _ (pow_nonneg t.le _)
   rw [← abs_pow] at h
   exact (le_abs_self _).trans h
 apply le_trans _ (add_le_add_right m 1)
 rcases le_total ((b:ℝ)*x) 1 with h'|h'
 · exact h'.trans (le_add_of_nonneg_right (Even.pow_nonneg (by decide: Even 64) _))
 · have le: (b:ℝ)*x ≤ ((b:ℝ)*x)^64 := by
     simpa only [pow_one] using pow_le_pow_right₀ h' (by decide: 1 ≤ 64)
   exact le.trans (le_add_of_nonneg_left zero_le_one)

theorem plane_average (a a': K → Bool) (hb: 0 < b) (s: Planes K A → ℝ)
   (f: K → Bits → ℝ) (unit: ∀ k x, |f k x| = 1)
   (parity: ∀ k, ∏ x, f k x = if a k = a' k then 1 else -1)
   (model: ∀ c: Cube K, ∃ t: Strings K → Lift A → ℝ,
     (∀ x, (b:ℝ)*av (fun n => s (woven a a' c x,n)) ≤ (b:ℝ)*av (t x) + 1) ∧
     (∀ n, ∃ H: Axis → Strings K → ℝ, (∀ i, bounded (H i)) ∧ Blind H ∧
       ∀ x, t x n = grid f x * ∏ i, H i x)) :
   (b:ℝ)*av s ≤ 2 + (b:ℝ)^64 * overlap a a' := by
 rw [av_pair,av_woven a a',← times_av]
 apply av_bound
 intro c
 obtain ⟨t,near,shape⟩ := model c
 rw [← times_av]
 apply (av_pad near).trans
 rw [times_av,av_swap,← times_av]
 apply le_trans (b:=1+(b:ℝ)^64 * overlap a a'+1) _ (by linarith)
 apply add_le_add_left
 apply av_bound
 intro n
 obtain ⟨H,bh,miss,eq⟩ := shape n
 simp_rw [eq]
 exact one_power _ hb (grid_bound axis_card a a' f unit parity H bh miss)

end

section
open Finset

def dotP (x y: Pt) := x.1*y.1 + x.2*y.2
def perpP (x: Pt): Pt := (-x.2,x.1)

lemma dotP_add (x y z: Pt): dotP x (y+z) = dotP x y + dotP x z := by
 simp only [dotP,Prod.fst_add,Prod.snd_add]
 ring

lemma dotP_smul (x y: Pt) (r: ℤ): dotP x (r • y) = r * dotP x y := by
 simp only [dotP,Prod.smul_fst,Prod.smul_snd,zsmul_eq_mul (α:=ℤ),Int.cast_id]
 ring

lemma dotP_perp (x: Pt): dotP x (perpP x) = 0 := by simp [dotP,perpP,mul_comm]

lemma dotP_sum {I: Type} (x: Pt) (s: Finset I) (y: I → Pt) :
   dotP x (∑ i ∈ s, y i) = ∑ i ∈ s, dotP x (y i) := by
 simp only [dotP,Prod.fst_sum,Prod.snd_sum,mul_sum,sum_add_distrib]

structure Same (m: ℤ) (x y: Pt): Prop where
 fst: x.1 ≡ y.1 [ZMOD m]
 snd: x.2 ≡ y.2 [ZMOD m]

namespace Same
variable {m n a b: ℤ} {x y z t: Pt}

lemma refl (x: Pt): Same m x x := ⟨.refl _,.refl _⟩
lemma symm (h: Same m x y): Same m y x := ⟨h.fst.symm,h.snd.symm⟩
lemma trans (h: Same m x y) (g: Same m y z): Same m x z :=
 ⟨h.fst.trans g.fst,h.snd.trans g.snd⟩

lemma of_dvd (h: Same m x y) (d: n ∣ m): Same n x y :=
 ⟨h.fst.of_dvd d,h.snd.of_dvd d⟩

lemma add (h: Same m x y) (g: Same m z t): Same m (x+z) (y+t) :=
 ⟨h.fst.add g.fst,h.snd.add g.snd⟩

lemma smul (h: Same m x y) (e: a ≡ b [ZMOD m]): Same m (a • x) (b • y) := by
 constructor <;> simp only [Prod.smul_fst,Prod.smul_snd,zsmul_eq_mul (α:=ℤ),Int.cast_id]
 · exact e.mul h.fst
 · exact e.mul h.snd

lemma dot (h: Same m x y) (g: Same m z t): dotP x z ≡ dotP y t [ZMOD m] :=
 (h.fst.mul g.fst).add (h.snd.mul g.snd)

lemma perp (h: Same m x y): Same m (perpP x) (perpP y) := ⟨h.snd.neg,h.fst⟩

lemma sum {I: Type} {s: Finset I} {f g: I → Pt} (h: ∀ i ∈ s, Same m (f i) (g i)) :
   Same m (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
 constructor <;> simp only [Prod.fst_sum,Prod.snd_sum]
 · exact Int.ModEq.sum fun i hi => (h i hi).fst
 · exact Int.ModEq.sum fun i hi => (h i hi).snd

end Same

lemma coord_mod {m: ℤ} {W: ℕ} (d: m ∣ W) (x y: Pt): Same m (coord x W y) x := by
 have h: (W:ℤ) ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.mpr d
 simpa only [coord,zero_smul,add_zero] using (Same.refl x).add ((Same.refl y).smul h)

end

section
open Finset

namespace FitsBox
variable {U T W: ℕ} {x y: Pt}

lemma perp (h: FitsBox T x): FitsBox T (perpP x) := by
 unfold FitsBox perpP
 simpa only [abs_neg] using And.intro h.2 h.1

lemma add (h: FitsBox T x) (g: FitsBox U y): FitsBox (T+U) (x+y) := by
 unfold FitsBox
 rw [Int.natCast_add]
 exact ⟨(abs_add_le ..).trans (add_le_add h.1 g.1),(abs_add_le ..).trans (add_le_add h.2 g.2)⟩

lemma sub (h: FitsBox T x) (g: FitsBox U y): FitsBox (T+U) (x-y) := by
 rw [sub_eq_add_neg]
 apply h.add
 simpa only [FitsBox,Prod.fst_neg,Prod.snd_neg,abs_neg] using g

lemma smul (h: FitsBox T x) {a: ℤ} (ha: |a| ≤ (U:ℤ)): FitsBox (U*T) (a • x) := by
 simp only [FitsBox,Prod.smul_fst,Prod.smul_snd,zsmul_eq_mul (α:=ℤ),
   Int.cast_id,abs_mul,Int.natCast_mul]
 exact ⟨mul_le_mul ha h.1 (abs_nonneg _) (Int.natCast_nonneg _),
   mul_le_mul ha h.2 (abs_nonneg _) (Int.natCast_nonneg _)⟩

lemma sum {I: Type} [Fintype I] {f: I → Pt} (h: ∀ i, FitsBox T (f i)) :
   FitsBox (Fintype.card I*T) (∑ i, f i) := by
 have one (g: I → ℤ) (hg: ∀ i, |g i| ≤ (T:ℤ)) :
     |∑ i, g i| ≤ ((Fintype.card I*T:ℕ):ℤ) := by
   apply (abs_sum_le_sum_abs _ _).trans
   exact (sum_le_sum (s:=univ) (fun i _ => hg i)).trans (by simp)
 simp only [FitsBox,Prod.fst_sum,Prod.snd_sum]
 exact ⟨one _ (fun i => (h i).1),one _ (fun i => (h i).2)⟩

lemma shrink (p: 0 < W) (h: FitsBox (W*T) ((W:ℤ) • x)): FitsBox T x := by
 have pw: (0:ℤ) < W := by exact_mod_cast p
 simp only [FitsBox,Prod.smul_fst,Prod.smul_snd,zsmul_eq_mul (α:=ℤ),Int.cast_id,
   abs_mul,abs_of_pos pw,Int.natCast_mul] at h
 exact ⟨le_of_mul_le_mul_left h.1 pw,le_of_mul_le_mul_left h.2 pw⟩

lemma small_shift (p: 0 < W) (eq: Same W x y) (h: FitsBox (W*T) (y-x)) :
   ∃ t, FitsBox T t ∧ y = coord x W t := by
 obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp eq.fst
 obtain ⟨s,hs⟩ := Int.modEq_iff_dvd.mp eq.snd
 have e: y-x = (W:ℤ) • (r,s) := by
   ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
     zsmul_eq_mul (α:=ℤ),Int.cast_id,hr,hs]
 rw [e] at h
 exact ⟨_,shrink p h,by rw [coord,← e,add_sub_cancel]⟩

end FitsBox
end

section
open Finset Twins

variable {K: Type} [Fintype K] {p: K → ℕ} {m: ℕ}

def modSize (p: K → ℕ) (m: ℕ) := ∏ k, p k ^ m

lemma modSize_pos (pp: Primes p) (m: ℕ): 0 < modSize p m :=
 pp.prod_pos (fun _ => m)

lemma modSize_dvd (p: K → ℕ) (k: K) (m: ℕ): (p k:ℤ)^m ∣ (modSize p m:ℤ) := by
 rw [← Int.natCast_pow,Int.natCast_dvd_natCast]
 exact dvd_prod_of_mem (fun i => p i^m) (mem_univ k)

lemma mod_join (pp: Primes p) {x y: ℤ}
   (h: ∀ k, x ≡ y [ZMOD (p k:ℤ)^m]): x ≡ y [ZMOD modSize p m] := by
 rw [Int.modEq_iff_dvd,← Int.dvd_natAbs,Int.natCast_dvd_natCast]
 refine prod_dvd_of_all (fun i _ j _ h => ((pp.cop h).pow_left _).pow_right _) ?_
 intro k _
 rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs,Int.natCast_pow]
 exact Int.modEq_iff_dvd.mp (h k)

lemma same_join (pp: Primes p) {x y: Pt}
   (h: ∀ k, Same ((p k:ℤ)^m) x y): Same (modSize p m) x y :=
 ⟨mod_join pp (fun k => (h k).fst),mod_join pp (fun k => (h k).snd)⟩

lemma short_crt (pp: Primes p) (m: ℕ) (f: K → ℤ): ∃ v: ℤ,
   (0 ≤ v ∧ v < modSize p m) ∧ ∀ k, v ≡ f k [ZMOD (p k:ℤ)^m] := by
 obtain ⟨a,ha⟩ := pp.place (fun _ => m) f
 have h: (0:ℤ) < modSize p m := by exact_mod_cast modSize_pos pp m
 exact ⟨(a:ℤ) % modSize p m,⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩,
   fun k => ((Int.mod_modEq _ _).of_dvd (modSize_dvd p k m)).trans (ha k)⟩

def InTile (W: ℕ) (v: Pt): Prop :=
 (0 ≤ v.1 ∧ v.1 < W) ∧ (0 ≤ v.2 ∧ v.2 < W)

lemma InTile.fits {W: ℕ} {v: Pt} (h: InTile W v): FitsBox W v :=
 ⟨(abs_of_nonneg h.1.1).le.trans h.1.2.le,(abs_of_nonneg h.2.1).le.trans h.2.2.le⟩

lemma point_crt (pp: Primes p) (m: ℕ) (f: K → Pt) :
   ∃ v, InTile (modSize p m) v ∧ ∀ k, Same ((p k:ℤ)^m) v (f k) := by
 obtain ⟨u,hu,eu⟩ := short_crt pp m (fun k => (f k).1)
 obtain ⟨v,hv,ev⟩ := short_crt pp m (fun k => (f k).2)
 exact ⟨(u,v),⟨hu,hv⟩,fun k => ⟨eu k,ev k⟩⟩

end

section
open Finset Twins

def zeros: Bits := fun _ => false

def displace (v: Axis → Pt) (x: Bits): Pt := ∑ i, if x i then v i else 0

structure Atlas (K: Type) where
 p: K → ℕ
 pp: Primes p
 atPt: K → Bits → Pt
 dir: K → Axis → Pt
 apart: ∀ k x y, Same ((p k:ℤ)^3) (atPt k x) (atPt k y) → x = y
 moves: ∀ k x, Same ((p k:ℤ)^3) (atPt k x) (atPt k zeros + displace (dir k) x)

namespace Atlas

variable {K: Type} [Fintype K] (C: Atlas K) {A: ℕ}

def W := modSize C.p 3

lemma pos: 0 < C.W := modSize_pos C.pp _

noncomputable def origin (c: Cube K) :=
 (point_crt C.pp 3 (fun k => C.atPt k (c k))).choose

lemma tiled (c: Cube K): InTile C.W (C.origin c) :=
 (point_crt C.pp 3 (fun k => C.atPt k (c k))).choose_spec.1

lemma entry (c: Cube K) (k: K) :
   Same ((C.p k:ℤ)^3) (C.origin c) (C.atPt k (c k)) :=
 (point_crt C.pp 3 (fun k => C.atPt k (c k))).choose_spec.2 k

noncomputable def draw (a: Planes K A) := coord (C.origin a.1) C.W (liftPt a.2)

lemma draw_eq (a: Planes K A) (k: K) :
   Same ((C.p k:ℤ)^3) (C.draw a) (C.atPt k (a.1 k)) :=
 (coord_mod (modSize_dvd C.p k 3) _ _).trans (C.entry a.1 k)

lemma inject (A: ℕ): Function.Injective (C.draw (A:=A)) := by
 rintro ⟨c,n⟩ ⟨y,t⟩ h
 have eq: c = y := by
   funext k
   apply C.apart k
   have s := C.draw_eq (c,n) k
   rw [h] at s
   exact s.symm.trans (C.draw_eq (y,t) k)
 subst y
 have ne: (C.W:ℤ) ≠ 0 := by exact_mod_cast C.pos.ne'
 have cmp: (C.W:ℤ) • liftPt n = (C.W:ℤ) • liftPt t := add_left_cancel h
 have z: n = t := by
   apply Prod.ext <;> apply Fin.ext
   · have e := congrArg Prod.fst cmp
     simp only [liftPt,Prod.smul_fst,zsmul_eq_mul (α:=ℤ),Int.cast_id] at e
     exact_mod_cast mul_left_cancel₀ ne e
   · have e := congrArg Prod.snd cmp
     simp only [liftPt,Prod.smul_snd,zsmul_eq_mul (α:=ℤ),Int.cast_id] at e
     exact_mod_cast mul_left_cancel₀ ne e
 rw [z]

end Atlas
end

section
open Finset

lemma swap_displace (d: Axis → Pt) (b: Bool) (x: Bits) :
   displace d (flipBits b x) = ∑ i, if x i then d (turn b i) else 0 := by
 apply Fintype.sum_equiv (turn_twice b).toPerm
 intro i
 change (if x (turn b i) then d i else 0) =
   (if x (turn b i) then d (turn b (turn b i)) else 0)
 rw [turn_twice b i]

namespace Atlas
variable {K: Type} [Fintype K] (C: Atlas K) {A: ℕ}
variable (a b: K → Bool) (s: Axis → Pt)

def Wired := ∀ k, a k ≠ b k → ∀ i, ∃ z: ℤ,
 Same ((C.p k:ℤ)^3) (z • perpP (s i)) (C.dir k (turn (a k) i))

def desired (i: Axis) (y: K → Bool) (k: K): Pt :=
 if a k = b k then 0 else if y k then C.dir k (turn (a k) i) else 0

omit [Fintype K] in
lemma shifted (c: Cube K) (x: Strings K) (k: K) :
   Same ((C.p k:ℤ)^3) (C.atPt k (woven a b c x k))
     (C.atPt k (woven a b c (fun _ _ => false) k) + ∑ i, C.desired a b i (x i) k) := by
 by_cases h: a k = b k
 · simp only [woven,interleave,h,if_true,desired,sum_const_zero,add_zero]
   exact .refl _
 · have hz: flipBits (a k) (fun _ => false) = zeros := rfl
   simp only [woven,interleave,h,if_false,desired,hz]
   have e := C.moves k (flipBits (a k) (fun i => x i k))
   rw [swap_displace] at e
   exact e

lemma choose_shift (w: C.Wired a b s) (i: Axis) (y: K → Bool) :
   ∃ z: ℤ, |z| ≤ (C.W:ℤ) ∧ ∀ k,
     Same ((C.p k:ℤ)^3) (z • perpP (s i)) (C.desired a b i y k) := by
 have h (k): ∃ t: ℤ, Same ((C.p k:ℤ)^3) (t • perpP (s i)) (C.desired a b i y k) := by
   unfold desired
   split
   · exact ⟨0,by rw [zero_smul];exact Same.refl _⟩
   next he =>
     split
     · exact w k he i
     · exact ⟨0,by rw [zero_smul];exact Same.refl _⟩
 choose t ht using h
 obtain ⟨z,hz,ez⟩ := short_crt C.pp 3 t
 exact ⟨z,(abs_of_nonneg hz.1).le.trans hz.2.le,fun k =>
   ((Same.refl _).smul (ez k)).trans (ht k)⟩

end Atlas
end

section
open Finset Function

variable {K: Type}

def Hidden (s: Axis → Pt) (D: Strings K → Pt): Prop :=
 ∀ i x y, dotP (s i) (D (update x i y)) = dotP (s i) (D x)

lemma hidden_sum (s: Axis → Pt) (t: Axis → (K → Bool) → ℤ) (o: Pt) :
   Hidden s (fun x => o + ∑ i, t i (x i) • perpP (s i)) := by
 intro i x y
 simp only [dotP_add,dotP_sum,dotP_smul]
 congr 1
 apply sum_congr rfl
 intro j _
 by_cases h: j = i
 · subst j; rw [dotP_perp,mul_zero,mul_zero]
 · rw [update_of_ne h]

namespace Atlas
variable [Fintype K] (C: Atlas K) {a b: K → Bool} {s: Axis → Pt} {R: ℕ}

lemma kernel_shift (w: C.Wired a b s) (bd: ∀ i, FitsBox R (s i)) (c: Cube K) :
   ∃ D: Strings K → Pt, Hidden s D ∧ ∀ x, ∃ v, FitsBox (6*R+2) v ∧
     D x = coord (C.origin (woven a b c x)) C.W v := by
 choose t ht et using C.choose_shift a b s w
 let y := woven a b c (fun _ _ => false)
 let u := fun (x: Strings K) i => t i (x i) • perpP (s i)
 let D := fun x => C.origin y + ∑ i, u x i
 refine ⟨D,hidden_sum s t _,fun x => ?_⟩
 apply FitsBox.small_shift C.pos
 · apply same_join C.pp
   intro k
   apply ((C.entry _ k).trans (C.shifted a b c x k)).trans
   exact ((C.entry y k).add (Same.sum (fun i _ => et i (x i) k))).symm
 · have hu (i): FitsBox (C.W*R) (u x i) := (bd i).perp.smul (ht i _)
   have h := ((C.tiled y).fits.add (FitsBox.sum hu)).sub (C.tiled (woven a b c x)).fits
   rw [axis_card,show C.W+6*(C.W*R)+C.W = C.W*(6*R+2) by ring] at h
   exact h

lemma draw_model (w: C.Wired a b s) (bd: ∀ i, FitsBox R (s i)) (c: Cube K)
   {A b': ℕ} [NeZero A] (room: b'*(4*(6*R+2)) ≤ A)
   (f: Strings K → Pt → ℝ) (hf: ∀ x, bounded (f x)) :
   ∃ E: Lift A → Strings K → Pt, (∀ n, Hidden s (E n)) ∧
     ∀ x, (b':ℝ)*av (fun n: Lift A => f x (C.draw (woven a b c x,n))) ≤
       (b':ℝ)*av (fun n => f x (E n x)) + 1 := by
 obtain ⟨D,hD,ok⟩ := C.kernel_shift w bd c
 refine ⟨fun n x => coord (D x) C.W (liftPt n),?_,?_⟩
 · intro n i x t
   simp only [coord,dotP_add,hD i x t]
 · intro x
   obtain ⟨v,hv,e⟩ := ok x
   let g := fun z => f x (coord (C.origin (woven a b c x)) C.W z)
   have eq (n: Lift A): f x (coord (D x) C.W (liftPt n)) = g (liftPt n + v) := by
     unfold g
     rw [e,coord,coord,coord,smul_add,add_assoc,add_comm ((C.W:ℤ) • v)]
   simp_rw [eq]
   exact lift_error room v hv g (fun _ => hf x _)

end Atlas
end

section
open Finset

def GoodSigns (χ: Bool → Bits → ℕ): Prop :=
 ∏ t, sign (χ false t) * sign (χ true t) = -1

noncomputable def compareSigns (χ: Bool → Bits → ℕ) (u v: Bool) (t: Bits) :=
 if u = v then (1:ℝ) else sign (χ u (flipBits u t)) * sign (χ v (flipBits u t))

lemma compare_abs (χ: Bool → Bits → ℕ) (u v: Bool) (t: Bits) :
   |compareSigns χ u v t| = 1 := by
 unfold compareSigns
 split <;> simp [abs_mul,sign_abs]

lemma compare_prod {χ: Bool → Bits → ℕ} (ok: GoodSigns χ) (u v: Bool) :
   ∏ t, compareSigns χ u v t = if u = v then 1 else -1 := by
 by_cases e: u = v
 · simp [compareSigns,e]
 rw [if_neg e]
 apply Eq.trans _ ok
 apply Fintype.prod_equiv (flip_twice u).toPerm
 intro t
 rw [compareSigns,if_neg e]
 change _ = sign (χ false (flipBits u t)) * sign (χ true (flipBits u t))
 cases u <;> cases v <;> first | rfl | contradiction | exact mul_comm _ _

variable {K: Type} [Fintype K] (χ: Bool → Bits → ℕ)

def ink (a: K → Bool) (y: Cube K) := ∑ k, χ (a k) (y k)

lemma ink_eq (a b: K → Bool) (c: Cube K) (x: Strings K) :
   sign (ink χ a (woven a b c x)) * sign (ink χ b (woven a b c x)) =
     grid (fun k => compareSigns χ (a k) (b k)) x := by
 unfold ink sign grid
 rw [← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib]
 apply prod_congr rfl
 intro k _
 by_cases h: a k = b k
 · simp only [compareSigns,h,if_true,← sq]
   rw [← sq_abs]
   simp
 · simp only [compareSigns,h,if_false,woven,interleave,sign]

end

section
open Finset

noncomputable def readRows (s: Axis → Pt) (f: Axis → ℤ → ℝ) (z: Pt) :=
 ∏ i, f i (dotP (s i) z)

lemma read_bound (s: Axis → Pt) {f: Axis → ℤ → ℝ} (hf: ∀ i, bounded (f i)) :
   bounded (readRows s f) := by
 intro z
 rw [readRows,abs_prod]
 exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hf i _)

variable {K: Type} [DecidableEq K] [Fintype K] {A b R: ℕ} [NeZero A] (C: Atlas K)
   {u v: K → Bool} {s: Axis → Pt} {χ: Bool → Bits → ℕ}

lemma Atlas.read_average (ok: GoodSigns χ) (w: C.Wired u v s) (bd: ∀ i, FitsBox R (s i))
   (hb: 0 < b) (room: b*(4*(6*R+2)) ≤ A) (f: Axis → ℤ → ℝ)
   (hf: ∀ i, bounded (f i)) :
   (b:ℝ)*av (fun a: Planes K A =>
     (sign (ink χ u a.1) * sign (ink χ v a.1)) * readRows s f (C.draw a)) ≤
       2 + (b:ℝ)^64 * overlap u v := by
 let g := fun k => compareSigns χ (u k) (v k)
 apply plane_average u v hb _ g (fun k => compare_abs χ (u k) (v k))
   (fun k => compare_prod ok (u k) (v k))
 intro c
 let F := fun x z => grid g x * readRows s f z
 have bf (x): bounded (F x) := by
   intro z
   unfold F
   rw [abs_mul,grid,abs_prod]
   simp only [g,compare_abs,prod_const_one,one_mul]
   exact read_bound _ hf z
 obtain ⟨E,hidden,h⟩ := C.draw_model w bd c room F bf
 refine ⟨fun x n => F x (E n x),?_,?_⟩
 · intro x
   simp only [ink_eq]
   exact h x
 · intro n
   refine ⟨fun i x => f i (dotP (s i) (E n x)),fun i x => hf i _,?_,fun _ => rfl⟩
   intro i x y
   simp only [hidden n i x y]

end

/-! ## 21. Rows shared by several planes -/

section
open Finset

structure Board (P J: Type) where
 z: P → Pt
 row: J → Role → Pt

namespace Board

variable {P J: Type} (D: Board P J)

def Node := {v: J × Role × ℤ // ∃ a, dotP (D.row v.1 v.2.1) (D.z a) = v.2.2}

def tag (v: D.Node) := v.val.1
def role (v: D.Node) := v.val.2.1
def third (v: D.Node) := v.val.2.2
def head (v: D.Node) := D.row (D.tag v) (D.role v)

def atRow (a: P) (j: J) (i: Role): D.Node :=
 ⟨(j,i,dotP (D.row j i) (D.z a)),a,rfl⟩

lemma ext {v w: D.Node} (j: D.tag v = D.tag w) (i: D.role v = D.role w)
   (x: D.third v = D.third w): v = w :=
 Subtype.ext (Prod.ext j (Prod.ext i x))

lemma covers (v: D.Node): ∃ a, D.atRow a (D.tag v) (D.role v) = v := by
 obtain ⟨a,e⟩ := v.property
 exact ⟨a,D.ext rfl rfl e⟩

instance [DecidableEq J]: DecidableEq D.Node := by unfold Node; infer_instance

noncomputable instance [Fintype P] [Fintype J]: Fintype D.Node := by
 classical
 exact Fintype.ofSurjective (fun p: P × J × Role => D.atRow p.1 p.2.1 p.2.2) (by
   intro v
   obtain ⟨a,h⟩ := D.covers v
   exact ⟨(a,D.tag v,D.role v),h⟩)

def net: Net P J D.Node :=
 ⟨fun a j => D.atRow a j 0,fun a j => D.atRow a j 1,fun a j => D.atRow a j 2⟩

def mark (kind: J → Bool): Marking D.net :=
 ⟨fun v => decide (D.role v = 0),fun v => kind (D.tag v),kind,
   fun _ _ => ⟨rfl,rfl,rfl⟩,fun _ _ => ⟨rfl,rfl,rfl⟩⟩

lemma simple (inj: Function.Injective D.z)
   (pin: ∀ j x y, dotP (D.row j 0) x = dotP (D.row j 0) y →
     dotP (D.row j 1) x = dotP (D.row j 1) y → x = y): Simple D.net := by
 refine ⟨fun _ _ _ _ e => (by decide: (0:Role) ≠ 1) (congrArg D.role e),
   fun _ _ _ _ e => (by decide: (0:Role) ≠ 2) (congrArg D.role e),
   fun _ _ _ _ e => (by decide: (1:Role) ≠ 2) (congrArg D.role e),?_⟩
 intro a j b k e h
 have jk: j = k := congrArg D.tag e
 subst k
 exact Prod.ext (inj (pin j _ _ (congrArg D.third e) (congrArg D.third h))) rfl

end Board
end

section
open Finset

def which {J: Type} (u v: J) (b: Bool) := if b then v else u

def six {J X: Type} (e: J → Role → X) (u v: J) (i: Axis) :=
 e (which u v i.1) i.2

lemma prod_six {J: Type} (f: J → Role → ℝ) (u v: J) :
   ∏ i, six f u v i = (f u 0*f u 1*f u 2)*(f v 0*f v 1*f v 2) := by
 rw [Fintype.prod_prod_type,Fintype.prod_bool]
 simp [Role,six,which,Fin.prod_univ_succ]
 ring

namespace Board
variable {P J: Type} (D: Board P J)

noncomputable def extendRow (f: D.Node → ℝ) (j: J) (i: Role) (t: ℤ): ℝ := by
 classical
 exact if h: ∃ a, dotP (D.row j i) (D.z a) = t then f ⟨(j,i,t),h⟩ else 0

lemma extend_bound {f: D.Node → ℝ} (hf: bounded f) (j: J) (i: Role) :
   bounded (D.extendRow f j i) := by
 intro t
 unfold extendRow
 split
 · exact hf _
 · simp

lemma extend_at (f: D.Node → ℝ) (a: P) (j: J) (i: Role) :
   D.extendRow f j i (dotP (D.row j i) (D.z a)) = f (D.atRow a j i) := by
 rw [extendRow,dif_pos (by exact ⟨a,rfl⟩)]
 rfl

def pick (f g h: D.Node → ℝ) (i: Role) := if i = 0 then f else if i = 1 then g else h

noncomputable def readers (f g h: D.Node → ℝ) (u v: J) :=
 six (fun j i => D.extendRow (D.pick f g h i) j i) u v

lemma readers_bound {f g h: D.Node → ℝ} (hf: bounded f) (hg: bounded g) (hh: bounded h)
   (u v: J) (i: Axis): bounded (D.readers f g h u v i) := by
 apply D.extend_bound
 unfold pick
 split
 · exact hf
 · split <;> assumption

lemma score_pair (δ: P → J → ℕ) (f g h: D.Node → ℝ) (a: P) (u v: J) :
   score D.net δ f g h a u * score D.net δ f g h a v =
   (sign (δ a u) * sign (δ a v)) *
     readRows (six D.row u v) (D.readers f g h u v) (D.z a) := by
 have eq: readRows (six D.row u v) (D.readers f g h u v) (D.z a) =
     ∏ i, six (fun j k => D.pick f g h k (D.atRow a j k)) u v i := by
   simp only [readRows,six,readers,D.extend_at]
 rw [eq,prod_six]
 simp [score,net,pick]
 ring

end Board
end

section
open Finset

def bitsum {K J: Type} [Fintype K] (χ: Bool → Bits → ℕ)
   (e: J ↪ (K → Bool) × Bool) {A: ℕ} (a: Planes K A) (j: J) :=
 ink χ (e j).1 a.1

namespace Atlas

variable {K J: Type} [Fintype K] (C: Atlas K)

noncomputable def board (A: ℕ) (s: J → Role → Pt): Board (Planes K A) J :=
 ⟨C.draw,s⟩

def Compatible (e: J ↪ (K → Bool) × Bool) (s: J → Role → Pt) :=
 ∀ j i k, ∃ t: ℤ,
   Same ((C.p k:ℤ)^3) (t • perpP (s j i)) (C.dir k ((e j).1 k,i))

variable {s: J → Role → Pt} {e: J ↪ (K → Bool) × Bool}

omit [Fintype K] in
lemma paired (matchup: C.Compatible e s) (u v: J) :
   C.Wired (e u).1 (e v).1 (six s u v) := by
 intro k ne
 rintro ⟨b,i⟩
 have h: turn ((e u).1 k) (b,i) = ((e (which u v b)).1 k,i) := by
   cases b <;> simp [turn,which]
   all_goals cases hu: (e u).1 k <;> cases hv: (e v).1 k <;> simp_all
 rw [h]
 exact matchup _ _ _

variable [DecidableEq K] [Fintype J] {A b R d r B: ℕ} [NeZero A] {χ: Bool → Bits → ℕ}

theorem board_mix (ok: GoodSigns χ) (matchup: C.Compatible e s)
   (size: Fintype.card K = d) (bd: ∀ j i, FitsBox R (s j i))
   (hr: Rates d r B b) (room: b*(4*(6*R+2)) ≤ A) :
   Mix (C.board A s).net (bitsum χ e) r B := by
 let D := C.board A s
 apply mixing size e hr
 intro f g h hf hg hh u v
 unfold crossAv
 simp_rw [(C.board A s).score_pair]
 exact C.read_average ok (C.paired matchup u v) (fun i => bd _ _) hr.pos room
   (D.readers f g h u v) (D.readers_bound hf hg hh u v)

end Atlas
end

/-! ## 22. Local choices on one cube -/

section
open Twins

lemma small_unit {p: ℕ} {x: ℤ} (nx: x ≠ 0) (b: x.natAbs < p) :
   ¬(p:ℤ) ∣ x :=
 fun d => nx (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by simpa using b))

lemma small_const {p: ℕ} {x y: ℤ} (nx: x ≠ 0) (b: x.natAbs < p) :
   ¬(p:ℤ) ∣ x+(p:ℤ)*y := fun d =>
 small_unit nx b ((dvd_add_left (dvd_mul_right ..)).mp d)

structure Jet where
 a: ℤ
 b: ℤ
 c: ℤ

namespace Jet

def ev (x: Jet) (p: ℤ) := x.a + p*(x.b+p*x.c)
def constant (a: ℤ): Jet := ⟨a,0,0⟩
def plus (x y: Jet): Jet := ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩
def times (r: ℤ) (x: Jet): Jet := ⟨r*x.a,r*x.b,r*x.c⟩
def mul (x y: Jet): Jet :=
 ⟨x.a*y.a,x.a*y.b+x.b*y.a,x.a*y.c+x.b*y.b+x.c*y.a⟩
def deg (x: Jet): ℕ := if x.a = 0 then if x.b = 0 then 2 else 1 else 0
def lead (x: Jet) := if x.a = 0 then if x.b = 0 then x.c else x.b else x.a
def safe (x: Jet): Bool := decide (x.lead ≠ 0 ∧ x.lead.natAbs < 200000)

lemma ev_constant (a p: ℤ): (constant a).ev p = a := by simp [constant,ev]

lemma ev_plus (x y: Jet) (p: ℤ): (x.plus y).ev p = x.ev p + y.ev p := by
 simp only [plus,ev]
 ring

lemma ev_times (r: ℤ) (x: Jet) (p: ℤ): (x.times r).ev p = r*x.ev p := by
 simp only [times,ev]
 ring

lemma ev_mul (x y: Jet) (p: ℤ): (x.mul y).ev p ≡ x.ev p * y.ev p [ZMOD p^3] := by
 rw [Int.modEq_iff_dvd]
 exact ⟨x.b*y.c+x.c*y.b+p*x.c*y.c,by simp only [mul,ev];ring⟩

lemma low (x: Jet): x.deg < 3 := by
 unfold deg
 split <;> first | decide | (split <;> decide)

lemma level {p: ℕ} (hp: 200000 < p) {x: Jet} (ok: x.safe = true) :
   Level p x.deg (x.ev p) := by
 have pp: 0 < p := by omega
 have val := of_decide_eq_true ok
 have b: x.lead.natAbs < p := val.2.trans hp
 have n := val.1
 unfold lead at n b
 unfold deg ev
 by_cases h: x.a = 0
 · simp only [h,if_true,zero_add] at n b ⊢
   by_cases g: x.b = 0
   · simp only [g,if_true,zero_add] at n b ⊢
     exact Level.of_eq (by rw [sq,mul_assoc]) pp (small_unit n b)
   · simp only [g,if_false] at n b ⊢
     exact Level.of_eq (by rw [pow_one]) pp (small_const n b)
 · simp only [h,if_false] at n b ⊢
   exact Level.iff_zero.mpr (small_const n b)

end Jet
end

section
open Finset

namespace LocalCube

abbrev Pack := Bool × Bool × Bool × Bool × Bool × Bool

def sixBits (a b c d e f: Bool): Bits :=
 fun i => if i.1 then ![d,e,f] i.2 else ![a,b,c] i.2

def unpack (p: Pack): Bits :=
 sixBits p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

def packed (x: Bits): Pack :=
 (x (false,0),x (false,1),x (false,2),x (true,0),x (true,1),x (true,2))

def encode: Pack ≃ Bits where
 toFun := unpack
 invFun := packed
 left_inv _ := rfl
 right_inv x := by
   funext ⟨b,i⟩
   cases b <;> fin_cases i <;> rfl

lemma every (P: Bits → Prop) (test: ∀ a b c d e f, P (sixBits a b c d e f)) (x: Bits) :
   P x := by
 rw [← encode.apply_symm_apply x]
 exact test _ _ _ _ _ _

def value (x: Bits) (i: Axis): ℤ := (x i).toNat

def R (x: Bits): Jet :=
 let b := value x (false,1)
 let c := value x (false,2)
 let d := value x (true,0)
 let e := value x (true,1)
 let f := value x (true,2)
 ⟨-2*b-4*c+12*d+20*e+40*f, 1-2*b-2*c,-b-c⟩

def S (x: Bits): Jet :=
 let a := value x (false,0)
 let c := value x (false,2)
 let d := value x (true,0)
 let e := value x (true,1)
 let f := value x (true,2)
 ⟨1-2*a+4*c-32*d+12*e-25*f,-2*a+2*c,1-a+c⟩

def bitCost (mode: Bool) (x: Bits): ℕ :=
 if mode || x (true,0) || x (true,1) || x (true,2) then 0
 else if x (false,2) then
   if x (false,0) && x (false,1) then 0 else 1
 else if x (false,1) then
   if x (false,0) then 1 else 2
 else if x (false,0) then 0 else 1

lemma correct_sign: GoodSigns bitCost := by
 have tally: ∑ x, (bitCost false x + bitCost true x) = 7 := by
   rw [← Equiv.sum_comp encode (fun t => bitCost false t + bitCost true t)]
   simp only [Fintype.sum_prod_type,Fintype.sum_bool]
   rfl
 unfold GoodSigns sign
 simp_rw [← pow_add]
 rw [prod_pow_eq_pow_sum,tally]
 norm_num

end LocalCube
end

section
open Finset Twins
namespace LocalCube

def denom (b: Bool): ℤ := if b then 7 else 1

def first (b: Bool) (x: Bits) :=
 if b then ((R x).times 8).plus ((S x).times 3) else R x

def second (b: Bool) (x: Bits) :=
 if b then ((R x).times (-3)).plus ((S x).times 5) else S x

def rowJet (b: Bool) (x: Bits) (i: Role) :=
 if i = 0 then first b x else if i = 1 then second b x else (first b x).plus (second b x)

def topJet (b: Bool) (x: Bits) (i: Role) :=
 let r := rowJet b x i
 (Jet.constant (denom b ^ 2)).plus ((r.mul r).times (-1))

def qJet (x: Bits) :=
 ((R x).mul (R x)).plus (((R x).mul (S x)).plus ((S x).mul (S x)))

def midJet (x: Bits) := (Jet.constant 1).plus ((qJet x).times (-1))

def rowSum (b: Bool) (x: Bits): ℕ :=
 (rowJet b x 0).deg + (rowJet b x 1).deg + (rowJet b x 2).deg

def topSum (b: Bool) (x: Bits): ℕ :=
 (topJet b x 0).deg + (topJet b x 1).deg + (topJet b x 2).deg

def atRow (b: Bool) (x: Bits) (i: Role) :=
 (rowJet b x i).safe && (topJet b x i).safe

def tests (b: Bool) (x: Bits) :=
 atRow b x 0 && atRow b x 1 && atRow b x 2 &&
 decide (bitCost b x ≤ 2 ∧ rowSum b x ≤ (midJet x).deg ∧
   topSum b x + 1 = 2 * rowSum b x + 2^(bitCost b x))

def bothTests (x: Bits) :=
 (qJet x).safe && (midJet x).safe && decide ((qJet x).deg = 0 ∧ (midJet x).deg ≤ 1) &&
 tests false x && tests true x &&
 decide ((R x).a.natAbs < 100 ∧ (S x).a.natAbs < 100)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem all_tests (x: Bits): bothTests x = true := by
 apply every (fun t => bothTests t = true) _ x
 decide

end LocalCube
end

section
open Finset Twins
namespace LocalCube

structure RowFacts (b: Bool) (x: Bits): Prop where
 row: ∀ i, (rowJet b x i).safe = true
 top: ∀ i, (topJet b x i).safe = true
 bound: bitCost b x ≤ 2
 inside: rowSum b x ≤ (midJet x).deg
 identity: topSum b x + 1 = 2 * rowSum b x + 2^(bitCost b x)

structure Facts (x: Bits): Prop where
 norm: (qJet x).safe = true
 center: (midJet x).safe = true
 unit: (qJet x).deg = 0
 cap: (midJet x).deg ≤ 1
 rows: ∀ b, RowFacts b x
 smallR: (R x).a.natAbs < 100
 smallS: (S x).a.natAbs < 100

lemma row_facts {b: Bool} {x: Bits} (h: tests b x = true): RowFacts b x := by
 simp only [tests,Bool.and_eq_true,atRow,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨r,u⟩,s,v⟩,t,w⟩,h1,h2,h3⟩ := h
 refine ⟨?_,?_,h1,h2,h3⟩
 · intro i
   fin_cases i <;> assumption
 · intro i
   fin_cases i <;> assumption

lemma facts (x: Bits): Facts x := by
 have h := all_tests x
 simp only [bothTests,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨a,b⟩,c,d⟩,t⟩,u⟩,r,s⟩ := h
 exact ⟨a,b,c,d,fun m => by cases m;exact row_facts t;exact row_facts u,r,s⟩

lemma row_cap (b: Bool) (x: Bits) (i: Role): (rowJet b x i).deg ≤ 1 := by
 have h := ((facts x).rows b).inside.trans (facts x).cap
 unfold rowSum at h
 fin_cases i
 · change (rowJet b x 0).deg ≤ 1;omega
 · change (rowJet b x 1).deg ≤ 1;omega
 · change (rowJet b x 2).deg ≤ 1;omega

end LocalCube
end

section
open Finset Twins
namespace LocalCube

lemma digit (x: Bits) (i: Axis): 0 ≤ value x i ∧ value x i ≤ 1 := by
 unfold value
 cases x i <;> decide

lemma digit_eq (x y: Bits) (i: Axis) (h: value x i = value y i): x i = y i := by
 unfold value at h
 cases hx: x i <;> cases hy: y i <;> simp_all

lemma unique_const {x y: Bits} (r: (R x).a = (R y).a) (s: (S x).a = (S y).a) :
   x = y := by
 simp only [R] at r
 simp only [S] at s
 have xa := digit x (false,0)
 have xb := digit x (false,1)
 have xc := digit x (false,2)
 have xd := digit x (true,0)
 have xe := digit x (true,1)
 have xf := digit x (true,2)
 have ya := digit y (false,0)
 have yb := digit y (false,1)
 have yc := digit y (false,2)
 have yd := digit y (true,0)
 have ye := digit y (true,1)
 have yf := digit y (true,2)
 have hf: value x (true,2) = value y (true,2) := by omega
 have he: value x (true,1) = value y (true,1) := by omega
 have hd: value x (true,0) = value y (true,0) := by omega
 have hc: value x (false,2) = value y (false,2) := by omega
 have hb: value x (false,1) = value y (false,1) := by omega
 have ha: value x (false,0) = value y (false,0) := by omega
 funext ⟨b,i⟩
 apply digit_eq
 cases b <;> fin_cases i <;> assumption

lemma eq_const {p: ℕ} (big: 200000 < p) {x y: Jet} (hx: x.a.natAbs < 100)
   (hy: y.a.natAbs < 100) (e: x.ev p ≡ y.ev p [ZMOD (p:ℤ)^3]): x.a = y.a := by
 have h: x.a ≡ y.a [ZMOD (p:ℤ)] := by
   have t := e.of_dvd (dvd_pow_self _ (by decide: 3 ≠ 0))
   simpa only [Int.ModEq,Jet.ev,Int.add_mul_emod_self_left] using t
 have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp h) (by omega)
 omega

def point (p: ℕ) (x: Bits): Pt := ((R x).ev p,(S x).ev p)

lemma apart {p: ℕ} (big: 200000 < p) {x y: Bits}
   (h: Same ((p:ℤ)^3) (point p x) (point p y)): x = y :=
 unique_const (eq_const big (facts x).smallR (facts y).smallR h.fst)
   (eq_const big (facts x).smallS (facts y).smallS h.snd)

end LocalCube
end

section
open Twins

variable {p n: ℕ} {x y u m: ℤ}

lemma rel_int (pp: p.Prime) (h: ¬(p:ℤ) ∣ x): IsCoprime (p:ℤ) x :=
 (Nat.prime_iff_prime_int.mp pp).coprime_iff_not_dvd.mpr h

lemma solve_mod (h: IsCoprime m x) (b: ℤ): ∃ t: ℤ, t*x ≡ b [ZMOD m] := by
 obtain ⟨a,c,e⟩ := h
 refine ⟨b*c,Int.modEq_iff_dvd.mpr ⟨a*b,?_⟩⟩
 linear_combination -b*e

lemma solve_pow (pp: p.Prime) (h: ¬(p:ℤ) ∣ x) (n: ℕ) (b: ℤ) :
   ∃ t: ℤ, t*x ≡ b [ZMOD (p:ℤ)^n] :=
 solve_mod (rel_int pp h).pow_left b

lemma cancel_mod (h: IsCoprime m u) (e: u*x ≡ u*y [ZMOD m]): x ≡ y [ZMOD m] := by
 rw [Int.modEq_iff_dvd,← mul_sub] at e
 exact Int.modEq_iff_dvd.mpr (h.dvd_of_dvd_mul_left e)

lemma cancel_pow (pp: p.Prime) (h: ¬(p:ℤ) ∣ u) (e: u*x ≡ u*y [ZMOD (p:ℤ)^n]) :
   x ≡ y [ZMOD (p:ℤ)^n] := cancel_mod (rel_int pp h).pow_left e

lemma unit_cancel (pp: p.Prime) (h: ¬(p:ℤ) ∣ u) (e: u*x ≡ 0 [ZMOD (p:ℤ)^n]) :
   x ≡ 0 [ZMOD (p:ℤ)^n] :=
 cancel_pow pp h (by rwa [mul_zero])

lemma level_cancel (pp: p.Prime) (h: ¬(p:ℤ) ∣ u) (e: Level p n (u*x)) :
   Level p n x :=
 ⟨(rel_int pp h).pow_left.dvd_of_dvd_mul_left e.1,fun d => e.2 (dvd_mul_of_dvd_right d _)⟩

lemma kernel_dir {r z: Pt} (cp: IsCoprime m r.1) (e: dotP r z ≡ 0 [ZMOD m]) :
   ∃ t: ℤ, Same m (t • perpP r) z := by
 obtain ⟨t,ht⟩ := solve_mod cp z.2
 refine ⟨t,?_⟩
 unfold perpP
 constructor
 · simp only [Prod.smul_fst,zsmul_eq_mul (α:=ℤ),Int.cast_id]
   apply cancel_mod cp
   calc
     _ = -(r.2*(t*r.1)) := by ring
     _ ≡ -(r.2*z.2) [ZMOD m] := (ht.mul_left _).neg
     _ ≡ r.1*z.1 [ZMOD m] := by
       have j := e.symm.sub_right (r.2*z.2)
       simpa only [dotP,zero_sub,add_sub_cancel_right] using j
 · exact ht

end

/-! ## 23. Rotations for the form x²+xy+y² -/

section

def rot (u x: Pt): Pt :=
 (u.1*x.1-u.2*x.2,u.2*x.1+(u.1+u.2)*x.2)

def reflectP (u: Pt): Pt := (u.1+u.2,-u.2)
def hex (x: Pt) := x.1^2 + x.1*x.2 + x.2^2
def axisRow (u: Pt) (i: Role): Pt :=
 if i = 0 then (u.1,-u.2) else if i = 1 then (u.2,u.1+u.2) else (u.1+u.2,u.1)

def readP (i: Role) (x: Pt): ℤ := if i = 0 then x.1 else if i = 1 then x.2 else x.1+x.2

lemma rot_comm (u v: Pt): rot u v = rot v u := by ext <;> simp only [rot] <;> ring

lemma rot_assoc (u v w: Pt): rot (rot u v) w = rot u (rot v w) := by
 ext <;> simp only [rot] <;> ring

lemma rot_one (u: Pt): rot (1,0) u = u := by simp [rot]

lemma rot_smul (u v: Pt) (z: ℤ): rot u (z • v) = z • rot u v := by
 ext <;> simp only [rot,Prod.smul_fst,Prod.smul_snd,zsmul_eq_mul (α:=ℤ),
   Int.cast_id] <;> ring

lemma rot_add (u v w: Pt): rot u (v+w) = rot u v + rot u w := by
 ext <;> simp only [rot,Prod.fst_add,Prod.snd_add] <;> ring

lemma hex_mul (u v: Pt): hex (rot u v) = hex u * hex v := by
 simp only [hex,rot]
 ring

lemma hex_reflect (u: Pt): hex (reflectP u) = hex u := by
 simp only [hex,reflectP]
 ring

lemma rot_inverse (u v: Pt): rot u (rot (reflectP u) v) = hex u • v := by
 ext <;> simp only [rot,reflectP,hex,Prod.smul_fst,Prod.smul_snd,zsmul_eq_mul (α:=ℤ),
   Int.cast_id] <;> ring

lemma read_rot (u x: Pt) (i: Role): dotP (axisRow u i) x = readP i (rot u x) := by
 fin_cases i <;> norm_num [axisRow,Role,readP,dotP,rot] <;> ring

lemma read_smul (i: Role) (x: Pt) (r: ℤ): readP i (r • x) = r * readP i x := by
 simp only [readP,Prod.smul_fst,Prod.smul_snd,zsmul_eq_mul (α:=ℤ),Int.cast_id]
 split <;> first | rfl | (split <;> first | rfl | ring)

lemma rot_inj (u: Pt) (hu: hex u ≠ 0) {x y: Pt} (e: rot u x = rot u y): x = y := by
 have h := congrArg (rot (reflectP u)) e
 have f (x: Pt): rot (reflectP u) (rot u x) = hex u • x := by
   rw [← rot_assoc,rot_comm (reflectP u),rot_assoc,rot_inverse]
 rw [f,f] at h
 exact smul_right_injective _ hu h

end

section

namespace Same

variable {x y u v: Pt} {m: ℤ}

lemma rot_eq (h: Same m x y) (e: Same m u v): Same m (rot x u) (rot y v) :=
 ⟨(h.fst.mul e.fst).sub (h.snd.mul e.snd),
   (h.snd.mul e.fst).add ((h.fst.add h.snd).mul e.snd)⟩

lemma norm_eq (h: Same m x y): hex x ≡ hex y [ZMOD m] :=
 ((h.fst.pow _).add (h.fst.mul h.snd)).add (h.snd.pow _)

lemma conj_eq (h: Same m x y): Same m (reflectP x) (reflectP y) :=
 ⟨h.fst.add h.snd,h.snd.neg⟩

lemma read_eq (h: Same m x y) (i: Role): readP i x ≡ readP i y [ZMOD m] := by
 unfold readP
 split
 · exact h.fst
 · split
   · exact h.snd
   · exact h.fst.add h.snd

lemma row_eq (h: Same m x y) (i: Role): Same m (axisRow x i) (axisRow y i) := by
 unfold axisRow
 split
 · exact ⟨h.fst,h.snd.neg⟩
 · split
   · exact ⟨h.snd,h.fst.add h.snd⟩
   · exact ⟨h.fst.add h.snd,h.fst⟩

end Same

def adjust (u: Pt) (t: ℤ) (x: Pt) := t • rot (reflectP u) x

lemma adjust_ok {u: Pt} {t m: ℤ} (h: t*hex u ≡ 1 [ZMOD m]) (x: Pt) :
   Same m (rot u (adjust u t x)) x := by
 rw [adjust,rot_smul,rot_inverse,smul_smul]
 simpa only [one_smul] using (Same.refl x).smul h

lemma adjust_add (u: Pt) (t: ℤ) (x y: Pt) :
   adjust u t (x+y) = adjust u t x + adjust u t y := by
 rw [adjust,rot_add,smul_add]
 rfl

lemma adjust_zero (u: Pt) (t: ℤ): adjust u t 0 = 0 := by simp [adjust,rot]

lemma adjust_sum {I: Type} (u: Pt) (t: ℤ) (s: Finset I) (f: I → Pt) :
   adjust u t (∑ i ∈ s, f i) = ∑ i ∈ s, adjust u t (f i) := by
 classical
 induction s using Finset.induction with
 | empty => simp [adjust_zero]
 | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,adjust_add,ih]

end

section
open Finset Twins
namespace LocalCube

def move (p: ℤ) (i: Axis): Pt :=
 let a := -2-2*p-p^2
 let c := -4-2*p-p^2
 if i.1 then if i.2 = 0 then (12,-32) else if i.2 = 1 then (20,12) else (40,-25)
 else if i.2 = 0 then (0,a) else if i.2 = 1 then (a,0) else (c,-c)

def mat (b: Bool): Pt := if b then (8,-3) else (1,0)

lemma perpendicular (p: ℤ) (b: Bool) (i: Role) :
   readP i (rot (mat b) (move p (b,i))) = 0 := by
 cases b <;> fin_cases i <;> norm_num [mat,move,readP,Role,rot]

lemma terms (d: Axis → Pt) (x: Bits) :
   displace d x = ∑ i, value x i • d i := by
 apply sum_congr rfl
 intro i _
 unfold value
 cases x i <;> simp

lemma formula (p: ℕ) (x: Bits) :
   point p x = point p zeros + displace (move p) x := by
 rw [terms,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_three,Fin.sum_univ_three]
 have e (i): value zeros i = 0 := rfl
 ext <;> norm_num [point,R,S,Jet.ev,e,move,show (2:Role) ≠ 0 by decide,
   show (2:Role) ≠ 1 by decide,Prod.smul_fst,Prod.smul_snd,
   zsmul_eq_mul (α:=ℤ)] <;> ring

def gamma (b: Bool): Pt := if b then (980,833) else (343,1372)

lemma matrix_id (b: Bool): rot (mat b) (gamma false) = denom b • gamma b := by
 cases b <;> decide

lemma norm_id: hex (gamma false) = 2470629 := by decide

lemma matrix_action {m t: ℤ} (inv: t*hex (gamma false) ≡ 1 [ZMOD m])
   {b: Bool} {L: Pt} (eq: Same m L (gamma b)) (z: Pt) :
   Same m (denom b • rot L (adjust (gamma false) t z)) (rot (mat b) z) := by
 let u := adjust (gamma false) t z
 apply ((eq.rot_eq (Same.refl u)).smul (Int.ModEq.refl _)).trans
 have h: denom b • rot (gamma b) u = rot (mat b) (rot (gamma false) u) := by
   rw [← rot_assoc,matrix_id,rot_comm (denom b • gamma b) u,rot_smul,rot_comm u]
 rw [h]
 exact (Same.refl _).rot_eq (adjust_ok inv _)

end LocalCube
end

section
open Finset Twins
namespace LocalCube

lemma denom_unit {p: ℕ} (hp: 200000 < p) (b: Bool): ¬ (p:ℤ) ∣ denom b := by
 apply small_unit
 · cases b <;> decide
 · exact lt_trans (by cases b <;> decide: (denom b).natAbs < 200000) hp

lemma fst_unit {p: ℕ} (hp: 200000 < p) (b: Bool) (i: Role) :
   ¬(p:ℤ) ∣ (axisRow (gamma b) i).1 := by
 apply small_unit
 · cases b <;> fin_cases i <;> decide
 · apply lt_trans _ hp
   cases b <;> fin_cases i <;> decide

lemma wired_dir {p: ℕ} (pp: p.Prime) (hp: 200000 < p) {t: ℤ}
   (inv: t*hex (gamma false) ≡ 1 [ZMOD (p:ℤ)^3]) {b: Bool} {L: Pt}
   (eq: Same ((p:ℤ)^3) L (gamma b)) (i: Role) :
   ∃ a: ℤ, Same ((p:ℤ)^3) (a • perpP (axisRow L i))
     (adjust (gamma false) t (move p (b,i))) := by
 have e := (eq.row_eq i).fst.of_dvd (dvd_pow_self _ (by decide: 3 ≠ 0))
 apply kernel_dir (rel_int pp (fun d => fst_unit hp b i (e.dvd_iff.mp d))).pow_left
 rw [read_rot]
 apply unit_cancel pp (denom_unit hp b)
 have g := (matrix_action inv eq (move p (b,i))).read_eq i
 rwa [read_smul,perpendicular] at g

variable {K: Type}

def Aligned (C: Atlas K): Prop := ∀ k, 200000 < C.p k ∧ ∀ b L,
 Same ((C.p k:ℤ)^3) L (gamma b) →
   (∀ x, Same ((C.p k:ℤ)^3) (denom b • rot L (C.atPt k x)) (rot (mat b) (point (C.p k) x))) ∧
   (∀ i, ∃ a: ℤ, Same ((C.p k:ℤ)^3) (a • perpP (axisRow L i)) (C.dir k (b,i)))

theorem atlas {p: K → ℕ} (pp: Primes p) (big: ∀ k, 2470629 < p k) :
   ∃ C: Atlas K, C.p = p ∧ Aligned C := by
 have hi (k): ¬(p k:ℤ) ∣ hex (gamma false) := by
   rw [norm_id]
   exact small_unit (by decide) (big k)
 choose t ht using fun k => solve_pow (pp.prime k) (hi k) 3 1
 let z := fun k x => adjust (gamma false) (t k) (point (p k) x)
 let d := fun k i => adjust (gamma false) (t k) (move (p k) i)
 have hb (k): 200000 < p k := lt_trans (by decide) (big k)
 refine ⟨⟨p,pp,z,d,?_,?_⟩,rfl,fun k =>
   ⟨hb k,fun b L h => ⟨fun x => matrix_action (ht k) h _,
     fun i => wired_dir (pp.prime k) (hb k) (ht k) h i⟩⟩⟩
 · intro k x y h
   exact apart (hb k) ((adjust_ok (ht k) _).symm.trans
     (((Same.refl _).rot_eq h).trans (adjust_ok (ht k) _)))
 · intro k x
   unfold z d displace
   rw [formula (p k) x,adjust_add,displace,adjust_sum]
   have E (i): adjust (gamma false) (t k) (if x i then move (p k) i else 0) =
       if x i then adjust (gamma false) (t k) (move (p k) i) else 0 := by
     split <;> simp [adjust_zero]
   simp_rw [E]
   exact .refl _

end LocalCube
end

/-! ## 24. Exponents read from a cube -/

section
open Finset Twins
namespace LocalCube

lemma jet1 (p: ℕ) (b: Bool) (x: Bits) :
   (first b x).ev p = (rot (mat b) (point p x)).1 := by
 cases b <;> simp [first,mat,point,rot,Jet.ev_plus,Jet.ev_times]

lemma jet2 (p: ℕ) (b: Bool) (x: Bits) :
   (second b x).ev p = (rot (mat b) (point p x)).2 := by
 cases b <;> simp [second,mat,point,rot,Jet.ev_plus,Jet.ev_times]

lemma jet_row (p: ℕ) (b: Bool) (x: Bits) (i: Role) :
   (rowJet b x i).ev p = readP i (rot (mat b) (point p x)) := by
 simp only [rowJet,readP]
 split
 · exact jet1 ..
 · split
   · exact jet2 ..
   · rw [Jet.ev_plus,jet1,jet2]

lemma jet_q (p: ℕ) (x: Bits) :
   hex (point p x) ≡ (qJet x).ev p [ZMOD (p:ℤ)^3] := by
 rw [qJet,Jet.ev_plus,Jet.ev_plus,hex,point]
 simp only [sq,add_assoc]
 exact ((Jet.ev_mul ..).add ((Jet.ev_mul ..).add (Jet.ev_mul ..))).symm

lemma jet_center {p: ℕ} (hp: 200000 < p) (x: Bits) :
   Level p (midJet x).deg (1-hex (point p x)) := by
 apply (Jet.level hp (facts x).center).transfer _ (Jet.low _)
 rw [midJet,Jet.ev_plus,Jet.ev_constant,Jet.ev_times,neg_one_mul,← sub_eq_add_neg]
 exact (Int.ModEq.refl _).sub (jet_q p x)

lemma jet_levels {p: ℕ} (pp: p.Prime) (hp: 200000 < p) {b: Bool} {x: Bits}
   {i: Role} {r: ℤ} (eq: denom b * r ≡ (rowJet b x i).ev p [ZMOD (p:ℤ)^3]) :
   Level p (rowJet b x i).deg r ∧ Level p (topJet b x i).deg (1-r^2) := by
 have g := (facts x).rows b
 have unit := denom_unit hp b
 refine ⟨level_cancel pp unit ((Jet.level hp (g.row i)).transfer eq (Jet.low _)),?_⟩
 have unit2: ¬(p:ℤ) ∣ denom b ^ 2 := fun h =>
   unit ((Nat.prime_iff_prime_int.mp pp).dvd_of_dvd_pow h)
 apply level_cancel pp unit2
 apply (Jet.level hp (g.top i)).transfer _ (Jet.low _)
 rw [topJet,Jet.ev_plus,Jet.ev_constant,Jet.ev_times,neg_one_mul,← sub_eq_add_neg,
   mul_sub,mul_one,← mul_pow,sq (denom b*r)]
 exact (Int.ModEq.refl _).sub ((eq.mul eq).trans (Jet.ev_mul ..).symm)

end LocalCube
end

section
open Twins

lemma abs_factor {p n: ℕ} {x: ℤ} (pp: p.Prime) (h: Level p n x) :
   x.natAbs.factorization p = n := by
 apply (Level.exact_nat pp (Int.natAbs_pos.mpr h.nonzero)).mp
 simpa only [Level,Int.dvd_natAbs] using h

namespace LocalCube

lemma mat_norm (b: Bool) (x: Pt) :
   hex (rot (mat b) x) = denom b ^ 2 * hex x := by
 rw [hex_mul,show hex (mat b) = denom b ^ 2 by cases b <;> decide]

lemma adjust_norm {p: ℕ} (pp: p.Prime) (hp: 200000 < p) {b: Bool} {u x: Pt}
   (eq: Same ((p:ℤ)^3) (denom b • u) (rot (mat b) x)) :
   hex u ≡ hex x [ZMOD (p:ℤ)^3] := by
 have h := eq.norm_eq
 have e: hex (denom b • u) = denom b ^ 2 * hex u := by
   simp only [hex,Prod.smul_fst,Prod.smul_snd,zsmul_eq_mul (α:=ℤ),Int.cast_id]
   ring
 rw [mat_norm,e] at h
 exact cancel_mod (rel_int pp (denom_unit hp b)).pow_left.pow_right h

variable {K J: Type} {A: ℕ} {C: Atlas K} {L: J → Pt} {e: J ↪ (K → Bool) × Bool}
   {D: Board (Planes K A) J} {s: Shape D.net}

def Orient (C: Atlas K) (L: J → Pt) (e: J ↪ (K → Bool) × Bool) :=
 ∀ j k, Same ((C.p k:ℤ)^3) (L j) (gamma ((e j).1 k))

def Sample (C: Atlas K) (L: J → Pt) {D: Board (Planes K A) J} (s: Shape D.net) :=
 ∀ k a j i, s.row (D.atRow a j i) ≡
   dotP (axisRow (L j) i) (C.atPt k (a.1 k)) [ZMOD (C.p k:ℤ)^3]

lemma sample_row (ca: Aligned C) (o: Orient C L e) (spec: Sample C L (D:=D) s)
   (k: K) (a: Planes K A) (j: J) (i: Role) :
   Level (C.p k) (rowJet ((e j).1 k) (a.1 k) i).deg (s.row (D.atRow a j i)) ∧
   Level (C.p k) (topJet ((e j).1 k) (a.1 k) i).deg (1-s.row (D.atRow a j i)^2) := by
 have h := (((ca k).2 _ _ (o j k)).1 (a.1 k)).read_eq i
 rw [read_smul,← read_rot,← jet_row] at h
 exact jet_levels (C.pp.prime k) (ca k).1 (((spec k a j i).mul_left _).trans h)

lemma sample_norm (ca: Aligned C) (o: Orient C L e) (spec: Sample C L (D:=D) s)
   (k: K) (a: Planes K A) (j: J) :
   (s.norm a:ℤ) ≡ hex (point (C.p k) (a.1 k)) [ZMOD (C.p k:ℤ)^3] := by
 have r := spec k a j 0
 have t := spec k a j 1
 rw [read_rot] at r t
 rw [s.eq a j]
 have h := adjust_norm (C.pp.prime k) (ca k).1 (((ca k).2 _ _ (o j k)).1 (a.1 k))
 exact (((r.pow 2).add (r.mul t)).add (t.pow 2)).trans h

end LocalCube
end

section
open Finset Twins
namespace LocalCube

variable {K J: Type} {A ℓ: ℕ} {C: Atlas K} {L: J → Pt} {e: J ↪ (K → Bool) × Bool}
   {D: Board (Planes K A) J} {s: Shape D.net}

def signals (C: Atlas K) (e: J ↪ (K → Bool) × Bool) (D: Board (Planes K A) J)
   (s: Shape D.net): SignData (Planes K A) J D.Node K where
 z k v := (s.val v).factorization (C.p k)
 e k a := (midJet (a.1 k)).deg
 d k v := (1-s.row v^2).natAbs.factorization (C.p k)
 bitCount k a j := bitCost ((e j).1 k) (a.1 k)

variable (ca: Aligned C) (o: Orient C L e) (spec: Sample C L (D:=D) s)
include ca o spec

lemma sample_eq (k: K) (a: Planes K A) (j: J) (i: Role) :
   (signals C e D s).z k (D.atRow a j i) = (rowJet ((e j).1 k) (a.1 k) i).deg ∧
   (signals C e D s).d k (D.atRow a j i) = (topJet ((e j).1 k) (a.1 k) i).deg := by
 obtain ⟨h,g⟩ := sample_row ca o spec k a j i
 exact ⟨abs_factor (C.pp.prime k) h,abs_factor (C.pp.prime k) g⟩

lemma sample_sum (k: K) (a: Planes K A) (j: J) :
   D.net.total ((signals C e D s).z k) a j = rowSum ((e j).1 k) (a.1 k) ∧
   D.net.total ((signals C e D s).d k) a j = topSum ((e j).1 k) (a.1 k) := by
 simp only [Net.total,Board.net,rowSum,topSum,fun i => (sample_eq ca o spec k a j i).1,
   fun i => (sample_eq ca o spec k a j i).2,and_self]

lemma at_one [Nonempty J] (k: K) :
   AtOne s (C.p k) ((signals C e D s).z k) ((signals C e D s).e k)
     ((signals C e D s).d k) := by
 refine ⟨fun _ => rfl,fun a => ⟨(facts _).cap.trans_lt (by decide),?_⟩,?_⟩
 · obtain ⟨j⟩: Nonempty J := inferInstance
   apply (jet_center (ca k).1 (a.1 k)).transfer ((Int.ModEq.refl _).sub
     (sample_norm ca o spec k a j))
   exact Jet.low _
 · intro v
   obtain ⟨a,h⟩ := D.covers v
   generalize D.tag v = j at h
   generalize D.role v = i at h
   rw [← h,(sample_eq ca o spec k a j i).2]
   exact ⟨(Jet.low _).trans (by decide),(sample_row ca o spec k a j i).2⟩

theorem chart_signs [Nonempty J] (good: ∀ k, Friendly (C.p k) ℓ) :
   SignTests s ℓ C.p (signals C e D s) := by
 refine ⟨good,at_one ca o spec,?_,fun _ _ => (facts _).cap,
   fun _ _ _ => ((facts _).rows _).bound,?_,?_,?_⟩
 · intro k v
   obtain ⟨a,h⟩ := D.covers v
   exact (congrArg ((signals C e D s).z k) h).symm.le.trans
     ((sample_eq ca o spec k a _ _).1.le.trans (row_cap ..))
 · intro k a j
   exact (sample_sum ca o spec k a j).1.le.trans ((facts _).rows _).inside
 · intro k a j
   rw [(sample_sum ca o spec k a j).1,(sample_sum ca o spec k a j).2]
   have eq := ((facts (a.1 k)).rows ((e j).1 k)).identity
   have pos := Nat.two_pow_pos (bitCost ((e j).1 k) (a.1 k))
   omega
 · intro k a j
   rw [(sample_sum ca o spec k a j).1,(sample_sum ca o spec k a j).2]
   simp only [signals]
   have eq := ((facts (a.1 k)).rows ((e j).1 k)).identity
   have pos := Nat.two_pow_pos (bitCost ((e j).1 k) (a.1 k))
   omega

end LocalCube
end

section
open Finset Twins
namespace LocalCube

variable {K J: Type} {A ℓ: ℕ} {C: Atlas K} {L: J → Pt} {e: J ↪ (K → Bool) × Bool}
   {D: Board (Planes K A) J} {s: Shape D.net}

lemma compatible (ca: Aligned C) (o: Orient C L e) :
   C.Compatible e (fun j => axisRow (L j)) := fun j i k =>
 ((ca k).2 _ _ (o j k)).2 i

variable [Fintype K] [DecidableEq K] [Fintype J] [NeZero A] {d r B b R: ℕ}

noncomputable def boardModel (C: Atlas K) (L: J → Pt) (A: ℕ) :=
 C.board A (fun j => axisRow (L j))

theorem play_chart (ca: Aligned C) (o: Orient C L e) (size: Fintype.card K = d)
   (bd: ∀ j i, FitsBox R (axisRow (L j) i))
   (hr: Rates d r B b) (room: b*(4*(6*R+2)) ≤ A)
   {kind: J → Bool} (space: Space ((boardModel C L A).mark kind) d r B)
   (shape: Shape (boardModel C L A).net) :
   Play ((boardModel C L A).mark kind) d r (signals C e _ shape).outer := by
 apply prediction space (C.board_mix correct_sign (compatible ca o) size bd hr room)
 intro a j
 exact (sum_le_sum (s:=univ) (fun k _ => ((facts (a.1 k)).rows ((e j).1 k)).bound)).trans
   (by simp [size,mul_comm])

omit [DecidableEq K] [Fintype J] in
lemma simple_board (C: Atlas K) (L: J → Pt) (A: ℕ) (unit: ∀ j, hex (L j) ≠ 0) :
   Simple (boardModel C L A).net := by
 apply Board.simple _ (C.inject A)
 intro j x y h t
 change dotP (axisRow (L j) 0) x = dotP (axisRow (L j) 0) y at h
 change dotP (axisRow (L j) 1) x = dotP (axisRow (L j) 1) y at t
 rw [read_rot,read_rot] at h t
 exact rot_inj _ (unit j) (Prod.ext h t)

end LocalCube
end

section
open Finset

lemma dotP_bound {R S: ℕ} {x y: Pt} (u: FitsBox R x) (v: FitsBox S y) :
   |dotP x y| ≤ ((2*R*S:ℕ):ℤ) := by
 unfold dotP
 apply (abs_add_le ..).trans
 rw [abs_mul,abs_mul]
 exact (add_le_add (mul_le_mul u.1 v.1 (abs_nonneg _) (Int.natCast_nonneg _))
   (mul_le_mul u.2 v.2 (abs_nonneg _) (Int.natCast_nonneg _))).trans (by push_cast; linarith)

lemma Board.count {P J: Type} [Fintype P] [Fintype J] (D: Board P J) {R S: ℕ}
   (rows: ∀ j i, FitsBox R (D.row j i)) (pts: ∀ a, FitsBox S (D.z a)) :
   Fintype.card D.Node ≤ Fintype.card J * (3*(4*R*S+1)) := by
 let T := 2*R*S
 let seg := Icc (-(T:ℤ)) (T:ℤ)
 have inc (v: D.Node): D.third v ∈ seg := by
   obtain ⟨a,h⟩ := v.property
   exact mem_Icc.mpr (abs_le.mp (show |v.val.2.2| ≤ (T:ℤ) by
     rw [← h]; exact dotP_bound (rows _ _) (pts _)))
 let f := fun v: D.Node => (D.tag v,D.role v,(⟨D.third v,inc v⟩: ↥seg))
 have inj: Function.Injective f := by
   intro u v h
   obtain ⟨a,j⟩ := Prod.mk.inj h
   obtain ⟨b,c⟩ := Prod.mk.inj j
   exact D.ext a b (congrArg Subtype.val c)
 apply (Fintype.card_le_of_injective f inj).trans
 have e: seg.card = 4*R*S+1 := by
   rw [show seg = Icc (-(T:ℤ)) (T:ℤ) from rfl,Int.card_Icc,
     show (T:ℤ)+1-(-T:ℤ) = ((4*R*S+1:ℕ):ℤ) by unfold T;push_cast;ring]
   exact Int.toNat_natCast _
 simp only [Fintype.card_prod,Role,Fintype.card_fin,Fintype.card_coe,e,le_refl]

variable {K: Type} [Fintype K] {A: ℕ}

lemma Atlas.draw_bound (C: Atlas K) (a: Planes K A) :
   FitsBox (C.W+C.W*A) (C.draw a) := by
 have h (i: Fin A): |(i.val:ℤ)| ≤ (A:ℤ) := by
   rw [abs_of_nonneg (Int.natCast_nonneg _)]
   exact_mod_cast i.isLt.le
 have l: FitsBox A (liftPt a.2) := ⟨h _,h _⟩
 exact (C.tiled a.1).fits.add (l.smul (abs_of_nonneg (Int.natCast_nonneg C.W)).le)

lemma planes_card [DecidableEq K] (A: ℕ) :
   Fintype.card (Planes K A) = 64^Fintype.card K * (A*A) := by
 simp only [Planes,Cube,Bits,Lift,Fintype.card_prod,Fintype.card_fun,
   Fintype.card_bool,Fintype.card_fin]
 rfl

end

/-! ## 25. Sizes sufficient for the predictions -/

section
open Finset

def batchSize (d r: ℕ) := 8*(reserve d r * (4*limit r+1))

structure Roomy (d r B b A R W: ℕ): Prop where
 rate: Rates d r B b
 high: b*(4*(6*R+2)) ≤ A
 wide: 48*(R*W+1) ≤ A
 cap: 6*(64^d*(A*A)) ≤ 2^r
 lab: 2*limit r ≤ 2^r
 count: batchSize d r ≤ B
 mult: B * widthCost r ≤ 2^d

variable {d r B b A R W: ℕ}

lemma node_estimate (wide: 48*(R*W+1) ≤ A) (d: ℕ) :
   2^d*2 * (3*(4*R*(W+W*A)+1)) ≤ 64^d*(A*A) := by
 have pa: 1 ≤ A := by omega
 have e: 2 * (3*(4*R*(W+W*A)+1)) ≤ A*A := by
   apply le_trans _ (Nat.mul_le_mul_right A wide)
   have m := Nat.mul_le_mul_left (R*W) pa
   linarith
 rw [mul_assoc]
 exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) d) e

lemma Roomy.node {K J: Type} [Fintype K] [DecidableEq K] [Fintype J] (C: Atlas K)
   (hd: Fintype.card K = d) (hr: Roomy d r B b A R C.W) (s: J → Role → Pt)
   (hs: ∀ j i, FitsBox R (s j i)) (e: J ↪ (K → Bool) × Bool) :
   Fintype.card (C.board A s).Node ≤ Fintype.card (Planes K A) := by
 have h := Fintype.card_le_of_injective e e.injective
 rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,hd] at h
 rw [planes_card,hd]
 apply ((C.board A s).count hs C.draw_bound).trans
 exact (Nat.mul_le_mul_right _ h).trans (node_estimate hr.wide d)

lemma Roomy.go {P J V: Type} {N: Net P J V} (F: Marking N)
   [Fintype P] [Nonempty P] [Fintype J] [Fintype V]
   (hr: Roomy d r B b A R W)
   (planes: Fintype.card P = 64^d*(A*A))
   (nodes: Fintype.card V ≤ Fintype.card P)
   (exactTag: ∃ t: V → J, ∀ a j, t (N.fst a j) = j)
   (balances: ∀ u, Fintype.card J ≤ 2*#{j | F.kind j = u})
   (indices: 2^d ≤ Fintype.card J) :
   Enough P V r ∧ Space F d r B := by
 have cap := hr.cap
 rw [← planes] at cap
 have pos := Fintype.card_pos (α:=P)
 have room: 4*(B*((limit r+3)*(3*r+1))) ≤ Fintype.card J := by
   rw [← mul_assoc,mul_comm 4 B,mul_assoc]
   exact hr.mult.trans indices
 have le: 2^d ≤ Fintype.card P := by
   have p: 0 < A := by have := hr.wide;omega
   rw [planes]
   exact (Nat.pow_le_pow_left (by decide) d).trans
     (Nat.le_mul_of_pos_right _ (Nat.mul_pos p p))
 refine ⟨?_,exactTag,balances,by omega,hr.lab,?_,room,?_⟩
 · simp only [Enough,Site,Fintype.card_option,Fintype.card_sum]
   omega
 · have g: 0 < widthCost r := by unfold widthCost;positivity
   exact ((Nat.le_mul_of_pos_right B g).trans hr.mult).trans (by omega)
 · rw [mul_comm (Fintype.card P)]
   apply le_trans _ (Nat.mul_le_mul_right _ hr.count)
   have h: 2*limit r * (Fintype.card P + Fintype.card V) + 1 ≤
       (4*limit r+1)*Fintype.card P := by
     linarith only [pos,Nat.mul_le_mul_left (limit r) nodes]
   unfold batchSize
   rw [mul_assoc 8 _ (Fintype.card P),mul_assoc _ (4*limit r+1)]
   gcongr

end

section
open Finset

lemma both_kinds (I: Type) [Fintype I] (u: Bool) :
   Fintype.card (I × Bool) ≤ 2*#{j: I × Bool | j.2 = u} := by
 classical
 let g := fun x: I => (x,u)
 have eq: ({j: I × Bool | j.2 = u}: Finset (I × Bool)) = (univ: Finset I).image g := by
   ext ⟨i,t⟩
   simp [g,eq_comm]
 have h: Function.Injective g := fun _ _ h => congrArg Prod.fst h
 rw [eq,card_image_of_injective _ h,card_univ,Fintype.card_prod,Fintype.card_bool,mul_comm]

def labels {I K: Type} (w: I ↪ (K → Bool)): I × Bool ↪ (K → Bool) × Bool where
 toFun j := (w j.1,j.2)
 inj' := fun _ _ h => Prod.ext (w.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

namespace LocalCube
variable {K I: Type} [Fintype K] [DecidableEq K] [Fintype I]
   {A b d r R B: ℕ} [NeZero A] {C: Atlas K} {L: I × Bool → Pt} {w: I ↪ (K → Bool)}

theorem sufficient
   (ca: Aligned C) (o: Orient C L (labels w)) (size: Fintype.card K = d)
   (bd: ∀ j i, FitsBox R (axisRow (L j) i)) (hr: Roomy d r B b A R C.W)
   (many: 2^d ≤ Fintype.card I * 2) :
   Enough (Planes K A) (boardModel C L A).Node r ∧
   ∀ shape: Shape (boardModel C L A).net,
     Play ((boardModel C L A).mark Prod.snd) d r
       (signals C (labels w) _ shape).outer := by
 have pt: Fintype.card (Planes K A) = 64^d*(A*A) := by rw [planes_card,size]
 have v := Roomy.node C size hr (fun j => axisRow (L j)) bd (labels w)
 have j: 2^d ≤ Fintype.card (I × Bool) := by
   rwa [Fintype.card_prod,Fintype.card_bool]
 obtain ⟨ok,space⟩ := hr.go ((boardModel C L A).mark Prod.snd) pt v
   ⟨(boardModel C L A).tag,fun _ _ => rfl⟩ (both_kinds I) j
 exact ⟨ok,play_chart ca o size bd hr.rate hr.high space⟩

end LocalCube
end

section
open Twins

structure Costs (d r: ℕ): Prop where
 toll: amp r ≤ r^2
 fee: widthCost r ≤ r^3
 batch: batchSize d r ≤ r^3
 lab: 2*limit r ≤ r^2

lemma costs {d r: ℕ} (h: 1000000000 ≤ r) (dr: d ≤ r): Costs d r := by
 have hh: limit r ≤ 1000*r := by unfold limit colours budget;linarith only [h]
 have h2: 1000000000*r ≤ r*r := Nat.mul_le_mul_right r h
 have h3: 1000000000*(r*r) ≤ r*(r*r) := Nat.mul_le_mul_right _ h
 refine ⟨?_,?_,?_,?_⟩
 · simp only [amp,Channel,Fintype.card_prod,Fintype.card_fin,sq];omega
 · calc
     widthCost r ≤ 4*((2000*r)*(4*r)) :=
       Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (by omega))
     _ ≤ r^3 := by linarith
 · calc
     batchSize d r ≤ 8*((4000*r)*(5000*r)) := by
       unfold batchSize reserve
       exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul (by omega) (by omega))
     _ ≤ r^3 := by linarith
 · rw [sq];omega

def slotsFor (d r: ℕ) := 2^d / widthCost r

variable {d r: ℕ}

lemma slotsFor_upper (d r: ℕ): slotsFor d r * widthCost r ≤ 2^d :=
 Nat.div_mul_le_self _ _

lemma slotsFor_lower (c: Costs d r) (pr: 1 ≤ r) (lots: r^16 ≤ 2^d) :
   r^3 ≤ slotsFor d r := by
 apply (Nat.le_div_iff_mul_le (by unfold widthCost;positivity: 0 < widthCost r)).mpr
 apply (Nat.mul_le_mul_left _ c.fee).trans
 rw [← pow_add]
 exact (Nat.pow_le_pow_right pr (by decide: 3+3 ≤ 16)).trans lots

lemma rates (c: Costs d r) (h: 1000000000 ≤ r) (lots: r^16 ≤ 2^d)
   (dec: ((r^16:ℕ):ℝ)^64*(63/64)^d ≤ 1) :
   Rates d r (slotsFor d r) (r^16) := by
 have pr: 1 ≤ r := by omega
 have pw: 0 < widthCost r := by unfold widthCost;positivity
 refine ⟨by positivity,?_,?_,dec⟩
 · have pb: 1 ≤ slotsFor d r := (Nat.one_le_pow 3 r pr).trans (slotsFor_lower c pr lots)
   have lt: 2^d < widthCost r*(slotsFor d r+1) := Nat.lt_mul_div_succ _ pw
   apply lt.le.trans
   rw [mul_comm 2,mul_assoc]
   exact Nat.mul_le_mul_left _ (by omega)
 · calc
     _ ≤ r * (r^2)^2 * (r^3)^2 :=
       Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left c.toll _))
         (Nat.pow_le_pow_left c.fee _)
     _ = r^11 := by ring
     _ ≤ _ := Nat.pow_le_pow_right pr (by decide)

end

/-! ## 26. Choosing the dimensions -/

section

def logSize (d: ℕ) := d^17
def lengthOfSide (d: ℕ) := 2^(d^16)
def heightLimit (d: ℕ) := 2^(d^15)

structure Long (d: ℕ): Prop where
 min: 1000000000 ≤ d
 lots: logSize d ^ 16 ≤ 2^d
 dec: ((logSize d ^ 16:ℕ):ℝ)^64*(63/64)^d ≤ 1

open Filter in
lemma long_words: ∃ d, Long d := by
 have a := (tendsto_pow_const_div_const_pow_of_one_lt (17*16) (by norm_num: (1:ℝ)<2)
   ).eventually_lt_const (by norm_num: (0:ℝ)<1)
 have c := (tendsto_pow_const_mul_const_pow_of_lt_one (17*16*64)
   (by norm_num: (0:ℝ) ≤ 63/64) (by norm_num: (63:ℝ)/64<1)
   ).eventually_lt_const (by norm_num: (0:ℝ)<1)
 obtain ⟨d,h,t,w⟩ := ((eventually_ge_atTop 1000000000).and (a.and c)).exists
 refine ⟨d,h,?_,?_⟩
 · have ht: (d:ℝ)^(17*16) / 2^d < 1 := t
   rw [div_lt_iff₀ (by positivity),one_mul,pow_mul] at ht
   unfold logSize
   exact_mod_cast ht.le
 · change (d:ℝ)^(17*16*64)*(63/64)^d < 1 at w
   rw [pow_mul,pow_mul] at w
   unfold logSize
   push_cast
   exact w.le

namespace Long
variable {d: ℕ} (h: Long d)
include h

lemma step (n: ℕ): 10*d^n + 10 ≤ d^(n+1) := by
 have lo: 20 ≤ d := by have := h.min;omega
 have pp: 1 ≤ d^n := Nat.one_le_pow _ _ (by omega)
 rw [pow_succ,mul_comm (d^n) d]
 have ht := Nat.mul_le_mul_right (d^n) lo
 omega

lemma space: 6*(64^d*(lengthOfSide d*lengthOfSide d)) ≤ 2^logSize d := by
 apply le_trans (Nat.mul_le_mul_right _ (show 6 ≤ 2^3 by decide))
 rw [show 64 = 2^6 by decide,← pow_mul,lengthOfSide,← pow_add,← pow_add,← pow_add]
 apply Nat.pow_le_pow_right (by decide)
 have g: 10*d^16+10 ≤ d^17 := h.step 16
 have f: d ≤ d^16 := Nat.le_self_pow (by decide) _
 unfold logSize
 omega

lemma tube: 128*(heightLimit d*heightLimit d) ≤ lengthOfSide d := by
 rw [heightLimit,show 128 = 2^7 by decide,← pow_add,← pow_add]
 apply Nat.pow_le_pow_right (by decide)
 have: 10*d^15+10 ≤ d^16 := h.step 15
 omega

end Long
end

section
namespace Long

variable {d: ℕ} (h: Long d)
include h

lemma room {R W: ℕ} (hr: R ≤ heightLimit d) (hw: W ≤ heightLimit d) :
   Roomy d (logSize d) (slotsFor d (logSize d)) (logSize d ^ 16) (lengthOfSide d) R W := by
 have le: d ≤ logSize d := Nat.le_self_pow (by decide: 17 ≠ 0) d
 have c := costs (h.min.trans le) le
 have big: 1 ≤ heightLimit d := Nat.one_le_pow _ _ (by decide)
 have p: 1 ≤ logSize d := by have := h.min;omega
 refine ⟨rates c (h.min.trans le) h.lots h.dec,?_,?_,h.space,?_,
   c.batch.trans (slotsFor_lower c p h.lots),slotsFor_upper _ _⟩
 · have b: logSize d ^ 16 ≤ heightLimit d := h.lots.trans
     (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide: 15 ≠ 0) d))
   apply le_trans _ h.tube
   rw [← mul_assoc 128,mul_comm (128 * heightLimit d),mul_comm 128]
   exact Nat.mul_le_mul b (by omega)
 · have g: 1 ≤ heightLimit d * heightLimit d := Nat.mul_pos big big
   have m := Nat.mul_le_mul hr hw
   apply le_trans _ h.tube
   omega
 · exact c.lab.trans ((Nat.pow_le_pow_right p (by decide: 2 ≤ 16)).trans
     (h.lots.trans (Nat.pow_le_pow_right (by decide) le)))

end Long
end

/-! ## 27. Choosing the primes and the rotations -/

section
open Twins

def SevenOK (q: ℕ) := ∃ x: ℤ, (q:ℤ) ∣ 7*x^2-1

lemma large_square (D k: ℕ) (hk: 0 < k) :
   ∃ q, q.Prime ∧ D < q ∧ q ≤ 7 * D.factorial^2 * k^2 ∧
     7 * D.factorial^2 * k^2 ≡ 1 [MOD q] := by
 let x := D.factorial*k
 have p: 0 < x := Nat.mul_pos (Nat.factorial_pos D) hk
 have eq: 7*D.factorial^2*k^2 = 7*x^2 := by rw [show x = D.factorial*k from rfl,mul_pow,mul_assoc]
 rw [eq]
 have h: 7 ≤ 7*x^2 := Nat.le_mul_of_pos_right _ (by positivity)
 obtain ⟨q,pp,d⟩ := Nat.exists_prime_and_dvd (show 7*x^2-1 ≠ 1 by omega)
 have rel: 7*x^2 ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' (by omega: 1 ≤ 7*x^2)).mpr d).symm
 refine ⟨q,pp,?_,(Nat.le_of_dvd (by omega) d).trans (Nat.sub_le ..),rel⟩
 by_contra! l
 have u: q ∣ x := dvd_mul_of_dvd_left (Nat.dvd_factorial pp.pos l) _
 exact pp.not_dvd_one ((rel.dvd_iff (dvd_refl q)).mp (dvd_mul_of_dvd_right (dvd_pow u (by decide: 2 ≠ 0)) _))

lemma seven_ok {q D k: ℕ} (h: 7*D.factorial^2*k^2 ≡ 1 [MOD q]): SevenOK q := by
 have e := Nat.modEq_iff_dvd.mp h.symm
 refine ⟨(D.factorial:ℤ)*k,?_⟩
 push_cast at e
 rwa [mul_pow,← mul_assoc]

lemma seven_large (D: ℕ): ∃ q, q.Prime ∧ D < q ∧ SevenOK q := by
 obtain ⟨q,p,h,_,e⟩ := large_square D 1 (by decide)
 exact ⟨q,p,h,seven_ok e⟩

lemma distinct_at {s q a b: ℕ} (ha: a^2 < q) (hb: b^2 < q)
   (x: s*a^2 ≡ 1 [MOD q]) (y: s*b^2 ≡ 1 [MOD q]): a = b := by
 have e: a^2 ≡ b^2 [MOD q] := by
   have l := y.symm.mul_right (a^2)
   have r := x.mul_right (b^2)
   rw [one_mul,mul_right_comm] at l
   rw [one_mul] at r
   exact l.trans r
 exact (Nat.pow_left_inj (by decide: 2 ≠ 0)).mp (e.eq_of_lt_of_lt ha hb)

end

section
open Twins Finset

structure Columns (d: ℕ) (C: Atlas (Fin d)): Prop where
 aligned: LocalCube.Aligned C
 square: ∀ k, SevenOK (C.p k)
 high: ∀ k, d^4 < C.p k
 cap: ∀ k, C.p k ≤ 2^(d^9)

namespace Long
variable {d: ℕ} (h: Long d)
include h

lemma pos: 0 < d := lt_of_lt_of_le (by decide) h.min

lemma power {n: ℕ} (hn: n ≠ 0): 1000000000 ≤ d^n :=
 h.min.trans (Nat.le_self_pow hn _)

lemma prime_cap: 7 * (d^4).factorial^2 * d^2 ≤ 2^(d^9) := by
 have f: (d^4).factorial ≤ 2^(d^8) := by
   have q := (Nat.factorial_le_pow (d^4)).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
   rwa [← pow_mul,← pow_add] at q
 apply (Nat.mul_le_mul (Nat.mul_le_mul (show 7 ≤ 2^3 by decide)
   (Nat.pow_le_pow_left f 2)) (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=d)).le 2)).trans
 rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
 apply Nat.pow_le_pow_right (by decide)
 have e: 10*d^8+10 ≤ d^9 := h.step 8
 have le: d ≤ d^8 := Nat.le_self_pow (by decide) d
 omega

lemma columns: ∃ C: Atlas (Fin d), Columns d C := by
 choose p pp high cap eq using fun i: Fin d =>
   large_square (d^4) (i.val+1) (Nat.succ_pos _)
 have small (i: Fin d): (i.val+1)^2 ≤ d^4 :=
   (Nat.pow_le_pow_left i.isLt 2).trans (Nat.pow_le_pow_right h.pos (by decide))
 have pr: Primes p := by
   refine ⟨pp,?_⟩
   intro i j ij
   have e := eq i
   rw [ij] at e
   have g := distinct_at ((small i).trans_lt (high j)) ((small j).trans_lt (high j)) e (eq j)
   exact Fin.ext (Nat.succ.inj g)
 have huge (k): 2470629 < p k :=
   lt_of_le_of_lt (le_trans (by decide) (h.power (by decide))) (high k)
 obtain ⟨C,pc,al⟩ := LocalCube.atlas pr huge
 refine ⟨C,al,?_,?_,?_⟩
 · rw [pc]; exact fun i => seven_ok (eq i)
 · rw [pc]; exact high
 · rw [pc]
   exact fun i => (cap i).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left i.isLt 2)).trans
     h.prime_cap)

end Long

lemma Columns.width {d: ℕ} {C: Atlas (Fin d)} (ok: Columns d C) :
   C.W ≤ 2^(3*d^10) := by
 have e := prod_le_prod (s:=univ) (fun _ _ => Nat.zero_le _) (fun i _ => Nat.pow_le_pow_left (ok.cap i) 3)
 rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,← pow_mul] at e
 apply e.trans
 apply Nat.pow_le_pow_right (by decide)
 exact le_of_eq (by ring)

end

section
open Finset Twins

structure Candidate (N D X: ℕ) (f: ℕ → ℕ): Prop where
 pos: ∀ i < N, 0 < f i
 cap: ∀ i < N, f i ≤ 2^X
 low: ∀ i < N, ∀ q: ℕ, q.Prime → q ∣ f i → D < q
 classes: ∀ q: ℕ, q.Prime → (LatticeCounts.classes N q f).card ≤ 2

lemma factor_bound {a X: ℕ} (pa: 0 < a) (ha: a ≤ 2^X): a.primeFactors.card ≤ X := by
 apply (Nat.pow_le_pow_iff_right (by decide: 1 < 2)).mp
 apply le_trans _ ((Nat.le_of_dvd pa (Nat.prod_primeFactors_dvd _)).trans ha)
 rw [← prod_const]
 exact prod_le_prod' fun _ h => (Nat.prime_of_mem_primeFactors h).two_le

variable {N D X: ℕ} {f g: ℕ → ℕ}

def hitsAt (N: ℕ) (f: ℕ → ℕ) (q: ℕ) := {i ∈ range N | q ∣ f i}

lemma Candidate.hit (hf: Candidate N D X f) {q: ℕ} (pp: q.Prime) (le: q ≤ N) :
   (hitsAt N f q).card ≤ 4*(N/q) := by
 have p: 1 ≤ N/q := (Nat.le_div_iff_mul_le pp.pos).mpr (by simpa using le)
 exact (classes.hit (hf.classes _ pp)).trans (by omega)

def handful (N D: ℕ) := (Ico (D+1) (N+1)).filter Nat.Prime

def sharedSmall (N D: ℕ) (f g: ℕ → ℕ) :=
 (handful N D).biUnion (fun q => (hitsAt N f q) ×ˢ (hitsAt N g q))

lemma small_collision (hd: 0 < D) (hf: Candidate N D X f) (hg: Candidate N D X g) :
   (sharedSmall N D f g).card ≤ 16*((N*N)/D) := by
 apply card_biUnion_le.trans
 apply le_trans (b:=∑ q ∈ handful N D, 16*((N*N)/(q*q)))
 · apply sum_le_sum
   intro q hq
   obtain ⟨hq,pr⟩ := mem_filter.mp hq
   have qn: q ≤ N := Nat.le_of_lt_succ (mem_Ico.mp hq).2
   rw [card_product]
   apply (Nat.mul_le_mul (hf.hit pr qn) (hg.hit pr qn)).trans
   rw [mul_mul_mul_comm,show 4*4=16 by decide]
   apply Nat.mul_le_mul_left
   apply (Nat.le_div_iff_mul_le (Nat.mul_pos pr.pos pr.pos)).mpr
   rw [mul_mul_mul_comm]
   exact Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
 · rw [← mul_sum]
   exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (filter_subset _ _)).trans
     (sum_square_tail _ _ _ hd))

end

section
open Finset

variable {N D X: ℕ} {f g: ℕ → ℕ}

def hitLarge (N z: ℕ) (g: ℕ → ℕ) :=
 (z.primeFactors.filter (N < ·)).biUnion (hitsAt N g)

def sharedLarge (N: ℕ) (f g: ℕ → ℕ) :=
 (range N).biUnion (fun i => ({i}: Finset ℕ) ×ˢ hitLarge N (f i) g)

lemma large_collision (hf: Candidate N D X f) (hg: Candidate N D X g) :
   (sharedLarge N f g).card ≤ N*(X*2) := by
 apply card_biUnion_le.trans
 rw [show N*(X*2) = ∑ _i ∈ range N, X*2 by simp]
 apply sum_le_sum
 intro i hi
 rw [card_product,card_singleton,one_mul]
 apply card_biUnion_le.trans
 apply le_trans (b:=∑ _q ∈ (f i).primeFactors.filter (N < ·), 2)
 · apply sum_le_sum
   intro q hq
   obtain ⟨hq,hn⟩ := mem_filter.mp hq
   have e := classes.hit (hg.classes q (Nat.prime_of_mem_primeFactors hq))
   rwa [Nat.div_eq_of_lt hn] at e
 · rw [sum_const,smul_eq_mul]
   exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans
     (factor_bound (hf.pos i (mem_range.mp hi)) (hf.cap i (mem_range.mp hi))))

def collisions (N: ℕ) (f g: ℕ → ℕ) :=
 {z ∈ range N ×ˢ range N | ¬ (f z.1).Coprime (g z.2)}

def allowance (N D X: ℕ) := 16*((N*N)/D)+N*(X*2)

lemma collision_limit (hd: 0 < D) (hf: Candidate N D X f) (hg: Candidate N D X g) :
   (collisions N f g).card ≤ allowance N D X := by
 apply le_trans _ (Nat.add_le_add (small_collision hd hf hg) (large_collision hf hg))
 apply le_trans _ (card_union_le ..)
 apply card_le_card
 intro z hz
 obtain ⟨h,bad⟩ := mem_filter.mp hz
 obtain ⟨hi,hj⟩ := mem_product.mp h
 obtain ⟨q,pp,u,v⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
 rcases le_or_gt q N with le|lt
 · have l := hf.low _ (mem_range.mp hi) q pp u
   exact mem_union_left _ (mem_biUnion.mpr ⟨q,mem_filter.mpr
     ⟨mem_Ico.mpr ⟨l,Nat.lt_succ_of_le le⟩,pp⟩,
     mem_product.mpr ⟨mem_filter.mpr ⟨hi,u⟩,mem_filter.mpr ⟨hj,v⟩⟩⟩)
 · have hq := Nat.mem_primeFactors.mpr ⟨pp,u,(hf.pos _ (mem_range.mp hi)).ne'⟩
   exact mem_union_right _ (mem_biUnion.mpr ⟨z.1,hi,mem_product.mpr ⟨mem_singleton_self _,
     mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,lt⟩,mem_filter.mpr ⟨hj,v⟩⟩⟩⟩)

end

section
open Finset Function

variable {I: Type} [Fintype I] [DecidableEq I] {N D X: ℕ} [NeZero N]

lemma av_two {Y: Type} [Fintype Y] [Nonempty Y] {i j: I} (h: i ≠ j)
   (f: Y → Y → ℝ) :
   av (fun x: I → Y => f (x i) (x j)) = av (fun y => av (f y)) := by
 rw [av_refresh i,av_refresh j]
 simp only [update_self,update_of_ne h.symm,av_const]
 exact (av_swap f).symm

noncomputable def common (f g: ℕ → ℕ) (i j: ℕ): ℝ :=
 if ¬(f i).Coprime (g j) then 1 else 0

lemma common_av (N: ℕ) (f g: ℕ → ℕ) :
   av (fun i: Fin N => av (fun j: Fin N => common f g i.val j.val)) =
   ((collisions N f g).card:ℝ) / ((N:ℝ)*N) := by
 simp only [av_sum,Fintype.card_fin,← sum_div,div_div]
 congr 1
 rw [collisions,← sum_boole,sum_product]
 apply Eq.trans (Fin.sum_univ_eq_sum_range
   (fun i => ∑ j: Fin N, common f g i j.val) N)
 apply sum_congr rfl
 intro i _
 exact Fin.sum_univ_eq_sum_range (common f g i) N

noncomputable def strikes (F: I → ℕ → ℕ) (x: I → Fin N) (i j: I) :=
 if i = j then (0:ℝ) else common (F i) (F j) (x i).val (x j).val

lemma strike_bound (hd: 0 < D) {F: I → ℕ → ℕ} (hf: ∀ i, Candidate N D X (F i)) (i j: I) :
   av (fun x: I → Fin N => strikes F x i j) ≤ (allowance N D X:ℝ) / ((N:ℝ)*N) := by
 by_cases h: i = j
 · simp only [strikes,h,if_true,av_const]
   positivity
 · simp only [strikes,h,if_false]
   rw [av_two h (fun u v: Fin N => common (F i) (F j) u.val v.val),common_av]
   exact div_le_div_of_nonneg_right (by exact_mod_cast collision_limit hd (hf i) (hf j))
     (by positivity)

lemma avoid_pairs (hd: 0 < D) {F: I → ℕ → ℕ} (hf: ∀ i, Candidate N D X (F i))
   (few: Fintype.card I * (Fintype.card I * allowance N D X) < N*N) :
   ∃ x: I → Fin N, ∀ i j, i ≠ j → (F i (x i).val).Coprime (F j (x j).val) := by
 by_contra! h
 let t := fun x: I → Fin N => ∑ i, ∑ j, strikes F x i j
 have low: 1 ≤ av t := by
   rw [← av_const (X:=I → Fin N) 1]
   apply av_mono
   intro x
   obtain ⟨i,j,ne,bad⟩ := h x
   have hn (u v): 0 ≤ strikes F x u v := by unfold strikes common;split_ifs <;> norm_num
   apply le_trans (single_le_sum (f:=fun v => strikes F x i v)
     (fun v _ => hn i v) (mem_univ j) |>.trans' (by simp [strikes,ne,common,bad]))
   exact single_le_sum (fun u _ => sum_nonneg (fun v _ => hn u v)) (mem_univ i)
 have high: av t < 1 := by
   simp only [t,av_comm_sum]
   apply lt_of_le_of_lt (sum_le_sum fun i _ => sum_le_sum fun j _ => strike_bound hd hf i j)
   have pn: (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
   rw [sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul,
     ← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
   exact_mod_cast few
 exact high.not_ge low

end

section

namespace Long
variable {d: ℕ} (h: Long d)
include h

lemma few :
   (d+1)*((d+1)*allowance (d^18) (d^4) (d^13)) < d^18*d^18 := by
 have p := h.pos
 have ht: d^18*d^18/d^4 ≤ d^32 := by
   rw [show d^18*d^18 = d^32*d^4 by ring,Nat.mul_div_cancel _ (by positivity)]
 have hu: allowance (d^18) (d^4) (d^13) ≤ 18*d^32 := by
   have le := Nat.pow_le_pow_right p (show 31 ≤ 32 by decide)
   unfold allowance
   linarith only [ht,le]
 have q: d+1 ≤ 2*d := by omega
 calc
   _ ≤ 2*d*(2*d*(18*d^32)) := Nat.mul_le_mul q (Nat.mul_le_mul q hu)
   _ = 72*d^34 := by ring
   _ < d^2*d^34 := Nat.mul_lt_mul_of_pos_right (by have := h.power (by decide: 2 ≠ 0);omega)
     (by positivity)
   _ = _ := by ring

theorem select {F: Option (Fin d) → ℕ → ℕ}
   (hf: ∀ i, Candidate (d^18) (d^4) (d^13) (F i)) :
   ∃ x: Option (Fin d) → ℕ, (∀ i, x i < d^18) ∧
     ∀ i j, i ≠ j → (F i (x i)).Coprime (F j (x j)) := by
 have p := h.pos
 have: NeZero (d^18) := ⟨by positivity⟩
 obtain ⟨x,hx⟩ := avoid_pairs (by positivity) hf
   (by simpa only [Fintype.card_option,Fintype.card_fin] using h.few)
 exact ⟨fun i => (x i).val,fun i => (x i).isLt,hx⟩

end Long
end

section

variable {q N: ℕ}

lemma alt_square (pp: q.Prime) {a b: ℕ} (e: a^2 ≡ b^2 [MOD q]) :
   a ≡ b [MOD q] ∨ q ∣ a+b := by
 have h := Nat.modEq_iff_dvd.mp e
 push_cast at h
 rw [sq_sub_sq] at h
 rcases (Nat.prime_iff_prime_int.mp pp).dvd_or_dvd h with u|v
 · exact Or.inr (by rw [add_comm];exact_mod_cast u)
 · exact Or.inl (Nat.modEq_iff_dvd.mpr v)

lemma class_quad (pp: q.Prime) {a b c: ℕ} {y f: ℕ → ℕ}
   (u: q.Coprime (2*a)) (lift: ∀ i j, y i ≡ y j [MOD q] → i ≡ j [MOD q])
   (eq: ∀ i, f i = a*y i^2 + b*y i + c): (classes N q f).card ≤ 2 := by
 let x := fun i => 2*a*y i + b
 apply classes.at_most_two (x:=x)
 · intro i _ j _ e
   exact lift _ _ (Nat.ModEq.cancel_left_of_coprime u.gcd_eq_one
     (Nat.ModEq.add_right_cancel' b e))
 intro i _ di j _ dj
 apply alt_square pp
 have identity: (x i)^2 + 4*a*f j = (x j)^2 + 4*a*f i := by
   rw [eq,eq]
   unfold x
   ring
 have g (k) (d: q ∣ f k) (n: ℕ): n+4*a*f k ≡ n [MOD q] := by
   have h := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right d (4*a))).add_left n
   simpa only [add_zero] using h
 exact (g j dj _).symm.trans (by rw [identity]; exact g i di _)

lemma quad_progression (pp: q.Prime) {a b c: ℕ} {z M: ℕ} {f: ℕ → ℕ}
   (u: ¬q ∣ 2*a) (v: ¬q ∣ M)
   (eq: ∀ i, f i = a*(z+M*i)^2 + b*(z+M*i) + c) :
   (classes N q f).card ≤ 2 := by
 exact class_quad (y:=fun i => z+M*i) pp (pp.coprime_iff_not_dvd.mpr u)
   (fun _ _ e => Nat.ModEq.cancel_left_of_coprime
     (pp.coprime_iff_not_dvd.mpr v).gcd_eq_one (Nat.ModEq.add_left_cancel' z e)) eq

end

section
open Finset Twins

def firstSet (d: ℕ) := {q ∈ range (d^4+1) | q.Prime}
abbrev SmallIndex (d: ℕ) := ↥(firstSet d)
abbrev BaseIndex (d: ℕ) := SmallIndex d ⊕ Fin d

variable {d: ℕ} {C: Atlas (Fin d)}

lemma firstSet_mem {q: ℕ}: q ∈ firstSet d ↔ q ≤ d^4 ∧ q.Prime := by
 simp [firstSet]

def seedPrimes (C: Atlas (Fin d)): BaseIndex d → ℕ := Sum.elim Subtype.val C.p

def seedMod (C: Atlas (Fin d)) := modSize (seedPrimes C) 3

lemma Columns.seeds (h: Columns d C): Primes (seedPrimes C) := by
 constructor
 · rintro (q|i)
   · exact (firstSet_mem.mp q.property).2
   · exact C.pp.prime i
 · rintro (q|i) (p|j) e
   · exact congrArg Sum.inl (Subtype.ext e)
   · exact (((firstSet_mem.mp q.property).1.trans_lt (h.high j)).ne e).elim
   · exact (((firstSet_mem.mp p.property).1.trans_lt (h.high i)).ne e.symm).elim
   · exact congrArg Sum.inr (C.pp.inj e)

lemma Columns.complete (h: Columns d C) {q: ℕ} (pq: q.Prime) :
   q ∣ seedMod C ↔ q ≤ d^4 ∨ ∃ k, q = C.p k := by
 constructor
 · intro dv
   obtain ⟨r|k,e⟩ := h.seeds.locate (b:=fun _ => 3) pq dv
   · exact Or.inl (e.le.trans (firstSet_mem.mp r.property).1)
   · exact Or.inr ⟨k,e⟩
 · intro e
   have m (i: BaseIndex d): seedPrimes C i ∣ seedMod C :=
     dvd_trans (dvd_pow_self _ (by decide: 3 ≠ 0))
       (dvd_prod_of_mem (fun j => (seedPrimes C j)^3) (mem_univ i))
   rcases e with le|⟨k,rfl⟩
   · exact m (.inl ⟨q,firstSet_mem.mpr ⟨le,pq⟩⟩)
   · exact m (.inr k)

lemma small_product (d: ℕ) :
   (∏ q: SmallIndex d, q.val^3) ≤ 2^((d^4*3)*(d^4+1)) := by
 have e (q: SmallIndex d): q.val ≤ 2^(d^4) :=
   (firstSet_mem.mp q.property).1.trans Nat.lt_two_pow_self.le
 apply le_trans (prod_le_prod' (s:=univ) (fun q _ => Nat.pow_le_pow_left (e q) 3))
 rw [prod_const,card_univ,Fintype.card_coe,← pow_mul,← pow_mul]
 apply Nat.pow_le_pow_right (by decide)
 rw [← mul_assoc]
 exact Nat.mul_le_mul_left _ ((card_filter_le (range (d^4+1)) Nat.Prime).trans_eq (card_range _))

lemma Columns.seed_bound (h: Columns d C) (hd: Long d): seedMod C ≤ 2^(d^11) := by
 rw [seedMod,modSize,Fintype.prod_sum_type]
 apply (Nat.mul_le_mul (small_product d) h.width).trans
 rw [← pow_add]
 apply Nat.pow_le_pow_right (by decide)
 have a: d^4 ≤ d^10 := Nat.pow_le_pow_right hd.pos (by decide)
 have b: d^8 ≤ d^10 := Nat.pow_le_pow_right hd.pos (by decide)
 have c: 10*d^10+10 ≤ d^11 := hd.step 10
 rw [show d^4*3*(d^4+1) = 3*d^8+3*d^4 by ring];omega

end

section
open Twins

abbrev Fac (d: ℕ) := Option (Fin d)

variable {d: ℕ} {C: Atlas (Fin d)}

def chip (i: Fac d) (y: ℤ): Pt := if i.isSome then (1+3*y,y) else (8,y)

def chipSize (i: Fac d) (y: ℕ) := if i.isSome then 13*y^2+7*y+1 else y^2+8*y+64

lemma chip_norm (i: Fac d) (y: ℕ): hex (chip i y) = (chipSize i y:ℤ) := by
 cases i <;> simp [hex,chip,chipSize] <;> ring

lemma chip_pos (i: Fac d) (y: ℕ): 0 < chipSize i y := by
 unfold chipSize
 split <;> omega

lemma chip_same (i: Fac d) {x y m: ℤ} (e: x ≡ y [ZMOD m]) :
   Same m (chip i x) (chip i y) := by
 unfold chip
 split
 · exact ⟨(e.mul_left 3).add_left 1,e⟩
 · exact ⟨.refl _,e⟩

def want (C: Atlas (Fin d)) (i: Fac d) (k: BaseIndex d): ℤ :=
 match i with
 | none => if seedPrimes C k = 7 then 0 else -5
 | some j => if k = Sum.inr j then 1 else 0

def Requested (C: Atlas (Fin d)) (i: Fac d) (y: ℕ) :=
 ∀ k: BaseIndex d, (y:ℤ) ≡ want C i k [ZMOD (seedPrimes C k:ℤ)^3]

lemma start_at (h: Columns d C) (i: Fac d) :
   ∃ z < seedMod C, ∀ n, Requested C i (z+seedMod C*n) := by
 obtain ⟨r,⟨nr,lt⟩,e⟩ := short_crt h.seeds 3 (want C i)
 refine ⟨r.toNat,by unfold seedMod;omega,?_⟩
 intro n k
 have t: (seedMod C:ℤ) * n ≡ 0 [ZMOD (seedPrimes C k:ℤ)^3] :=
   Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (modSize_dvd _ _ _) _)
 rw [Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg nr]
 simpa only [add_zero] using (e k).add t

lemma prime_seed (h: Columns d C) (i: Fac d) (k: BaseIndex d) :
   ¬ (seedPrimes C k:ℤ) ∣ hex (chip i (want C i k)) := by
 have pp := h.seeds.prime k
 cases i with
 | none =>
   by_cases hk: seedPrimes C k = 7
   · simp only [want,hk,if_true]
     exact (by decide: ¬(7:ℤ) ∣ 64)
   · simp only [want,hk,if_false]
     change ¬(seedPrimes C k:ℤ) ∣ 49
     have nz: ¬(seedPrimes C k:ℤ) ∣ 7 := fun d =>
       hk ((Nat.prime_dvd_prime_iff_eq pp (by decide: Nat.Prime 7)).mp (by exact_mod_cast d))
     exact fun hq => nz ((Nat.prime_iff_prime_int.mp pp).dvd_of_dvd_pow
       (show (seedPrimes C k:ℤ) ∣ 7^2 from hq))
 | some j =>
   by_cases hk: k = Sum.inr j
   · subst k
     change ¬(C.p j:ℤ) ∣ hex (chip (some j) (want C (some j) (.inr j)))
     rw [want,if_pos rfl]
     change ¬(C.p j:ℤ) ∣ 21
     apply small_unit
     · decide
     · exact lt_trans (by decide) ((h.aligned j).1)
   · rw [want,if_neg hk]
     change ¬(seedPrimes C k:ℤ) ∣ 1
     exact_mod_cast pp.not_dvd_one

end

section
open Finset Twins

variable {d: ℕ} {C: Atlas (Fin d)}

lemma Long.hundred (h: Long d) (n: ℕ): 100*d^n ≤ d^(n+1) := by
 rw [pow_succ,mul_comm (d^n)]
 exact Nat.mul_le_mul_right _ (le_trans (by decide) h.min)

lemma chip_bound (h: Long d) {y: ℕ} (hy: y ≤ 2^(d^12)) (i: Fac d) :
   chipSize i y ≤ 2^(d^13) := by
 let u := 2^(d^12)
 have p: 1 ≤ u := Nat.one_le_pow _ _ (by decide)
 have le := hy.trans (Nat.le_self_pow (by decide: 2 ≠ 0) _)
 have q := Nat.pow_le_pow_left hy 2
 apply le_trans (b:=2^7*(u^2))
 · have hh: 1 ≤ u^2 := Nat.one_le_pow _ u p
   change y ≤ u^2 at le
   change y^2 ≤ u^2 at q
   unfold chipSize
   split <;> omega
 · unfold u
   rw [← pow_mul,← pow_add]
   apply Nat.pow_le_pow_right (by decide)
   have z: 10*d^12+10 ≤ d^13 := h.step 12
   omega

lemma Columns.height (h: Long d) (ok: Columns d C) {z: ℕ} (hz: z < seedMod C)
   {n: ℕ} (hn: n < d^18): z+seedMod C*n ≤ 2^(d^12) := by
 calc
   _ ≤ seedMod C * (n+1) := by rw [mul_add,mul_one];omega
   _ ≤ 2^(d^11) * (2^d)^18 := Nat.mul_le_mul (ok.seed_bound h)
     (Nat.le_trans hn (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 18))
   _ ≤ 2^(d^12) := by
     rw [← pow_mul,← pow_add]
     apply Nat.pow_le_pow_right (by decide)
     have le: d ≤ d^11 := Nat.le_self_pow (by decide) d
     have e: 100*d^11 ≤ d^12 := h.hundred 11
     omega

lemma Requested.avoid {i: Fac d} {y q: ℕ} (hy: Requested C i y) (ok: Columns d C)
   (pq: q.Prime) (m: q ∣ seedMod C): ¬q ∣ chipSize i y := by
 obtain ⟨k,rfl⟩ := ok.seeds.locate (b:=fun _ => 3) pq m
 rw [← Int.natCast_dvd_natCast,← chip_norm]
 have eq := (chip_same i (hy k)).norm_eq.of_dvd (dvd_pow_self _ (by decide: 3 ≠ 0))
 exact fun d => prime_seed ok i k (eq.dvd_iff.mp d)

end

/-! ## 28. Integral factors of the rotations -/

section
open Finset Twins

variable {d: ℕ} {C: Atlas (Fin d)}

lemma chip_candidate (h: Long d) (ok: Columns d C) (i: Fac d) {z: ℕ}
   (hz: z < seedMod C) (req: ∀ n, Requested C i (z+seedMod C*n)) :
   Candidate (d^18) (d^4) (d^13) (fun n => chipSize i (z+seedMod C*n)) := by
 refine ⟨fun _ _ => chip_pos _ _,fun _ hn => chip_bound h (ok.height h hz hn) i,?_,?_⟩
 · intro n _ q pq dv
   exact lt_of_not_ge fun le => (req n).avoid ok pq ((ok.complete pq).mpr (.inl le)) dv
 intro q pq
 by_cases m: q ∣ seedMod C
 · have none: {n ∈ range (d^18) | q ∣ chipSize i (z+seedMod C*n)} = ∅ := by
     exact eq_empty_iff_forall_notMem.mpr fun n hn => (req n).avoid ok pq m (mem_filter.mp hn).2
   simp [classes,none]
 have big: d^4 < q := lt_of_not_ge (fun e => m ((ok.complete pq).mpr (.inl e)))
 have p (n: ℕ) (n0: 0 < n) (le: n ≤ 26): ¬ q ∣ n := fun dv =>
   big.not_ge ((Nat.le_of_dvd n0 dv).trans (le.trans
     (le_trans (by decide) (h.power (by decide)))))
 cases i with
 | none =>
   apply quad_progression (z:=z) (a:=1) (b:=8) (c:=64) pq (p _ (by decide) (by decide)) m
   intro n
   simp [chipSize]
 | some i =>
   apply quad_progression (z:=z) (a:=13) (b:=7) (c:=1) pq (p _ (by decide) (by decide)) m
   exact fun _ => rfl

structure Picked (C: Atlas (Fin d)) (f: Fac d → ℕ): Prop where
 req: ∀ i, Requested C i (f i)
 cap: ∀ i, chipSize i (f i) ≤ 2^(d^13)
 cop: ∀ i j, i ≠ j → (chipSize i (f i)).Coprime (chipSize j (f j))

theorem pick_chips (h: Long d) (ok: Columns d C): ∃ f, Picked C f := by
 choose z hz req using start_at ok
 have hf := fun i => chip_candidate h ok i (hz i) (req i)
 obtain ⟨x,hx,sep⟩ := h.select hf
 exact ⟨fun i => z i+seedMod C*x i,fun i => req i _,fun i => (hf i).cap _ (hx i),sep⟩

end

section
open Finset

local instance: Std.Commutative rot := ⟨rot_comm⟩
local instance: Std.Associative rot := ⟨rot_assoc⟩

variable {I: Type} {s: Finset I} {m: ℤ} {f: I → Pt}

def spin (s: Finset I) (f: I → Pt) := s.fold rot (1,0) f

lemma spin_insert [DecidableEq I] {i: I} (hi: i ∉ s) :
   spin (insert i s) f = rot (f i) (spin s f) := fold_insert hi

lemma spin_empty: spin ∅ f = (1,0) := fold_empty

lemma split_spin [DecidableEq I] {i: I} (hi: i ∈ s) (g: I → Pt) :
   spin s g = rot (g i) (spin (s.erase i) g) := by
 rw [← spin_insert (notMem_erase i s),insert_erase hi]

lemma spin_size (s: Finset I) (f: I → Pt) :
   hex (spin s f) = ∏ i ∈ s, hex (f i) := by
 classical
 induction s using Finset.induction with
 | empty => rw [spin_empty,prod_empty];rfl
 | insert i s hi ih => rw [spin_insert hi,hex_mul,ih,prod_insert hi]

lemma spin_mod_one (h: ∀ i ∈ s, Same m (f i) (1,0)): Same m (spin s f) (1,0) := by
 classical
 induction s using Finset.induction with
 | empty => rw [spin_empty];exact Same.refl _
 | insert i s hi ih =>
   rw [spin_insert hi]
   exact (h i (mem_insert_self ..)).rot_eq (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma spin_except [DecidableEq I] {i: I} (hi: i ∈ s)
   (h: ∀ j ∈ s, j ≠ i → Same m (f j) (1,0)): Same m (spin s f) (f i) := by
 rw [split_spin hi,rot_comm]
 have he := spin_mod_one (m:=m) (s:=s.erase i) (f:=f) fun j hj =>
   h j (mem_erase.mp hj).2 (mem_erase.mp hj).1
 simpa only [rot_one] using he.rot_eq (Same.refl (f i))

end

section
open Finset

abbrev Letter (d: ℕ) := (Fin d → Bool) × Bool

def conjugateIf (b: Bool) (x: Pt) := if b then reflectP x else x
def switch (b: Bool): Pt := if b then (-16,55) else (49,0)

def special (b: Bool) (x: Pt) := rot (switch b) (conjugateIf (!b) x)

variable {d: ℕ} {C: Atlas (Fin d)} {f: Fac d → ℕ}

def rotor (f: Fac d → ℕ) (j: Letter d): Fac d → Pt
 | none => special j.2 (chip (d:=d) none (f none))
 | some i => conjugateIf (j.1 i) (chip (some i) (f (some i)))

def mass (f: Fac d → ℕ) (i: Fac d) := (if i.isSome then 1 else 7^4) * chipSize i (f i)
def commonNorm (f: Fac d → ℕ) := ∏ i, mass f i
def axisMult (f: Fac d → ℕ) (j: Letter d) := spin univ (rotor f j)

lemma conj_norm (b: Bool) (x: Pt): hex (conjugateIf b x) = hex x := by
 cases b <;> simp [conjugateIf,hex_reflect]

lemma switch_norm (b: Bool): hex (switch b) = (7:ℤ)^4 := by cases b <;> decide

lemma rotor_norm (f: Fac d → ℕ) (j: Letter d) (i: Fac d) :
   hex (rotor f j i) = (mass f i:ℤ) := by
 cases i <;> simp [rotor,mass,special,hex_mul,switch_norm,conj_norm,chip_norm]

lemma total_norm (f: Fac d → ℕ) (j: Letter d) :
   hex (axisMult f j) = (commonNorm f:ℤ) := by
 simp only [axisMult,spin_size,rotor_norm,commonNorm,Nat.cast_prod]

lemma total_eq (f: Fac d → ℕ) :
   commonNorm f = 7^4 * ∏ i, chipSize i (f i) := by
 simp only [commonNorm,mass,prod_mul_distrib]
 congr 1
 rw [Fintype.prod_option]
 simp

lemma total_pos (f: Fac d → ℕ): 0 < commonNorm f := by
 rw [total_eq]
 exact Nat.mul_pos (by decide) (prod_pos (fun i _ => chip_pos ..))

lemma marked_mod {x y: Pt} {m: ℤ} (h: Same m x y) (b: Bool) :
   Same m (conjugateIf b x) (conjugateIf b y) := by
 cases b
 · exact h
 · exact h.conj_eq

lemma special_mod {x y: Pt} {m: ℤ} (h: Same m x y) (b: Bool) :
   Same m (special b x) (special b y) :=
 (Same.refl _).rot_eq (marked_mod h _)

end

section
open Finset

variable {d: ℕ} {C: Atlas (Fin d)} {f: Fac d → ℕ}

def sharedUnit: Pt := (147,245)

lemma shared_eq (b: Bool): special b (8,-5) = sharedUnit := by cases b <;> decide

lemma shared_norm: hex sharedUnit = (7:ℤ)^6 := by decide

lemma entry_eq (b: Bool) :
   rot sharedUnit (conjugateIf b (4,1)) = LocalCube.gamma b := by cases b <;> decide

namespace Picked
variable (hf: Picked C f)
include hf

lemma plain {k: BaseIndex d} (j: Letter d) (i: Fin d) (ne: k ≠ Sum.inr i) :
   Same ((seedPrimes C k:ℤ)^3) (rotor f j (some i)) (1,0) := by
 have h := hf.req (some i) k
 rw [want,if_neg ne] at h
 have u: conjugateIf (j.1 i) (chip (some i) 0) = (1,0) := by
   cases j.1 i <;> rfl
 rw [← u]
 exact marked_mod (chip_same _ h) _

lemma initial {k: BaseIndex d} (j: Letter d) (ne: seedPrimes C k ≠ 7) :
   Same ((seedPrimes C k:ℤ)^3) (rotor f j none) sharedUnit := by
 have h := hf.req none k
 rw [want,if_neg ne] at h
 rw [← shared_eq j.2]
 exact special_mod (chip_same (d:=d) none h) _

lemma at_cube (hc: Columns d C) (j: Letter d) (k: Fin d) :
   Same ((C.p k:ℤ)^3) (axisMult f j) (LocalCube.gamma (j.1 k)) := by
 have ne: C.p k ≠ 7 := (lt_trans (by decide: 7 < 200000) (hc.aligned k).1).ne'
 have g := hf.req (some k) (Sum.inr k)
 rw [want,if_pos rfl] at g
 have a: Same ((C.p k:ℤ)^3) (rotor f j (some k)) (conjugateIf (j.1 k) (4,1)) :=
   marked_mod (chip_same (some k) g) _
 have mem: some k ∈ (univ: Finset (Fac d)).erase none := by simp
 have v: Same ((C.p k:ℤ)^3) (spin (univ.erase none) (rotor f j)) (rotor f j (some k)) := by
   apply spin_except mem
   rintro (_|i) hi neq
   · simp at hi
   · exact hf.plain (k:=Sum.inr k) j i (fun e => neq (congrArg some (Sum.inr.inj e).symm))
 rw [axisMult,split_spin (mem_univ none),← entry_eq]
 exact (hf.initial (k:=Sum.inr k) j ne).rot_eq (v.trans a)

lemma at_small {q: ℕ} (hq: q ∈ firstSet d) (j: Letter d) :
   Same ((q:ℤ)^3) (axisMult f j) (rotor f j none) := by
 apply spin_except (mem_univ none)
 rintro (_|i) _ ne
 · contradiction
 exact hf.plain (k:=Sum.inl ⟨q,hq⟩) j i (by simp)

lemma ordinary {q: ℕ} (hq: q ∈ firstSet d) (ne: q ≠ 7) (j: Letter d) :
   Same ((q:ℤ)^3) (axisMult f j) sharedUnit :=
 (hf.at_small hq j).trans (hf.initial (k:=Sum.inl ⟨q,hq⟩) _ ne)

lemma at_seven (h: Long d) (j: Letter d) :
   Same ((7:ℤ)^3) (axisMult f j) (special j.2 (8,0)) := by
 have hq: 7 ∈ firstSet d := firstSet_mem.mpr
   ⟨le_trans (by decide) (h.power (by decide)),by decide⟩
 have e := hf.req none (Sum.inl ⟨7,hq⟩)
 rw [want,if_pos (show seedPrimes C (.inl ⟨7,hq⟩) = 7 from rfl)] at e
 exact (hf.at_small hq j).trans (special_mod (chip_same (d:=d) none e) _)

end Picked
end

section
open Finset Twins

variable {d: ℕ} {C: Atlas (Fin d)} {f: Fac d → ℕ}

lemma rotate_bound (u: Pt) {P: ℕ} (h: hex u = P) (i: Role) :
   FitsBox (2*P) (axisRow u i) := by
 have cap (x: ℤ) (e: x^2 ≤ 2*(P:ℤ)): |x| ≤ ((2*P:ℕ):ℤ) := by
   have m: |x| ≤ x^2 := by
     by_cases z: x = 0
     · simp [z]
     · have p := abs_pos.mpr z
       have p1: 1 ≤ |x| := by omega
       rw [← sq_abs]
       exact le_self_pow₀ p1 (by decide)
   simpa using m.trans e
 have form: u.1^2 + u.2^2 + (u.1+u.2)^2 = 2*(P:ℤ) := by rw [← h,hex];ring
 have a := cap u.1 (by nlinarith [sq_nonneg (u.1+u.2)])
 have b := cap u.2 (by nlinarith [sq_nonneg (u.1+u.2)])
 have c := cap (u.1+u.2) (by nlinarith)
 unfold axisRow
 split
 · exact ⟨a,by simpa using b⟩
 · split
   · exact ⟨b,c⟩
   · exact ⟨c,a⟩

namespace Picked
variable (hf: Picked C f)
include hf

lemma norm_bound (h: Long d): 2*commonNorm f ≤ heightLimit d := by
 rw [total_eq,← mul_assoc]
 have g: 2*7^4 ≤ 2^13 := by decide
 apply (Nat.mul_le_mul g (prod_le_prod' (fun i _ => hf.cap i))).trans
 rw [prod_const,card_univ,Fintype.card_option,Fintype.card_fin,← pow_mul,← pow_add]
 apply Nat.pow_le_pow_right (by decide)
 rw [show 13+d^13*(d+1) = d^14+d^13+13 by ring]
 have a: 100*d^14 ≤ d^15 := h.hundred 14
 have b: d^13 ≤ d^14 := Nat.pow_le_pow_right h.pos (by decide)
 have c := h.power (by decide: 14 ≠ 0)
 omega

lemma norm_seven (h: Long d) (ok: Columns d C): Level 7 4 (commonNorm f:ℤ) := by
 have a: 7 ∣ seedMod C := (ok.complete (by decide: Nat.Prime 7)).mpr
   (.inl ((show 7 ≤ 1000000000 by decide).trans (h.power (by decide))))
 have clean: ¬7 ∣ ∏ i, chipSize i (f i) := by
   intro dv
   obtain ⟨i,_,m⟩ := ((by decide: Nat.Prime 7).prime.dvd_finsetProd_iff _).mp dv
   exact (hf.req i).avoid ok (by decide) a m
 rw [total_eq,Int.natCast_mul,Int.natCast_pow]
 exact Level.of_eq rfl (by decide) (by exact_mod_cast clean)

lemma norm_large (ok: Columns d C) {q: ℕ} (pp: q.Prime) (ne: q ≠ 7)
   (dv: q ∣ commonNorm f): d^4 < q := by
 rw [total_eq] at dv
 have n: ¬q ∣ 7^4 := fun g =>
   ne ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp (pp.dvd_of_dvd_pow g))
 obtain ⟨i,_,m⟩ := (pp.prime.dvd_finsetProd_iff _).mp ((pp.dvd_or_dvd dv).resolve_left n)
 exact lt_of_not_ge fun l =>
   (hf.req i).avoid ok pp ((ok.complete pp).mpr (.inl l)) m

end Picked
end

section
open Finset

lemma rot_zero (u: Pt): rot u 0 = 0 := by simp [rot]

lemma cancel_rot {q: ℕ} (pp: q.Prime) {u v: Pt} (unit: ¬(q:ℤ) ∣ hex u)
   (eq: Same q (rot u v) 0): Same q v 0 := by
 have h := (Same.refl (reflectP u)).rot_eq eq
 rw [← rot_assoc,rot_comm (reflectP u),rot_assoc,rot_inverse,rot_zero] at h
 have c := rel_int pp unit
 have clean (x: ℤ) (e: hex u • x ≡ 0 [ZMOD q]): x ≡ 0 [ZMOD q] := by
   rw [zsmul_eq_mul,Int.cast_id] at e
   apply cancel_mod c
   rwa [mul_zero]
 exact ⟨clean _ h.fst,clean _ h.snd⟩

lemma spin_primitive {I: Type} {q: ℕ} (pp: q.Prime) (s: Finset I) (f: I → Pt)
   (valid: ∀ i ∈ s, ¬Same q (f i) 0)
   (apart: ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (q:ℤ) ∣ hex (f i) → ¬(q:ℤ) ∣ hex (f j)) :
   ¬Same q (spin s f) 0 := by
 classical
 induction s using Finset.induction with
 | empty =>
   rw [spin_empty]
   intro e
   have d: (q:ℤ) ∣ 1 := Int.modEq_zero_iff_dvd.mp e.fst
   exact pp.not_dvd_one (by exact_mod_cast d)
 | @insert i s hi ih =>
   rw [spin_insert hi]
   intro eq
   by_cases h: (q:ℤ) ∣ hex (f i)
   · have unit: ¬(q:ℤ) ∣ hex (spin s f) := by
       rw [spin_size]
       intro d
       obtain ⟨j,hj,dj⟩ := ((Nat.prime_iff_prime_int.mp pp).dvd_finsetProd_iff _).mp d
       exact apart i (mem_insert_self ..) j (mem_insert_of_mem hj)
         (by rintro rfl;contradiction) h dj
     rw [rot_comm] at eq
     exact valid i (mem_insert_self ..) (cancel_rot pp unit eq)
   · exact ih (fun j hj => valid j (mem_insert_of_mem hj))
       (fun j hj k hk => apart j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
       (cancel_rot pp h eq)

lemma unreflect {m: ℤ} {u: Pt} (b: Bool) (e: Same m (conjugateIf b u) 0) :
   Same m u 0 := by
 cases b
 · exact e
 · have t: Same m (reflectP u) 0 := e
   have k := t.conj_eq
   change Same m u (0,0)
   simpa [reflectP] using k

end

section
open Finset Twins

variable {d: ℕ} {C: Atlas (Fin d)} {f: Fac d → ℕ}
variable {q: ℕ}

lemma rotor_nonzero (pp: q.Prime) (large: 2401 < q)
   (f: Fac d → ℕ) (j: Letter d) (i: Fac d): ¬Same q (rotor f j i) 0 := by
 intro e
 cases i with
 | none =>
   have h: ¬(q:ℤ) ∣ hex (switch j.2) := by
     rw [switch_norm]
     exact small_unit (by decide) large
   have u := unreflect (!j.2) (cancel_rot pp h e)
   exact small_unit (x:=8) (by decide) ((show (8:ℤ).natAbs < 2401 by decide).trans large)
     (Int.modEq_zero_iff_dvd.mp u.fst)
 | some i =>
   have u := unreflect (j.1 i) (u:=chip (some i) (f (some i))) e
   have eq: 1+3*(f (some i):ℤ) ≡ 0 [ZMOD q] := u.fst
   have dv: (q:ℤ) ∣ 3*(f (some i):ℤ) := dvd_mul_of_dvd_right
     (Int.modEq_zero_iff_dvd.mp u.snd) _
   have a: (q:ℤ) ∣ 1 := (dvd_add_left dv).mp (Int.modEq_zero_iff_dvd.mp eq)
   exact pp.not_dvd_one (by exact_mod_cast a)

lemma rotor_factor (pp: q.Prime) (large: 2401 < q) {j: Letter d} {i: Fac d}
   (dv: (q:ℤ) ∣ hex (rotor f j i)): q ∣ chipSize i (f i) := by
 rw [rotor_norm,Int.natCast_dvd_natCast,mass] at dv
 apply (pp.dvd_or_dvd dv).resolve_left
 intro dd
 apply large.not_ge
 apply (Nat.le_of_dvd _ dd).trans
 · split <;> decide
 · split <;> decide

lemma Picked.primitive (hf: Picked C f) (pp: q.Prime) (large: 2401 < q)
   (j: Letter d): ¬Same q (axisMult f j) 0 := by
 apply spin_primitive pp _ _ (fun i _ => rotor_nonzero pp large f j i)
 intro i _ t _ ne a b
 exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,pp,rotor_factor pp large a,
   rotor_factor pp large b⟩) (hf.cop i t ne)

lemma null_hex (pp: q.Prime) {x: Pt} (dv: (q:ℤ) ∣ hex x) (nz: ¬Same q x 0)
   (i: Role): ¬(q:ℤ) ∣ readP i x := by
 have pr := Nat.prime_iff_prime_int.mp pp
 have ne (a: (q:ℤ) ∣ x.1) (b: (q:ℤ) ∣ x.2): False :=
   nz ⟨Int.modEq_zero_iff_dvd.mpr a,Int.modEq_zero_iff_dvd.mpr b⟩
 have h: ¬(q:ℤ) ∣ x.1 := by
   intro u
   apply ne u
   apply pr.dvd_of_dvd_pow (n:=2)
   exact (dvd_add_right (dvd_add (dvd_pow u (by decide: 2 ≠ 0))
     (dvd_mul_of_dvd_left u x.2))).mp dv
 have k: ¬(q:ℤ) ∣ x.2 := by
   intro v
   apply h
   apply pr.dvd_of_dvd_pow (n:=2)
   exact (dvd_add_left (dvd_mul_of_dvd_right v x.1)).mp
     ((dvd_add_left (dvd_pow v (by decide: 2 ≠ 0))).mp dv)
 unfold readP
 split
 · exact h
 split
 · exact k
 intro e
 have t := dvd_sub (dvd_pow e (by decide: 2 ≠ 0)) dv
 rw [show (x.1+x.2)^2-hex x = x.1*x.2 by unfold hex;ring] at t
 exact (pr.dvd_or_dvd t).elim h k

end

/-! ## 29. Distinct directions -/

section
open LocalCube

def detP (u v: Pt) := dotP (perpP u) v
def keyPt (u: Pt) := rot (reflectP u) (1,1)
def probe (u v: Pt) (i: Role) := dotP (axisRow v i) (keyPt u)

def clearOf (x n: ℤ) := x ≠ 0 ∧ x ≠ n ∧ x ≠ -n

structure Separated {J: Type} (L: J → Pt): Prop where
 nonzero: ∀ j, hex (L j) ≠ 0
 distinct: ∀ j k i t, detP (axisRow (L j) i) (axisRow (L k) t) = 0 → j = k ∧ i = t
 other: ∀ j k, j ≠ k → ∀ i, clearOf (probe (L j) (L k) i) (hex (L j))

lemma key_id (u: Pt): rot u (keyPt u) = (hex u,hex u) := by
 rw [keyPt,rot_inverse]
 simp

variable {u v x y: Pt} {m: ℤ}

lemma Same.det_eq (h: Same m u v) (g: Same m x y) :
   detP u x ≡ detP v y [ZMOD m] := h.perp.dot g

lemma Same.probe_eq (h: Same m u v) (g: Same m x y) (i: Role) :
   probe u x i ≡ probe v y i [ZMOD m] :=
 (g.row_eq i).dot (h.conj_eq.rot_eq (Same.refl _))

lemma unequal_mod {x y a b: ℤ} (hx: x ≡ a [ZMOD m]) (hy: y ≡ b [ZMOD m])
   (e: ¬m ∣ a-b): x ≠ y := by
 rintro rfl
 exact e (Int.modEq_iff_dvd.mp (hy.symm.trans hx))

lemma clear_mod {x n a b: ℤ} (hx: x ≡ a [ZMOD m]) (hn: n ≡ b [ZMOD m])
   (e: ¬m ∣ a ∧ ¬m ∣ a-b ∧ ¬m ∣ a+b): clearOf x n :=
 ⟨unequal_mod hx (.refl _) (by simpa using e.1),unequal_mod hx hn e.2.1,
   unequal_mod hx hn.neg (by simpa using e.2.2)⟩

def tiny (x: ℤ) := x ≠ 0 ∧ x.natAbs < 1000000000

local instance (x: ℤ): Decidable (tiny x) := by unfold tiny;infer_instance

lemma cube_det_test: ∀ (a b: Bool) (i t: Role),
   (a,i) ≠ (b,t) → tiny (detP (axisRow (gamma a) i) (axisRow (gamma b) t)) := by decide

lemma cube_probe_test: ∀ (a b: Bool) (i: Role), a ≠ b →
   tiny (probe (gamma a) (gamma b) i) ∧
   tiny (probe (gamma a) (gamma b) i - hex (gamma a)) ∧
   tiny (probe (gamma a) (gamma b) i + hex (gamma a)) := by decide

def altAt (b: Bool) := special b (8,0)

lemma seven_det_test: ∀ (a b: Bool) (i t: Role), a ≠ b →
   ¬(7:ℤ)^3 ∣ detP (axisRow (altAt a) i) (axisRow (altAt b) t) := by decide

lemma seven_probe_test: ∀ (a b: Bool) (i: Role), a ≠ b →
   (¬(7:ℤ)^3 ∣ probe (altAt a) (altAt b) i) ∧
   (¬(7:ℤ)^3 ∣ probe (altAt a) (altAt b) i - hex (altAt a)) ∧
   (¬(7:ℤ)^3 ∣ probe (altAt a) (altAt b) i + hex (altAt a)) := by decide

end

section
open LocalCube

variable {d: ℕ} {C: Atlas (Fin d)} {f: Fac d → ℕ}

lemma tiny_not_dvd {p: ℕ} (b: 1000000000 < p) {n: ℤ} (h: tiny n) :
   ¬(p:ℤ)^3 ∣ n :=
 fun e => small_unit h.1 (h.2.trans b) (dvd_trans (dvd_pow_self _ (by decide: 3 ≠ 0)) e)

theorem Picked.separated (hf: Picked C f) (h: Long d) (hc: Columns d C) :
   Separated (axisMult f) := by
 have high (k: Fin d): 1000000000 < C.p k :=
   (h.power (by decide)).trans_lt (hc.high k)
 refine ⟨fun j => ?_,?_,?_⟩
 · rw [total_norm]
   exact_mod_cast (total_pos f).ne'
 · intro j k i t eq
   have e (w: Fin d): (j.1 w,i) = (k.1 w,t) := by
     by_contra ne
     have m := ((hf.at_cube hc j w).row_eq i).det_eq ((hf.at_cube hc k w).row_eq t)
     rw [eq] at m
     exact tiny_not_dvd (high w) (cube_det_test _ _ _ _ ne) (Int.modEq_zero_iff_dvd.mp m.symm)
   have r: j.2 = k.2 := by
     by_contra ne
     have m := ((hf.at_seven h j).row_eq i).det_eq ((hf.at_seven h k).row_eq t)
     rw [eq] at m
     exact seven_det_test _ _ _ _ ne (Int.modEq_zero_iff_dvd.mp m.symm)
   exact ⟨Prod.ext (funext fun w => (Prod.mk.inj (e w)).1) r,(Prod.mk.inj (e ⟨0,h.pos⟩)).2⟩
 · intro j k ne i
   by_cases r: j.2 = k.2
   · have n: ¬∀ w, j.1 w = k.1 w := fun eq => ne (Prod.ext (funext eq) r)
     obtain ⟨w,u⟩ := not_forall.mp n
     have e := hf.at_cube hc j w
     obtain ⟨x,y,z⟩ := cube_probe_test _ _ i u
     exact clear_mod (e.probe_eq (hf.at_cube hc k w) i) e.norm_eq
       ⟨tiny_not_dvd (high w) x,tiny_not_dvd (high w) y,tiny_not_dvd (high w) z⟩
   · have e := hf.at_seven h j
     exact clear_mod (e.probe_eq (hf.at_seven h k) i) e.norm_eq (seven_probe_test _ _ i r)

lemma Separated.restrict {I J: Type} {L: J → Pt} (h: Separated L) (e: I ↪ J) :
   Separated (fun i => L (e i)) :=
 ⟨fun _ => h.nonzero _,fun j k i t eq =>
   (h.distinct (e j) (e k) i t eq).imp (fun h => e.injective h) id,
   fun _ _ ne => h.other _ _ (fun he => ne (e.injective he))⟩

end

/-! ## 30. Removing exceptional primes on a line -/

section
open Finset Twins

variable {I V: Type} [Fintype I] {p: I → ℕ} {r H n M: ℕ}

structure ShortTail (r H: ℕ) (p: I → ℕ) (n: ℕ): Prop where
 pos: 0 < n
 single: ∀ q ∈ rest p n, n.factorization q = 1
 large: ∀ q ∈ rest p n, H < q
 small: (rest p n).card < limit r

lemma ShortTail.down {k: ℕ} (h: ShortTail r H p (k*n)) (known: Known p k) :
   ShortTail r H p n := by
 have a := Nat.pos_of_dvd_of_pos (dvd_mul_right k n) h.pos
 have b := Nat.pos_of_dvd_of_pos (dvd_mul_left n k) h.pos
 have e: rest p (k*n) = rest p n := by rw [rest_mul a b,rest_known known,empty_union]
 refine ⟨b,?_,by rw [← e]; exact h.large,by rw [← e]; exact h.small⟩
 intro q hq
 have eq := h.single q (e.symm ▸ hq)
 rwa [Nat.factorization_mul a.ne' b.ne',Finsupp.add_apply,known.off (mem_rest.mp hq).2,
   zero_add] at eq

lemma int_level {q: ℕ} (pr: q.Prime) {x: ℤ} (nz: x ≠ 0) :
   Level q (x.natAbs.factorization q) x := by
 simpa only [Level,Int.dvd_natAbs] using Level.of_nat pr (Int.natAbs_pos.mpr nz)

variable [Fintype V]

lemma translate (pr: Primes p) (cover: Covers p r) (card: Fintype.card V ≤ 2^r)
   (c: V → ℤ) (nz: ∀ v, c v ≠ 0) (pm: 0 < M) (km: Known p M) (H: ℕ) :
   ∃ n: ℕ, M ∣ n ∧ ∀ v, ShortTail r H p ((n:ℤ)+c v).natAbs := by
 let a := fun i v => (c v).natAbs.factorization (p i)
 have loc (i v): Level (p i) (a i v) (0+c v) := by
   rw [zero_add];exact int_level (pr.prime i) (nz v)
 obtain ⟨n,f,pn,hn,hf⟩ := prescribe_fixed pr rfl card cover c a (fun _ => 0)
   (fun i => M.factorization (p i)) loc 0 H
 refine ⟨n,known_divides km pm pn ?_,?_⟩
 · intro i
   apply ((pr.prime i).pow_dvd_iff_le_factorization pn.ne').mp
   exact_mod_cast Int.modEq_zero_iff_dvd.mp (hn i)
 intro v
 obtain ⟨eq,profile,large⟩ := hf v
 rw [← eq]
 change ShortTail r H p (f v)
 refine ⟨profile.pos,profile.single,large,?_⟩
 have := profile.few
 unfold limit colours budget
 unfold colours at this
 omega

end

section
open Finset Twins

variable {I V: Type} {p: I → ℕ} {r H Q M: ℕ}

lemma Known.of_dvd (h: Known p M) (pos: 0 < M) {n: ℕ} (d: n ∣ M): Known p n :=
 fun q hq => h q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
   dvd_trans (Nat.dvd_of_mem_primeFactors hq) d,pos.ne'⟩)

variable [Fintype V]

def commonStep (A: V → ℤ) := ∏ v, (A v).natAbs

lemma steps (A: V → ℤ) (nz: ∀ v, A v ≠ 0) (kn: ∀ v, Known p (A v).natAbs) :
   ∃ M: ℕ, 0 < M ∧ Known p M ∧ ∀ v, ∃ c: ℤ,
     c ≠ 0 ∧ Known p c.natAbs ∧ c*A v = M := by
 let M := commonStep A
 have pos: 0 < M := prod_pos fun v _ => Int.natAbs_pos.mpr (nz v)
 have k: Known p M := by
   intro q hq
   obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp hq
   obtain ⟨v,_,dv⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
   exact kn v q (Nat.mem_primeFactors.mpr ⟨pp,dv,(Int.natAbs_pos.mpr (nz v)).ne'⟩)
 refine ⟨M,pos,k,?_⟩
 intro v
 have e: A v ∣ (M:ℤ) := Int.natAbs_dvd_natAbs.mp
   (dvd_prod_of_mem (fun w => (A w).natAbs) (mem_univ v))
 obtain ⟨c,h⟩ := e
 have a: c ≠ 0 := by
   intro z
   rw [z,mul_zero] at h
   exact pos.ne' (by exact_mod_cast h)
 have dc: c ∣ (M:ℤ) := h.symm ▸ dvd_mul_left _ _
 exact ⟨c,a,Known.of_dvd k pos (Int.natAbs_dvd_natAbs.mpr dc),(mul_comm ..).trans h.symm⟩

variable [Fintype I]

theorem line_sieve (pr: Primes p) (cover: Covers p r) (card: Fintype.card V ≤ 2^r)
   (A B: V → ℤ) (nz: ∀ v, A v ≠ 0) (kn: ∀ v, Known p (A v).natAbs)
   (nb: ∀ v, B v ≠ 0) (pq: 0 < Q) (kq: Known p Q) (H: ℕ) :
   ∃ t: ℤ, (Q:ℤ) ∣ t ∧ ∀ v, ShortTail r H p (B v + t*A v).natAbs := by
 obtain ⟨M,pm,km,g⟩ := steps A nz kn
 choose c nc kc eq using g
 obtain ⟨n,⟨w,e⟩,good⟩ := translate pr cover card (fun v => c v * B v)
   (fun v => mul_ne_zero (nc v) (nb v)) (Nat.mul_pos pm pq)
   (product_known km kq pm pq) H
 refine ⟨Q*(w:ℤ),dvd_mul_right ..,fun v => ?_⟩
 have u: (n:ℤ) + c v * B v = c v * (B v + Q*(w:ℤ)*A v) := by
   rw [e,Int.natCast_mul,Int.natCast_mul,← eq v]
   ring
 have x := good v
 rw [u,Int.natAbs_mul] at x
 exact x.down (kc v)

end

/-! ## 31. Affine evaluation on all planes -/

section
open Twins

abbrev Setting := Pt × ℤ

def along (X: Setting) (u: Pt) (t: ℤ): Setting := (X.1 + t • u,X.2)

structure Agree (r: ℤ) (X Y: Setting): Prop where
 top: Same r X.1 Y.1
 end': X.2 ≡ Y.2 [ZMOD r]

def Local (q: ℕ) (test: Setting → Prop) :=
 ∃ (X: Setting) (n: ℕ), ∀ Y, Agree ((q:ℤ)^n) Y X → test Y

lemma Agree.lower {a b: ℤ} {X Y: Setting} (e: Agree a X Y) (d: b ∣ a) :
   Agree b X Y := ⟨e.top.of_dvd d,e.end'.of_dvd d⟩

namespace Board

variable {P J: Type} (D: Board P J)

def eval (X: Setting) (v: D.Node) := dotP (D.head v) X.1 + D.third v * X.2

def vector (X: Setting) (a: P) := X.1 + X.2 • D.z a

def radius (m: ℕ) (X: Setting) (a: P) := (m:ℤ) * hex (D.vector X a)

def slope (u: Pt) (v: D.Node) := dotP (D.head v) u

lemma eval_at (X: Setting) (a: P) (j: J) (i: Role) :
   D.eval X (D.atRow a j i) = dotP (D.row j i) (D.vector X a) := by
 rw [vector,dotP_add,dotP_smul,mul_comm X.2]
 rfl

lemma vector_along (X: Setting) (u: Pt) (t: ℤ) (a: P) :
   D.vector (along X u t) a = D.vector X a + t • u := by
 exact add_right_comm _ _ _

lemma eval_along (X: Setting) (u: Pt) (t: ℤ) (v: D.Node) :
   D.eval (along X u t) v = D.eval X v + t*D.slope u v := by
 simp only [along,slope,eval,dotP_add,dotP_smul]
 exact add_right_comm _ _ _

variable {X Y: Setting} {r: ℤ}

lemma eval_eq (e: Agree r X Y) (v: D.Node) :
   D.eval X v ≡ D.eval Y v [ZMOD r] :=
 ((Same.refl _).dot e.top).add (e.end'.mul_left _)

lemma vector_eq (e: Agree r X Y) (a: P) :
   Same r (D.vector X a) (D.vector Y a) :=
 e.top.add ((Same.refl _).smul e.end')

lemma radius_eq (m: ℕ) (e: Agree r X Y) (a: P) :
   D.radius m X a ≡ D.radius m Y a [ZMOD r] :=
 (D.vector_eq e a).norm_eq.mul_left _

end Board

structure Frame {P J: Type} (D: Board P J) (m: ℕ) (L: J → Pt): Prop where
 pos: 0 < m
 common: ∀ j, hex (L j) = m
 row: ∀ j i, D.row j i = axisRow (L j) i
 apart: Separated L
 inject: Function.Injective D.z

end

section
open Finset Twins

def Tested {I: Type} (p: I → ℕ) (F: I → Setting → Prop) :=
 ∀ i, Local (p i) (F i)

lemma tested_join {I J: Type} {p: I → ℕ} {q: J → ℕ} {F: I → Setting → Prop}
   {G: J → Setting → Prop} (a: Tested p F) (b: Tested q G) :
   Tested (Sum.elim p q) (Sum.elim F G) := by
 rintro (i|j)
 · exact a i
 · exact b j

lemma place_all {I: Type} [Fintype I] {p: I → ℕ} {F: I → Setting → Prop}
   (pp: Primes p) (h: Tested p F) :
   ∃ (X: Setting) (Q: ℕ), 0 < Q ∧ Known p Q ∧
     ∀ t: ℤ, (Q:ℤ) ∣ t → ∀ u i, F i (along X u t) := by
 choose x n e using h
 let Q := ∏ i, p i ^ n i
 obtain ⟨a,ha⟩ := pp.place n (fun i => (x i).1.1)
 obtain ⟨b,hb⟩ := pp.place n (fun i => (x i).1.2)
 obtain ⟨c,hc⟩ := pp.place n (fun i => (x i).2)
 let v: Pt := (a,b)
 refine ⟨(v,c),Q,pp.prod_pos n,?_,?_⟩
 · exact fun q hq => pp.locate (b:=n) (Nat.prime_of_mem_primeFactors hq)
     (Nat.dvd_of_mem_primeFactors hq)
 intro t ht u i
 have dv: (p i:ℤ)^n i ∣ (Q:ℤ) := by
   rw [← Int.natCast_pow,Int.natCast_dvd_natCast]
   exact dvd_prod_of_mem (fun k => p k ^ n k) (mem_univ i)
 have z := (Same.refl u).smul (Int.modEq_zero_iff_dvd.mpr (dvd_trans dv ht))
 rw [zero_smul] at z
 have g: Same ((p i:ℤ)^n i) v (x i).1 := ⟨ha i,hb i⟩
 have j := g.add z
 rw [add_zero] at j
 exact e i _ ⟨j,hc i⟩

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}

lemma Frame.first (f: Frame D m L) (X: Setting) (a: P) (j: J) :
   D.eval X (D.net.fst a j) = (rot (L j) (D.vector X a)).1 := by
 change D.eval X (D.atRow a j 0) = _
 rw [D.eval_at,f.row,read_rot];rfl

lemma Frame.second (f: Frame D m L) (X: Setting) (a: P) (j: J) :
   D.eval X (D.net.snd a j) = (rot (L j) (D.vector X a)).2 := by
 change D.eval X (D.atRow a j 1) = _
 rw [D.eval_at,f.row,read_rot];rfl

lemma Frame.third (f: Frame D m L) (X: Setting) (a: P) (j: J) :
   D.eval X (D.net.add a j) = D.eval X (D.net.fst a j) + D.eval X (D.net.snd a j) := by
 rw [f.first,f.second]
 change D.eval X (D.atRow a j 2) = _
 rw [D.eval_at,f.row,read_rot];rfl

lemma Frame.rad (f: Frame D m L) (X: Setting) (a: P) (j: J) :
   D.radius m X a = D.eval X (D.net.fst a j)^2 +
     D.eval X (D.net.fst a j)*D.eval X (D.net.snd a j) + D.eval X (D.net.snd a j)^2 := by
 rw [f.first,f.second,Board.radius,← f.common j,← hex_mul]
 rfl

end

section
open Filter

lemma late_linear (a b c: ℤ) (h: b = 0 → a ≠ c) :
   ∀ᶠ n: ℕ in atTop, a+(n:ℤ)*b ≠ c := by
 filter_upwards [eventually_gt_atTop (c-a).natAbs] with n hn
 intro e
 have eq: c-a = n*b := by omega
 have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (show (n:ℤ) ∣ c-a from ⟨b,eq⟩)
   (by simpa using hn)
 have pn: (n:ℤ) ≠ 0 := by omega
 exact h (mul_eq_zero.mp (eq.symm.trans z) |>.resolve_left pn) (by omega)

lemma late_quadratic (a b c: ℤ) (h: c ≠ 0) :
   ∀ᶠ n: ℕ in atTop, a+(n:ℤ)*(b+n*c) ≠ 0 := by
 filter_upwards [eventually_gt_atTop a.natAbs,late_linear b c 0 (fun z => (h z).elim)]
   with n hn he
 intro e
 have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (show (n:ℤ) ∣ a from
   ⟨-(b+n*c),by rw [mul_neg];omega⟩) (by simpa using hn)
 exact (mul_ne_zero (by omega: (n:ℤ) ≠ 0) he) (by omega)

lemma hex_pos {x: Pt} (h: x ≠ 0): 0 < hex x := by
 have g: x.1 ≠ 0 ∨ x.2 ≠ 0 := by
   by_contra! t
   exact h (Prod.ext t.1 t.2)
 unfold hex
 rcases g with u|u <;> nlinarith [sq_pos_of_ne_zero u,sq_nonneg (x.1+x.2)]

lemma hex_nn (x: Pt): 0 ≤ hex x := by
 by_cases h: x = 0
 · subst x;decide
 · exact (hex_pos h).le

lemma far_hex {m: ℕ} (pm: 0 < m) (x y: Pt) (hy: y ≠ 0) (c: ℤ) :
   ∀ᶠ n: ℕ in atTop, (m:ℤ)*hex (x + (n:ℤ) • y) ≠ c := by
 let b := (m:ℤ)*(2*x.1*y.1+x.1*y.2+x.2*y.1+2*x.2*y.2)
 have ne: (m:ℤ)*hex y ≠ 0 :=
   (mul_pos (by exact_mod_cast pm) (hex_pos hy)).ne'
 filter_upwards [late_quadratic (m*hex x-c) b _ ne] with n hn
 intro e
 apply hn
 rw [← e]
 simp only [b,hex,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
   zsmul_eq_mul (α:=ℤ),Int.cast_id]
 ring

lemma eventually_unit {x: ℤ} (h: x ≠ 0): ∀ᶠ q: ℕ in atTop, ¬(q:ℤ) ∣ x :=
 (eventually_gt_atTop x.natAbs).mono fun _ hn => small_unit h hn

end

/-! ## 32. Isolating a single row -/

section
open Filter

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}

namespace Frame

lemma row_ne (f: Frame D m L) (j: J) (i: Role): D.row j i ≠ 0 := by
 let t: Role := if i = 0 then 1 else 0
 have ne: i ≠ t := by unfold t; split <;> simp_all
 intro e
 apply ne
 apply (f.apart.distinct j j i t _).2
 rw [← f.row,e]
 simp [detP,dotP,perpP]

lemma head_ne (f: Frame D m L) (v: D.Node): D.head v ≠ 0 := f.row_ne _ _

lemma same_row (f: Frame D m L) {v w: D.Node} (e: dotP (D.head w) (perpP (D.head v)) = 0) :
   D.tag v = D.tag w ∧ D.role v = D.role w := by
 unfold Board.head at e
 rw [f.row,f.row] at e
 apply f.apart.distinct
 unfold detP
 rwa [show ∀ a b, dotP a b = dotP b a by intros;unfold dotP;ring]

lemma direction [Fintype J] (f: Frame D m L) :
   ∃ u, ∀ j i, dotP (D.row j i) u ≠ 0 := by
 have h: ∀ᶠ n: ℕ in atTop, ∀ j i, dotP (D.row j i) (1,n) ≠ 0 := by
   refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
   have nz: (D.row j i).2 = 0 → (D.row j i).1 ≠ 0 := fun e a => f.row_ne j i (Prod.ext a e)
   simpa only [dotP,mul_one,mul_comm (D.row j i).2] using late_linear _ _ _ nz
 obtain ⟨n,hn⟩ := h.exists
 exact ⟨_,hn⟩

lemma anchor (f: Frame D m L) (v: D.Node) :
   ∃ (X: Setting) (d: Pt), X.2 ≠ 0 ∧ D.eval X v = 0 ∧ D.slope d v ≠ 0 := by
 rcases ne_or_eq (D.head v).1 0 with h|h
 · exact ⟨((-(D.third v),0),(D.head v).1),(1,0),h,
     by simp [Board.eval,dotP,mul_comm],by simpa [Board.slope,dotP] using h⟩
 have k: (D.head v).2 ≠ 0 := fun e => f.head_ne v (Prod.ext h e)
 exact ⟨((0,-(D.third v)),(D.head v).2),(0,1),k,
   by simp [Board.eval,dotP,mul_comm],by simpa [Board.slope,dotP] using k⟩

end Frame
end

section
open Filter Twins

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}
variable {X: Setting} {v w: D.Node}

lemma Frame.nearby (f: Frame D m L) (h: X.2 ≠ 0) (hv: D.eval X v = 0) (ne: w ≠ v) :
   ∀ᶠ n: ℕ in atTop, D.eval (along X (perpP (D.head v)) n) w ≠ 0 := by
 simp only [Board.eval_along]
 apply late_linear
 intro same hw
 obtain ⟨e,t⟩ := f.same_row (v:=v) (w:=w) same
 have he: D.head v = D.head w := by rw [Board.head,e,t];rfl
 apply ne
 apply D.ext e.symm t.symm
 unfold Board.eval at hv hw
 rw [he] at hv
 exact mul_right_cancel₀ h (by omega)

lemma Frame.one_zero [Fintype P] [Fintype J] (f: Frame D m L) (v: D.Node) :
   ∃ (Y: Setting) (d: Pt), D.eval Y v = 0 ∧ D.slope d v ≠ 0 ∧
     (∀ w, w ≠ v → D.eval Y w ≠ 0) ∧ ∀ a, D.radius m Y a ≠ 0 := by
 obtain ⟨X,d,h,hv,hd⟩ := f.anchor v
 let u := perpP (D.head v)
 have hu: u ≠ 0 := by
   intro e
   apply f.head_ne v
   exact Prod.ext (congrArg Prod.snd e) (by simpa [u,perpP] using congrArg Prod.fst e)
 have ha: ∀ᶠ n: ℕ in atTop, ∀ a, D.radius m (along X u n) a ≠ 0 := by
   refine eventually_all.mpr fun a => ?_
   simp only [Board.radius,Board.vector_along]
   exact far_hex f.pos _ _ hu _
 have hw: ∀ᶠ n: ℕ in atTop, ∀ w, w ≠ v → D.eval (along X u n) w ≠ 0 := by
   refine eventually_all.mpr fun w => ?_
   by_cases e: w = v
   · exact Eventually.of_forall fun _ k => (k e).elim
   exact (f.nearby h hv e).mono fun _ hn _ => hn
 obtain ⟨n,g,j⟩ := (hw.and ha).exists
 exact ⟨along X u n,d,by simp [Board.eval_along,Board.slope,u,hv,dotP_perp],hd,g,j⟩

lemma along_same {r t: ℤ} (hr: r ∣ t) (X: Setting) (u: Pt) :
   Agree r (along X u t) X := by
 have e := (Same.refl X.1).add ((Same.refl u).smul (Int.modEq_zero_iff_dvd.mpr hr))
 rw [zero_smul,add_zero] at e
 exact ⟨e,.refl _⟩

end

section
open Filter Twins

structure Solo {P J: Type} (D: Board P J) (m: ℕ) (v: D.Node) (q: ℕ) (X: Setting): Prop where
 one: Level q 1 (D.eval X v)
 other: ∀ w, w ≠ v → ¬(q:ℤ) ∣ D.eval X w
 norms: ∀ a, ¬(q:ℤ) ∣ D.radius m X a

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}

lemma Solo.localize {X: Setting} {v: D.Node} {q: ℕ} (h: Solo D m v q X) :
   Local q (Solo D m v q) := by
 refine ⟨X,2,fun Y e => ⟨h.one.transfer (D.eval_eq e v) (by decide),?_,?_⟩⟩
 · intro w ne dv
   exact h.other w ne ((D.eval_eq (e.lower (dvd_pow_self _ (by decide: 2 ≠ 0))) w).dvd_iff.mp dv)
 · intro a dv
   exact h.norms a ((D.radius_eq m (e.lower (dvd_pow_self _ (by decide: 2 ≠ 0))) a).dvd_iff.mp dv)

lemma Frame.make_solo [Fintype P] [Fintype J] (f: Frame D m L) (v: D.Node) :
   ∀ᶠ q: ℕ in atTop, Local q (Solo D m v q) := by
 obtain ⟨X,d,hv,hd,other,norms⟩ := f.one_zero v
 have hw: ∀ᶠ q: ℕ in atTop, ∀ w, w ≠ v → ¬(q:ℤ) ∣ D.eval X w := by
   refine eventually_all.mpr fun w => ?_
   by_cases ne: w = v
   · exact Eventually.of_forall fun _ h => (h ne).elim
   exact (eventually_unit (other w ne)).mono fun _ g _ => g
 have ha := eventually_all.mpr (fun a => eventually_unit (norms a))
 filter_upwards [eventually_gt_atTop 0,eventually_unit hd,hw,ha] with q pq nq wq aq
 have e := along_same (dvd_refl (q:ℤ)) X d
 apply Solo.localize (X:=along X d q)
 refine ⟨?_,fun w ne dv => wq w ne ((D.eval_eq e w).dvd_iff.mp dv),
   fun a dv => aq a ((D.radius_eq m e a).dvd_iff.mp dv)⟩
 rw [D.eval_along,hv,zero_add]
 exact Level.of_eq (by rw [pow_one]) pq nq

end

/-! ## 33. Isolating a pair -/

section
open Filter

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}

namespace Frame
variable (g: Frame D m L)

def focus (D: Board P J) (L: J → Pt) (a: P) (j: J) (n: ℤ): Setting :=
 (keyPt (L j) - n • D.z a,n)

lemma shift (a p: P) (j: J) (n: ℤ) :
   D.vector (focus D L a j n) p = keyPt (L j) + n • (D.z p-D.z a) := by
 simp only [Board.vector,focus,smul_sub]
 abel

lemma center (a: P) (j: J) (n: ℤ) :
   D.vector (focus D L a j n) a = keyPt (L j) := by simp [shift]

lemma entry (a: P) (j: J) (n: ℤ) (v: D.Node) :
   D.eval (focus D L a j n) v = dotP (D.head v) (keyPt (L j)) +
     n*(D.third v - dotP (D.head v) (D.z a)) := by
 simp only [Board.eval,focus,sub_eq_add_neg,dotP_add]
 have e (x y: Pt): dotP x (-y) = -dotP x y := by simp [dotP,add_comm]
 rw [e,dotP_smul]
 ring

include g

lemma hits (a: P) (j: J) (n: ℤ) :
   D.eval (focus D L a j n) (D.net.fst a j) = m ∧
   D.eval (focus D L a j n) (D.net.snd a j) = m ∧
   D.radius m (focus D L a j n) a = 3*(m:ℤ)^2 := by
 rw [g.rad _ _ j,g.first,g.second,center,key_id,g.common]
 simp only [true_and]
 ring

lemma plane_other {a: P} {j: J} {v: D.Node} (nf: v ≠ D.net.fst a j)
   (ns: v ≠ D.net.snd a j) (e: D.third v - dotP (D.head v) (D.z a) = 0) :
   clearOf (dotP (D.head v) (keyPt (L j))) m := by
 have eq: v = D.atRow a (D.tag v) (D.role v) := D.ext rfl rfl (sub_eq_zero.mp e)
 by_cases h: j = D.tag v
 · have nf': D.role v ≠ 0 := by intro u;rw [← h,u] at eq;exact nf eq
   have ns': D.role v ≠ 1 := by intro u;rw [← h,u] at eq;exact ns eq
   have t: D.role v = 2 := (by decide: ∀ i: Role, i ≠ 0 → i ≠ 1 → i = 2) _ nf' ns'
   rw [Board.head,← h,t,g.row,read_rot,key_id,g.common]
   change clearOf ((m:ℤ)+m) m
   have p := g.pos
   unfold clearOf
   omega
 · rw [Board.head,g.row,← g.common j]
   exact g.apart.other j _ h _

end Frame
end

section
open Filter

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}

def Omitted (D: Board P J) (a: P) (j: J) (v: D.Node) :=
 v ≠ D.net.fst a j ∧ v ≠ D.net.snd a j

structure Clear (D: Board P J) (m: ℕ) (a: P) (j: J) (X: Setting)
   (ok: ℤ → Prop): Prop where
 row: ∀ v, Omitted D a j v → ok (D.eval X v) ∧ ok ((m:ℤ)^2 - D.eval X v ^ 2)
 norm: ∀ b, ok (D.radius m X b) ∧ ok ((m:ℤ)^2 - D.radius m X b) ∧
   (b ≠ a → ok (3*(m:ℤ)^2-D.radius m X b))

namespace Frame

variable (g: Frame D m L)
include g

lemma away_row (a: P) (j: J) (v: D.Node) :
   ∀ᶠ n: ℕ in atTop, Omitted D a j v → D.eval (focus D L a j n) v ≠ 0 ∧
     (m:ℤ)^2 - D.eval (focus D L a j n) v^2 ≠ 0 := by
 by_cases h: Omitted D a j v
 swap
 · exact Eventually.of_forall fun _ e => (h e).elim
 have z := g.plane_other h.1 h.2
 filter_upwards [late_linear _ _ _ (fun e => (z e).1),
   late_linear _ _ _ (fun e => (z e).2.1),late_linear _ _ _ (fun e => (z e).2.2)]
   with n t u w
 intro _
 rw [entry]
 refine ⟨t,?_⟩
 rw [sq_sub_sq]
 exact mul_ne_zero (fun e => w (by omega)) (fun e => u (by omega))

lemma away_norm (a: P) (j: J) (b: P) :
   ∀ᶠ n: ℕ in atTop, D.radius m (focus D L a j n) b ≠ 0 ∧
     (m:ℤ)^2 - D.radius m (focus D L a j n) b ≠ 0 ∧
     (b ≠ a → 3*(m:ℤ)^2 - D.radius m (focus D L a j n) b ≠ 0) := by
 rcases eq_or_ne b a with rfl|ne
 · apply Eventually.of_forall
   intro n
   rw [(g.hits _ _ _).2.2]
   have p: 0 < (m:ℤ)^2 := by have := g.pos;positivity
   exact ⟨by omega,by omega,fun h => (h rfl).elim⟩
 have h := far_hex g.pos (keyPt (L j)) (D.z b-D.z a) (sub_ne_zero.mpr (g.inject.ne ne))
 filter_upwards [h 0,h ((m:ℤ)^2),h (3*(m:ℤ)^2)] with n hn hm ht
 rw [Board.radius,shift]
 exact ⟨hn,sub_ne_zero.mpr (Ne.symm hm),fun _ => sub_ne_zero.mpr (Ne.symm ht)⟩

lemma focus_choice [Fintype P] [Fintype J] (a: P) (j: J) :
   ∃ X, D.eval X (D.net.fst a j) = m ∧ D.eval X (D.net.snd a j) = m ∧
     D.radius m X a = 3*(m:ℤ)^2 ∧ Clear D m a j X (· ≠ 0) := by
 obtain ⟨n,rows,norms⟩ := ((eventually_all.mpr (g.away_row a j)).and
   (eventually_all.mpr (g.away_norm a j))).exists
 obtain ⟨p,q,r⟩ := g.hits a j n
 exact ⟨_,p,q,r,rows,norms⟩

end Frame
end

section
open Filter Twins

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}
variable {X Y: Setting} {a: P} {j: J}

lemma Clear.eventually [Fintype P] [Fintype J] (h: Clear D m a j X (· ≠ 0)) :
   ∀ᶠ q: ℕ in atTop, Clear D m a j X (fun z => ¬(q:ℤ) ∣ z) := by
 have r: ∀ᶠ q: ℕ in atTop, ∀ v, Omitted D a j v →
     ¬(q:ℤ) ∣ D.eval X v ∧ ¬(q:ℤ) ∣ (m:ℤ)^2 - D.eval X v^2 := by
   apply eventually_all.mpr
   intro v
   by_cases g: Omitted D a j v
   · exact ((eventually_unit (h.row v g).1).and (eventually_unit (h.row v g).2)).mono
       (fun _ t _ => t)
   · exact Eventually.of_forall fun _ e => (g e).elim
 have n: ∀ᶠ q: ℕ in atTop, ∀ b, ¬(q:ℤ) ∣ D.radius m X b ∧
     ¬(q:ℤ) ∣ (m:ℤ)^2-D.radius m X b ∧ (b ≠ a → ¬(q:ℤ) ∣ 3*(m:ℤ)^2-D.radius m X b) := by
   apply eventually_all.mpr
   intro b
   obtain ⟨e,f,g⟩ := h.norm b
   rw [eventually_and,eventually_and]
   refine ⟨eventually_unit e,eventually_unit f,?_⟩
   by_cases ne: b ≠ a
   · exact (eventually_unit (g ne)).mono fun _ t _ => t
   · exact Eventually.of_forall fun _ e => (ne e).elim
 exact (r.and n).mono fun _ g => ⟨g.1,g.2⟩

lemma scaled_eval (D: Board P J) (X: Setting) (v: D.Node) (n: ℤ) :
   D.eval (n • X) v = n * D.eval X v := by
 simp only [Board.eval,Prod.smul_fst,Prod.smul_snd,dotP_smul,zsmul_eq_mul (α:=ℤ),Int.cast_id]
 ring

lemma scaled_radius (D: Board P J) (m: ℕ) (X: Setting) (a: P) (n: ℤ) :
   D.radius m (n • X) a = n^2 * D.radius m X a := by
 have h: D.vector (n • X) a = n • D.vector X a := by
   simp only [Board.vector,Prod.smul_fst,Prod.smul_snd,smul_add,smul_smul,zsmul_eq_mul (α:=ℤ),
     Int.cast_id]
 rw [Board.radius,h,Board.radius]
 simp only [hex,Prod.smul_fst,Prod.smul_snd,zsmul_eq_mul (α:=ℤ),Int.cast_id]
 ring

lemma scaled_adj {r u t: ℤ} (h: u*t ≡ 1 [ZMOD r]) (e: Agree r Y X) :
   Agree r (u • t • Y) X := by
 have k := (Same.refl Y.1).smul h
 rw [one_smul] at k
 have z := h.mul_right Y.2
 rw [one_mul] at z
 rw [smul_smul]
 exact ⟨k.trans e.top,z.trans e.end'⟩

end

section
open Filter Twins

structure PairTest {P J: Type} (D: Board P J) (m: ℕ) (a: P) (j: J)
   (q: ℕ) (X: Setting): Prop where
 fst: D.eval X (D.net.fst a j) ≡ 1+(q:ℤ)^6 [ZMOD (q:ℤ)^8]
 snd: D.eval X (D.net.snd a j) ≡ 1+(q:ℤ)^7 [ZMOD (q:ℤ)^8]
 row: ∀ v, Omitted D a j v → ¬(q:ℤ) ∣ D.eval X v ∧ ¬(q:ℤ) ∣ 1-D.eval X v^2
 norm: ∀ b, ¬(q:ℤ) ∣ D.radius m X b ∧ ¬(q:ℤ) ∣ 1-D.radius m X b
 diff: ∀ b, b ≠ a → D.radius m X a ≠ D.radius m X b

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}
variable {X Y: Setting} {a: P} {j: J} {q: ℕ}

lemma unscale {x y r t: ℤ} (e: t*x ≡ y [ZMOD r]) (ny: ¬ r ∣ y): ¬r ∣ x :=
 fun d => ny (e.dvd_iff.mp (dvd_mul_of_dvd_right d _))

lemma prepare_pair (h: Clear D m a j X (fun z => ¬(q:ℤ) ∣ z))
   (ha: D.radius m X a = 3*(m:ℤ)^2)
   (g: Agree q ((m:ℤ) • Y) X)
   (fr: D.eval Y (D.net.fst a j) ≡ 1+(q:ℤ)^6 [ZMOD (q:ℤ)^8])
   (sr: D.eval Y (D.net.snd a j) ≡ 1+(q:ℤ)^7 [ZMOD (q:ℤ)^8]) :
   PairTest D m a j q Y := by
 have n (b): (m:ℤ)^2 * D.radius m Y b ≡ D.radius m X b [ZMOD q] := by
   rw [← scaled_radius]
   exact D.radius_eq m g b
 refine ⟨fr,sr,?_,?_,?_⟩
 · intro v ne
   have e := D.eval_eq g v
   rw [scaled_eval] at e
   refine ⟨unscale e (h.row v ne).1,?_⟩
   apply unscale (t:=(m:ℤ)^2) _ (h.row v ne).2
   rw [mul_sub,mul_one,← mul_pow]
   exact (Int.ModEq.refl _).sub (e.pow 2)
 · intro b
   refine ⟨unscale (n b) (h.norm b).1,?_⟩
   apply unscale (t:=(m:ℤ)^2) _ (h.norm b).2.1
   rw [mul_sub,mul_one]
   exact (Int.ModEq.refl _).sub (n b)
 · intro b ne e
   have u := n a
   rw [ha,e] at u
   exact (h.norm b).2.2 ne (Int.modEq_iff_dvd.mp ((n b).symm.trans u))

lemma PairTest.localize {Z: Setting} (h: Clear D m a j X (fun z => ¬(q:ℤ) ∣ z))
   (ha: D.radius m X a = 3*(m:ℤ)^2)
   (e: Agree q ((m:ℤ) • Z) X)
   (fr: D.eval Z (D.net.fst a j) ≡ 1+(q:ℤ)^6 [ZMOD (q:ℤ)^8])
   (sr: D.eval Z (D.net.snd a j) ≡ 1+(q:ℤ)^7 [ZMOD (q:ℤ)^8]) :
   Local q (PairTest D m a j q) := by
 refine ⟨Z,8,fun Y g => prepare_pair h ha ?_ ((D.eval_eq g _).trans fr)
   ((D.eval_eq g _).trans sr)⟩
 have low := g.lower (dvd_pow_self _ (by decide: 8 ≠ 0))
 exact ⟨(low.top.smul (Int.ModEq.refl (m:ℤ))).trans e.top,(low.end'.mul_left _).trans e.end'⟩

end

section
open Filter Twins

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}
variable {a: P} {j: J} {X: Setting} {q: ℕ}

lemma Frame.correct_both (f: Frame D m L) (fr: D.eval X (D.net.fst a j) = m)
   (sr: D.eval X (D.net.snd a j) = m) (q: ℕ) :
   ∃ T: Setting, Agree q T X ∧
     D.eval T (D.net.fst a j) = m*(1+(q:ℤ)^6) ∧ D.eval T (D.net.snd a j) = m*(1+(q:ℤ)^7) := by
 let z: Pt := ((q:ℤ)^5,(q:ℤ)^6)
 let u := rot (reflectP (L j)) z
 have e: rot (L j) u = (m:ℤ) • z := by rw [show u = rot (reflectP (L j)) z from rfl,rot_inverse,f.common]
 refine ⟨along X u q,along_same (dvd_refl _) _ _,?_⟩
 rw [f.first] at fr
 rw [f.second] at sr
 rw [f.first,f.second,D.vector_along,rot_add,rot_smul,e]
 simp only [Prod.fst_add,Prod.snd_add,fr,sr,z,Prod.smul_fst,Prod.smul_snd,
   zsmul_eq_mul (α:=ℤ),Int.cast_id]
 constructor <;> ring

lemma Frame.try_pair [Fintype P] [Fintype J] (f: Frame D m L) (a: P) (j: J) :
   ∀ᶠ q: ℕ in atTop, q.Prime → Local q (PairTest D m a j q) := by
 obtain ⟨x,hx,hy,hz,clear⟩ := f.focus_choice a j
 filter_upwards [clear.eventually,eventually_gt_atTop m] with q hq b
 intro pp
 have nm := small_does_not_divide f.pos b
 obtain ⟨t,ht⟩ := solve_pow pp nm 8 1
 obtain ⟨T,he,hf,hs⟩ := f.correct_both hx hy q
 have inv := ht.of_dvd (dvd_pow_self _ (by decide: 8 ≠ 0))
 rw [mul_comm] at inv
 apply PairTest.localize hq hz (scaled_adj inv he)
 · rw [scaled_eval,hf,← mul_assoc]
   simpa only [one_mul] using ht.mul_right (1+(q:ℤ)^6)
 · rw [scaled_eval,hs,← mul_assoc]
   simpa only [one_mul] using ht.mul_right (1+(q:ℤ)^7)

end

section
open Twins

lemma near_one {q k: ℕ} {x: ℤ} (big: 2 < q) (p: 0 < k) (lt: k < 8)
   (e: x ≡ 1+(q:ℤ)^k [ZMOD (q:ℤ)^8]): ¬(q:ℤ) ∣ x ∧ Level q k (1-x^2) := by
 have d := dvd_pow_self (q:ℤ) p.ne'
 constructor
 · intro t
   have u := (e.of_dvd (dvd_pow_self _ (by decide: 8 ≠ 0))).dvd_iff.mp t
   exact small_unit (x:=1) (by decide) ((show (1:ℤ).natAbs ≤ 2 by decide).trans_lt big)
     ((dvd_add_left d).mp u)
 apply Level.transfer _ ((Int.ModEq.refl _).sub (e.pow 2)) lt
 apply Level.of_eq (y:=-(2+(q:ℤ)^k)) (by ring) (by omega)
 rw [dvd_neg,dvd_add_left d]
 exact small_unit (by decide) big

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}

lemma PairTest.levels [DecidableEq D.Node] {a: P} {j: J} {q: ℕ} {X: Setting}
   (t: PairTest D m a j q X) (big: 2 < q) (v: D.Node) :
   ¬(q:ℤ) ∣ D.eval X v ∧ Level q (raised D.net (a,j) v) (1-D.eval X v^2) := by
 unfold raised
 dsimp only
 split
 · rename_i e
   subst v
   exact near_one big (by decide) (by decide) t.fst
 next a1 =>
   split
   · rename_i e
     subst v
     exact near_one big (by decide) (by decide) t.snd
   next a2 =>
     have h := t.row v ⟨a1,a2⟩
     exact ⟨h.1,Level.iff_zero.mpr h.2⟩

end

/-! ## 34. Pruning pairs of words at ordinary primes -/

section
open LocalCube Twins

def CleanTag (q: ℕ) (x u: Pt) :=
 ¬Same q (rot u x) 0 ∧ ∀ i, ¬(q:ℤ)^2 ∣ dotP (axisRow u i) x

lemma clean_of_unit {q: ℕ} {x u: Pt} (h: ∀ i, ¬(q:ℤ) ∣ dotP (axisRow u i) x) :
   CleanTag q x u := by
 constructor
 · intro e
   apply h 0
   rw [read_rot]
   exact Int.modEq_zero_iff_dvd.mp e.fst
 intro i g
 exact h i (dvd_trans (dvd_pow_self _ (by decide: 2 ≠ 0)) g)

variable {d: ℕ} {C: Atlas (Fin d)} {f: Fac d → ℕ}
variable {q: ℕ}

lemma Picked.at_factor (hf: Picked C f) (ok: Columns d C) (h: Long d)
   (pp: q.Prime) (ne: q ≠ 7) (dv: q ∣ commonNorm f) (j: Letter d) :
   CleanTag q (1,0) (axisMult f j) := by
 have g := hf.norm_large ok pp ne dv
 have big: 2401 < q := (le_trans (by decide) (h.power (by decide))).trans_lt g
 have n: (q:ℤ) ∣ hex (axisMult f j) := by rw [total_norm];exact_mod_cast dv
 apply clean_of_unit
 intro i
 rw [read_rot,rot_comm,rot_one]
 exact null_hex pp n (hf.primitive pp big j) i

lemma CleanTag.shared {u: Pt} (pp: q.Prime) (ne: q ≠ 7)
   (eq: Same ((q:ℤ)^3) u sharedUnit): CleanTag q (keyPt sharedUnit) u := by
 have g := eq.rot_eq (Same.refl (keyPt sharedUnit))
 rw [key_id,shared_norm] at g
 have n: ¬(q:ℤ) ∣ (7:ℤ)^6 := by
   intro t
   have d := (Nat.prime_iff_prime_int.mp pp).dvd_of_dvd_pow t
   exact ne ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp (by exact_mod_cast d))
 constructor
 · intro e
   have z := (g.fst.of_dvd (dvd_pow_self _ (by decide: 3 ≠ 0))).symm.trans e.fst
   exact n (Int.modEq_zero_iff_dvd.mp z)
 intro i t
 rw [read_rot] at t
 have u := ((g.read_eq i).of_dvd (pow_dvd_pow _ (by decide: 2 ≤ 3))).dvd_iff.mp t
 unfold readP at u
 split at u
 · exact n (dvd_trans (dvd_pow_self _ (by decide: 2 ≠ 0)) u)
 split at u
 · exact n (dvd_trans (dvd_pow_self _ (by decide: 2 ≠ 0)) u)
 rw [← two_mul] at u
 have a := (rel_int pp n).pow_left.dvd_of_dvd_mul_right u
 have b: q^2 ∣ 2 := by exact_mod_cast a
 exact (by have := pp.two_le; nlinarith [Nat.le_of_dvd (by decide: 0 < 2) b]: False)

end

section
open Finset

lemma dual_hex (u: Pt) (i: Role) :
   hex u = (axisRow u i).1^2 - (axisRow u i).1*(axisRow u i).2 + (axisRow u i).2^2 := by
 fin_cases i <;> norm_num [axisRow,hex] <;> ring

variable {q: ℕ} {u: Pt}

lemma bad_slope (pp: q.Prime) (nd: ¬(q:ℤ) ∣ hex u) (i: Role) :
   #{t ∈ range (q*q) | (q:ℤ)^2 ∣ dotP (axisRow u i) (1,(t:ℕ))} ≤ 1 := by
 let v := axisRow u i
 apply card_le_one.mpr
 intro a ha b hb
 obtain ⟨ra,ea⟩ := mem_filter.mp ha
 obtain ⟨rb,eb⟩ := mem_filter.mp hb
 change (q:ℤ)^2 ∣ v.1*1 + v.2*a at ea
 change (q:ℤ)^2 ∣ v.1*1 + v.2*b at eb
 rw [mul_one] at ea eb
 have ok: ¬(q:ℤ) ∣ v.2 := by
   intro h
   have t := dvd_trans (dvd_pow_self _ (by decide: 2 ≠ 0)) ea
   have l := (dvd_add_left (dvd_mul_of_dvd_left h (a:ℤ))).mp t
   exact nd (by rw [dual_hex u i]
                exact dvd_add (dvd_sub (dvd_pow l (by decide: 2 ≠ 0))
                  (dvd_mul_of_dvd_left l _)) (dvd_pow h (by decide: 2 ≠ 0)))
 have e := cancel_pow pp ok (Int.ModEq.add_left_cancel' _ ((Int.modEq_zero_iff_dvd.mpr ea).trans
   (Int.modEq_zero_iff_dvd.mpr eb).symm))
 rw [sq,← Int.natCast_mul,Int.natCast_modEq_iff] at e
 exact e.eq_of_lt_of_lt (mem_range.mp ra) (mem_range.mp rb)

end

section
open Finset

abbrev Words (d: ℕ) := Fin d → Bool
lemma words_card (d: ℕ): Fintype.card (Words d) = 2^d := by
 unfold Words
 rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

variable {d q: ℕ} {f: Fac d → ℕ}
def obstruction (f: Fac d → ℕ) (q: ℕ) (w: Words d) (t: ℕ): Prop :=
 ∃ i: Axis, (q:ℤ)^2 ∣ dotP (axisRow (axisMult f (w,i.1)) i.2) (1,t)

lemma obstruction_bound (pp: q.Prime) (nd: ¬q ∣ commonNorm f) (w: Words d) :
   ∃ S: Finset ℕ, #S ≤ 6 ∧ ∀ t < q*q, obstruction f q w t → t ∈ S := by
 classical
 let g (i: Axis) := {t ∈ range (q*q) |
   (q:ℤ)^2 ∣ dotP (axisRow (axisMult f (w,i.1)) i.2) (1,(t:ℕ))}
 refine ⟨univ.biUnion g,card_biUnion_le.trans ?_,?_⟩
 · calc
     _ ≤ ∑ _i: Axis, (1:ℕ) := by
       apply sum_le_sum
       intro i _
       exact bad_slope pp (u:=axisMult f (w,i.1)) (by rw [total_norm];exact_mod_cast nd) i.2
     _ = 6 := by simp
 rintro t ht ⟨i,e⟩
 exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_range.mpr ht,e⟩⟩

lemma few_bad (pp: q.Prime) (nd: ¬q ∣ commonNorm f) :
   ∃ t: ℕ, ∃ s: Finset (Words d), #s ≤ (6*2^d)/(q*q) ∧ ∀ w ∉ s, ¬obstruction f q w t := by
 classical
 let bad: ℕ → Finset (Words d) := fun t => {w: Words d | obstruction f q w t}
 have bound: ∑ t ∈ range (q*q), #(bad t) ≤ 6*2^d := by
   simp only [bad,card_filter]
   rw [sum_comm,mul_comm,← words_card,← card_univ]
   apply le_trans (sum_le_card_nsmul _ _ 6 ?_) (by simp [mul_comm])
   intro w _
   obtain ⟨s,hs,h⟩ := obstruction_bound pp nd w
   rw [← card_filter]
   exact (card_le_card (fun t ht => h t (mem_range.mp (mem_filter.mp ht).1)
     (mem_filter.mp ht).2)).trans hs
 have pos := Nat.mul_pos pp.pos pp.pos
 obtain ⟨t,_,m⟩ := exists_min_image (range (q*q)) (fun t => #(bad t)) (nonempty_range_iff.mpr pos.ne')
 refine ⟨t,bad t,(Nat.le_div_iff_mul_le pos).mpr ?_,fun w h g =>
   h (mem_filter.mpr ⟨mem_univ _,g⟩)⟩
 have k := (sum_le_sum m).trans bound
 simpa only [sum_const,card_range,smul_eq_mul,mul_comm (q*q)] using k

end

section
open Finset Twins

variable {d: ℕ} {C: Atlas (Fin d)} {f: Fac d → ℕ}

lemma Picked.tag (hf: Picked C f) (ok: Columns d C) (h: Long d) (q: ℕ) :
   ∃ s: Finset (Words d), #s ≤ (6*2^d)/(q*q) ∧ (q ≤ d^4 → s = ∅) ∧
     (q.Prime → q ≠ 7 → ∃ x: Pt, x ≠ 0 ∧ ∀ w ∉ s, ∀ b,
       CleanTag q x (axisMult f (w,b))) := by
 by_cases e: q.Prime ∧ q ≠ 7
 · obtain ⟨pp,ne⟩ := e
   by_cases lo: q ≤ d^4
   · refine ⟨∅,by simp,fun _ => rfl,fun _ _ =>
       ⟨keyPt sharedUnit,by decide,fun _ _ _ => CleanTag.shared pp ne ?_⟩⟩
     exact hf.ordinary (firstSet_mem.mpr ⟨lo,pp⟩) ne _
   by_cases dv: q ∣ commonNorm f
   · exact ⟨∅,by simp,fun _ => rfl,fun _ _ =>
       ⟨(1,0),by decide,fun _ _ _ => hf.at_factor ok h pp ne dv _⟩⟩
   obtain ⟨t,s,br,g⟩ := few_bad pp dv
   refine ⟨s,br,fun l => (lo l).elim,fun _ _ => ⟨(1,t),by simp,?_⟩⟩
   intro w hw b
   refine ⟨fun a => ?_,fun i u => g w hw ⟨(b,i),u⟩⟩
   have eq := cancel_rot pp (u:=axisMult f (w,b)) (by rw [total_norm];exact_mod_cast dv) a
   have z: (q:ℤ) ∣ 1 := Int.modEq_zero_iff_dvd.mp eq.fst
   exact pp.not_dvd_one (by exact_mod_cast z)
 exact ⟨∅,by simp,fun _ => rfl,fun pp ne => (e ⟨pp,ne⟩).elim⟩

lemma Picked.prune (hf: Picked C f) (ok: Columns d C) (h: Long d) (U: ℕ) :
   ∃ s: Finset (Words d), 2^d ≤ #s*2 ∧ ∀ q ≤ U, q.Prime → q ≠ 7 →
     ∃ x: Pt, x ≠ 0 ∧ ∀ w ∈ s, ∀ b, CleanTag q x (axisMult f (w,b)) := by
 classical
 choose bad bound small works using hf.tag ok h
 let z := (Ico (d^4+1) (U+1)).biUnion bad
 have pd: 12 ≤ d^4 := le_trans (by decide) (h.power (by decide))
 have sz: #z*12 ≤ 6*2^d := by
   have l: #z ≤ (6*2^d)/(d^4) :=
     card_biUnion_le.trans ((sum_le_sum fun q _ => bound q).trans
       (sum_square_tail _ _ _ (by omega)))
   exact (Nat.mul_le_mul_left _ pd).trans ((Nat.le_div_iff_mul_le (by omega)).mp l)
 refine ⟨univ \ z,by rw [card_univ_sdiff,words_card];omega,?_⟩
 intro q l pp ne
 obtain ⟨x,hx,ht⟩ := works q pp ne
 refine ⟨x,hx,fun w hw => ht w (fun g => ?_)⟩
 by_cases v: q ≤ d^4
 · rw [small q v] at g
   exact notMem_empty _ g
 exact (mem_sdiff.mp hw).2 (mem_biUnion.mpr ⟨q,mem_Ico.mpr (by omega),g⟩)

end

/-! ## 35. From congruences to valuations -/

section
open Twins

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}
variable {X: Setting} {q n: ℕ} {s: Shape D.net}

structure Planted (D: Board P J) (m: ℕ) (X: Setting) (s: Shape D.net): Prop where
 row: ∀ v, s.row v = D.eval X v
 norm: ∀ a, (s.norm a:ℤ) = D.radius m X a

namespace Planted
variable (g: Planted D m X s) (pp: q.Prime)
include g pp

lemma row_val {v: D.Node} (l: Level q n (D.eval X v)): (s.val v).factorization q = n := by
 rw [Shape.val,g.row]
 exact abs_factor pp l

lemma norm_val {a: P} (l: Level q n (D.radius m X a)): (s.norm a).factorization q = n := by
 apply (Level.exact_nat pp (s.pn a)).mp
 rwa [g.norm]

lemma clear_row {v: D.Node} (l: ¬(q:ℤ) ∣ D.eval X v): (s.val v).factorization q = 0 :=
 g.row_val pp (Level.iff_zero.mpr l)

lemma clear_norm {a: P} (l: ¬(q:ℤ) ∣ D.radius m X a): (s.norm a).factorization q = 0 :=
 g.norm_val pp (Level.iff_zero.mpr l)

lemma low {v: D.Node} (l: ¬(q:ℤ)^2 ∣ D.eval X v): (s.val v).factorization q ≤ 1 := by
 by_contra! h
 have p := int_level pp (s.nz v)
 rw [g.row] at p
 rw [Shape.val,g.row] at h
 exact l (dvd_trans (pow_dvd_pow _ h) p.1)

end Planted

def Unspoiled (D: Board P J) (m: ℕ) (L: J → Pt) (q: ℕ) (X: Setting) :=
 (∃ n, ∀ a, Level q n (D.radius m X a)) ∧ ∀ a j, CleanTag q (D.vector X a) (L j)

lemma Frame.plant_clean (f: Frame D m L) (pp: q.Prime) {x: Pt} (nz: x ≠ 0)
   (t: ∀ j, CleanTag q x (L j)): Local q (Unspoiled D m L q) := by
 let z := (m:ℤ) * hex x
 let n := z.natAbs.factorization q
 have v: Level q n z := int_level pp (mul_pos (by exact_mod_cast f.pos) (hex_pos nz)).ne'
 refine ⟨(x,0),n+2,fun Y e => ⟨⟨n,fun a => v.transfer (b:=n+2) ?_ (by omega)⟩,?_⟩⟩
 · simpa [Board.radius,Board.vector,z] using D.radius_eq m e a
 intro a j
 have r: Same ((q:ℤ)^2) (D.vector Y a) x := by
   simpa [Board.vector] using D.vector_eq (e.lower (pow_dvd_pow _ (by omega: 2 ≤ n+2))) a
 refine ⟨fun k => (t j).1 ?_,fun i l => (t j).2 i (((Same.refl _).dot r).dvd_iff.mp l)⟩
 exact (((Same.refl _).rot_eq r).of_dvd (dvd_pow_self _ (by decide: 2 ≠ 0))).symm.trans k

end

section
open Twins

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}
variable {X: Setting} {q: ℕ} {s: Shape D.net}

lemma Unspoiled.ordinary (t: Unspoiled D m L q X) (f: Frame D m L)
   (g: Planted D m X s) (pp: q.Prime) :
   ∃ n, Ordinary s q n (fun v => (s.val v).factorization q) := by
 obtain ⟨⟨n,z⟩,h⟩ := t
 have low (v: D.Node): (s.val v).factorization q ≤ 1 := by
   apply g.low pp
   obtain ⟨a,ea⟩ := D.covers v
   rw [← ea,Board.eval_at,f.row]
   exact (h _ _).2 _
 refine ⟨n,pp,fun _ => rfl,fun a => g.norm_val pp (z a),low,?_,?_⟩
 · intro a j
   have e (x: (q:ℤ) ∣ D.eval X (D.net.fst a j))
       (y: (q:ℤ) ∣ D.eval X (D.net.snd a j)): False := by
     rw [f.first] at x
     rw [f.second] at y
     exact (h a j).1 ⟨Int.modEq_zero_iff_dvd.mpr x,Int.modEq_zero_iff_dvd.mpr y⟩
   have l := low (D.net.fst a j)
   have u := low (D.net.snd a j)
   have v := low (D.net.add a j)
   have b := f.third X a j
   dsimp only [Net.total]
   by_cases r: (q:ℤ) ∣ D.eval X (D.net.fst a j)
   · have c := g.clear_row pp (e r)
     have d := g.clear_row pp (v:=D.net.add a j) (by rw [b,dvd_add_right r];exact e r)
     omega
   have c := g.clear_row pp r
   by_cases w: (q:ℤ) ∣ D.eval X (D.net.snd a j)
   · have d := g.clear_row pp (v:=D.net.add a j) (by rw [b,dvd_add_left w];exact r)
     omega
   have d := g.clear_row pp w
   omega
 intro ne v
 apply g.clear_row pp
 obtain ⟨a,ea⟩ := D.covers v
 rw [← ea,Board.eval_at,f.row,read_rot]
 apply null_hex pp _ (h _ _).1
 rw [hex_mul,f.common]
 exact dvd_trans (dvd_pow_self _ ne) (z a).1

end

section
open Twins

lemma special_level (b: Bool) (i: Role) :
   Level 7 (sevenRow b) (dotP (axisRow (special b (8,0)) i) (1,1)) := by
 cases b <;> fin_cases i <;> unfold Level <;> decide

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}
variable {kind: J → Bool}

def AtSeven (D: Board P J) (m: ℕ) (kind: J → Bool) (X: Setting): Prop :=
 (∀ v, Level 7 (sevenRow (kind (D.tag v))) (D.eval X v)) ∧
   ∀ a, Level 7 4 (D.radius m X a)

lemma Frame.at_seven (f: Frame D m L) (sz: Level 7 4 (m:ℤ))
   (t: ∀ j, Same ((7:ℤ)^3) (L j) (special (kind j) (8,0))) :
   Local 7 (AtSeven D m kind) := by
 refine ⟨((1,1),0),5,fun Y e => ⟨?_,?_⟩⟩
 · intro v
   obtain ⟨a,ea⟩ := D.covers v
   rw [← ea,Board.eval_at,f.row]
   have u: Same ((7:ℤ)^3) (D.vector Y a) (1,1) := by
     simpa [Board.vector] using D.vector_eq (e.lower (pow_dvd_pow _ (by decide: 3 ≤ 5))) a
   apply (special_level (kind (D.tag v)) (D.role v)).transfer (b:=3)
   · rw [read_rot,read_rot]
     exact ((t _).rot_eq u).read_eq _
   · cases kind (D.tag v) <;> decide
 intro a
 apply Level.transfer _ (D.radius_eq m e a) (by decide)
 simp only [Board.radius,Board.vector,zero_smul,add_zero]
 rw [show hex (1,1) = 3 by decide]
 have cp: IsCoprime (7:ℤ) 3 := rel_int (p:=7) (by decide) (by decide)
 exact ⟨dvd_mul_of_dvd_left sz.1 _,fun d => sz.2 (cp.pow_left.dvd_of_dvd_mul_right d)⟩

end

section
open Filter Twins LocalCube

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}

def AtAux (D: Board P J) (m q: ℕ) (X: Setting): Prop :=
 (∀ v, ¬(q:ℤ) ∣ D.eval X v) ∧ ∀ a, ¬(q:ℤ) ∣ D.radius m X a

lemma Frame.auxiliary [Fintype P] [Fintype J] [Nonempty J] (f: Frame D m L) :
   ∀ᶠ q: ℕ in atTop, Local q (AtAux D m q) := by
 obtain ⟨u,h⟩ := f.direction
 obtain ⟨j⟩ := ‹Nonempty J›
 have ne: u ≠ 0 := fun e => h j 0 (by simp [e,dotP])
 have z: (m:ℤ)*hex u ≠ 0 := (mul_pos (by exact_mod_cast f.pos) (hex_pos ne)).ne'
 have t: ∀ᶠ q: ℕ in atTop, ∀ v, ¬(q:ℤ) ∣ D.eval (u,0) v := by
   refine eventually_all.mpr fun v => eventually_unit ?_
   simpa [Board.eval,Board.head] using h (D.tag v) (D.role v)
 filter_upwards [t,eventually_unit z] with q r n
 refine ⟨(u,0),1,fun Y e => ?_⟩
 rw [pow_one] at e
 refine ⟨fun v dv => r v ((D.eval_eq e v).dvd_iff.mp dv),fun a dv => n ?_⟩
 simpa [Board.radius,Board.vector] using (D.radius_eq m e a).dvd_iff.mp dv

def AtCube (q: ℕ) (X: Setting) := Agree ((q:ℤ)^3) X (0,1)

lemma at_cube_test {K: Type} (p: K → ℕ): Tested p (fun k => AtCube (p k)) :=
 fun _ => ⟨(0,1),3,fun _ e => e⟩

lemma sample_of_cube {K: Type} [Fintype K] [DecidableEq K] {A: ℕ} [NeZero A]
   {C: Atlas K} {s: Shape (boardModel C L A).net} {X: Setting}
   (g: Planted (boardModel C L A) m X s) (h: ∀ k, AtCube (C.p k) X) :
   Sample C L (D:=boardModel C L A) s := by
 let B := boardModel C L A
 intro k a j i
 rw [g.row,Board.eval_at]
 have v := B.vector_eq (h k) a
 simp only [Board.vector,one_smul,zero_add] at v
 exact (Same.refl _).dot (v.trans (C.draw_eq a k))

end

section
open Twins

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}
variable {X: Setting} {q ℓ: ℕ}

lemma Solo.hit {v: D.Node} (t: Solo D m v q X): (q:ℤ) ∣ D.eval X v := by
 simpa only [pow_one] using t.one.1

lemma Frame.make_shape (f: Frame D m L) (simple: Simple D.net) (aux: AtAux D m ℓ X)
   (singles: ∀ v, ∃ q, q.Prime ∧ Solo D m v q X)
   (pairs: ∀ a, ∃ j q, PairTest D m a j q X) :
   ∃ s: Shape D.net, Planted D m X s := by
 let R a := (D.radius m X a).natAbs
 have e (a): (R a:ℤ) = D.radius m X a :=
   Int.natAbs_of_nonneg (mul_nonneg (by positivity: (0:ℤ) ≤ m) (hex_nn _))
 have u (v: D.Node): ((D.eval X v).natAbs:ℤ)^2 = D.eval X v^2 := by
   rw [Int.natCast_natAbs,sq_abs]
 have nz (v): D.eval X v ≠ 0 := fun h => aux.1 v (h ▸ dvd_zero _)
 have pos (a): 0 < R a := Int.natAbs_pos.mpr (fun h => aux.2 a (h ▸ dvd_zero _))
 refine ⟨⟨D.eval X,R,nz,pos,f.third X,fun a j => (e a).trans (f.rad X a j),?_,?_,?_,
   fun a j => simple.fs a j a j,fun a j => simple.fa a j a j,
   fun a j => simple.sa a j a j⟩,fun _ => rfl,e⟩
 · intro v w eq
   obtain ⟨q,p,h⟩ := singles v
   have k: ((D.eval X v).natAbs:ℤ)^2 = ((D.eval X w).natAbs:ℤ)^2 := by exact_mod_cast eq
   rw [u,u] at k
   by_contra ne
   exact h.other _ (Ne.symm ne) ((Nat.prime_iff_prime_int.mp p).dvd_of_dvd_pow
     (k ▸ dvd_pow h.hit (by decide: 2 ≠ 0)))
 · intro a b eq
   obtain ⟨j,q,h⟩ := pairs a
   by_contra ne
   exact h.diff b (Ne.symm ne) (by rw [← e,← e,eq])
 intro a v eq
 obtain ⟨q,_,h⟩ := singles v
 apply h.norms a
 rw [← e,eq,Int.natCast_pow,u]
 exact dvd_pow h.hit (by decide: 2 ≠ 0)

end

section
open Finset Twins

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}
variable {X: Setting} {q ℓ: ℕ} {s: Shape D.net} {kind: J → Bool}

lemma Planted.exceptional (g: Planted D m X s) (pp: ℓ.Prime) (ne: 7 ≠ ℓ)
   (sev: AtSeven D m kind X) (aux: AtAux D m ℓ X): Exceptional s (D.mark kind) ℓ :=
 ⟨pp,ne,fun v => g.row_val (by decide) (sev.1 v),fun a => g.norm_val (by decide) (sev.2 a),
   fun v => g.clear_row pp (aux.1 v),fun a => g.clear_norm pp (aux.2 a)⟩

variable [DecidableEq D.Node]

lemma PairTest.reserved {a: P} {j: J} (t: PairTest D m a j q X)
   (g: Planted D m X s) (p: Friendly q ℓ): Reserved s ℓ q (a,j) := by
 have l := t.levels (lt_trans (by decide) p.big)
 have r (v) := g.clear_row p.prime (l v).1
 refine ⟨p,r,fun b => g.clear_norm p.prime (t.norm b).1,⟨r,?_,?_⟩⟩
 · intro b
   rw [g.norm]
   exact ⟨by decide,Level.iff_zero.mpr (t.norm b).2⟩
 intro v
 rw [g.row]
 exact ⟨by unfold raised;split_ifs <;> decide,(l v).2⟩

lemma Planted.private_rows {T: D.Node → Type} {p: (Σ v, T v) → ℕ}
   (g: Planted D m X s) (prime: ∀ i, (p i).Prime) (big: ∀ i, 4 < p i)
   (solo: ∀ i, Solo D m i.1 (p i) X): PrivateRows s p := by
 refine ⟨prime,big,?_,fun i a => g.clear_norm (prime i) ((solo i).norms a)⟩
 intro i v
 unfold spike
 split
 · subst v
   exact g.row_val (prime i) (solo i).one
 next ne => exact g.clear_row (prime i) ((solo i).other _ ne)

end

/-! ## 36. The remaining primes of the rows -/

section
open Filter Twins

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}
variable {X: Setting} {q: ℕ} {u: Pt} {v: D.Node}

def Board.meet (D: Board P J) (X: Setting) (u: Pt) (v: D.Node) :=
 along (D.slope u v • X) u (-D.eval X v)

lemma Board.meet_along (D: Board P J) (X: Setting) (u: Pt) (t: ℤ) (v: D.Node) :
   D.meet (along X u t) u v = D.meet X u v := by
 rw [meet,meet,eval_along]
 apply Prod.ext
 · simp only [along,Prod.smul_fst,smul_add,smul_smul]
   module
 rfl

def Avoided (D: Board P J) (m: ℕ) (v: D.Node) (q: ℕ) (X: Setting) :=
 (∀ w, w ≠ v → ¬(q:ℤ) ∣ D.eval X w) ∧ ∀ a, ¬(q:ℤ) ∣ D.radius m X a

lemma meet_eval (u: Pt) (d: (q:ℤ) ∣ D.eval X v) (w: D.Node) :
   (q:ℤ) ∣ D.eval (D.meet X u v) w ↔ (q:ℤ) ∣ D.slope u v * D.eval X w := by
 rw [← scaled_eval]
 exact (D.eval_eq (along_same (dvd_neg.mpr d) _ _) w).dvd_iff

lemma meet_radius (m: ℕ) (u: Pt) (d: (q:ℤ) ∣ D.eval X v) (a: P) :
   (q:ℤ) ∣ D.radius m (D.meet X u v) a ↔ (q:ℤ) ∣ D.slope u v ^ 2 * D.radius m X a := by
 rw [← scaled_radius]
 exact (D.radius_eq m (along_same (dvd_neg.mpr d) _ _) a).dvd_iff

lemma Solo.meet (s: Solo D m v q X) (pp: q.Prime) (n: ¬(q:ℤ) ∣ D.slope u v) :
   Avoided D m v q (D.meet X u v) :=
 ⟨fun w ne e => s.other w ne ((rel_int pp n).dvd_of_dvd_mul_left ((meet_eval u s.hit w).mp e)),
   fun a e => s.norms a ((rel_int pp n).pow_right.dvd_of_dvd_mul_left
     ((meet_radius m u s.hit a).mp e))⟩

lemma Avoided.back (h: Avoided D m v q (D.meet X u v))
   (d: (q:ℤ) ∣ D.eval X v): Avoided D m v q X :=
 ⟨fun w ne e => h.1 w ne ((meet_eval u d w).mpr (dvd_mul_of_dvd_right e _)),
   fun a e => h.2 a ((meet_radius m u d a).mpr (dvd_mul_of_dvd_right e _))⟩

lemma Avoided.late [Fintype P] [Fintype J] (h: Avoided D m v q X) :
   ∀ᶠ p: ℕ in atTop, Avoided D m v p X := by
 apply Eventually.and
 · refine eventually_all.mpr fun w => ?_
   by_cases e: w = v
   · exact Eventually.of_forall fun _ ne => (ne e).elim
   exact (eventually_unit (x:=D.eval X w) (fun t => h.1 w e (t ▸ dvd_zero _))).mono fun _ z _ => z
 exact eventually_all.mpr fun a => eventually_unit (x:=D.radius m X a) (fun t => h.2 a (t ▸ dvd_zero _))

end

section
open Filter Finset Twins

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}
variable {I: Type} [Fintype I] {p: I → ℕ} {r Q: ℕ} {X: Setting} {u: Pt}

def CompleteRows (D: Board P J) (m: ℕ) (p: I → ℕ) (r: ℕ) (X: Setting): Prop :=
 ∀ v, #(rest p (D.eval X v).natAbs) < limit r ∧
   ∀ q ∈ rest p (D.eval X v).natAbs, 4 < q ∧ Solo D m v q X

variable [Fintype P] [Fintype J]

theorem sieve_rows (pr: Primes p) (cover: Covers p r) (sz: Enough P D.Node r)
   (nz: ∀ v, D.slope u v ≠ 0) (kn: ∀ v, Known p (D.slope u v).natAbs)
   (seed: ∀ v, ∃ q, q.Prime ∧ Solo D m v q X ∧ ¬(q:ℤ) ∣ D.slope u v)
   (pq: 0 < Q) (kq: Known p Q) :
   ∃ t: ℤ, (Q:ℤ) ∣ t ∧ CompleteRows D m p r (along X u t) := by
 have card: Fintype.card D.Node ≤ 2^r := by
   simp only [Enough,Site,Fintype.card_option,Fintype.card_sum] at sz
   omega
 have a: ∀ᶠ q: ℕ in atTop, ∀ v, Avoided D m v q (D.meet X u v) := by
   refine eventually_all.mpr fun v => ?_
   obtain ⟨_,pp,h,e⟩ := seed v
   exact (h.meet pp e).late
 obtain ⟨H,hH⟩ := eventually_atTop.mp a
 have nb (v): D.eval X v ≠ 0 := by
   obtain ⟨_,_,h,_⟩ := seed v
   exact h.one.nonzero
 obtain ⟨t,ht,z⟩ := line_sieve pr cover card _ _ nz kn nb pq kq (H+4)
 simp only [← Board.eval_along] at z
 refine ⟨t,ht,fun v => ⟨(z v).small,?_⟩⟩
 intro q h
 have big := (z v).large q h
 have pp := Nat.prime_of_mem_primeFactors (mem_rest.mp h).1
 have one := int_level pp (Int.natAbs_pos.mp (z v).pos)
 rw [(z v).single q h] at one
 have d: (q:ℤ) ∣ D.eval (along X u t) v := by simpa only [pow_one] using one.1
 have g := hH q (by omega) v
 rw [← Board.meet_along D X u t] at g
 exact ⟨by omega,one,(g.back d).1,(g.back d).2⟩

end

section
open Twins

variable {I J K T: Type} {p: I → ℕ} {q: J → ℕ} {b: K → ℕ} {r: T → ℕ}

def Interleave (p: I → ℕ) (b: K → ℕ) (q: J → ℕ) :=
 ∃ e: J ≃ I ⊕ K, ∀ j, q j = Sum.elim p b (e j)

namespace Interleave

lemma left (h: Interleave p b q) (r: T → ℕ) :
   Interleave (Sum.elim r p) b (Sum.elim r q) := by
 obtain ⟨e,g⟩ := h
 refine ⟨(Equiv.sumCongr (.refl T) e).trans (Equiv.sumAssoc T I K).symm,?_⟩
 rintro (t|j)
 · rfl
 rw [Sum.elim_inr,g,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr]
 cases e j <;> rfl

lemma right (h: Interleave p b q) (r: T → ℕ) :
   Interleave (Sum.elim p r) b (Sum.elim q r) := by
 obtain ⟨e,g⟩ := h
 refine ⟨(Equiv.sumCongr e (.refl T)).trans ((Equiv.sumAssoc I K T).trans
   ((Equiv.sumCongr (.refl I) (Equiv.sumComm K T)).trans (Equiv.sumAssoc I T K).symm)),?_⟩
 rintro (j|t)
 · rw [Sum.elim_inl,g,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl]
   cases e j <;> rfl
 rfl

lemma primes (h: Interleave p b q) (hp: Primes p) (hb: Primes b) (ne: ∀ i k, p i ≠ b k) :
   Primes q := by
 obtain ⟨e,g⟩ := h
 rw [funext g]
 exact (hp.join hb ne).part e.injective

lemma has (h: Interleave p b q) (i: I ⊕ K): ∃ j, Sum.elim p b i = q j := by
 obtain ⟨e,g⟩ := h
 exact ⟨e.symm i,by rw [g,Equiv.apply_symm_apply]⟩

lemma cover {n: ℕ} (h: Interleave p b q) (c: Covers p n): Covers q n := by
 intro a pp le
 obtain ⟨i,rfl⟩ := c a pp le
 exact h.has (.inl i)

end Interleave

variable {V: Type} {A B: V → Type}
def combineAt (p: (Σ v, A v) → ℕ) (q: (Σ v, B v) → ℕ) (i: Σ v, A v ⊕ B v) :=
 Sum.elim (fun a => p ⟨i.1,a⟩) (fun b => q ⟨i.1,b⟩) i.2

lemma interleave_at (p: (Σ v, A v) → ℕ) (q: (Σ v, B v) → ℕ) :
   Interleave p q (combineAt p q) := by
 refine ⟨Equiv.sigmaSumDistrib A B,?_⟩
 rintro ⟨_,_|_⟩ <;> rfl

end

section
open Twins Finset

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}
variable {I: Type} [Fintype I] {p: I → ℕ} {r: ℕ} {X: Setting}

abbrev More (D: Board P J) (p: I → ℕ) (X: Setting) (v: D.Node) :=
 ↥(rest p (D.eval X v).natAbs)

def leftover (D: Board P J) (p: I → ℕ) (X: Setting) (i: Σ v, More D p X v) :=
 i.2.val

lemma CompleteRows.primes (z: CompleteRows D m p r X): Primes (leftover D p X) := by
 refine ⟨fun i => Nat.prime_of_mem_primeFactors (mem_rest.mp i.2.property).1,?_⟩
 rintro ⟨v,a⟩ ⟨w,b⟩ eq
 change a.val = b.val at eq
 have e: w = v := by
   by_contra ne
   have h := ((z w).2 _ b.property).2.hit
   rw [← eq] at h
   exact ((z v).2 _ a.property).2.other _ ne h
 subst w
 exact congrArg (Sigma.mk v) (Subtype.ext eq)

variable {T: Type} {q: T → ℕ}

lemma fresh_rest (h: Interleave p (leftover D p X) q) (pr: Primes p)
   (z: CompleteRows D m p r X): Primes q :=
 h.primes pr z.primes fun i k => Ne.symm ((mem_rest.mp k.2.property).2 i)

lemma rest_known_all (h: Interleave p (leftover D p X) q) {s: Shape D.net}
   (g: Planted D m X s) (v: D.Node): Known q (s.val v) := by
 rw [Shape.val,g.row]
 intro a ha
 by_cases hit: ∃ i, a = p i
 · obtain ⟨i,rfl⟩ := hit
   exact h.has (.inl i)
 exact h.has (.inr ⟨v,⟨a,mem_rest.mpr ⟨ha,fun i e => hit ⟨i,e⟩⟩⟩⟩)

variable {n: ℕ} {w: (Σ _: D.Node, Fin (2*n)) → ℕ}

lemma CompleteRows.combine (z: CompleteRows D m p r X)
   (big: ∀ i, 4 < w i) (priv: ∀ i, Solo D m i.1 (w i) X) :
   ∀ i, 4 < combineAt w (leftover D p X) i ∧
     Solo D m i.1 (combineAt w (leftover D p X) i) X := by
 rintro ⟨v,a|b⟩
 · exact ⟨big ⟨v,a⟩,priv ⟨v,a⟩⟩
 exact (z v).2 _ b.property

lemma CompleteRows.supply {d t k: ℕ} (z: CompleteRows D m p r X)
   (v: D.Node) (room: 20*(d+limit r+t+1) ≤ n) (bd: k ≤ d) :
   Supplies n d (limit r) (Fintype.card (Fin (2*n) ⊕ More D p X v)) t k := by
 rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
 exact ⟨Nat.le_add_right ..,Nat.add_le_add_left (z v).1.le _,bd,room⟩

end

section
open Twins Finset

variable {P J I K: Type} {D: Board P J} {m: ℕ} {L: J → Pt} {X: Setting}
   [Fintype I] [Fintype K] [Fintype P] [Fintype J] [DecidableEq D.Node]
   {s: Shape D.net} {kind: J → Bool} {ℓ d r n: ℕ} {p: I → ℕ} {Q: K → ℕ}
   {w: (Σ _: D.Node, Fin (2*n)) → ℕ} {W: Slots P J (reserve d r) → ℕ}
   {Z: SignData P J D.Node K}

def demand (d r c: ℕ) := 20*(d+limit r+c+1)

theorem data_suffice (g: Planted D m X s) (simple: Simple D.net) (size: Enough P D.Node r)
   (count: Fintype.card K ≤ d) (room: demand d r (Fintype.card I) ≤ n)
   (pr: Primes (allPrimes ℓ p w Q W)) (cov: Covers (allPrimes ℓ p w Q W) r)
   (ex: Exceptional s (D.mark kind) ℓ) (cl: 2*Fintype.card (Site P D.Node) < ℓ)
   (ord: ∀ i, ∃ k, Ordinary s (p i) k (fun v => (s.val v).factorization (p i)))
   (big: ∀ i, 4 < w i) (priv: ∀ i, Solo D m i.1 (w i) X)
   (cube: SignTests s ℓ Q Z) (stock: Stock s ℓ W)
   (z: CompleteRows D m (allPrimes ℓ p w Q W) r X)
   (play: Play (D.mark kind) d r Z.outer): ∀ h, PairFamily h := by
 choose a ha using ord
 let U: Regular I D.Node := ⟨a,fun i v => (s.val v).factorization (p i)⟩
 let b := leftover D (allPrimes ℓ p w Q W) X
 let c := combineAt w b
 have ins: Interleave (allPrimes ℓ p w Q W) b (allPrimes ℓ p c Q W) :=
   (((interleave_at w b).left (Sum.elim (specialPrimes ℓ) p)).right Q).right W
 have pp := fresh_rest ins pr z
 have more := z.combine big priv
 have sys: System s (D.mark kind) ℓ p c Q U Z n d r W := by
   refine ⟨size,count,simple,⟨ex,cl,ha,g.private_rows ?_ (fun i => (more i).1)
     (fun i => (more i).2),?_⟩,cube,stock,pp,ins.cover cov,rest_known_all ins g⟩
   · exact fun i => pp.prime (.inl (.inl (.inr i)))
   intro v
   have bd: U.occ v ≤ Fintype.card I := by
     simpa only [Regular.occ,card_univ,smul_eq_mul,mul_one] using
       (sum_le_card_nsmul univ (fun i => U.z i v) 1 (fun i _ => (ha i).small v))
   apply z.supply v _ ((cube.shift_bound v).trans count)
   exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
     (Nat.add_le_add_left bd _) _)) room
 exact sys.all_even play

end

/-! ## 37. Selecting disjoint families of primes -/

section
open Finset Twins

variable {I K: Type} {U r: ℕ} {p: I → ℕ} {Q: K → ℕ}

structure Primary (U: ℕ) (p: I → ℕ) (Q: K → ℕ): Prop where
 primes: Primes p
 cube: Primes Q
 ord: ∀ i, p i ≤ U ∧ p i ≠ 7 ∧ ∀ k, p i ≠ Q k
 special: ∀ k, Q k ≤ U ∧ 7 < Q k ∧ SevenOK (Q k)
 covers: ∀ a: ℕ, a.Prime → a ≤ U → a = 7 ∨ (∃ i, a = p i) ∨ ∃ k, a = Q k

lemma primary [Fintype K] (cube: Primes Q)
   (hs: ∀ k, Q k ≤ U ∧ 7 < Q k ∧ SevenOK (Q k)) :
   ∃ s: Finset ℕ, Primary U (fun i: ↥s => i.val) Q := by
 let s := {q ∈ range (U+1) | q.Prime ∧ q ≠ 7 ∧ ∀ k, q ≠ Q k}
 have e (q: ℕ): q ∈ s ↔ q ≤ U ∧ q.Prime ∧ q ≠ 7 ∧ ∀ k, q ≠ Q k := by simp [s]
 refine ⟨s,⟨fun i => ((e _).mp i.property).2.1,fun _ _ => Subtype.ext⟩,cube,
   fun i => ⟨((e _).mp i.property).1,((e _).mp i.property).2.2⟩,hs,?_⟩
 intro a prime le
 by_cases d: a = 7
 · exact .inl d
 by_cases b: ∃ k, a = Q k
 · exact .inr (.inr b)
 exact .inr (.inl ⟨⟨a,(e a).mpr ⟨le,prime,d,fun k u => b ⟨k,u⟩⟩⟩,rfl⟩)

variable {P J V: Type} {T: V → Type} {w: (Σ v, T v) → ℕ} {ℓ d: ℕ}
   {W: Slots P J (reserve d r) → ℕ}

lemma Primary.locate (h: Primary U p Q) (ℓ: ℕ) (w: (Σ v, T v) → ℕ)
   (W: Slots P J (reserve d r) → ℕ) {a: ℕ} (pp: a.Prime) (le: a ≤ U) :
   ∃ i, a = allPrimes ℓ p w Q W i := by
 rcases h.covers a pp le with rfl|⟨i,rfl⟩|⟨k,rfl⟩
 · exact ⟨.inl (.inl (.inl (.inl (.inl ())))),rfl⟩
 · exact ⟨.inl (.inl (.inl (.inr i))),rfl⟩
 · exact ⟨.inl (.inr k),rfl⟩

lemma Primary.support (h: Primary U p Q) (ℓ: ℕ) (w: (Σ v, T v) → ℕ)
   (W: Slots P J (reserve d r) → ℕ) {n: ℕ} (le: n ≤ U) :
   Known (allPrimes ℓ p w Q W) n :=
 fun _ ha => h.locate _ _ _ (Nat.prime_of_mem_primeFactors ha)
   ((Nat.le_of_mem_primeFactors ha).trans le)

end

section
open Twins Finset

variable {I K: Type} {U r: ℕ} {p: I → ℕ} {Q: K → ℕ}
   {P J V: Type} {T: V → Type} {w: (Σ v, T v) → ℕ} {ℓ d: ℕ}
   {W: Slots P J (reserve d r) → ℕ}

lemma Primary.expand (h: Primary U p Q) (a: 7 ≤ U) (pl: ℓ.Prime) (hl: U < ℓ)
   (pw: Primes w) (pW: Primes W) (b: ∀ i, U < w i ∧ w i < ℓ)
   (c: ∀ j, U < W j ∧ W j < ℓ ∧ ∀ i, w i < W j) :
   Primes (allPrimes ℓ p w Q W) := by
 have s: Primes (specialPrimes ℓ) :=
   Primes.join (p:=fun _: Unit => 7) (q:=fun _: Unit => ℓ)
     ⟨fun _ => by decide,fun _ _ _ => Subsingleton.elim ..⟩
     ⟨fun _ => pl,fun _ _ _ => Subsingleton.elim ..⟩ (fun _ _ => (a.trans_lt hl).ne)
 refine Primes.join ?_ pW ?_
 · refine Primes.join ?_ h.cube ?_
   · refine Primes.join ?_ pw ?_
     · apply s.join h.primes
       rintro (_|_) i
       · exact Ne.symm (h.ord i).2.1
       exact ((h.ord i).1.trans_lt hl).ne'
     rintro ((_ | _)|i) j
     · exact (a.trans_lt (b j).1).ne
     · exact (b j).2.ne'
     exact ((h.ord i).1.trans_lt (b j).1).ne
   rintro (((_|_)|i)|j) k
   · exact (h.special k).2.1.ne
   · exact ((h.special k).1.trans_lt hl).ne'
   · exact (h.ord i).2.2 k
   exact ((h.special k).1.trans_lt (b j).1).ne'
 rintro ((((_|_)|i)|j)|k) t
 · exact (a.trans_lt (c t).1).ne
 · exact (c t).2.1.ne'
 · exact ((h.ord i).1.trans_lt (c t).1).ne
 · exact ((c t).2.2 j).ne
 exact ((h.special k).1.trans_lt (c t).1).ne

end

section
open Finset Filter Twins

lemma distribute {I: Type} [Fintype I] (A: I → ℕ → Prop)
   (h: ∀ i, ∀ᶠ q: ℕ in atTop, q.Prime → A i q) :
   ∃ p: I → ℕ, Primes p ∧ ∀ i, SevenOK (p i) ∧ A i (p i) := by
 apply assign (fun i q => SevenOK q ∧ A i q)
 intro i n
 obtain ⟨b,hb⟩ := eventually_atTop.mp (h i)
 obtain ⟨q,pp,lt,e⟩ := seven_large (n+b)
 exact ⟨q,pp,by omega,e,hb q (by omega) pp⟩

lemma large_aux {I: Type} [Fintype I] {p: I → ℕ} (pp: Primes p)
   {A: ℕ → Prop} (h: ∀ᶠ ℓ: ℕ in atTop, A ℓ) :
   ∃ ℓ, ℓ.Prime ∧ A ℓ ∧ ∀ i, ℓ ≡ 1 [MOD p i] := by
 obtain ⟨b,hb⟩ := eventually_atTop.mp h
 have nz: 0 < ∏ i, p i := prod_pos fun i _ => (pp.prime i).pos
 obtain ⟨ℓ,pl,gt,e⟩ := Nat.exists_prime_gt_modEq_one b nz.ne'
 exact ⟨ℓ,pl,hb ℓ gt.le,fun i => e.of_dvd (dvd_prod_of_mem p (mem_univ i))⟩

variable {P J: Type} {D: Board P J} {m: ℕ} {L: J → Pt}
variable [Fintype P] [Fintype J]

abbrev Hands (V: Type) (n: ℕ) := Σ _: V, Fin (2*n)

lemma Frame.pick_solos (f: Frame D m L) (n U: ℕ) :
   ∃ w: Hands D.Node n → ℕ, Primes w ∧ ∀ i, U < w i ∧
     Local (w i) (Solo D m i.1 (w i)) := by
 obtain ⟨w,p,h⟩ := distribute (fun (i: Hands D.Node n) q => U < q ∧
   Local q (Solo D m i.1 q)) (fun i =>
     ((eventually_gt_atTop U).and (f.make_solo i.1)).mono fun _ z _ => z)
 exact ⟨w,p,fun i => (h i).2⟩

lemma Frame.pick_pairs {I: Type} [Fintype I] (f: Frame D m L) (w: I → ℕ) (s U: ℕ) :
   ∃ W: Slots P J s → ℕ, Primes W ∧ ∀ j, SevenOK (W j) ∧ U < W j ∧
     (∀ i, w i < W j) ∧ Local (W j) (PairTest D m j.1.1 j.1.2 (W j)) := by
 apply distribute (fun (j: Slots P J s) q => U < q ∧ (∀ i, w i < q) ∧
   Local q (PairTest D m j.1.1 j.1.2 q))
 intro j
 have e: ∀ᶠ q: ℕ in atTop, ∀ i, w i < q := eventually_all.mpr fun i => eventually_gt_atTop _
 filter_upwards [eventually_gt_atTop U,e,f.try_pair j.1.1 j.1.2] with q l b t
 exact fun pp => ⟨l,b,t pp⟩

end

section
open Twins Filter

variable {P J I K: Type} {D: Board P J} {m: ℕ} {L: J → Pt} {X: Setting}
   {kind: J → Bool} {ℓ d r n U: ℕ} {p: I → ℕ} {Q: K → ℕ}
   {w: Hands D.Node n → ℕ} {W: Slots P J (reserve d r) → ℕ}

structure Resources (D: Board P J) (m U: ℕ) (p: I → ℕ) (Q: K → ℕ) (ℓ: ℕ)
   (w: Hands D.Node n → ℕ) (W: Slots P J (reserve d r) → ℕ): Prop where
 core: Primes (allPrimes ℓ p w Q W)
 prime: ℓ.Prime
 high: U < ℓ
 aux: Local ℓ (AtAux D m ℓ)
 rows: ∀ i, U < w i ∧ Local (w i) (Solo D m i.1 (w i))
 cube: ∀ k, Friendly (Q k) ℓ
 paired: ∀ t, U < W t ∧ Friendly (W t) ℓ ∧
   Local (W t) (PairTest D m t.1.1 t.1.2 (W t))

lemma Frame.resources [Fintype P] [Fintype J] [Nonempty J] [Fintype K]
   (f: Frame D m L) (h: Primary U p Q) (lo: 7 ≤ U) (n d r: ℕ) :
   ∃ (ℓ: ℕ) (w: Hands D.Node n → ℕ) (W: Slots P J (reserve d r) → ℕ),
     Resources D m U p Q ℓ w W := by
 obtain ⟨w,pw,b⟩ := f.pick_solos n U
 obtain ⟨W,pW,c⟩ := f.pick_pairs w (reserve d r) U
 have pr := h.cube.join pW (fun k t => ((h.special k).1.trans_lt (c t).2.1).ne)
 have a: ∀ᶠ ℓ: ℕ in atTop, ∀ i, w i < ℓ :=
   eventually_all.mpr fun i => eventually_gt_atTop _
 have z: ∀ᶠ ℓ: ℕ in atTop, ∀ i, W i < ℓ :=
   eventually_all.mpr fun i => eventually_gt_atTop _
 obtain ⟨ℓ,pl,⟨hl,aux,lt,lt'⟩,e⟩ := large_aux pr ((eventually_gt_atTop U).and
   (f.auxiliary.and (a.and z)))
 have p0 := h.expand lo pl hl pw pW (fun i => ⟨(b i).1,lt i⟩)
   (fun t => ⟨(c t).2.1,lt' t,(c t).2.2.1⟩)
 refine ⟨ℓ,w,W,p0,pl,hl,aux,b,fun k =>
   ⟨h.cube.prime k,(h.special k).2.1,(h.special k).2.2,e (.inl k)⟩,?_⟩
 intro t
 obtain ⟨sq,u,_,g⟩ := c t
 exact ⟨u,⟨pW.prime t,lo.trans_lt u,sq,e (.inr t)⟩,g⟩

end

/-! ## 38. Simultaneous realization -/

section
open Twins

variable {P J I K: Type} {D: Board P J} {m: ℕ} {L: J → Pt} {X: Setting}
   {kind: J → Bool} {ℓ d r n U: ℕ} {p: I → ℕ} {Q: K → ℕ}
   {w: Hands D.Node n → ℕ} {W: Slots P J (reserve d r) → ℕ}

structure AtAll (D: Board P J) (m: ℕ) (L: J → Pt) (kind: J → Bool)
   (p: I → ℕ) (Q: K → ℕ) (ℓ: ℕ) (w: Hands D.Node n → ℕ)
   (W: Slots P J (reserve d r) → ℕ) (X: Setting): Prop where
 sev: AtSeven D m kind X
 aux: AtAux D m ℓ X
 ord: ∀ i, Unspoiled D m L (p i) X
 priv: ∀ i, Solo D m i.1 (w i) X
 cube: ∀ i, AtCube (Q i) X
 pairs: ∀ t, PairTest D m t.1.1 t.1.2 (W t) X

variable [Fintype I] [Fintype K] [Fintype P] [Fintype J]

lemma Resources.place (a: Resources D m U p Q ℓ w W) (seven: Local 7 (AtSeven D m kind))
   (ord: Tested p (fun i => Unspoiled D m L (p i))) :
   ∃ (Y: Setting) (M: ℕ), 0 < M ∧ Known (allPrimes ℓ p w Q W) M ∧
     ∀ t: ℤ, (M:ℤ) ∣ t → ∀ u, AtAll D m L kind p Q ℓ w W (along Y u t) := by
 have x: Tested (fun _: Unit => 7) (fun _ => AtSeven D m kind) := fun _ => seven
 have y: Tested (fun _: Unit => ℓ) (fun _ => AtAux D m ℓ) := fun _ => a.aux
 have z: Tested w (fun i => Solo D m i.1 (w i)) := fun i => (a.rows i).2
 have b: Tested W (fun t => PairTest D m t.1.1 t.1.2 (W t)) := fun t => (a.paired t).2.2
 have h := tested_join (tested_join (tested_join (tested_join (tested_join x y) ord) z)
   (at_cube_test Q)) b
 obtain ⟨Y,M,pm,km,done⟩ := place_all a.core h
 refine ⟨Y,M,pm,km,fun t ht u => ?_⟩
 have v := done t ht u
 exact ⟨v (.inl (.inl (.inl (.inl (.inl ()))))),
   v (.inl (.inl (.inl (.inl (.inr ()))))),
   fun i => v (.inl (.inl (.inl (.inr i)))),
   fun i => v (.inl (.inl (.inr i))),fun i => v (.inl (.inr i)),fun t => v (.inr t)⟩

end

section
open Twins

variable {P J I K: Type} {D: Board P J} {m: ℕ} {L: J → Pt} {X: Setting}
   {kind: J → Bool} {ℓ d r n U: ℕ} {p: I → ℕ} {Q: K → ℕ}
   {w: Hands D.Node n → ℕ} {W: Slots P J (reserve d r) → ℕ}

lemma AtAll.singles (h: AtAll D m L kind p Q ℓ w W X) (a: Resources D m U p Q ℓ w W)
   (pn: 0 < n) (v: D.Node): ∃ q, q.Prime ∧ U < q ∧ Solo D m v q X := by
 let i: Hands D.Node n := ⟨v,⟨0,by omega⟩⟩
 exact ⟨w i,a.core.prime (.inl (.inl (.inr i))),(a.rows i).1,h.priv i⟩

lemma AtAll.plant [Nonempty J] (h: AtAll D m L kind p Q ℓ w W X)
   (a: Resources D m U p Q ℓ w W) (pn: 0 < n)
   (f: Frame D m L) (simple: Simple D.net): ∃ s: Shape D.net, Planted D m X s := by
 apply f.make_shape simple h.aux
 · intro v
   obtain ⟨q,pp,_,z⟩ := h.singles a pn v
   exact ⟨q,pp,z⟩
 intro b
 obtain ⟨j⟩ := ‹Nonempty J›
 let i: Slots P J (reserve d r) := ⟨(b,j),⟨0,by unfold reserve;omega⟩⟩
 exact ⟨j,W i,h.pairs i⟩

variable [Fintype I] [Fintype K] [Fintype P] [Fintype J]

lemma Resources.finish (a: Resources D m U p Q ℓ w W) (h: Primary U p Q)
   (pn: 0 < n) (ur: 2^r ≤ U) (sz: Enough P D.Node r)
   (seven: Local 7 (AtSeven D m kind)) (ord: Tested p (fun i => Unspoiled D m L (p i)))
   {u: Pt} (slope: ∀ v, D.slope u v ≠ 0 ∧ (D.slope u v).natAbs ≤ U) :
   ∃ X, AtAll D m L kind p Q ℓ w W X ∧ CompleteRows D m (allPrimes ℓ p w Q W) r X := by
 obtain ⟨Y,M,pm,km,test⟩ := a.place seven ord
 have c: Covers (allPrimes ℓ p w Q W) r := fun _ pp l => h.locate _ _ _ pp (l.trans ur)
 have t: AtAll D m L kind p Q ℓ w W Y := by
   simpa only [along,zero_smul,add_zero,Prod.mk.eta] using test 0 (dvd_zero _) u
 have b (v): ∃ q, q.Prime ∧ Solo D m v q Y ∧ ¬(q:ℤ) ∣ D.slope u v := by
   obtain ⟨q,pp,big,s⟩ := t.singles a pn v
   exact ⟨q,pp,s,small_unit (slope v).1 ((slope v).2.trans_lt big)⟩
 obtain ⟨z,hz,g⟩ := sieve_rows a.core c sz (fun v => (slope v).1)
   (fun v => h.support _ _ _ (slope v).2) b pm km
 exact ⟨_,test z hz u,g⟩

end

section
open Twins

variable {P J I K: Type} {D: Board P J} {m: ℕ} {L: J → Pt} {X: Setting}
   {kind: J → Bool} {ℓ d r n U: ℕ} {p: I → ℕ} {Q: K → ℕ}
   {w: Hands D.Node n → ℕ} {W: Slots P J (reserve d r) → ℕ}
variable [Fintype I] [Fintype K] [Fintype P] [Fintype J] [Nonempty J] [DecidableEq D.Node]

def FitSigns (D: Board P J) (m: ℕ) (Q: K → ℕ) (kind: J → Bool) (d r: ℕ) :=
 ∀ (ℓ: ℕ) (X: Setting) (s: Shape D.net), Planted D m X s →
   (∀ k, AtCube (Q k) X) → (∀ k, Friendly (Q k) ℓ) →
   ∃ Z: SignData P J D.Node K, SignTests s ℓ Q Z ∧ Play (D.mark kind) d r Z.outer

theorem Frame.deliver (f: Frame D m L) (simple: Simple D.net) (sz: Enough P D.Node r)
   (count: Fintype.card K ≤ d) (h: Primary U p Q) (lo: 7 ≤ U) (ur: 2^r ≤ U)
   (seven: Local 7 (AtSeven D m kind)) (ord: Tested p (fun i => Unspoiled D m L (p i)))
   {u: Pt} (slope: ∀ v, D.slope u v ≠ 0 ∧ (D.slope u v).natAbs ≤ U)
   (signs: FitSigns D m Q kind d r): ∀ k, PairFamily k := by
 let n := demand d r (Fintype.card I)
 have pn: 0 < n := by unfold n demand;omega
 obtain ⟨ℓ,w,W,a⟩ := f.resources h lo n d r
 obtain ⟨X,t,z⟩ := a.finish h pn ur sz seven ord slope
 obtain ⟨s,g⟩ := t.plant a pn f simple
 have ex := g.exceptional a.prime (lo.trans_lt a.high).ne t.sev t.aux
 obtain ⟨Z,cube,play⟩ := signs ℓ X s g t.cube a.cube
 have bd: 2*Fintype.card (Site P D.Node) ≤ U := le_trans sz ur
 have stock: Stock s ℓ W := ⟨fun i => bd.trans_lt (a.paired i).1,
   fun i => (t.pairs i).reserved g (a.paired i).2.1⟩
 exact data_suffice g simple sz count le_rfl a.core
   (fun _ pp l => h.locate _ _ _ pp (l.trans ur)) ex (bd.trans_lt a.high)
   (fun i => (t.ord i).ordinary f g (h.primes.prime i))
   (fun i => lt_trans (by decide: 4 < 7) (lo.trans_lt (a.rows i).1))
   t.priv cube stock z play

end

/-! ## 39. Proof for every power of two -/

section
open Finset LocalCube

variable {d: ℕ} {C: Atlas (Fin d)} {f: Fac d → ℕ} {I J: Type}

lemma Columns.fits (ok: Columns d C) (h: Long d): C.W ≤ heightLimit d := by
 apply ok.width.trans
 apply Nat.pow_le_pow_right (by decide)
 have a: 10*d^10 + 10 ≤ d^11 := h.step 10
 have b: d^11 ≤ d^15 := Nat.pow_le_pow_right h.pos (by decide)
 omega

lemma Picked.frame (hf: Picked C f) (ok: Columns d C) (h: Long d) (e: J ↪ Letter d)
   (A: ℕ) [NeZero A] :
   Frame (boardModel C (fun j => axisMult f (e j)) A)
     (commonNorm f) (fun j => axisMult f (e j)) :=
 ⟨total_pos f,fun _ => total_norm _ _,fun _ _ => rfl,(hf.separated h ok).restrict e,C.inject A⟩

lemma Picked.enough [Fintype I] [Nonempty I] (hf: Picked C f) (ok: Columns d C) (h: Long d)
   (w: I ↪ Words d) (many: 2^d ≤ Fintype.card I * 2) [NeZero (lengthOfSide d)] :
   let D := boardModel C (fun j => axisMult f (labels w j)) (lengthOfSide d)
   Enough (Planes (Fin d) (lengthOfSide d)) D.Node (logSize d) ∧ FitSigns D (commonNorm f) C.p Prod.snd d (logSize d) := by
 let L := fun j => axisMult f (labels w j)
 let D := boardModel C L (lengthOfSide d)
 have o: Orient C L (labels w) := fun _ _ => hf.at_cube ok _ _
 have b (j i) := rotate_bound (L j) (total_norm f (labels w j)) i
 have room := h.room (hf.norm_bound h) (ok.fits h)
 obtain ⟨size,play⟩ := sufficient ok.aligned o (Fintype.card_fin d) b room many
 refine ⟨size,?_⟩
 intro ℓ X s g cube friend
 exact ⟨signals C (labels w) D s,chart_signs ok.aligned o (sample_of_cube g cube) friend,play s⟩

end

section
open Filter Finset LocalCube

variable {d: ℕ} {C: Atlas (Fin d)} {f: Fac d → ℕ}

lemma Picked.cutoff (hf: Picked C f) (ok: Columns d C) (h: Long d) :
   ∃ (u: Pt) (U: ℕ), 7 ≤ U ∧ 2^logSize d ≤ U ∧ (∀ k, C.p k ≤ U) ∧
     ∀ j i, dotP (axisRow (axisMult f j) i) u ≠ 0 ∧
       (dotP (axisRow (axisMult f j) i) u).natAbs ≤ U := by
 obtain ⟨u,z⟩ := (hf.frame ok h (.refl (Letter d)) 1).direction
 refine ⟨u,?_⟩
 have a: ∀ᶠ U: ℕ in atTop, ∀ k, C.p k ≤ U := eventually_all.mpr fun _ => eventually_ge_atTop _
 have b: ∀ᶠ U: ℕ in atTop, ∀ j i, dotP (axisRow (axisMult f j) i) u ≠ 0 ∧
     (dotP (axisRow (axisMult f j) i) u).natAbs ≤ U := by
   refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
   exact (eventually_ge_atTop _).mono fun _ e => ⟨z j i,e⟩
 exact ((eventually_ge_atTop 7).and ((eventually_ge_atTop _).and (a.and b))).exists

theorem all_families: ∀ k, PairFamily k := by
 classical
 obtain ⟨d,h⟩ := long_words
 obtain ⟨C,ok⟩ := h.columns
 obtain ⟨f,hf⟩ := pick_chips h ok
 obtain ⟨u,U,lo,ur,cap,sl⟩ := hf.cutoff ok h
 obtain ⟨b,hb⟩ := primary C.pp (fun k =>
   ⟨cap k,lt_trans (by decide) (ok.aligned k).1,ok.square k⟩)
 obtain ⟨s,many,t⟩ := hf.prune ok h U
 have pos: 0 < #s := by
   have: 0 < 2^d := by positivity
   omega
 let: Nonempty ↥s := (card_pos.mp pos).to_subtype
 let: NeZero (lengthOfSide d) := ⟨by unfold lengthOfSide;positivity⟩
 let w: ↥s ↪ Words d := ⟨Subtype.val,Subtype.val_injective⟩
 let L := fun j => axisMult f (labels w j)
 let D := boardModel C L (lengthOfSide d)
 have g := hf.frame ok h (labels w) (lengthOfSide d)
 obtain ⟨sz,signs⟩ := hf.enough ok h w (by rw [Fintype.card_coe];exact many)
 have simple := simple_board C L (lengthOfSide d) (fun j => g.apart.nonzero j)
 have sv: Local 7 (AtSeven D (commonNorm f) Prod.snd) :=
   g.at_seven (hf.norm_seven h ok) (fun j => hf.at_seven h (labels w j))
 refine g.deliver simple sz (Fintype.card_fin d).le hb lo ur sv ?_
   (u:=u) (fun v => sl (labels w (D.tag v)) (D.role v)) signs
 intro i
 obtain ⟨x,nz,tags⟩ := t i.val (hb.ord i).1 (hb.primes.prime i) (hb.ord i).2.1
 exact g.plant_clean (hb.primes.prime i) nz (fun j => tags _ j.1.property j.2)

end
end LatticeCounts

/-! ## 40. Odd gaps by overlapping triples -/

namespace Twins
section
open Finset

abbrev Arc := Fin 6
abbrev Ink := Fin 3
def first: Arc → Ink := ![0,0,1,1,2,2]
def last: Arc → Ink := ![1,2,0,2,0,1]
def missing: Arc → Ink := ![2,1,2,0,1,0]

lemma endpoints_ne: ∀ a, first a ≠ last a := by decide
lemma arc_ext: ∀ a b, first a = first b → last a = last b → a = b := by decide

lemma complement (u: Ink → ℤ) (a: Arc) :
   u 0 + u 1 + u 2 - u (missing a) = u (first a) + u (last a) := by
 fin_cases a <;> simp [missing,first,last] <;> ring

abbrev Word (s: ℕ) := Fin s → Ink
abbrev Path (s: ℕ) := Fin s → Arc
abbrev Edge (s: ℕ) := Bool → Path s
abbrev Core (s: ℕ) := Bool → Word s
abbrev Endpoint (s: ℕ) := Word s × Path s
abbrev Vertex (s: ℕ) := Core s ⊕ (Bool × Bool × Endpoint s)
abbrev Coords (s: ℕ) := Bool → Fin s → Ink → ℤ

variable {s: ℕ}

def pathEnd (a: Path s) (b: Bool): Word s := fun i =>
 if b then last (a i) else first (a i)
def absent (a: Path s): Word s := fun i => missing (a i)
def mid (e: Edge s): Vertex s := .inl (fun t => absent (e t))
def tip (e: Edge s) (t b: Bool): Vertex s :=
 .inr (t,b,pathEnd (e t) b,e (!t))

def len (l: ℕ) (t: Bool): ℕ := if t then l else 1
def sign (b: Bool): ℤ := if b then 1 else -1
def side (l: ℕ) (t b: Bool): ℤ := sign b * len l t
def slope (l: ℕ): Vertex s → ℤ
 | .inl _ => 0
 | .inr (t,b,_) => side l t b

def wordVal (Z: Coords s) (t: Bool) (w: Word s): ℤ := ∑ i, Z t i (w i)
def duo (Z: Coords s) (t: Bool) (w: Word s): ℤ :=
 ∑ i, (Z t i 0 + Z t i 1 + Z t i 2 - Z t i (w i))
def delta (Z: Coords s) (t: Bool) (a: Path s): ℤ :=
 wordVal Z t (pathEnd a true) - wordVal Z t (pathEnd a false)
def step (Z: Coords s) (e: Edge s) := delta Z false (e false) + delta Z true (e true)
def offset (l: ℕ) (Z: Coords s): Vertex s → ℤ
 | .inl w => duo Z false (w false) + l * duo Z true (w true)
 | .inr (t,b,w,a) => 2*(len l t:ℤ)*wordVal Z t w +
     len l (!t) * duo Z (!t) (absent a) + side l t b * delta Z (!t) a
def posAt (l: ℕ) (Z: Coords s) (H: ℤ) (v: Vertex s) := offset l Z v + slope l v * H

lemma duo_path (Z: Coords s) (t: Bool) (a: Path s) :
   duo Z t (absent a) = wordVal Z t (pathEnd a false) + wordVal Z t (pathEnd a true) := by
 unfold duo wordVal
 rw [← sum_add_distrib]
 exact sum_congr rfl fun i _ => complement (Z t i) (a i)

lemma offset_tip (l: ℕ) (Z: Coords s) (e: Edge s) (t b: Bool) :
   offset l Z (tip e t b) = offset l Z (mid e) + side l t b * step Z e := by
 cases t <;> cases b <;>
   simp only [tip,mid,offset,Bool.not_false,Bool.not_true,duo_path,
     step,delta,side,len,sign,Bool.false_eq_true,if_false,if_true,Nat.cast_one] <;> ring

lemma at_tip (l: ℕ) (Z: Coords s) (H: ℤ) (e: Edge s) (t b: Bool) :
   posAt l Z H (tip e t b) = posAt l Z H (mid e) + side l t b * (H+step Z e) := by
 unfold posAt
 rw [offset_tip]
 change _ + side l t b * H = offset l Z (mid e) + 0 * H + _
 ring

lemma centre_card (s: ℕ): Fintype.card (Core s) = 9^s := by
 simp only [Core,Word,Ink,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
 rw [← pow_mul,mul_comm,pow_mul]
 rfl

lemma edge_card (s: ℕ): Fintype.card (Edge s) = 36^s := by
 simp only [Edge,Path,Arc,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
 rw [← pow_mul,mul_comm,pow_mul]
 rfl

lemma vertex_card (s: ℕ): Fintype.card (Vertex s) = 9^s+4*18^s := by
 rw [Fintype.card_sum,centre_card]
 simp only [Endpoint,Word,Ink,Path,Arc,Fintype.card_prod,Fintype.card_fun,
   Fintype.card_fin,Fintype.card_bool,←mul_pow]
 ring

end

section
open Finset

lemma separates {I X: Type} [Nonempty X] (s: Finset I) (f: I → X → ℤ)
   (add: ∀ (x y: X) (k: ℤ), ∃ z, ∀ i, f i z = f i y + k*f i x) :
   ∃ x, ∀ i ∈ s, f i x = 0 → ∀ y, f i y = 0 := by
 classical
 induction s using Finset.induction with
 | empty => exact ⟨Classical.arbitrary X,by simp⟩
 | @insert i s hi ih =>
   obtain ⟨x,good⟩ := ih
   by_cases key: f i x = 0 → ∀ y, f i y = 0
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
   have small: (f j y).natAbs < k :=
     Nat.lt_succ_of_le (le_sup (f:=fun t => (f t y).natAbs) h)
   have pk: (0:ℤ) < k := by omega
   have limits: -(k:ℤ) < f j y ∧ f j y < k := by omega
   rcases lt_trichotomy (f j x) 0 with lt|e|gt
   · have bd: f j x ≤ -1 := by omega
     nlinarith
   · exact e
   · have bd: 1 ≤ f j x := by omega
     nlinarith

variable {s: ℕ}

def mix (X Y: Coords s) (k: ℤ): Coords s := fun t i j => Y t i j + k * X t i j

lemma word_mix (X Y: Coords s) (k: ℤ) (t) (w) :
   wordVal (mix X Y k) t w = wordVal Y t w + k * wordVal X t w := by
 simp [wordVal,mix,sum_add_distrib,mul_sum]

lemma duo_mix (X Y: Coords s) (k: ℤ) (t) (w) :
   duo (mix X Y k) t w = duo Y t w + k * duo X t w := by
 unfold duo mix
 rw [mul_sum,←sum_add_distrib]
 exact sum_congr rfl fun _ _ => by ring

lemma step_mix (X Y: Coords s) (k: ℤ) (e) :
   step (mix X Y k) e = step Y e + k * step X e := by
 simp only [step,delta,word_mix]
 ring

lemma offset_mix (l) (X Y: Coords s) (k: ℤ) (v) :
   offset l (mix X Y k) v = offset l Y v + k * offset l X v := by
 rcases v with w|⟨t,b,w,a⟩ <;> simp only [offset,duo_mix,delta,word_mix] <;> ring

def tests (l: ℕ) (Z: Coords s) (i: Edge s ⊕ Vertex s) :=
 Sum.elim (step Z) (offset l Z) i

lemma generic_test (l s: ℕ) :
   ∃ Z: Coords s, ∀ i j, tests l Z i = tests l Z j → ∀ Y, tests l Y i = tests l Y j := by
 classical
 have lin (X Y: Coords s) (k: ℤ) (i) :
     tests l (mix X Y k) i = tests l Y i + k * tests l X i := by
   rcases i with e|v
   · exact step_mix ..
   · exact offset_mix ..
 let f := fun t: (Edge s ⊕ Vertex s) × (Edge s ⊕ Vertex s) =>
   fun Z: Coords s => tests l Z t.1 - tests l Z t.2
 obtain ⟨Z,hz⟩ := separates univ f (by
   intro X Y k
   refine ⟨mix X Y k,fun i => ?_⟩
   simp only [f,lin];ring)
 exact ⟨Z,fun i j e Y =>
   sub_eq_zero.mp (hz (i,j) (mem_univ _) (sub_eq_zero.mpr e) Y)⟩

lemma side_distinct {l: ℕ} (hl: 2 ≤ l) {t b u c} (eq: side l t b = side l u c) :
   t = u ∧ b = c := by
 cases t <;> cases u <;> cases b <;> cases c <;> simp [side,sign,len] at eq ⊢ <;> omega

lemma side_ne_zero {l: ℕ} (hl: 2 ≤ l) (t b): side l t b ≠ 0 := by
 cases t <;> cases b <;> simp [side,sign,len] <;> omega

end

section
open Finset

def ink: Ink → ℤ := ![0,1,3]
def hue (a: Arc) := ink (last a) - ink (first a)
def totalInk (a: Arc) := ink (first a) + ink (last a)

lemma ink_unique: ∀ a b, ink a = ink b → a = b := by decide
lemma hue_unique: ∀ a b, hue a = hue b → a = b := by decide
lemma hue_range: ∀ a, -3 ≤ hue a ∧ hue a ≤ 3 := by decide
lemma total_range: ∀ a, 1 ≤ totalInk a ∧ totalInk a ≤ 4 := by decide

lemma small_multiple {l: ℕ} (hl: 7 ≤ l) {x y: ℤ} (lo: -6 ≤ y) (hi: y ≤ 6)
   (e: (l:ℤ)*x = y): x = 0 ∧ y = 0 := by
 rcases lt_trichotomy x 0 with h|rfl|h
 · have a: x ≤ -1 := by omega
   have b: (7:ℤ) ≤ l := by omega
   nlinarith
 · simp at e;omega
 · have a: 1 ≤ x := by omega
   have b: (7:ℤ) ≤ l := by omega
   nlinarith

lemma other_ink {l: ℕ} (hl: 7 ≤ l) (t b: Bool) (a c: Arc)
   (eq: (len l (!t):ℤ)*totalInk a + side l t b*hue a =
     (len l (!t):ℤ)*totalInk c + side l t b*hue c): a = c := by
 apply hue_unique
 have ra := hue_range a
 have rc := hue_range c
 have ta := total_range a
 have tc := total_range c
 cases t
 · have e: (l:ℤ)*(totalInk a-totalInk c) = sign b * (hue c - hue a) := by
     simp [side,len] at eq
     linarith
   have sm := small_multiple hl (by cases b <;> simp [sign] <;> omega)
     (by cases b <;> simp [sign] <;> omega) e
   cases b <;> simp [sign] at sm <;> omega
 · have e: (l:ℤ)*(sign b*(hue a-hue c)) = totalInk c-totalInk a := by
     simp [side,len] at eq
     linarith
   have sm := small_multiple hl (by omega) (by omega) e
   cases b <;> simp [sign] at sm <;> omega

variable {s: ℕ}
def probe (t: Bool) (i: Fin s): Coords s :=
 fun u j c => if j = i then (if t = u then ink c else 0) else 0

lemma word_probe (t u: Bool) (i: Fin s) (w: Word s) :
   wordVal (probe t i) u w = if t = u then ink (w i) else 0 := by
 simp [wordVal,probe]

lemma duo_probe (t u: Bool) (i: Fin s) (w: Word s) :
   duo (probe t i) u w = if t = u then 4-ink (w i) else 0 := by
 unfold duo
 rw [sum_eq_single i]
 · by_cases e: t = u
   · simp [probe,e,ink]
   · simp [probe,e]
 · intro j _ ne
   simp [probe,ne]
 · simp

lemma delta_probe (t u: Bool) (i: Fin s) (a: Path s) :
   delta (probe t i) u a = if t = u then hue (a i) else 0 := by
 by_cases e: t = u <;> simp [delta,word_probe,e,hue,pathEnd]

lemma duo_arc_probe (t u: Bool) (i: Fin s) (a: Path s) :
   duo (probe t i) u (absent a) = if t = u then totalInk (a i) else 0 := by
 rw [duo_path]
 by_cases e: t = u <;> simp [word_probe,e,totalInk,pathEnd]

lemma path_test (a b: Edge s) (e: ∀ Z, step Z a = step Z b): a = b := by
 funext t i
 have h := e (probe t i)
 apply hue_unique
 cases t <;> simpa [step,delta_probe] using h

lemma core_test {l: ℕ} (hl: 7 ≤ l) (v w: Core s)
   (e: ∀ Z, offset l Z (.inl v) = offset l Z (.inl w)): v = w := by
 funext t i
 have h := e (probe t i)
 apply ink_unique
 have ne: l ≠ 0 := by omega
 cases t <;> simp [offset,duo_probe,ne] at h <;> omega

lemma end_test {l: ℕ} (hl: 7 ≤ l) (t b: Bool) (v w: Word s) (a c: Path s)
   (e: ∀ Z, offset l Z (.inr (t,b,v,a)) = offset l Z (.inr (t,b,w,c))) :
   v = w ∧ a = c := by
 constructor
 · funext i
   have h := e (probe t i)
   have ne: len l t ≠ 0 := by cases t <;> simp [len]; omega
   apply ink_unique
   simpa [offset,word_probe,duo_arc_probe,delta_probe,ne] using h
 · funext i
   apply other_ink hl t b
   simpa [offset,word_probe,duo_arc_probe,delta_probe] using e (probe (!t) i)

structure Separate (l: ℕ) (Z: Coords s): Prop where
 paths: Function.Injective (step Z)
 vertices: ∀ v w, slope l v = slope l w → offset l Z v = offset l Z w → v = w

lemma separation {l: ℕ} (hl: 7 ≤ l) (s: ℕ) :
   ∃ Z: Coords s, Separate l Z := by
 obtain ⟨Z,test⟩ := generic_test l s
 refine ⟨Z,fun a b eq => path_test a b (test (.inl a) (.inl b) eq),?_⟩
 intro v w sl eq
 have same: ∀ Y, offset l Y v = offset l Y w := test (.inr v) (.inr w) eq
 rcases v with a|⟨t,b,y,c⟩ <;> rcases w with d|⟨u,g,z,j⟩
 · exact congrArg Sum.inl (core_test hl a d same)
 · exact (side_ne_zero (by omega: 2 ≤ l) u g sl.symm).elim
 · exact (side_ne_zero (by omega: 2 ≤ l) t b sl).elim
 · change side l t b = side l u g at sl
   obtain ⟨rfl,rfl⟩ := side_distinct (by omega: 2 ≤ l) sl
   obtain ⟨rfl,rfl⟩ := end_test hl t b y z c j same
   rfl

end

section

open Finset

private lemma twoTerms (b r: ℕ) :
   b^(r+1)+(r+1)*b^r ≤ (b+1)^(r+1) := by
 induction r with
 | zero => simp
 | succ r ih =>
   calc
     _ ≤ (b^(r+1)+(r+1)*b^r)*(b+1) := by
       simp only [pow_succ]
       nlinarith [Nat.zero_le ((r+1)*b^r)]
     _ ≤ (b+1)^(r+1+1) := by rw [pow_succ (b+1) (r+1)]; gcongr

private lemma dropOne (s: ℕ) (hs: 0 < s): 2 * (s-1)^s ≤ s^s := by
 obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
 change 2 * b^(b+1) ≤ (b+1)^(b+1)
 have h := twoTerms b b
 rw [pow_succ b b] at h ⊢
 nlinarith [Nat.zero_le (b^b)]

private lemma cover_bound {q k v m: ℕ} (hk: 0 < k)
   (room: k*(q*v+1) ≤ m): q^v*(k-1)^m < k^m := by
 let a := q*v+1
 have e: q^v < 2^a := by
   calc
     _ ≤ (2^q)^v := Nat.pow_le_pow_left Nat.lt_two_pow_self.le v
     _ = 2^(q*v) := (pow_mul ..).symm
     _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
 obtain ⟨r,he⟩ := Nat.exists_eq_add_of_le room
 change m = k*a+r at he
 by_cases h: k = 1
 · subst k
   have pm: 0 < m := by omega
   simp [pm.ne']
 have pk: 0 < k-1 := by omega
 calc
   _ < 2^a*(k-1)^m := Nat.mul_lt_mul_of_pos_right e (by positivity)
   _ = (2*(k-1)^k)^a * (k-1)^r := by rw [he,pow_add (k-1) (k*a) r,pow_mul (k-1) k a,mul_pow,mul_assoc]
   _ ≤ (k^k)^a*k^r := Nat.mul_le_mul (Nat.pow_le_pow_left (dropOne k hk) _)
     (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
   _ = k^m := by rw [he,pow_add k (k*a) r,pow_mul k k a]

theorem guess_family {V E L: Type} [Fintype V] [Fintype E] [Fintype L]
   {q: ℕ} (hk: 0 < Fintype.card L)
   (room: Fintype.card L*(q*Fintype.card V+1) ≤ Fintype.card E)
   (readout: (V → Fin q) → E → L) :
   ∃ g: E → L, ∀ a: V → Fin q, ∃ e, g e = readout a e := by
 classical
 let C := V → Fin q
 let Away (c: C) (e: E) := {v: L // ¬ v = readout c e}
 let Bad := (c: C) × ((e: E) → Away c e)
 let proj: Bad → (E → L) := fun z e => (z.2 e).val
 by_contra! h
 have surj: Function.Surjective proj := by
   intro g
   obtain ⟨a,hg⟩ := h g
   exact ⟨⟨a,fun e => ⟨g e,hg e⟩⟩,rfl⟩
 have bound := Fintype.card_le_of_surjective proj surj
 have card (c: C) (e: E): Fintype.card (Away c e) = Fintype.card L-1 := by
   unfold Away
   rw [Fintype.card_subtype_compl (fun v => v=readout c e), Fintype.card_subtype_eq]
 have ct: Fintype.card Bad = q^Fintype.card V*(Fintype.card L-1)^Fintype.card E := by
   unfold Bad
   rw [Fintype.card_sigma]
   simp_rw [Fintype.card_pi,card]
   simp [C]
 change Fintype.card (E → L) ≤ Fintype.card Bad at bound
 rw [ct,Fintype.card_fun] at bound
 exact (cover_bound hk room).not_ge bound

abbrev Guess (r: ℕ) := Fin (colours r) × (Bool → Bool → Fin (colours r))
def reading {s r: ℕ} (a: Vertex s → Fin (colours r)) (e: Edge s): Guess r :=
 (a (mid e),fun t b => a (tip e t b))

structure Room (s r: ℕ): Prop where
 paths: Fintype.card (Edge s) ≤ 2^r
 vertices: Fintype.card (Vertex s) ≤ 2^r
 labels: Fintype.card (Guess r)*(colours r*Fintype.card (Vertex s)+1)
   ≤ Fintype.card (Edge s)

lemma enough_room: ∃ s r, Room s r := by
 have label (r: ℕ): Fintype.card (Guess r) = colours r ^ 5 := by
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

lemma Room.labels_exist {s r: ℕ} (h: Room s r) :
   ∃ g: Edge s → Guess r, ∀ a: Vertex s → Fin (colours r), ∃ e, g e = reading a e := by
 refine guess_family ?_ h.labels reading
 let z: Fin (colours r) := ⟨0,by unfold colours;omega⟩
 exact Fintype.card_pos_iff.mpr ⟨(z,fun _ _ => z)⟩

end

section
open Finset

def height {I: Type} [Fintype I] (f: I → ℤ): ℕ :=
 univ.sup fun i => (f i).natAbs

lemma ht_le {I: Type} [Fintype I] (f: I → ℤ) (i: I): (f i).natAbs ≤ height f :=
 le_sup (f:=fun j => (f j).natAbs) (mem_univ i)

lemma small_nondiv {x: ℤ} {p: ℕ} (lt: x.natAbs < p) (ne: x ≠ 0): ¬ (p:ℤ) ∣ x :=
 fun d => lt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.ofNat_dvd_left.mp d))

lemma small_equal {x y: ℤ} {p: ℕ} (h: x ≡ y [ZMOD p]) (lt: (y-x).natAbs < p) :
   x = y := by
 by_contra ne
 exact small_nondiv lt (sub_ne_zero.mpr (Ne.symm ne)) (Int.modEq_iff_dvd.mp h)

lemma dominate {x y a b: ℤ} {k: ℕ} (lt: x.natAbs + y.natAbs < k)
   (eq: x + k*a = y + k*b): a = b := by
 have pk: (k:ℤ) ≠ 0 := by omega
 have dv: (k:ℤ) ∣ y-x := ⟨a-b,by linarith⟩
 have e: x = y := small_equal (Int.modEq_iff_dvd.mpr dv) (by omega)
 exact mul_left_cancel₀ pk (by linarith: (k:ℤ)*a = k*b)

variable {s l: ℕ} {Z X: Coords s} {d: ℤ}
def CoordEq (d: ℤ) (Z X: Coords s): Prop := ∀ t i j, Z t i j ≡ X t i j [ZMOD d]

namespace CoordEq
variable (h: CoordEq d Z X)
include h

lemma word (t w): wordVal Z t w ≡ wordVal X t w [ZMOD d] :=
 Int.ModEq.sum fun i _ => h t i (w i)

lemma two (t w): duo Z t w ≡ duo X t w [ZMOD d] :=
 Int.ModEq.sum fun i _ => (((h t i 0).add (h t i 1)).add (h t i 2)).sub (h t i (w i))

lemma diff (t a): delta Z t a ≡ delta X t a [ZMOD d] :=
 (h.word t _).sub (h.word t _)

lemma path (e): step Z e ≡ step X e [ZMOD d] :=
 (h.diff _ _).add (h.diff _ _)

lemma point (l v): offset l Z v ≡ offset l X v [ZMOD d] := by
 rcases v with w|⟨t,b,w,a⟩
 · exact (h.two _ _).add ((h.two _ _).mul_left _)
 · exact (((h.word _ _).mul_left _).add ((h.two _ _).mul_left _)).add
     ((h.diff _ _).mul_left _)

end CoordEq

lemma separated_placement {I: Type} [Fintype I] {p: I → ℕ} (pr: Primes p)
   (hl: 7 ≤ l) (b: I → ℕ) (X: I → Coords s) :
   ∃ Z, Separate l Z ∧ ∀ i, CoordEq ((p i:ℤ)^b i) Z (X i) := by
 classical
 obtain ⟨U,good⟩ := separation hl s
 choose r hr using fun t j a => pr.place b (fun i => X i t j a)
 let Y: Coords s := fun t j a => r t j a
 let M := ∏ i, p i ^ b i
 let D := height (step Y) + height (offset l Y)
 let k := M*(2*D+1)
 have high: 2*D < k := Nat.le_mul_of_pos_left _ (pr.prod_pos b)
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
   have dv: p i ^ b i ∣ k := dvd_mul_of_dvd_left
     (dvd_prod_of_mem (fun u => p u ^ b u) (mem_univ i)) _
   have dd: (p i:ℤ)^b i ∣ k := by exact_mod_cast dv
   apply Int.ModEq.trans _ (hr t j a i)
   change Y t j a + (k:ℤ)*U t j a ≡ Y t j a [ZMOD _]
   simpa using (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dd (U t j a))).add_left (Y t j a)

lemma Separate.injective (h: Separate l Z) {H: ℕ} (hi: 2*height (offset l Z) < H) :
   Function.Injective (posAt l Z H) := by
 intro v w e
 unfold posAt at e
 rw [mul_comm (slope l v),mul_comm (slope l w)] at e
 have a := ht_le (offset l Z) v
 have b := ht_le (offset l Z) w
 have same := dominate (by omega) e
 rw [same] at e
 exact h.vertices v w same (add_right_cancel e)

end

section
open Finset

variable {s l: ℕ}

def anchor (e: Edge s): Vertex s → Vertex s
 | .inl _ => mid e
 | .inr (t,b,_) => tip e t b

def focal (e: Edge s) (v: Vertex s): Prop := v = anchor e v

instance (e: Edge s) (v: Vertex s): Decidable (focal e v) := by
 unfold focal
 infer_instance

lemma focal_mid (e f: Edge s): focal e (mid f) ↔ mid f = mid e := Iff.rfl
lemma focal_tip (e f: Edge s) (t b): focal e (tip f t b) ↔ tip f t b = tip e t b := Iff.rfl

lemma anchor_slope (e: Edge s) (v): slope l (anchor e v) = slope l v := by
 rcases v with w|⟨t,b,y⟩ <;> rfl

lemma anchor_formula (Z: Coords s) (H: ℤ) (e: Edge s) (v) :
   posAt l Z H v - posAt l Z H (mid e) =
     offset l Z v - offset l Z (anchor e v) + slope l v*(H+step Z e) := by
 rcases v with w|⟨t,b,y⟩
 · simp [posAt,mid,anchor,slope]
 · unfold posAt
   rw [anchor,offset_tip]
   change _ + side l t b * H - (offset l Z (mid e) + 0 * H) =
     _ - _ + side l t b * _
   ring

def separationBound (l: ℕ) (Z: Coords s) :=
 2*(height (offset l Z)+height (step Z))

lemma Separate.offset_small {Z: Coords s} (h: Separate l Z) {p: ℕ}
   (large: separationBound l Z < p) {e: Edge s} {v: Vertex s} (ne: ¬ focal e v) :
   ¬ (p:ℤ) ∣ offset l Z v - offset l Z (anchor e v) := by
 have a := ht_le (offset l Z) v
 have b := ht_le (offset l Z) (anchor e v)
 unfold separationBound at large
 exact small_nondiv (by omega)
   (sub_ne_zero.mpr fun eq => ne (h.vertices _ _ (anchor_slope e v).symm eq))

lemma Separate.step_small {Z: Coords s} (h: Separate l Z) {p: ℕ}
   (large: separationBound l Z < p) {e f: Edge s} (ne: f ≠ e) :
   ¬ (p:ℤ) ∣ step Z f - step Z e := by
 have a := ht_le (step Z) f
 have b := ht_le (step Z) e
 unfold separationBound at large
 exact small_nondiv (by omega) (sub_ne_zero.mpr fun eq => ne (h.paths eq))

abbrev Mode := Bool × Bool

def AtPrime (l p: ℕ) (d: Edge s → ℕ) (a: Mode → Vertex s → ℕ): Prop :=
 ∃ (X: Coords s) (H: ℤ),
   (∀ e, Level p (d e) (H + step X e)) ∧
   ∀ c, ∃ T: ℤ, ∀ v, Level p (a c v) (T+posAt l X H v)

variable {I: Type} [Fintype I]

structure Frame (r l: ℕ) (p: I → ℕ) (d: I → Edge s → ℕ)
   (x: Vertex s → ℤ) (h: Edge s → ℕ): Prop where
 distinct: Function.Injective x
 line: ∀ e t b, x (tip e t b) = x (mid e) + side l t b * h e
 levels: ∀ e, Profile r p (fun i => d i e) (h e)
 only: ∀ e, ∀ q ∈ rest p (h e), ∀ f, f ≠ e → ¬ q ∣ h f
 away: ∀ e, ∀ q ∈ rest p (h e), ∀ v, ¬ focal e v → ¬ (q:ℤ) ∣ x v - x (mid e)

lemma make_frame {Z: Coords s} (sep: Separate l Z) {H r: ℕ}
   (big: 2*height (offset l Z) < H)
   {p: I → ℕ} {d: I → Edge s → ℕ} {h: Edge s → ℕ}
   (stepInfo: ∀ e, (h e:ℤ) = H+step Z e ∧ Profile r p (fun i => d i e) (h e) ∧
     ∀ q ∈ rest p (h e), separationBound l Z < q) :
   Frame r l p d (posAt l Z H) h := by
 have divs (e) (q) (hq: q ∈ rest p (h e)): (q:ℤ) ∣ H+step Z e := by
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

end

section
open Finset

variable {s r l: ℕ} {I: Type} [Fintype I] {p: I → ℕ}

theorem stage (pr: Primes p) (hl: 7 ≤ l) (room: Room s r)
   (cover: ∀ q: ℕ, q.Prime → q ≤ 2^r → ∃ i, q = p i)
   {d: I → Edge s → ℕ} {a: I → Mode → Vertex s → ℕ}
   (localData: ∀ i, AtPrime l (p i) (d i) (a i)) :
   ∃ (x: Vertex s → ℤ) (h: Edge s → ℕ), Frame r l p d x h ∧
     ∀ c: I → Mode, Feasible p (fun i => a i (c i)) x := by
 classical
 choose X H data using localData
 let b (i: I) := univ.sup (d i) + univ.sup (fun t: Mode × Vertex s => a i t.1 t.2) + 1
 have steple (i e): d i e < b i := by
   have le := le_sup (s:=univ) (f:=d i) (mem_univ e)
   unfold b;omega
 have posle (i c v): a i c v < b i := by
   have le: a i c v ≤ univ.sup (fun t: Mode × Vertex s => a i t.1 t.2) :=
     le_sup (f:=fun t: Mode × Vertex s => a i t.1 t.2) (mem_univ (c,v))
   unfold b;omega
 obtain ⟨Z,sep,modZ⟩ := separated_placement pr hl b X
 have localStep (i e): Level (p i) (d i e) (H i+step Z e) :=
   ((data i).1 e).transfer (((modZ i).path e).add_left _) (steple i e)
 obtain ⟨u,h,hu,lock,info⟩ := prescribe_fixed pr rfl room.paths cover (step Z) d H b localStep
   (2*height (offset l Z)) (separationBound l Z)
 refine ⟨posAt l Z u,h,make_frame sep hu info,?_⟩
 intro c i
 obtain ⟨T,hT⟩ := (data i).2 (c i)
 refine ⟨T,fun v => (hT v).transfer ?_ (posle i (c i) v)⟩
 exact (((modZ i).point l v).add ((lock i).mul_left (slope l v))).add_left T

abbrev FreeIndex (p: I → ℕ) (h: Edge s → ℕ) := (e: Edge s) × ↥(rest p (h e))

def freePrime {h: Edge s → ℕ} (w: FreeIndex p h): ℕ := w.2.val

variable {d: I → Edge s → ℕ} {x: Vertex s → ℤ} {h: Edge s → ℕ}

lemma Frame.extend (frame: Frame r l p d x h) (pr: Primes p) :
   Primes (Sum.elim p (freePrime (p:=p) (h:=h))) := by
 have mem (w: FreeIndex p h) := mem_rest.mp w.2.property
 apply pr.join
 · constructor
   · exact fun w => Nat.prime_of_mem_primeFactors (mem w).1
   · rintro ⟨e,i⟩ ⟨f,j⟩ eq
     change i.val = j.val at eq
     have same: f = e := by
       by_contra ne
       exact frame.only e i.val i.property f ne (by
         rw [eq];exact Nat.dvd_of_mem_primeFactors (mem_rest.mp j.property).1)
     subst f
     rw [Subtype.ext eq]
 · exact fun i w => ((mem w).2 i).symm

end

section
open Finset

def lead (p l k: ℕ) (m: ℤ): ℤ :=
 if k = 0 then l+1 else (p:ℤ)^k - m

lemma lead_level {p l: ℕ} (pp: p.Prime) (big: 2*l+1 < p) (d k: ℕ)
   {m z: ℤ} (hm: m.natAbs ≤ l) (hz: z.natAbs ≤ l) :
   Level p (d + if z=m then k else 0) ((p:ℤ)^d*(lead p l k m + z)) := by
 by_cases e: k = 0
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
   have dd: (p:ℤ) ∣ (p:ℤ)^k := dvd_pow_self _ e
   apply small_nondiv (by omega: (z-m).natAbs < p) (sub_ne_zero.mpr ne)
   rw [show z-m = (p:ℤ)^k - m + z - (p:ℤ)^k by ring]
   exact dvd_sub dv dd

lemma two_digits {p: ℕ} (pp: p.Prime) (a b c: ℤ)
   (small: a.natAbs < p) (unit: ¬ (p:ℤ) ∣ b) :
   Level p (if a = 0 then 1 else 0) (a+p*b+(p:ℤ)^2*c) := by
 by_cases e: a = 0
 · rw [if_pos e,e]
   apply Level.of_eq (y:=b+(p:ℤ)*c) (by ring) pp.pos
   exact fun dv => unit ((dvd_add_left (dvd_mul_right _ _)).mp dv)
 rw [if_neg e,Level.iff_zero]
 intro dv
 exact small_nondiv small e ((dvd_add_left (dvd_mul_right _ _)).mp
   ((dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide: 2 ≠ 0)) _)).mp dv))

variable {s l: ℕ}

lemma slope_small (hl: 1 ≤ l) (v: Vertex s): (slope l v).natAbs ≤ l := by
 rcases v with w|⟨t,b,y⟩
 · simp [slope]
 · cases t <;> cases b <;> simp [slope,side,sign,len] <;> omega

lemma offset_zero (l: ℕ) (v: Vertex s): offset l 0 v = 0 := by
 rcases v with w|⟨t,b,y,a⟩ <;> simp [offset,duo,delta,wordVal]

lemma step_zero (e: Edge s): step 0 e = 0 := by simp [step,delta,wordVal]

def concentrated (e: Edge s) (d: ℕ) (g: Edge s) := if g = e then d else 0

def raised (l: ℕ) (e: Edge s) (d k: ℕ) (m: ℤ) (v: Vertex s): ℕ :=
 if focal e v then d + if slope l v = m then k else 0 else 0

lemma isolated_prime {p: ℕ} {U: Coords s} (sep: Separate l U)
   (hl: 1 ≤ l) (pp: p.Prime) (bound: separationBound l U < p) (big: 2*l+1 < p)
   (e: Edge s) {d: ℕ} (pd: 0 < d) (k: Mode → ℕ) (m: Mode → ℤ)
   (small: ∀ c, (m c).natAbs ≤ l) :
   AtPrime l p (concentrated e d) (fun c => raised l e d (k c) (m c)) := by
 let H := (p:ℤ)^d - step U e
 have key: H + step U e = (p:ℤ)^d := sub_add_cancel _ _
 have dvd: (p:ℤ) ∣ (p:ℤ)^d := dvd_pow_self _ pd.ne'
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
 have eq: (p:ℤ)^d*lead p l (k c) (m c) - posAt l U H (mid e) + posAt l U H v =
     offset l U v - offset l U (anchor e v) +
       (p:ℤ)^d*(lead p l (k c) (m c) + slope l v) := by
   have a := anchor_formula (l:=l) U H e v
   rw [key] at a
   linarith
 simp only [eq,raised]
 split
 · rename_i h
   have he: offset l U v = offset l U (anchor e v) := congrArg (offset l U) h
   rw [he,sub_self,zero_add]
   exact lead_level pp big d _ (small c) (slope_small hl v)
 · rename_i ne
   rw [Level.iff_zero]
   exact fun dv => sep.offset_small bound ne
     ((dvd_add_left (dvd_mul_of_dvd_left dvd _)).mp dv)

end

section
open Finset

variable {s: ℕ}

def countInk (v w: Word s) := #{i | w i = v i}

lemma count_top (v w: Word s): countInk v w ≤ s := by
 simpa [countInk] using (card_le_card (filter_subset (fun i => w i = v i) univ))

lemma count_full {v w: Word s}: countInk v w = s ↔ w = v := by
 constructor
 · intro h
   have full: {i ∈ (univ: Finset (Fin s)) | w i = v i} = univ :=
     eq_of_subset_of_card_le (filter_subset _ _) (by simpa [countInk] using h.ge)
   funext i
   exact (mem_filter.mp (show i ∈ {j ∈ (univ: Finset (Fin s)) | w j = v j} by rw [full];simp)).2
 · rintro rfl
   simp [countInk]

lemma count_none (a: Path s): countInk (pathEnd a false) (pathEnd a true) = 0 := by
 unfold countInk
 apply card_eq_zero.mpr
 exact eq_empty_iff_forall_notMem.mpr fun i h =>
   endpoints_ne (a i) (mem_filter.mp h).2.symm

def pointAt (t: Bool) (w: Word s): Coords s :=
 fun u i j => if t = u then if j = w i then 1 else 0 else 0

lemma word_count (t u: Bool) (v w: Word s) :
   wordVal (pointAt t v) u w = if t = u then (countInk v w:ℤ) else 0 := by
 by_cases e: t=u
 · simp [pointAt,wordVal,e,countInk]
 · simp [pointAt,wordVal,e]

lemma step_count (t: Bool) (w: Word s) (g: Edge s) :
   step (pointAt t w) g =
     (countInk w (pathEnd (g t) true):ℤ) - countInk w (pathEnd (g t) false) := by
 cases t <;> simp [step,delta,word_count]

lemma mid_count (l: ℕ) (t: Bool) (w: Word s) (g: Edge s) :
   offset l (pointAt t w) (mid g) =
     (len l t:ℤ) * (countInk w (pathEnd (g t) false) + (countInk w (pathEnd (g t) true):ℤ)) := by
 cases t <;> simp [mid,offset,duo_path,word_count,len]

def expose (e: Edge s) (t bit: Bool): Coords s :=
 if bit then pointAt t (pathEnd (e t) false) else 0

lemma same_step (e g: Edge s) (t bit: Bool) :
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

lemma same_mid (l: ℕ) (e g: Edge s) (t bit: Bool)
   (eq: step (expose e t bit) g = step (expose e t bit) e) :
   offset l (expose e t bit) (mid g) = offset l (expose e t bit) (mid e) := by
 rcases (same_step e g t bit).mp eq with rfl|same
 · simp [expose,offset_zero]
 cases bit
 · simp [expose,offset_zero]
 simp only [expose,if_true,mid_count]
 have ce: countInk (pathEnd (e t) false) (pathEnd (g t) true) = 0 := by
   rw [← same,count_none]
 rw [ce,count_none,same]

lemma same_tip (l: ℕ) (e g: Edge s) (t bit u b: Bool)
   (eq: step (expose e t bit) g = step (expose e t bit) e) :
   offset l (expose e t bit) (tip g u b) = offset l (expose e t bit) (tip e u b) := by
 rw [offset_tip,offset_tip,eq,same_mid l e g t bit eq]

lemma equal_tip_cases {e g: Edge s} {t u b: Bool} (bit: Bool)
   (hit: focal e (tip g u b)) :
   step (expose e t bit) g = step (expose e t bit) e ∨
     (bit = true ∧ u = t ∧ b = true) := by
 have eq: tip g u b = tip e u b := hit
 have pair: pathEnd (g u) b = pathEnd (e u) b ∧ g (!u) = e (!u) := by
   simpa [tip] using eq
 rw [same_step]
 by_cases h: u = t
 · subst u
   cases bit <;> cases b <;> simp_all
 · have same: (!u) = t := by cases u <;> cases t <;> simp_all
   exact Or.inl (Or.inr (by rw [←same,pair.2]))

lemma other_high_step {e g: Edge s} {t: Bool} (ne: g ≠ e)
   (hit: focal e (tip g t true)) :
   step (expose e t true) g ≠ step (expose e t true) e := by
 intro eq
 have left := ((same_step e g t true).mp eq).resolve_left (by decide)
 have ep: tip g t true = tip e t true := hit
 have right: pathEnd (g t) true = pathEnd (e t) true ∧ g (!t) = e (!t) := by
   simpa [tip] using ep
 have both: g t = e t := by
   funext i
   exact arc_ext _ _ (congrFun left i) (congrFun right.1 i)
 apply ne
 funext u
 by_cases h: u=t
 · rw [h,both]
 · have diff: u = (!t) := by cases u <;> cases t <;> simp_all
   rw [diff,right.2]

end

section
open Finset

variable {s l: ℕ}

def switchD (e: Edge s) (t bit: Bool) (g: Edge s): ℕ :=
 if g=e then 2 else if step (expose e t bit) g = step (expose e t bit) e then 1 else 0

def switchA (l: ℕ) (e: Edge s) (t bit: Bool) (v: Vertex s): ℕ :=
 if focal e v then 2 + if slope l v = side l t true then bit.toNat else 0
 else if offset l (expose e t bit) v = offset l (expose e t bit) (anchor e v) then 1 else 0

lemma switch_A_mid {e g: Edge s} {t bit: Bool} (hl: 2 ≤ l) :
   switchA l e t bit (mid g) =
     if mid g = mid e then 2 else
     if offset l (expose e t bit) (mid g) = offset l (expose e t bit) (mid e) then 1 else 0 := by
 have z: (0:ℤ) ≠ side l t true := (side_ne_zero hl _ _).symm
 simp only [switchA,focal_mid,show slope l (mid g) = 0 by rfl, if_neg z, add_zero]
 rfl

lemma switch_A_tip {e g: Edge s} {t bit u b: Bool} (hl: 2 ≤ l) :
   switchA l e t bit (tip g u b) =
     if focal e (tip g u b) then 2+(if u=t ∧ b=true then bit.toNat else 0)
     else if offset l (expose e t bit) (tip g u b) =
       offset l (expose e t bit) (tip e u b) then 1 else 0 := by
 have eq: slope l (tip g u b) = side l t true ↔ u=t ∧ b=true :=
   ⟨fun h => side_distinct hl (show side l u b = side l t true from h),
     by rintro ⟨rfl,rfl⟩;rfl⟩
 simp only [switchA,eq]
 rfl

lemma switch_prime {p: ℕ} {U: Coords s} (sep: Separate l U)
   (hl: 2 ≤ l) (pp: p.Prime) (bound: separationBound l U < p)
   (big: 2*l+1 < p) (e: Edge s) (t bit: Bool)
   (tiny: separationBound l (expose e t bit) < p) :
   AtPrime l p (switchD e t bit) (fun _ => switchA l e t bit) := by
 let X := expose e t bit
 let Z := mix U X p
 let H := (p:ℤ)^2 - step Z e
 let m := side l t true
 let w := lead p l bit.toNat m
 let T := (p:ℤ)^2*w - posAt l Z H (mid e)
 have hh: H + step Z e = (p:ℤ)^2 := sub_add_cancel _ _
 have small: 2*(height (offset l X)+height (step X)) < p := tiny
 refine ⟨Z,H,?_,fun _ => ⟨T,?_⟩⟩
 · intro g
   unfold switchD
   by_cases ne: g = e
   · rw [if_pos ne,ne,hh]
     exact Level.pure pp _
   rw [if_neg ne]
   have h1 := ht_le (step X) g
   have h2 := ht_le (step X) e
   have eq: H + step Z g = step X g - step X e +
       (p:ℤ)*(step U g-step U e) + (p:ℤ)^2*1 := by
     unfold H Z
     rw [step_mix,step_mix];ring
   rw [eq]
   simpa only [sub_eq_zero] using
     two_digits pp (step X g-step X e) (step U g-step U e) 1 (by omega)
       (sep.step_small bound ne)
 · intro v
   have eq: T + posAt l Z H v = offset l Z v - offset l Z (anchor e v) +
       (p:ℤ)^2*(w+slope l v) := by
     have a := anchor_formula (l:=l) Z H e v
     rw [hh] at a
     unfold T
     linarith
   rw [eq]
   change Level p (switchA l e t bit v) _
   unfold switchA
   by_cases he: focal e v
   · rw [if_pos he,show offset l Z v = offset l Z (anchor e v) from congrArg _ he,
       sub_self,zero_add]
     have sm: m.natAbs ≤ l := by
       change (side l t true).natAbs ≤ l
       cases t <;> simp [side,sign,len]; omega
     exact lead_level pp big 2 bit.toNat sm (slope_small (by omega) v)
   · rw [if_neg he]
     have eq': offset l Z v - offset l Z (anchor e v) =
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

end

section
open Finset

def Allowed (d x y b: ℕ): Prop :=
 (d=0 ∧ b=0 ∧ (x≤1 ∨ x=3) ∧ (y≤1 ∨ y=3)) ∨
 (d=1 ∧ b=0 ∧ (x=1 ∨ x=2) ∧ (y=1 ∨ y=2)) ∨
 (d=2 ∧ b≤1 ∧ x=2 ∧ y=2+b)

variable {s l: ℕ}

structure Compatible (d: Edge s → ℕ) (a: Vertex s → ℕ) (k: Edge s → Bool → ℕ): Prop where
 center: ∀ g, d g ≤ a (mid g) ∧ a (mid g) ≤ 2
 pair: ∀ g u, Allowed (d g) (a (tip g u false)) (a (tip g u true)) (k g u)

def switchBit (e: Edge s) (t bit: Bool) (g: Edge s) (u: Bool) :=
 if (e,t) = (g,u) then bit.toNat else 0

lemma outer_unit {e g: Edge s} {t bit: Bool} (hl: 2 ≤ l)
   (h: step (expose e t bit) g ≠ step (expose e t bit) e) (u b: Bool) :
   switchA l e t bit (tip g u b) ≤ 1 ∨ switchA l e t bit (tip g u b) = 3 := by
 rw [switch_A_tip hl]
 by_cases hit: focal e (tip g u b)
 · obtain ⟨rfl,rfl,rfl⟩ := (equal_tip_cases (t:=t) bit hit).resolve_left h
   simp [hit]
 · rw [if_neg hit]
   split <;> omega

lemma outer_one {e g: Edge s} {t bit: Bool} (hl: 2 ≤ l) (ne: g ≠ e)
   (h: step (expose e t bit) g = step (expose e t bit) e) (u b: Bool) :
   switchA l e t bit (tip g u b) = 1 ∨ switchA l e t bit (tip g u b) = 2 := by
 rw [switch_A_tip hl]
 by_cases hit: focal e (tip g u b)
 · rw [if_pos hit]
   by_cases high: u=t ∧ b=true
   · obtain ⟨rfl,rfl⟩ := high
     cases bit
     · simp
     · exact (other_high_step ne hit h).elim
   · simp [high]
 · rw [if_neg hit,if_pos (same_tip l e g t bit u b h)]
   exact Or.inl rfl

lemma compatible_switch (hl: 2 ≤ l) (e: Edge s) (t bit: Bool) :
   Compatible (switchD e t bit) (switchA l e t bit) (switchBit e t bit) := by
 constructor
 · intro g
   rw [switch_A_mid hl,switchD]
   by_cases ge: g = e
   · subst g;simp
   rw [if_neg ge]
   by_cases eq: step (expose e t bit) g = step (expose e t bit) e
   · rw [if_pos eq,if_pos (same_mid l e g t bit eq)]
     split <;> omega
   · rw [if_neg eq]
     split_ifs <;> omega
 intro g u
 by_cases ne: g = e
 · subst g
   have a (b): focal e (tip e u b) := rfl
   refine Or.inr (Or.inr ?_)
   rw [switch_A_tip hl,switch_A_tip hl,if_pos (a false),if_pos (a true)]
   by_cases eq: u=t <;> cases bit <;> simp [switchBit,switchD,eq,show t=u ↔ u=t from eq_comm]
 have key: switchBit e t bit g u = 0 := by
   rw [switchBit,if_neg]
   exact fun h => ne (congrArg Prod.fst h.symm)
 rw [key,switchD,if_neg ne]
 by_cases h: step (expose e t bit) g = step (expose e t bit) e
 · rw [if_pos h]
   exact Or.inr (Or.inl ⟨rfl,rfl,outer_one hl ne h _ _,outer_one hl ne h _ _⟩)
 · rw [if_neg h]
   exact Or.inl ⟨rfl,rfl,outer_unit hl h _ _,outer_unit hl h _ _⟩

def freeLevel (e: Edge s) (v: Vertex s): ℕ := if focal e v then 1 else 0

lemma compatible_free (e: Edge s) :
   Compatible (concentrated e 1) (freeLevel e) (fun _ _ => 0) := by
 constructor
 · intro g
   by_cases ge: g = e
   · subst g;simp [concentrated,freeLevel,focal_mid]
   · simp [concentrated,ge,freeLevel];split <;> omega
 intro g u
 by_cases ge: g = e
 · subst g
   exact Or.inr (Or.inl (by simp [concentrated,freeLevel,focal_tip]))
 · refine Or.inl ?_
   simp only [concentrated,if_neg ge,freeLevel]
   split_ifs <;> simp

end

section
open Finset
variable {s l r: ℕ} {I: Type} [Fintype I] {p: I → ℕ} {h: Edge s → ℕ}
   {d: I → Edge s → ℕ} {x: Vertex s → ℤ}

def Covers (p: I → ℕ) (a: ℕ): Prop :=
 ∀ q: ℕ, q.Prime → q ≤ a → ∃ i, q = p i

omit [Fintype I] in
lemma Covers.mono {a b: ℕ} (h: Covers p a) (le: b ≤ a): Covers p b :=
 fun q hp hb => h q hp (hb.trans le)

lemma Covers.free {a: ℕ} (cv: Covers p a) (w: FreeIndex p h): a < freePrime w := by
 obtain ⟨hq,off⟩ := mem_rest.mp w.2.property
 by_contra! le
 obtain ⟨i,hi⟩ := cv w.2.val (Nat.prime_of_mem_primeFactors hq) le
 exact off i hi

lemma Frame.free_count (fr: Frame r l p d x h) :
   Fintype.card (FreeIndex p h) ≤ Fintype.card (Edge s)*colours r := by
 unfold FreeIndex
 rw [Fintype.card_sigma]
 calc
   _ ≤ ∑ _e: Edge s, colours r := by
     apply sum_le_sum
     intro e _
     rw [Fintype.card_coe]
     exact (fr.levels e).few.le
   _ = _ := by simp

lemma Frame.free_val (fr: Frame r l p d x h) (g: Edge s) (w: FreeIndex p h) :
   (h g).factorization (freePrime w) = concentrated w.1 1 g := by
 unfold concentrated
 split
 · rename_i he
   subst g
   exact (fr.levels w.1).single _ w.2.property
 · rename_i ne
   exact Nat.factorization_eq_zero_of_not_dvd (fr.only _ _ w.2.property g ne)

lemma Frame.prime_support (_fr: Frame r l p d x h) (g: Edge s)
   {q: ℕ} (mem: q ∈ (h g).primeFactors) :
   (∃ i, q = p i) ∨ ∃ w: FreeIndex p h, q = freePrime w := by
 by_cases hit: ∃ i, q = p i
 · exact .inl hit
 · have out: q ∈ rest p (h g) := mem_rest.mpr ⟨mem,not_exists.mp hit⟩
   exact .inr ⟨⟨g,⟨q,out⟩⟩,rfl⟩

lemma Frame.at_anchor (fr: Frame r l p d x h) (e: Edge s) (v) :
   x (anchor e v) = x (mid e) + slope l v * h e := by
 rcases v with w|⟨t,b,y⟩
 · simp [anchor,slope]
 · exact fr.line e t b

lemma Frame.free_placement (fr: Frame r l p d x h)
   (hl: 1 ≤ l) (cv: Covers p (2*l+1)) :
   Feasible (freePrime (p:=p) (h:=h)) (fun w => freeLevel w.1) x := by
 intro w
 let e := w.1
 let q := freePrime w
 have large: 2*l+1 < q := cv.free w
 have pp: q.Prime := Nat.prime_of_mem_primeFactors (mem_rest.mp w.2.property).1
 have one: Level q 1 (h e:ℤ) := (Level.exact_nat pp (fr.levels e).pos).mpr
   ((fr.levels e).single q w.2.property)
 have hd: (q:ℤ) ∣ h e := by simpa using one.1
 refine ⟨(l+1:ℤ)*h e-x (mid e),fun v => ?_⟩
 change Level q (freeLevel e v) _
 unfold freeLevel
 split
 · rename_i key
   have eq: x v = x (mid e) + slope l v * h e :=
     (congrArg x key).trans (fr.at_anchor e v)
   rw [eq,show (l+1:ℤ)*h e-x (mid e)+(x (mid e)+slope l v*h e) =
     (l+1+slope l v)*h e by ring]
   have sm := slope_small hl v
   have unit: ¬(q:ℤ) ∣ (l+1+slope l v) := small_nondiv (by omega) (by omega)
   refine ⟨dvd_mul_of_dvd_right one.1 _,fun d₂ => ?_⟩
   obtain ⟨y,hy⟩ := hd
   rw [hy,mul_left_comm, pow_succ, pow_one] at d₂
   obtain ⟨b,hb⟩ := d₂
   have pz: (q:ℤ) ≠ 0 := by omega
   rw [mul_assoc] at hb
   have div: (q:ℤ) ∣ (l+1+slope l v)*y := ⟨b,mul_left_cancel₀ pz hb⟩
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

end

section
open Finset

def outerCount (d x y: ℕ) := (x-d+1)*(y-d+1)

structure Fits (d x y z: ℕ): Prop where
 mid: d ≤ x
 left: d ≤ y
 right: d ≤ z

variable {s n: ℕ} {I J: Type} [Fintype I] [Fintype J]
 {p: I → ℕ} {d: I → ℕ} {a: I → Vertex s → ℕ} {g: Edge s} {t: Bool}
 {D E C B: ℕ}

structure Counts (n: ℕ) (p: I → ℕ) (d: I → ℕ) (a: I → Vertex s → ℕ) (g: Edge s)
   (t: Bool) (D E C B: ℕ): Prop where
 fits: ∀ i, Fits (d i) (a i (mid g)) (a i (tip g t false)) (a i (tip g t true))
 center: (∏ i, localCount (n.factorization (p i)) 2 (d i) (a i (mid g))) * D = C
 outer: (∏ i, outerCount (d i) (a i (tip g t false)) (a i (tip g t true))) * E = B

lemma Counts.join {p': J → ℕ} {d': J → ℕ} {a': J → Vertex s → ℕ} {D' E' C' B': ℕ}
   (h: Counts n p d a g t D E C B) (k: Counts n p' d' a' g t D' E' C' B') :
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

lemma Counts.realize {r h: ℕ} {f: Vertex s → ℕ}
   (hc: Counts n p d a g t D E C B)
   (pr: Primes p) (hn: 0 < n) (kn: Known p n) (ph: 0 < h)
   (kh: Known p h) (exp: ∀ i, h.factorization (p i) = d i)
   (prof: ∀ v, Profile r p (fun i => a i v) (f v)) :
   h ∣ f (mid g) ∧ h ∣ f (tip g t false) ∧ h ∣ f (tip g t true) ∧
   (n*(f (mid g)/h)^2).divisors.card * D = C * 3^(rest p (f (mid g))).card ∧
   ((f (tip g t false)/h).divisors.card * (f (tip g t true)/h).divisors.card) * E =
     B * 2^((rest p (f (tip g t false))).card+(rest p (f (tip g t true))).card) := by
 have cut (v) (fit: ∀ i, d i ≤ a i v): h ∣ f v := by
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
 · have eq (v) (dvd: h ∣ f v): (f v/h).divisors.card =
       (∏ i, (a i v-d i+1)) * 2^(rest p (f v)).card := by
     simpa only [pow_one,one_mul,localCount,Nat.factorization_one,Finsupp.zero_apply,
       zero_add,exp] using
       count_quotient pr (prof v) (by decide: 0 < 1) (Known.one _) kh dvd 1
   rw [eq _ cl, eq _ cr, mul_mul_mul_comm,mul_right_comm,←prod_mul_distrib,
     ←pow_add]
   exact congrArg (fun z => z * 2^((rest p (f (tip g t false))).card+
     (rest p (f (tip g t true))).card)) hc.outer

end

section
open Finset

def rawC (a: ℕ) := if a = 1 then 3 else if a = 2 then 5 else 1
def rawO (a: ℕ) := if a = 1 then 2 else if a = 3 then 4 else 1

lemma low_core {d a: ℕ} (h: d ≤ a ∧ a ≤ 2) :
   ∃ u v: ℕ, u ≤ 2 ∧ v ≤ 2 ∧
     localCount 0 2 d a * 15 = rawC a * 3^u * 5^v := by
 by_cases e: d=0
 · refine ⟨1,1,by decide,by decide,?_⟩
   subst d
   have bd := h.2
   interval_cases a <;> decide
 have dd: d=1 ∨ d=2 := by omega
 rcases dd with rfl|rfl
 · rcases (by omega: a=1 ∨ a=2) with rfl|rfl
   · exact ⟨0,1,by decide⟩
   · exact ⟨2,0,by decide⟩
 · have eq: a=2 := by omega
   subst a;exact ⟨1,0,by decide⟩

lemma low_ends {d x y b: ℕ} (h: Allowed d x y b) :
   ∃ w: ℕ, w ≤ 3 ∧
     outerCount d x y * 16 = rawO x * rawO y * 2^(2*w+b) := by
 rcases h with ⟨rfl,rfl,xh,yh⟩|⟨rfl,rfl,xh,yh⟩|⟨rfl,hb,rfl,rfl⟩
 · have eq (a: ℕ) (ha: a ≤ 1 ∨ a = 3): rawO a = a+1 := by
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

lemma Allowed.le {d x y b: ℕ} (h: Allowed d x y b): d ≤ x ∧ d ≤ y := by
 unfold Allowed at h
 omega

lemma large_off {n p: ℕ} (hn: 0 < n) (hp: n < p): n.factorization p = 0 :=
 Nat.factorization_eq_zero_of_not_dvd fun d => hp.not_ge (Nat.le_of_dvd hn d)

variable {I: Type} [Fintype I] {s n: ℕ}

def lowC (a: I → Vertex s → ℕ) (v: Vertex s) := ∏ i, rawC (a i v)
def lowO (a: I → Vertex s → ℕ) (v: Vertex s) := ∏ i, rawO (a i v)

theorem low_counts {p: I → ℕ} (hn: 0 < n) (hp: ∀ i, n < p i)
   {d: I → Edge s → ℕ} {a: I → Vertex s → ℕ} {k: I → Edge s → Bool → ℕ}
   (h: ∀ i, Compatible (d i) (a i) (k i)) (g: Edge s) (t: Bool) :
   ∃ u v w: ℕ, u ≤ 2*Fintype.card I ∧ v ≤ 2*Fintype.card I ∧ w ≤ 3*Fintype.card I ∧
     Counts n p (fun i => d i g) a g t (15^Fintype.card I) (16^Fintype.card I)
       (lowC a (mid g) * 3^u * 5^v)
       (lowO a (tip g t false) * lowO a (tip g t true) * 2^(2*w+∑ i, k i g t)) := by
 choose U V hm using fun i => low_core ((h i).center g)
 choose W ho using fun i => low_ends ((h i).pair g t)
 have ub (b: I → ℕ) (c: ℕ) (hb: ∀ i, b i ≤ c) :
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

end

section
open Finset

abbrev Kind := Fin 3
def baseLevel: Kind → ℕ := ![22,27,7]
def addition: Kind → ℕ := ![5,121,6]
def gainC: Kind → ℕ := ![9,45,1]
def gainO: Kind → ℕ := ![1,1,4]
def costC (k: Kind) := 2 * baseLevel k + 1
def costO (k: Kind) := (baseLevel k + 1)^2

variable {s l: ℕ}
def raiseBy (k: Kind) (c: Mode) := if c.1 then addition k else 0
def raiseAt (l: ℕ) (k: Kind) (c: Mode): ℤ := if k=2 then side l c.2 true else 0

def activeD (e: Edge s) (k: Kind) := concentrated e (baseLevel k)
def activeA (l: ℕ) (e: Edge s) (k: Kind) (c: Mode) :=
 raised l e (baseLevel k) (raiseBy k c) (raiseAt l k c)

lemma active_prime {p: ℕ} {U: Coords s} (sep: Separate l U)
   (hl: 2 ≤ l) (pp: p.Prime) (bound: separationBound l U < p)
   (big: 2*l+1 < p) (e: Edge s) (k: Kind) :
   AtPrime l p (activeD e k) (activeA l e k) := by
 apply isolated_prime sep (by omega) pp bound big e (by fin_cases k <;> decide)
 intro c
 rw [raiseAt]
 split
 · cases h: c.2 <;> simp [side,sign,len];omega
 · simp

lemma center_level (hl: 2 ≤ l) (e: Edge s) (k: Kind) (c: Mode) :
   activeA l e k c (mid e) = baseLevel k + if k=2 then 0 else raiseBy k c := by
 have ne := (side_ne_zero hl c.2 true).symm
 unfold activeA raised raiseAt
 rw [if_pos (show focal e (mid e) from rfl), show slope l (mid e) = 0 from rfl]
 by_cases h: k = 2 <;> simp [h,ne]

lemma end_level (hl: 2 ≤ l) (e: Edge s) (k: Kind) (c: Mode) (b: Bool) :
   activeA l e k c (tip e c.2 b) =
     baseLevel k + if k=2 ∧ b=true then raiseBy k c else 0 := by
 have ne := side_ne_zero hl c.2 b
 have same: side l c.2 b = side l c.2 true ↔ b = true :=
   ⟨fun h => (side_distinct hl h).2,by rintro rfl;rfl⟩
 unfold activeA raised raiseAt
 rw [if_pos (show focal e (tip e c.2 b) from rfl),
   show slope l (tip e c.2 b) = side l c.2 b from rfl]
 by_cases h: k = 2 <;> simp [h,ne,same]

lemma active_local (hl: 2 ≤ l) (e g: Edge s) (k: Kind) (c: Mode)
   (t: Bool) (same: g = e → c.2 = t) :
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
 by_cases eq: g = e
 · subst g
   rw [←same rfl,center_level hl,end_level hl,end_level hl]
   simp only [activeD,concentrated,if_true]
   refine ⟨⟨Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..⟩,?_⟩
   rcases c with ⟨flag,t⟩
   have pick: k=0 ∨ k=1 ∨ k=2 := (by decide: ∀ i: Kind, i=0 ∨ i=1 ∨ i=2) k
   rcases pick with rfl|rfl|rfl <;> cases flag <;> cases t <;> decide
 · have zero: activeD e k g = 0 := if_neg eq
   simp only [zero,if_neg eq,localCount,outerCount,Nat.sub_zero,zero_add,mul_one]
   exact ⟨⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,trivial,trivial⟩

end

section
open Finset

abbrev Slot (s L: ℕ) := Kind × Fin L × Edge s
variable {s L l: ℕ}

def slotsD (j: Slot s L) := activeD j.2.2 j.1
def slotsA (l: ℕ) (j: Slot s L) := activeA l j.2.2 j.1

def selectMode (win: Edge s → Bool) (cut: Edge s → Kind → ℕ) (j: Slot s L): Mode :=
 (decide (j.2.1.val < cut j.2.2 j.1),win j.2.2)

def slotCost (v: Kind → ℕ) (L: ℕ) := ∏ k, v k ^ L
def slotGain (v: Kind → ℕ) (d: Kind → ℕ) := ∏ k, v k ^ d k

lemma initial_slots {L d: ℕ} (hd: d ≤ L) (b: ℕ) :
   (∏ i: Fin L, if i.val < d then b else 1) = b^d := by
 rw [Fin.prod_univ_eq_prod_range (fun j => if j < d then b else 1) L,←prod_filter]
 have s: {j ∈ range L | j < d} = range d := by ext j;simp;omega
 rw [s,prod_const,card_range]

lemma cost_slots (v: Kind → ℕ) (g: Edge s) :
   (∏ j: Slot s L, if g=j.2.2 then v j.1 else 1) = slotCost v L := by
 rw [Fintype.prod_prod_type]
 refine prod_congr rfl ?_
 intro k _
 rw [Fintype.prod_prod_type]
 simp

lemma gain_slots {win: Edge s → Bool} {cut: Edge s → Kind → ℕ}
   (bound: ∀ g k, cut g k ≤ L) (v: Kind → ℕ) (g: Edge s) :
   (∏ j: Slot s L, if g=j.2.2 then if (selectMode win cut j).1 then v j.1 else 1 else 1)
     = slotGain v (cut g) := by
 rw [Fintype.prod_prod_type]
 refine prod_congr rfl ?_
 intro k _
 rw [Fintype.prod_prod_type,←initial_slots (bound g k)]
 refine prod_congr rfl ?_
 intro i _
 simp only [selectMode,decide_eq_true_eq]
 exact Fintype.prod_ite_eq g (fun e => if i.val < cut e k then v k else 1)

lemma center_gain (a: Kind → ℕ) :
   slotGain gainC a = 3^(2*a 0+2*a 1) * 5^a 1 := by
 rw [slotGain,Fin.prod_univ_three]
 change 9^a 0 * 45^a 1 * 1^a 2 = _
 rw [show (9:ℕ) = 3^2 by rfl,show (45:ℕ)=3^2*5 by rfl,mul_pow,
   one_pow,mul_one,←pow_mul,←pow_mul,←mul_assoc,←pow_add]

lemma outer_gain (a: Kind → ℕ) :
   slotGain gainO a = 2^(2*a 2) := by
 rw [slotGain,Fin.prod_univ_three]
 change 1^a 0 * 1^a 1 * 4^a 2 = _
 rw [one_pow,one_pow,one_mul,one_mul,pow_mul]
 rfl

def slotC (a: Slot s L → Vertex s → ℕ) (v: Vertex s) := ∏ i, (2*a i v+1)
def slotO (a: Slot s L → Vertex s → ℕ) (v: Vertex s) := ∏ i, (a i v+1)

lemma slot_counts {p: Slot s L → ℕ} {n: ℕ} (hn: 0 < n) (hp: ∀ i, n < p i)
   (hl: 2 ≤ l) (win: Edge s → Bool) {cut: Edge s → Kind → ℕ}
   (bound: ∀ g k, cut g k ≤ L) (g: Edge s) :
   let a := fun j: Slot s L => slotsA l j (selectMode win cut j)
   Counts n p (fun j => slotsD j g) a g (win g) (slotCost costC L) (slotCost costO L)
     (slotC a (mid g)*3^(2*cut g 0+2*cut g 1)*5^cut g 1)
     (slotO a (tip g (win g) false)*slotO a (tip g (win g) true)*2^(2*cut g 2)) := by
 intro a
 have single (j: Slot s L) :=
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

end

section
open Finset

variable {l p n s P: ℕ}

def smallSet (P l: ℕ) := (band 0 P).erase l
abbrev Small (P l: ℕ) := ↥(smallSet P l)
abbrev Base (P l: ℕ) := Small P l ⊕ Unit
def rootPrime (i: Base P l): ℕ := Sum.elim (fun j: Small P l => j.val) (fun _ => l) i

lemma small_spec (i: Small P l): i.val.Prime ∧ i.val ≤ P ∧ i.val ≠ l :=
 let h := mem_erase.mp i.property
 ⟨(mem_band.mp h.2).1,(mem_band.mp h.2).2.2,h.1⟩

lemma root_prime (pl: l.Prime): Primes (rootPrime (P:=P) (l:=l)) := by
 apply Primes.join
 · exact ⟨fun i => (small_spec i).1, Subtype.val_injective⟩
 · exact ⟨fun _ => pl, fun _ _ _ => Subsingleton.elim _ _⟩
 · exact fun i _ => (small_spec i).2.2

lemma cover_base (P l: ℕ): Covers (rootPrime (P:=P) (l:=l)) P := by
 intro q pq le
 by_cases e: q = l
 · exact ⟨.inr (),e⟩
 · have m: q ∈ smallSet P l := mem_erase.mpr ⟨e,mem_band.mpr ⟨pq,pq.pos,le⟩⟩
   exact ⟨.inl ⟨q,m⟩,rfl⟩

lemma base_small (le: l ≤ P) (i: Base P l): rootPrime i ≤ P := by
 rcases i with j|_
 · exact (small_spec j).2.1
 · exact le

def baseA (n: ℕ) (i: Base P l): Vertex s → ℕ :=
 Sum.elim
   (fun j: Small P l => fun v: Vertex s =>
     Sum.elim (fun _ => n.factorization j.val+1) (fun _ => 0) v)
   (fun _ => fun v: Vertex s =>
     Sum.elim (fun _ => 1) (fun y => y.1.toNat) v) i

def baseD (t: Bool) (i: Base P l): ℕ :=
 Sum.elim (fun _ => 0) (fun _ => t.toNat) i

def short (t: Bool) := if t then 0 else 1

lemma small_place (pl: l.Prime) (i: Small P l) (n: ℕ) :
   AtPrime (s:=s) l i.val (fun _ => 0) (fun _ => baseA n (.inl i)) := by
 have pp := (small_spec i).1
 have nd: ¬ (i.val:ℤ) ∣ (l:ℤ) := fun e => (small_spec i).2.2
   ((Nat.prime_dvd_prime_iff_eq pp pl).mp (Int.natCast_dvd_natCast.mp e))
 have none: ¬ (i.val:ℤ) ∣ (1:ℤ) := by exact_mod_cast pp.not_dvd_one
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

lemma length_place (pl: l.Prime) (large: 7 ≤ l) (n: ℕ) :
   AtPrime (s:=s) l l (fun _ => 0) (fun _ => baseA (P:=P) (l:=l) n (.inr ())) := by
 have none: ¬ (l:ℤ) ∣ (1:ℤ) := by exact_mod_cast pl.not_dvd_one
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

lemma base_place (pl: l.Prime) (large: 7 ≤ l) (n: ℕ) (i: Base P l) :
   AtPrime (s:=s) l (rootPrime i) (fun _ => 0) (fun _ => baseA n i) := by
 rcases i with j|⟨⟩
 · exact small_place pl j n
 · exact length_place pl large n

end

section
open Finset

variable {s n l P: ℕ}

lemma small_known (hn: 0 < n) (lt: n < l) (lp: l ≤ P) :
   Known (fun j: Small P l => j.val) n := by
 intro q hq
 have pq := Nat.prime_of_mem_primeFactors hq
 have le := (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)).trans_lt lt
 have mem: q ∈ smallSet P l := mem_erase.mpr ⟨le.ne,mem_band.mpr
   ⟨pq,pq.pos,le.le.trans lp⟩⟩
 exact ⟨⟨q,mem⟩,rfl⟩

lemma base_counts (hn: 0 < n) (lt: n < l) (lp: l ≤ P) (g: Edge s) (t: Bool) :
   Counts n (rootPrime (P:=P) (l:=l)) (baseD t) (baseA n) g t 1 1
     (n.divisors.card * 3^Fintype.card (Small P l) * 3^short t) 1 := by
 have pr: Primes (fun j: Small P l => j.val) :=
   ⟨fun j => (small_spec j).1,Subtype.val_injective⟩
 have known := small_known hn lt lp
 constructor
 · rintro (i|j)
   · exact ⟨Nat.zero_le _,le_rfl,le_rfl⟩
   · exact ⟨by change t.toNat ≤ 1; cases t <;> decide,le_rfl,le_rfl⟩
 · rw [Fintype.prod_sum_type, Fintype.prod_unique (ι:=Unit),mul_one,known.card pr hn]
   have mid1 (i: Small P l) :
       localCount (n.factorization i.val) 2 0 (n.factorization i.val+1) =
       (n.factorization i.val+1)*3 := by unfold localCount;omega
   have outer: localCount (n.factorization l) 2 t.toNat 1 = 3^short t := by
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

lemma base_length {i: Base P l} (t: Bool) (pl: l.Prime) :
   (len l t).factorization (rootPrime i) = baseD t i := by
 cases t
 · rw [show len l false = 1 by rfl,Nat.factorization_one]
   rcases i with j|u <;> rfl
 · change l.factorization (rootPrime i) = _
   rcases i with j|u
   · exact Nat.factorization_eq_zero_of_not_dvd (fun h =>
       (small_spec j).2.2 ((Nat.prime_dvd_prime_iff_eq (small_spec j).1 pl).mp h))
   · exact pl.factorization_self

lemma base_mid_positive (g: Edge s) (i: Base P l) :
   0 < baseA n i (mid g) := by
 rcases i with j|u
 · exact Nat.succ_pos _
 · exact Nat.zero_lt_one

lemma base_len_support (P: ℕ) (pl: l.Prime) (t: Bool) :
   Known (rootPrime (P:=P) (l:=l)) (len l t) := by
 intro q hq
 have le: q ∣ len l t := Nat.dvd_of_mem_primeFactors hq
 cases t
 · exact ((Nat.prime_of_mem_primeFactors hq).not_dvd_one le).elim
 · exact ⟨.inr (), (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) pl).mp le⟩

end

section
open Finset

variable {s r M L: ℕ}

def endpointGuess (a: Guess r) (t: Bool): ℕ :=
 (a.2 t false).val + (a.2 t true).val
def parity (a: Guess r) (t: Bool): Bool := decide (endpointGuess a t % 2 = 1)

lemma parity_val (a: Guess r) (t: Bool) :
   (parity a t).toNat = endpointGuess a t % 2 := by
 unfold parity
 by_cases h: endpointGuess a t % 2 = 1
 · simp [h]
 · have h₀: endpointGuess a t % 2 = 0 := by omega
   simp [h₀]

structure Adjusted (M L: ℕ) (a: Guess r) (u v w: ℕ) (t: Bool) (k: Kind → ℕ): Prop where
 bound: ∀ i, k i ≤ L
 fives: v+k 1 = 2*M
 threes: short t + u + (2*k 0+2*k 1) + a.1.val = 2*L
 twos: 2*w+(parity a t).toNat + 2*k 2 + endpointGuess a t = 2*L

lemma choose_adjustments (cost: 8*(M+colours r+1) ≤ L) (a: Guess r)
   {u v: ℕ} {w: Bool → ℕ} (hu: u ≤ 2*M) (hv: v ≤ 2*M)
   (hw: ∀ t, w t ≤ 3*M) :
   ∃ t k, Adjusted M L a u v (w t) t k := by
 let t := decide ((u+a.1.val)%2 = 0)
 let y := 2*M-v
 let x := L-y-(u+a.1.val+short t)/2
 let z := L-w t-(endpointGuess a t+(parity a t).toNat)/2
 have low := a.1.isLt
 have hi := hw t
 have endBound: endpointGuess a t < 2*colours r := by
   unfold endpointGuess
   have l := (a.2 t false).isLt
   have h := (a.2 t true).isLt
   omega
 have bit: (u+a.1.val+short t)%2 = 0 := by
   by_cases eq: (u+a.1.val)%2 = 0
   · simp [t,eq,short]
   · simp [t,eq,short];omega
 let k: Kind → ℕ := ![x,y,z]
 refine ⟨t,k,?_,?_,?_,?_⟩
 · intro i
   have h: i=0 ∨ i=1 ∨ i=2 := (by decide: ∀ j: Kind, j=0 ∨ j=1 ∨ j=2) i
   rcases h with rfl|rfl|rfl
   · change x ≤ L;unfold x;omega
   · change y ≤ L;unfold y;omega
   · change z ≤ L;unfold z;omega
 · change v+y=2*M
   unfold y;omega
 · change short t+u+(2*x+2*y)+a.1.val=2*L
   have sht: short t ≤ 1 := by unfold short;split <;> omega
   unfold x y;omega
 · change 2*w t+(parity a t).toNat+2*z+endpointGuess a t=2*L
   unfold z
   rw [parity_val]
   omega

variable {I: Type} [Fintype I] {n: ℕ} {p: I → ℕ} {d: I → Edge s → ℕ}
 {a: I → Vertex s → ℕ} {k: I → Edge s → Bool → ℕ}

lemma adjustable (cost: 8*(Fintype.card I+colours r+1) ≤ L)
   (hn: 0 < n) (hp: ∀ i, n < p i)
   (good: ∀ i, Compatible (d i) (a i) (k i)) (label: Edge s → Guess r)
   (bits: ∀ g t, ∑ i, k i g t = (parity (label g) t).toNat) (g: Edge s) :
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

end

section
open Finset

variable {s r l P n M L: ℕ} {I: Type} [Fintype I]

def Predicted (n: ℕ) (p: I → ℕ) (d: I → ℕ) (a: I → Vertex s → ℕ)
   (g: Edge s) (t: Bool) (label: Guess r) (D E C B: ℕ): Prop :=
 ∃ c b, Counts n p d a g t D E c b ∧ c * 3^label.1.val = n.divisors.card * C ∧
   b * 2^endpointGuess label t = B

def coreScale (N L M: ℕ) := 3^N * 3^(2*L) * 5^(2*M)
def endScale (L: ℕ) := 2^(2*L)
def coreCost (L M: ℕ) := slotCost costC L * 15^M
def endCost (L M: ℕ) := slotCost costO L * 16^M

lemma core_cancel {a: Guess r} {u v w: ℕ} {t: Bool} {k: Kind → ℕ}
   (adj: Adjusted M L a u v w t k) (N A B X: ℕ) :
   (X * 3^N * 3^short t * (A*3^(2*k 0+2*k 1)*5^k 1)) *
     (B*3^u*5^v)*3^a.1.val = X * (coreScale N L M * (A*B)) := by
 unfold coreScale
 rw [←adj.fives,←adj.threes]
 simp only [pow_add]
 ac_rfl

lemma end_cancel {a: Guess r} {u v w: ℕ} {t: Bool} {k: Kind → ℕ}
   (adj: Adjusted M L a u v w t k) (A B C D: ℕ) :
   1*(A*B*2^(2*k 2))*(C*D*2^(2*w+(parity a t).toNat))*2^endpointGuess a t =
     endScale L * (A*C) * (B*D) := by
 unfold endScale
 rw [←adj.twos]
 simp only [one_mul,pow_add]
 ac_rfl

abbrev Group (P l s L: ℕ) (I: Type) := (Base P l ⊕ Slot s L) ⊕ I

def groupP (P l: ℕ) (q: Slot s L → ℕ) (p: I → ℕ): Group P l s L I → ℕ :=
 Sum.elim (Sum.elim rootPrime q) p

def groupD (P l L: ℕ) (d: I → Edge s → ℕ) (g: Edge s) (t: Bool) :
   Group P l s L I → ℕ :=
 Sum.elim (Sum.elim (baseD t) (fun i => slotsD i g)) (fun i => d i g)

def groupA (P l n: ℕ) (b: Slot s L → Vertex s → ℕ) (a: I → Vertex s → ℕ) :
   Group P l s L I → Vertex s → ℕ := Sum.elim (Sum.elim (baseA n) b) a

def coreRaw (b: Slot s L → Vertex s → ℕ) (a: I → Vertex s → ℕ) (v: Vertex s) :=
 slotC b v * lowC a v
def endRaw (b: Slot s L → Vertex s → ℕ) (a: I → Vertex s → ℕ) (v: Vertex s) :=
 slotO b v * lowO a v

theorem normalize_counts {p: I → ℕ} {d: I → Edge s → ℕ} {a: I → Vertex s → ℕ}
   {k: I → Edge s → Bool → ℕ} {q: Slot s L → ℕ}
   (cost: 8*(Fintype.card I+colours r+1) ≤ L)
   (hn: 0 < n) (hp: ∀ i, n < p i) (hq: ∀ j, n < q j)
   (hl: 2 ≤ l) (lt: n < l) (lp: l ≤ P)
   (good: ∀ i, Compatible (d i) (a i) (k i)) (label: Edge s → Guess r)
   (bits: ∀ g t, ∑ i, k i g t = (parity (label g) t).toNat) :
   ∃ (win: Edge s → Bool) (mode: Slot s L → Mode),
     let b := fun j: Slot s L => slotsA l j (mode j)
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

end

section
open Finset

def Supported (b x: ℕ): Prop := ∃ k: ℕ, x ∣ b^k

namespace Supported
variable {b c x y: ℕ}

lemma one (b: ℕ): Supported b 1 := ⟨0,one_dvd _⟩

lemma mul (hx: Supported b x) (hy: Supported b y): Supported b (x*y) := by
 obtain ⟨k,l⟩ := hx
 obtain ⟨j,r⟩ := hy
 exact ⟨k+j,by rw [pow_add];exact mul_dvd_mul l r⟩

lemma pow (hx: Supported b x) (e: ℕ): Supported b (x^e) := by
 obtain ⟨k,l⟩ := hx
 exact ⟨k*e,by rw [pow_mul];exact pow_dvd_pow_of_dvd l _⟩

lemma prod {I: Type} {S: Finset I} {f: I → ℕ} (h: ∀ i ∈ S, Supported b (f i)) :
   Supported b (∏ i ∈ S, f i) := by
 classical
 induction S using Finset.induction with
 | empty => simp only [prod_empty];exact one b
 | @insert i s ne ih =>
   rw [prod_insert ne]
   exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma positive (hx: Supported b x) (hb: 0 < b): 0 < x := by
 obtain ⟨k,l⟩ := hx
 exact Nat.pos_of_dvd_of_pos l (pow_pos hb _)

lemma coprime (hx: Supported b x) (hy: Supported c y) (h: b.Coprime c) :
   x.Coprime y := by
 obtain ⟨k,l⟩ := hx
 obtain ⟨j,r⟩ := hy
 exact ((((h.pow_left k).pow_right j).of_dvd_left l).of_dvd_right r)

lemma odd (hx: Supported b x) (hb: Odd b): Odd x := by
 obtain ⟨k,l⟩ := hx
 by_contra h
 have even: Even x := Nat.not_odd_iff_even.mp h
 have ee: Even (b^k) := even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp even) l)
 exact (Nat.not_even_iff_odd.mpr hb.pow) ee

end Supported

def ca := 3*5*11
def oa := 2*7*23*149

lemma low_support (a: ℕ): Supported ca (rawC a) ∧ Supported oa (rawO a) := by
 unfold rawC rawO
 split_ifs <;> exact ⟨⟨2,by decide⟩,⟨2,by decide⟩⟩

variable {s L l M: ℕ} {I: Type} [Fintype I]

lemma active_support (j: Slot s L) (c: Mode) (v: Vertex s) :
   Supported ca (2*slotsA l j c v+1) ∧ Supported oa (slotsA l j c v+1) := by
 have general (a: ℕ) (ha: a=0 ∨ a=22 ∨ a=27 ∨ a=148 ∨ a=7 ∨ a=13) :
     Supported ca (2*a+1) ∧ Supported oa (a+1) := by
   rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨⟨3,by decide⟩,⟨3,by decide⟩⟩
 apply general
 unfold slotsA activeA raised raiseBy
 have pick: j.1=0 ∨ j.1=1 ∨ j.1=2 :=
   (by decide: ∀ i: Kind, i=0 ∨ i=1 ∨ i=2) _
 rcases pick with h|h|h <;> rw [h] <;> split_ifs <;> decide

lemma fixed_support (L M N: ℕ) :
   Supported ca (coreCost L M) ∧ Supported oa (endCost L M) ∧
   Supported ca (coreScale N L M) ∧ Supported oa (endScale L) := by
 have j (k: Kind): Supported ca (costC k) ∧ Supported oa (costO k) := by
   fin_cases k <;> exact ⟨⟨2,by decide⟩,⟨6,by decide⟩⟩
 have a: Supported ca 15 := ⟨1,by decide⟩
 have b: Supported oa 16 := ⟨4,by decide⟩
 have c: Supported ca 3 := ⟨1,by decide⟩
 have d: Supported ca 5 := ⟨1,by decide⟩
 have e: Supported oa 2 := ⟨1,by decide⟩
 exact ⟨(Supported.prod fun k _ => (j k).1.pow L).mul (a.pow M),
   (Supported.prod fun k _ => (j k).2.pow L).mul (b.pow M),
   ((c.pow N).mul (c.pow (2*L))).mul (d.pow (2*M)),e.pow (2*L)⟩

lemma raw_support (mode: Slot s L → Mode) (a: I → Vertex s → ℕ) (v: Vertex s) :
   let b := fun j => slotsA l j (mode j)
   Supported ca (coreRaw b a v) ∧ Supported oa (endRaw b a v) := by
 intro b
 exact ⟨(Supported.prod fun j _ => (active_support (l:=l) j (mode j) v).1).mul
     (Supported.prod fun i _ => (low_support (a i v)).1),
   (Supported.prod fun j _ => (active_support (l:=l) j (mode j) v).2).mul
     (Supported.prod fun i _ => (low_support (a i v)).2)⟩

end

section
open Finset

lemma positive_linear {A B: ℕ} (pA: 0 < A) (pB: 0 < B) (cp: A.Coprime B)
   (eb: Even B) {r: ℤ} (hr: Odd r) :
   ∃ a b: ℕ, Odd a ∧ 0 < b ∧ (A:ℤ)*a - (B:ℤ)*b = r := by
 have id := Nat.gcd_eq_gcd_ab A B
 rw [cp.gcd_eq_one,Nat.cast_one] at id
 let x := A.gcdA B*r
 let y := -(A.gcdB B*r)
 have lin: (A:ℤ)*x-(B:ℤ)*y = r := by
   unfold x y
   linarith [congrArg (fun z => z*r) id]
 let k := |x| + |y| + 1
 have kx: -x < k := by unfold k;linarith [neg_le_abs x,abs_nonneg y]
 have ky: -y < k := by unfold k;linarith [neg_le_abs y,abs_nonneg x]
 have pk: 0 < k := by unfold k;positivity
 have ax: 0 < x + (B:ℤ)*k := by
   have a: (1:ℤ) ≤ B := by omega
   linarith [le_mul_of_one_le_left pk.le a]
 have byy: 0 < y + (A:ℤ)*k := by
   have a: (1:ℤ) ≤ A := by omega
   linarith [le_mul_of_one_le_left pk.le a]
 let a := (x + B*k).toNat
 let b := (y + A*k).toNat
 have eq: (A:ℤ)*a - (B:ℤ)*b = r := by
   unfold a b
   rw [Int.toNat_of_nonneg ax.le, Int.toNat_of_nonneg byy.le]
   linarith
 refine ⟨a,b,?_,by unfold b;omega,eq⟩
 by_contra bad
 have ev := (Int.even_coe_nat a).mpr (Nat.not_odd_iff_even.mp bad)
 have er := (ev.mul_left (A:ℤ)).sub (((Int.even_coe_nat B).mpr eb).mul_right (b:ℤ))
 rw [eq] at er
 exact Int.not_even_iff_odd.mpr hr er

variable {V: Type} [Fintype V]

theorem choose_padding {C O: V → ℕ} {D E X Y: ℕ}
   (c: ∀ v, Supported ca (C v)) (o: ∀ v, Supported oa (O v))
   (d: Supported ca D) (e: Supported oa E)
   (x: Supported ca X) (y: Supported oa Y) (ev: Even Y)
   {r: ℤ} (hr: Odd r) :
   ∃ (A B: ℕ) (m: V → ℕ) (j: Bool → V → ℕ),
     (A:ℤ)-B = r ∧
     (∀ v, (X*C v)*(2*m v+1) = A*D) ∧
     ∀ v w, (Y*O v*O w)*((j false v+1)*(j true w+1)) = B*E := by
 classical
 let Ac := X * ∏ v, C v
 let Bo := Y * E * (∏ v, O v) * (∏ v, O v)
 have ax: Supported ca Ac := x.mul (Supported.prod fun i _ => c i)
 have byy: Supported oa Bo := ((y.mul e).mul (Supported.prod fun i _ => o i)).mul
   (Supported.prod fun i _ => o i)
 have pe := e.positive (by decide)
 have eb: Even Bo := ((ev.mul_right _).mul_right _).mul_right _
 obtain ⟨a,b,oa',pb,lin⟩ := positive_linear (ax.positive (by decide)) (byy.positive (by decide))
   (ax.coprime byy (by decide)) eb hr
 let M := fun v => D * (∏ i ∈ univ.erase v, C i) * a
 let J := fun (t: Bool) v => E * (∏ i ∈ univ.erase v, O i) * (if t then 1 else b)
 have odd (v): Odd (M v) :=
   ((d.mul (Supported.prod fun i _ => c i)).odd (by decide)).mul oa'
 have pos (t v): 0 < J t v := by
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
   have eq: Bo = Y*E*(O v*∏ i ∈ univ.erase v, O i)*(O w*∏ i ∈ univ.erase w, O i) := by
     rw [mul_prod_erase univ O (mem_univ v),mul_prod_erase univ O (mem_univ w)]
   rw [eq]
   simp only [J, Bool.false_eq_true, if_false,if_true,mul_one]
   ac_rfl

end

section
open Finset

variable {V: Type} [Fintype V] [DecidableEq V]
 {p: V → ℕ} {x: V → ℤ}

def isolated (k: V → ℕ) (i v: V): ℕ := if v=i then k v else 0

lemma private_placement (inj: Function.Injective x) (pr: Primes p)
   (big: ∀ i, 2*height x < p i) (sz: ∀ i, Fintype.card V < p i) (k: V → ℕ) :
   Feasible p (isolated k) x := by
 intro i
 by_cases off: k i=0
 · obtain ⟨t,ht⟩ := avoid_offsets (sz i) x
   refine ⟨t,fun v => ?_⟩
   have zero: isolated k i v = 0 := by
     by_cases h: v=i
     · simp [isolated,h,off]
     · simp [isolated,h]
   rw [zero];exact ht v
 refine ⟨(p i:ℤ)^k i - x i,fun v => ?_⟩
 by_cases e: v=i
 · subst v
   rw [sub_add_cancel, isolated, if_pos rfl]
   exact Level.pure (pr.prime i) _
 rw [isolated,if_neg e,Level.iff_zero,sub_add_eq_add_sub,add_sub_assoc]
 have dv: (p i:ℤ) ∣ (p i:ℤ)^k i := dvd_pow_self _ off
 rw [dvd_add_right dv]
 have bi := big i
 have a := ht_le x i
 have b := ht_le x v
 exact small_nondiv (by omega) (sub_ne_zero.mpr (fun h => e (inj h)))

lemma isolated_count (k: V → ℕ) (d: ℕ) (v: V) :
   (∏ i, (d * isolated k i v+1)) = d*k v+1 := by
 rw [prod_eq_single v]
 · simp [isolated]
 · intro i _ ne
   simp [isolated,ne.symm]
 · simp

variable {s n: ℕ}

def padding (m: Vertex s → ℕ) (j: Bool → Vertex s → ℕ) (v: Vertex s): ℕ :=
 match v with
 | .inl _ => m v
 | .inr (_,b,_) => j b v

open scoped Classical in
lemma private_count {q: Vertex s → ℕ} (hn: 0 < n) (big: ∀ i, n < q i)
   (m: Vertex s → ℕ) (j: Bool → Vertex s → ℕ) (g: Edge s) (t: Bool) :
   Counts n q (fun _ => 0) (isolated (padding m j)) g t 1 1
     (2*m (mid g)+1) ((j false (tip g t false)+1)*(j true (tip g t true)+1)) := by
 constructor
 · exact fun _ => ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
 · simp only [fun i => large_off hn (big i),localCount,Nat.sub_zero,zero_add,mul_one]
   exact isolated_count (padding m j) 2 (mid g)
 · simp only [outerCount,Nat.sub_zero,mul_one,prod_mul_distrib]
   have arg (b): (∏ i, (isolated (padding m j) i (tip g t b)+1)) = j b (tip g t b)+1 := by
     have h := isolated_count (padding m j) 1 (tip g t b)
     simp only [one_mul] at h
     exact h
   rw [arg,arg]

omit [Fintype V] [DecidableEq V] in
lemma feasible_join {I J: Type} {p: I → ℕ} {q: J → ℕ} {x: V → ℤ}
   {a: I → V → ℕ} {b: J → V → ℕ}
   (h: Feasible p a x) (g: Feasible q b x) :
   Feasible (Sum.elim p q) (Sum.elim a b) x := by
 rintro (i|j)
 · exact h i
 · exact g j

theorem add_private {I: Type} [Fintype I] {p: I → ℕ} {a: I → V → ℕ}
   {r: ℕ} (pr: Primes p) (cv: Covers p (2^r)) (inj: Function.Injective x)
   (sz: Fintype.card V ≤ 2^r) (feas: Feasible p a x) (n: ℕ) (k: V → ℕ) :
   ∃ q: V → ℕ, Primes (Sum.elim p q) ∧ (∀ i, n < q i) ∧ (∀ i, univ.sup p < q i) ∧
     ∀ low, ∃ (t: ℕ) (f: V → ℕ), low < t ∧ ∀ v, (f v:ℤ) = t+x v ∧
       Profile r (Sum.elim p q) (fun i => Sum.elim a (isolated k) i v) (f v) := by
 classical
 obtain ⟨q,pq,hu⟩ := fresh (I:=V) (n+univ.sup p+2*height x+2^r)
 have pv (i): n < q i := by have := hu i;omega
 have above (i): univ.sup p < q i := by have := hu i;omega
 have all := pr.join pq (fun i j => ((le_sup (f:=p) (mem_univ i)).trans_lt (above j)).ne)
 have priv := private_placement inj pq (fun i => by have := hu i;omega)
   (fun i => by have := hu i;omega) k
 have cv': Covers (Sum.elim p q) (2^r) := by
   intro u pu sm
   obtain ⟨i,eq⟩ := cv u pu sm
   exact ⟨.inl i,eq⟩
 refine ⟨q,all,pv,above,fun low => ?_⟩
 obtain ⟨t,f,ht,info⟩ := prescribe all rfl sz cv' x _ (feasible_join feas priv) low 0
 exact ⟨t,f,ht,fun v => ⟨(info v).1,(info v).2.1⟩⟩

end

section
open Finset

variable {s r n: ℕ} {I: Type} [Fintype I] {p: I → ℕ}
   {a: I → Vertex s → ℕ} {x: Vertex s → ℤ} {h: Edge s → ℕ} {win: Edge s → Bool}

structure Scheme (n r: ℕ) (p: I → ℕ) (a: I → Vertex s → ℕ) (x: Vertex s → ℤ)
   (h: Edge s → ℕ) (win: Edge s → Bool): Prop where
 primes: Primes p
 cover: Covers p (2^r)
 known: Known p n
 distinct: Function.Injective x
 feasible: Feasible p a x
 pos: ∀ g, 0 < h g
 support: ∀ g, Known p (h g)
 line: ∀ g b, x (tip g (win g) b) = x (mid g) + sign b * h g
 small: ∀ g, ∀ q: ℕ, q.Prime → (q=2 ∨ q ∣ n) →
   ∃ i, q = p i ∧ (h g).factorization (p i) = 0 ∧ 0 < a i (mid g)

def Normalized (n: ℕ) (p: I → ℕ) (a: I → Vertex s → ℕ)
   (h: Edge s → ℕ) (win: Edge s → Bool) (label: Edge s → Guess r): Prop :=
 ∃ (D E X Y: ℕ) (C O: Vertex s → ℕ), Supported ca D ∧ Supported oa E ∧
   Supported ca X ∧ Supported oa Y ∧ Even Y ∧
   (∀ v, Supported ca (C v)) ∧ (∀ v, Supported oa (O v)) ∧
   ∀ g, Predicted n p (fun i => (h g).factorization (p i)) a g (win g) (label g)
     D E (X*C (mid g)) (Y*O (tip g (win g) false)*O (tip g (win g) true))

omit [Fintype I] in
lemma Scheme.divides_mid (syst: Scheme n r p a x h win) (g: Edge s)
   {v: ℕ} (hv: 0 < v) (hd: h g ∣ v) (fixed: ∀ i, v.factorization (p i) = a i (mid g)) :
   ∀ q: ℕ, q.Prime → (q = 2 ∨ q ∣ n) → q ∣ v / h g := by
 intro q pq hit
 obtain ⟨i,rfl,off,present⟩ := syst.small g q pq hit
 have none: ¬ p i ∣ h g := by
   intro d
   have le: 1 ≤ (h g).factorization (p i) := (pq.pow_dvd_iff_le_factorization
     (syst.pos g).ne').mp (by simpa using d)
   omega
 have dv: p i ∣ v := by
   rw [←fixed i] at present
   simpa using (pq.pow_dvd_iff_le_factorization (k:=1) hv.ne').mpr present
 have d: p i ∣ h g * (v / h g) := by rw [Nat.mul_div_cancel' hd];exact dv
 exact (pq.dvd_mul.mp d).resolve_left none

omit [Fintype I] in
lemma Known.right_zero {y: ℕ} {J: Type} {q: J → ℕ}
   (h: Known p y) (pr: Primes (Sum.elim p q)) (j: J) :
   y.factorization (q j) = 0 := h.off fun i e =>
 (show (Sum.inr j: I ⊕ J) ≠ .inl i by simp) (pr.inj e)

omit [Fintype I] in
lemma joined_exp {y: ℕ} {J: Type} {q: J → ℕ}
   (h: Known p y) (pr: Primes (Sum.elim p q)) (i: I ⊕ J) :
   y.factorization (Sum.elim p q i) =
     Sum.elim (fun k => y.factorization (p k)) (fun _ => 0) i := by
 rcases i with i|j
 · rfl
 · exact h.right_zero pr j

omit [Fintype I] in
lemma Known.extend {y: ℕ} {J: Type} (h: Known p y) (q: J → ℕ) :
   Known (Sum.elim p q) y := h.lift (fun i => ⟨.inl i,rfl⟩)

end

section
open Finset

variable {s r n: ℕ} {I: Type} [Fintype I] {p: I → ℕ}
 {a: I → Vertex s → ℕ} {x: Vertex s → ℤ} {h: Edge s → ℕ}
 {win: Edge s → Bool} {label: Edge s → Guess r}

def GuessesAll (label: Edge s → Guess r): Prop :=
 ∀ a: Vertex s → Fin (colours r), ∃ g, label g = reading a g

lemma GuessesAll.match_at (h: GuessesAll label) {f: Vertex s → ℕ}
   (prof: ∀ v, Profile r p (fun i => a i v) (f v)) :
   ∃ g, (rest p (f (mid g))).card = (label g).1.val ∧
     ∀ t, (rest p (f (tip g t false))).card + (rest p (f (tip g t true))).card =
       endpointGuess (label g) t := by
 obtain ⟨g,hg⟩ := h (fun v => ⟨_,(prof v).few⟩)
 refine ⟨g,?_,?_⟩
 · rw [hg];rfl
 · intro t;rw [hg];rfl

structure ResultAt (n A B: ℕ) (f: Vertex s → ℕ) (g: Edge s) (t: Bool) (d: ℕ): Prop where
 divides: d ∣ f (mid g)
 dividesSmall: ∀ q: ℕ, q.Prime → (q=2 ∨ q ∣ n) → q ∣ f (mid g)/d
 center: (n*(f (mid g)/d)^2).divisors.card = n.divisors.card * A
 sides: (f (tip g t false)/d).divisors.card * (f (tip g t true)/d).divisors.card = B

lemma final_arithmetic {a b X C n D z V k: ℕ} (pd: 0 < D)
   (cnt: V*D = (a*k)*z) (first: a*z = n*(X*C)) (pad: X*C*k=b*D) :
   V = n*b := by
 apply Nat.eq_of_mul_eq_mul_right pd
 rw [cnt,mul_right_comm a k z,first,mul_assoc n, pad,mul_assoc]

open scoped Classical in
theorem match_at_position {q: Vertex s → ℕ} {g: Edge s} {f: Vertex s → ℕ}
   {m: Vertex s → ℕ} {j: Bool → Vertex s → ℕ} {D E A B X Y: ℕ}
   {C O: Vertex s → ℕ}
   (syst: Scheme n r p a x h win) (hn: 0 < n)
   (all: Primes (Sum.elim p q)) (big: ∀ v, n < q v)
   (prof: ∀ v, Profile r (Sum.elim p q) (fun i => Sum.elim a (isolated (padding m j)) i v) (f v))
   (dc: 0 < D) (de: 0 < E)
   (padded: ∀ v, X*C v*(2*m v+1)=A*D)
   (padded': ∀ v w, Y*O v*O w*((j false v+1)*(j true w+1))=B*E)
   (pred: Predicted n p (fun i => (h g).factorization (p i)) a g (win g) (label g)
     D E (X*C (mid g)) (Y*O (tip g (win g) false)*O (tip g (win g) true)))
   (cm: (rest (Sum.elim p q) (f (mid g))).card = (label g).1.val)
   (co: (rest (Sum.elim p q) (f (tip g (win g) false))).card +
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
   (syst: Scheme n r p a x h win) (hn: 0 < n) (room: Room s r)
   (guess: GuessesAll label) (model: Normalized n p a h win label)
   {z: ℤ} (odd: Odd z) :
   ∃ A B: ℕ, (A:ℤ)-B = z ∧
     ∀ low: ℕ, ∃ (T: ℕ) (f: Vertex s → ℕ) (g: Edge s),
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

end

section
open Finset

variable {n u: ℕ}

lemma consecutive_unit {q: ℕ} (pp: q.Prime) (pu: 1 ≤ u) (dv: q ∣ u) :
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

lemma split_count (hu: 1 ≤ u)
   (small: ∀ q: ℕ, q.Prime → (q=2 ∨ q ∣ n) → q ∣ u) :
   (n*(u^2-1)).divisors.card =
     n.divisors.card * ((u-1).divisors.card * (u+1).divisors.card) := by
 have cop: (u-1).Coprime (u+1) := by
   apply Nat.coprime_of_dvd
   intro q pp d e
   have two := Nat.dvd_sub e d
   rw [show u+1-(u-1)=2 by omega] at two
   have eq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp two
   exact (consecutive_unit pp hu (small q pp (.inl eq))).1 d
 have cn: n.Coprime ((u-1)*(u+1)) := by
   apply Nat.coprime_of_dvd
   intro q pp d e
   have both := consecutive_unit pp hu (small q pp (.inr d))
   exact (pp.dvd_mul.mp e).elim both.1 both.2
 have id: u^2-1=(u-1)*(u+1) := by
   obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
   simp only [Nat.succ_sub_one]
   rw [show v.succ^2=v*(v.succ+1)+1 by simp only [Nat.succ_eq_add_one]; ring,Nat.add_sub_cancel]
 rw [id,cn.card_divisors_mul,cop.card_divisors_mul]

lemma translate_div {d x y z: ℕ} (pd: 0 < d) (div: d ∣ x)
   (left: y+d=x) (right: z=x+d) :
   y/d=x/d-1 ∧ z/d=x/d+1 := by
 have eq := Nat.mul_div_cancel' div
 have ge: 1 ≤ x/d := (Nat.le_div_iff_mul_le pd).mpr (by omega)
 have yl: d*(x/d-1)=y := by rw [Nat.mul_sub,eq,mul_one];omega
 have zr: d*(x/d+1)=z := by rw [mul_add,eq,mul_one];omega
 exact ⟨by rw [←yl,Nat.mul_div_cancel_left _ pd],
        by rw [←zr,Nat.mul_div_cancel_left _ pd]⟩

variable {s r: ℕ} {I: Type} [Fintype I] {p: I → ℕ}
 {a: I → Vertex s → ℕ} {x: Vertex s → ℤ} {h: Edge s → ℕ}
 {win: Edge s → Bool} {label: Edge s → Guess r}

def FixedDifference (n: ℕ) (z: ℤ): Prop :=
 ∃ A B: ℕ, (A:ℤ)-B=z ∧ ∀ bound: ℕ, ∃ u: ℕ, bound+1 < u ∧
   (n*u^2).divisors.card = n.divisors.card*A ∧
   (n*(u^2-1)).divisors.card = n.divisors.card*B

theorem finish_scheme
   (syst: Scheme n r p a x h win) (hn: 0 < n) (room: Room s r)
   (guess: GuessesAll label) (model: Normalized n p a h win label)
   {z: ℤ} (odd: Odd z): FixedDifference n z := by
 obtain ⟨A,B,eq,cof⟩ := matched_translations syst hn room guess model odd
 refine ⟨A,B,eq,fun bound => ?_⟩
 obtain ⟨T,f,g,large,coord,hit⟩ := cof (height x + (bound+1)*univ.sup h)
 let d := h g
 let m := f (mid g)
 have pd := syst.pos g
 have far: bound+1 < m/d := by
   by_contra! le
   have bd := Nat.mul_le_mul (le_sup (f:=h) (mem_univ g)) le
   change d*(f (mid g)/d) ≤ _ at bd
   rw [Nat.mul_div_cancel' hit.divides, mul_comm (univ.sup h)] at bd
   have size := ht_le x (mid g)
   have actual := coord (mid g)
   omega
 have left: f (tip g (win g) false)+h g = f (mid g) := by
   have eq := coord (tip g (win g) false)
   rw [syst.line] at eq
   simp only [sign,Bool.false_eq_true,if_false,neg_one_mul] at eq
   have actual := coord (mid g)
   omega
 have right: f (tip g (win g) true)=f (mid g)+h g := by
   have eq := coord (tip g (win g) true)
   rw [syst.line] at eq
   simp only [sign,if_true,one_mul] at eq
   have actual := coord (mid g)
   omega
 obtain ⟨le,ri⟩ := translate_div pd hit.divides left right
 have sides := hit.sides
 rw [le,ri] at sides
 refine ⟨m/d,far,hit.center,?_⟩
 rw [split_count (by omega: 1 ≤ m/d) hit.dividesSmall]
 exact congrArg (fun b => n.divisors.card*b) sides

end

section
open Finset

variable {s r n l P L: ℕ} {I: Type} [Fintype I]
   {q: Slot s L → ℕ} {p: I → ℕ} {d: I → Edge s → ℕ}
   {a: I → Vertex s → ℕ} {x: Vertex s → ℤ} {h: Edge s → ℕ}

def groupStep (P l L: ℕ) (d: I → Edge s → ℕ) (i: Group P l s L I) (g: Edge s) :=
 groupD P l L d g false i
def stepLength (l: ℕ) (h: Edge s → ℕ) (win: Edge s → Bool) (g: Edge s) :=
 len l (win g) * h g
def slotInput (l: ℕ) (mode: Slot s L → Mode) (j: Slot s L) :=
 slotsA l j (mode j)

structure Combined (n P l: ℕ) (q: Slot s L → ℕ) (p: I → ℕ)
   (d: I → Edge s → ℕ) (a: I → Vertex s → ℕ) (x: Vertex s → ℤ) (h: Edge s → ℕ): Prop where
 pl: l.Prime
 hn: 0 < n
 high: 7 ≤ l
 lt: n < l
 lp: l ≤ P
 pq: ∀ j, P < q j
 pp: ∀ i, P < p i
 primes: Primes (groupP P l q p)
 distinct: Function.Injective x
 pos: ∀ g, 0 < h g
 line: ∀ e t b, x (tip e t b) = x (mid e) + side l t b * h e
 known: ∀ g, Known (groupP P l q p) (h g)
 val: ∀ g i, (h g).factorization (groupP P l q p i) = groupStep P l L d i g
 choose: ∀ mode, Feasible (groupP P l q p) (groupA P l n (slotInput l mode) a) x

omit [Fintype I] in
lemma covers_group (P l: ℕ) (q: Slot s L → ℕ) (p: I → ℕ) :
   Covers (groupP P l q p) P := by
 intro u pu hu
 obtain ⟨i,eq⟩ := cover_base P l u pu hu
 exact ⟨.inl (.inl i),eq⟩

namespace Combined
variable (z: Combined n P l q p d a x h)
include z

omit [Fintype I] in
lemma len_pos (t): 0 < len l t := by
 cases t
 · exact Nat.zero_lt_one
 · exact z.pl.pos

omit [Fintype I] in
lemma far_off {k: ℕ} (t) (hk: P < k): (len l t).factorization k = 0 := by
 have le: len l t ≤ l := by
   cases t
   · exact z.pl.pos
   · exact le_rfl
 exact large_off (z.len_pos t) ((le.trans z.lp).trans_lt hk)

omit [Fintype I] in
lemma full_val (win: Edge s → Bool) (g: Edge s) (i: Group P l s L I) :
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
lemma full_support (win: Edge s → Bool) (g: Edge s) :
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
lemma scheme (cap: 2^r ≤ P) (win: Edge s → Bool) (mode: Slot s L → Mode) :
   Scheme n r (groupP P l q p) (groupA P l n (slotInput l mode) a)
     x (stepLength l h win) win := by
 have known: Known (groupP P l q p) n :=
   (small_known z.hn z.lt z.lp).lift (fun i => ⟨.inl (.inl (.inl i)),rfl⟩)
 refine ⟨z.primes,(covers_group P l q p).mono cap,known,z.distinct,z.choose mode,
   fun g => Nat.mul_pos (z.len_pos _) (z.pos g),z.full_support win,?_,?_⟩
 · intro g b
   rw [z.line,side,stepLength,Int.natCast_mul,mul_assoc]
 intro g u pu small
 have lt: u < l := by
   rcases small with rfl|dv
   · exact lt_of_lt_of_le (by decide: 2 < 7) z.high
   · exact (Nat.le_of_dvd z.hn dv).trans_lt z.lt
 have mem: u ∈ smallSet P l := mem_erase.mpr ⟨lt.ne,mem_band.mpr
   ⟨pu,pu.pos,lt.le.trans z.lp⟩⟩
 let i: Base P l := .inl ⟨u,mem⟩
 refine ⟨.inl (.inl i),rfl,?_,base_mid_positive g i⟩
 rw [z.full_val]
 rfl

end Combined
end

section
open Finset

variable {s r n l P L: ℕ} {I: Type} [Fintype I]
   {q: Slot s L → ℕ} {p: I → ℕ} {d: I → Edge s → ℕ}
   {a: I → Vertex s → ℕ} {x: Vertex s → ℤ} {h: Edge s → ℕ}

theorem Combined.solve (data: Combined n P l q p d a x h)
   (cap: 2^r ≤ P) (room: Room s r)
   (cost: 8*(Fintype.card I+colours r+1) ≤ L)
   {k: I → Edge s → Bool → ℕ} (good: ∀ i, Compatible (d i) (a i) (k i))
   {label: Edge s → Guess r} (guess: GuessesAll label)
   (bits: ∀ g t, ∑ i, k i g t = (parity (label g) t).toNat)
   {z: ℤ} (odd: Odd z): FixedDifference n z := by
 have lp := data.lt.trans_le data.lp
 have high: 2 ≤ l := le_trans (by decide: 2 ≤ 7) data.high
 obtain ⟨win,mode,model⟩ := normalize_counts cost data.hn
   (fun i => lp.trans (data.pp i)) (fun j => lp.trans (data.pq j))
   high data.lt data.lp good label bits
 refine finish_scheme (data.scheme cap win mode) data.hn room guess ?_ odd
 let M := Fintype.card I
 let N := Fintype.card (Small P l)
 obtain ⟨dc,do',sc,so⟩ := fixed_support L M N
 have ev: Even (endScale L) := even_iff_two_dvd.mpr (dvd_pow_self _ (by omega: 2*L ≠ 0))
 have su := raw_support (l:=l) mode a
 refine ⟨coreCost L M,endCost L M,coreScale N L M,endScale L,
   coreRaw (slotInput l mode) a,endRaw (slotInput l mode) a,
   dc,do',sc,so,ev,fun v => (su v).1,fun v => (su v).2,?_⟩
 intro g
 have eq := funext (data.full_val win g)
 rw [eq]
 exact model g

end

section
open Finset

lemma primes_assoc {A B C: Type} {f: A → ℕ} {g: B → ℕ} {h: C → ℕ}
   (pr: Primes (Sum.elim (Sum.elim f g) h)) :
   Primes (Sum.elim f (Sum.elim g h)) := by
 let e := (Equiv.sumAssoc A B C).symm
 have eq: Sum.elim f (Sum.elim g h) = fun i => Sum.elim (Sum.elim f g) h (e i) := by
   funext i
   rcases i with a|b|c <;> rfl
 rw [eq]
 exact pr.part e.injective

variable {s r n l P L: ℕ} {I: Type} [Fintype I]
   {q: Slot s L → ℕ} {p: I → ℕ} {d: I → Edge s → ℕ}
   {a: I → Vertex s → ℕ} {x: Vertex s → ℤ} {h: Edge s → ℕ}

lemma append_free (pl: l.Prime) (hn: 0 < n) (high: 7 ≤ l) (lt: n < l)
   (big: 2*l+1 ≤ P) (pq: ∀ j, P < q j) (pp: ∀ i, P < p i)
   (pr: Primes (groupP P l q p))
   (fr: Frame r l (groupP P l q p) (groupStep P l L d) x h)
   (choose: ∀ mode, Feasible (groupP P l q p) (groupA P l n (slotInput l mode) a) x) :
   let J := FreeIndex (groupP P l q p) h
   Combined n P l q (Sum.elim p (freePrime (p:=groupP P l q p) (h:=h)))
     (Sum.elim d (fun w: J => concentrated w.1 1))
     (Sum.elim a (fun w: J => freeLevel w.1)) x h := by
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

theorem solve_frame (pl: l.Prime) (hn: 0 < n) (high: 7 ≤ l) (lt: n < l)
   (big: 2*l+1 ≤ P) (pq: ∀ j, P < q j) (pp: ∀ i, P < p i)
   (pr: Primes (groupP P l q p))
   (fr: Frame r l (groupP P l q p) (groupStep P l L d) x h)
   (choose: ∀ mode, Feasible (groupP P l q p) (groupA P l n (slotInput l mode) a) x)
   (cap: 2^r ≤ P) (room: Room s r)
   (cost: 8*(Fintype.card I+Fintype.card (Edge s)*colours r+colours r+1) ≤ L)
   {k: I → Edge s → Bool → ℕ} (good: ∀ i, Compatible (d i) (a i) (k i))
   {label: Edge s → Guess r} (guess: GuessesAll label)
   (bits: ∀ g t, ∑ i, k i g t = (parity (label g) t).toNat)
   {z: ℤ} (odd: Odd z): FixedDifference n z := by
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

end

section
open Finset

variable {s r n l P L: ℕ} {I: Type} [Fintype I]

lemma prime_bank (pl: l.Prime) (lp: l ≤ P) :
   ∃ (q: Slot s L → ℕ) (p: I → ℕ), (∀ j, P < q j) ∧ (∀ i, P < p i) ∧
     Primes (groupP P l q p) := by
 obtain ⟨q,hq,large⟩ := fresh (I:=Slot s L) P
 obtain ⟨p,hp,higher⟩ := fresh (I:=I) (P+univ.sup q)
 have above (i): P < p i := by have := higher i;omega
 have mixed := (root_prime (P:=P) pl).join hq (fun i j =>
   ((base_small lp i).trans_lt (large j)).ne)
 refine ⟨q,p,large,above,mixed.join hp ?_⟩
 rintro (i|j) k
 · exact ((base_small lp i).trans_lt (above k)).ne
 · have b := le_sup (f:=q) (mem_univ j)
   have a := higher k
   change q j ≠ p k
   omega

def choices (P l n L: ℕ) (a: I → Vertex s → ℕ) (i: Group P l s L I) (c: Mode) :=
 groupA P l n (fun j => slotsA l j c) a i

lemma select_steps {q: Slot s L → ℕ} {p: I → ℕ}
   {d: I → Edge s → ℕ} {a: I → Vertex s → ℕ}
   (room: Room s r) (cap: 2^r ≤ P) (pl: l.Prime) (high: 7 ≤ l)
   (pr: Primes (groupP P l q p))
   (active: ∀ j, AtPrime l (q j) (slotsD j) (slotsA l j))
   (low: ∀ i, AtPrime l (p i) (d i) (fun _ => a i)) :
   ∃ x h, Frame r l (groupP P l q p) (groupStep P l L d) x h ∧
     ∀ mode, Feasible (groupP P l q p) (groupA P l n (slotInput l mode) a) x := by
 have data: ∀ i, AtPrime l (groupP P l q p i) (groupStep P l L d i)
     (choices P l n L a i) := by
   rintro ((i|j)|b)
   · rcases i with i|u
     · exact base_place pl high n (P:=P) (.inl i)
     · exact base_place pl high n (P:=P) (.inr u)
   · exact active j
   · exact low b
 obtain ⟨x,h,fr,ready⟩ := stage pr high room ((covers_group P l q p).mono cap) data
 refine ⟨x,h,fr,fun mode => ?_⟩
 let c: Group P l s L I → Mode := Sum.elim (Sum.elim (fun _ => (false,false)) mode)
   (fun _ => (false,false))
 rintro ((i|j)|b)
 · exact ready c (.inl (.inl i))
 · exact ready c (.inl (.inr j))
 · exact ready c (.inr b)

abbrev SignIndex (s: ℕ) := Edge s × Bool
def wants (label: Edge s → Guess r) (i: SignIndex s) := parity (label i.1) i.2
def signD (label: Edge s → Guess r) (i: SignIndex s) :=
 switchD i.1 i.2 (wants label i)
def signA (l: ℕ) (label: Edge s → Guess r) (i: SignIndex s) :=
 switchA l i.1 i.2 (wants label i)
def signBit (label: Edge s → Guess r) (i: SignIndex s) :=
 switchBit i.1 i.2 (wants label i)

lemma sign_sum (label: Edge s → Guess r) (g: Edge s) (t: Bool) :
   ∑ i, signBit label i g t = (parity (label g) t).toNat := by
 exact Fintype.sum_ite_eq' (g,t) (fun i => (wants label i).toNat)

end

section
open Finset

theorem odd_shift (n: ℕ) (hn: 0 < n) (z: ℤ) (hz: Odd z): FixedDifference n z := by
 classical
 obtain ⟨s,r,room⟩ := enough_room
 obtain ⟨label,guess⟩ := room.labels_exist
 obtain ⟨l,hl,pl⟩ := Nat.exists_infinite_primes (n+7)
 have lt: n < l := by omega
 have high: 7 ≤ l := by omega
 obtain ⟨U,sep⟩ := separation high s
 let exposure := fun i: SignIndex s => separationBound l (expose i.1 i.2 (wants label i))
 let P := 2^r + (2*l+1) + separationBound l U + univ.sup exposure
 let L := 8*(Fintype.card (SignIndex s) + Fintype.card (Edge s)*colours r + colours r + 1)
 have power: 0 < (2:ℕ)^r := by positivity
 have cap: 2^r ≤ P := by unfold P;omega
 have big: 2*l+1 ≤ P := by unfold P;omega
 have bound: separationBound l U ≤ P := by unfold P;omega
 have small (i): exposure i ≤ P :=
   (le_sup (f:=exposure) (mem_univ i)).trans (Nat.le_add_left _ _)
 obtain ⟨q,p,pq,pp,pr⟩ := prime_bank (I:=SignIndex s) (s:=s) (L:=L)
   pl (by omega: l ≤ P)
 have act (j: Slot s L): AtPrime l (q j) (slotsD j) (slotsA l j) :=
   active_prime sep (by omega) (pr.prime (.inl (.inr j)))
     (bound.trans_lt (pq j)) (big.trans_lt (pq j)) _ _
 have low (i: SignIndex s) :
     AtPrime l (p i) (signD label i) (fun _ => signA l label i) :=
   switch_prime sep (by omega) (pr.prime (.inr i)) (bound.trans_lt (pp i))
     (big.trans_lt (pp i)) _ _ _ ((small i).trans_lt (pp i))
 obtain ⟨x,h,fr,choose⟩ := select_steps (n:=n) room cap pl high pr act low
 have good (i: SignIndex s): Compatible (signD label i) (signA l label i)
     (signBit label i) := compatible_switch (by omega) _ _ _
 exact solve_frame pl hn high lt big pq pp pr fr choose cap room le_rfl
   good (label:=label) guess (sign_sum label) hz

end
end Twins

/-! ## 41. All signed gaps and the conjecture -/

namespace LatticeCounts
section

lemma fixed_odd {z: ℤ} (hz: Odd z): Fixed z := by
 obtain ⟨A,B,eq,p⟩ := Twins.odd_shift 1 (by decide) z hz
 refine ⟨A,B,eq,fun n => ?_⟩
 obtain ⟨u,hu,ha,hb⟩ := p n
 simp only [one_mul,Nat.divisors_one,Finset.card_singleton] at ha hb
 exact ⟨u^2,lt_of_lt_of_le (by omega) (Nat.le_self_pow (by decide) u),ha,hb⟩

lemma multiples {k: ℕ} {z: ℤ} (o: Odd z): Fixed (2^k*z) := by
 cases k with
 | zero => simpa using fixed_odd o
 | succ k => exact (all_families k).signed o

theorem signed_counts (z: ℤ) (ne: z ≠ 0): Fixed z := by
 obtain ⟨k,m,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_pos.mpr ne).ne'
 have e: |z| = 2^k*(m:ℤ) := by rw [← Int.natCast_natAbs,eq];push_cast;rfl
 have h: Odd (m:ℤ) := by exact_mod_cast odd
 rcases le_total 0 z with a|a
 · rw [abs_of_nonneg a] at e
   rw [e]
   exact multiples h
 rw [abs_of_nonpos a] at e
 rw [show z = 2^k*(-(m:ℤ)) by rw [mul_neg,← e,neg_neg]]
 exact multiples h.neg

theorem murthy (n: ℕ) :
   ∃ k: ℕ, 2 ≤ k ∧ k.divisors.card = (k-1).divisors.card+n := by
 by_cases h: n = 0
 · subst n
   exact ⟨3,by decide,by decide⟩
 obtain ⟨x,y,d,p⟩ := signed_counts n (by exact_mod_cast h)
 obtain ⟨k,hk,a,b⟩ := p 1
 exact ⟨k,hk,by omega⟩

end
end LatticeCounts

theorem OMA.solution : type_of% @OMA.S_oeis_a086550.main :=
  LatticeCounts.murthy
