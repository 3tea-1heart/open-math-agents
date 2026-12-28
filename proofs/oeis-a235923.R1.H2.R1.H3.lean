import OMAReductions.R_oeis_a235923_R1_H2_R1
import Mathlib

/-!
# From the digit product estimate to counts on multiples

Set j = floor(log_{k^15} X), so d ≤ k^(4j) once j ≥ 15.
Split the interval into complete blocks of length k^(10j) and a
remainder. Fourier expansion of the divisibility conditions uses a
root z of order dividing the product of T, and d-th roots t. The term
z = 1 just counts multiples of d.

For nontrivial z, factor the generating function of a complete block
into three packets with 2j, 4j and 4j digits. Use the assumed
contraction on the first packet. For each of the last two, summing the
squared modulus over t gives at most 2 k times the square of its length.
Indeed, orthogonality leaves pairs with x ≡ y modulo d/gcd(d,k^m),
and squarefreeness gives gcd(d,k^m) ≤ k. Thus the last two packets
absorb the number of frequencies even for moduli sharing factors with
the base. The incomplete block costs only k^(10j), negligible since
d k^(10j) ≤ X/k^j. Both error terms decay geometrically in j after
normalization by X/d, so six logarithmic factors are harmless.
-/

noncomputable section
namespace DigitSieveTransfer
open Finset Filter
open scoped ComplexConjugate

private def digit (k b x : ℕ) := Nat.ofDigits b (Nat.digits k x)
private def phase (k b x : ℕ) (z t : ℂ) := z ^ digit k b x * t^x
private def packet (k b n : ℕ) (z t : ℂ) := ∑ x ∈ range (k^n), phase k b x z t

private lemma digit_one {k b a : ℕ} (hk : 1 < k) (ha : a < k) (y : ℕ) :
    digit k b (a+k*y) = a + b * digit k b y := by
  unfold digit
  by_cases h : a ≠ 0 ∨ y ≠ 0
  · rw [Nat.digits_add k hk a y ha h,Nat.ofDigits_cons]
  push Not at h
  simp [h.1,h.2]

private lemma digit_add {k b x : ℕ} (hk : 1 < k) (n : ℕ) (hx : x < k^n) (y : ℕ) :
    digit k b (x+k^n*y) = digit k b x + b^n * digit k b y := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp [show x = 0 by omega,digit]
  | succ n ih =>
    have hm := Nat.mod_lt x (show 0 < k by omega)
    have hd : x / k < k^n := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [← pow_succ])
    have hh : x + k^(n+1) * y = x % k + k * (x/k + k^n*y) := by
      rw [mul_add,← add_assoc,Nat.mod_add_div,pow_succ',mul_assoc]
    rw [hh,digit_one hk hm,ih hd,pow_succ']
    conv_rhs => enter [1,3]; rw [← Nat.mod_add_div x k]
    rw [digit_one hk hm]
    ring

private lemma packet_split {k b : ℕ} (hk : 1 < k) (n m : ℕ) (z t : ℂ) :
    packet k b (n+m) z t = packet k b n z t *
      packet k b m (z^(b^n)) (t^(k^n)) := by
  have hs (M : ℕ) : ∑ x ∈ range (k^n * M), phase k b x z t =
      packet k b n z t * ∑ y ∈ range M, phase k b y (z^(b^n)) (t^(k^n)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.mul_succ,sum_range_add,sum_range_succ,mul_add,ih]
      congr 1
      rw [packet,sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [add_comm]
      simp only [phase,digit_add hk n (mem_range.mp hx),pow_add,pow_mul]
      ring
  rw [packet,pow_add]
  exact hs _

private lemma packet_prod {k b : ℕ} (hk : 1 < k) (n : ℕ) (z t : ℂ) :
    ‖packet k b n z t‖ =
      ∏ i ∈ range n, ‖∑ a ∈ range k, (z^(b^i) * t^(k^i))^a‖ := by
  induction n with
  | zero => simp [packet,phase,digit]
  | succ n ih =>
    rw [packet_split hk,norm_mul,ih,prod_range_succ]
    congr 2
    rw [packet,pow_one]
    apply sum_congr rfl
    intro a ha
    have hh : digit k b a = a := by
      simpa [show digit k b 0 = 0 by simp [digit]] using
        (digit_one (b:=b) hk (mem_range.mp ha) 0)
    rw [phase,hh,mul_pow]

private lemma geom {d : ℕ} {t : ℂ} (ht : t^d = 1) (hne : t ≠ 1) :
    ∑ r ∈ range d, t^r = 0 := by
  have hh := geom_sum_mul t d
  rw [ht,sub_self] at hh
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne)

private lemma orthog {d : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w d) (x : ℕ) :
    ∑ r ∈ range d, (w^r)^x = if d ∣ x then (d:ℂ) else 0 := by
  have he (r : ℕ) : (w^r)^x = (w^x)^r := by rw [← pow_mul,mul_comm,pow_mul]
  simp_rw [he]
  split
  next h => simp [(hw.pow_eq_one_iff_dvd x).mpr h]
  next h =>
    exact geom (by rw [← pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow])
      (fun ht => h ((hw.pow_eq_one_iff_dvd x).mp ht))

private lemma character_sum {d : ℕ} {w : ℂ} (hd : 0 < d) (hw : IsPrimitiveRoot w d)
    (x y : ℕ) :
    ∑ r ∈ range d, (w^r)^x * conj ((w^r)^y) =
      if x % d = y % d then (d:ℂ) else 0 := by
  have he (r : ℕ) : (w^r)^x * conj ((w^r)^y) = (w^x * conj (w^y))^r := by
    rw [mul_pow,← map_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      mul_comm x,mul_comm y]
  have hh : w^y * conj (w^y) = 1 := by
    rw [Complex.mul_conj',norm_pow,hw.norm'_eq_one hd.ne']
    simp
  have hxy : w^x = w^y ↔ x % d = y % d := by
    have hu (e : ℕ) : w ^ (e % d) = w^e := by rw [hw.eq_orderOf,pow_mod_orderOf]
    rw [← hu x,← hu y]
    exact ⟨hw.pow_inj (Nat.mod_lt _ hd) (Nat.mod_lt _ hd),congrArg (w^·)⟩
  simp_rw [he]
  split
  next h => simp only [hxy.mpr h,hh,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  next h =>
    apply geom
    · rw [mul_pow,← map_pow,← pow_mul,← pow_mul,mul_comm x,mul_comm y,
        pow_mul,pow_mul,hw.pow_eq_one]
      simp
    intro hq
    have hn : conj (w^y) ≠ 0 := right_ne_zero_of_mul_eq_one hh
    exact h (hxy.mp (mul_right_cancel₀ hn (hq.trans hh.symm)))

private def row (N d v x : ℕ) :=
  (range N).filter fun y => (v*x) % d = (v*y) % d

private lemma row_bound {k N d : ℕ} (hk : 1 < k) (hd : 0 < d) (hs : Squarefree d)
    (hN : d ≤ N) (m x : ℕ) : (row N d (k^m) x).card * d ≤ 2*k*N := by
  let g := d.gcd (k^m)
  let u := d / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hdg : g ∣ d := Nat.gcd_dvd_left _ _
  have hgk : g ≤ k := by
    apply Nat.le_of_dvd (show 0 < k by omega)
    by_cases hm : m = 0
    · simp [g,hm]
    exact ((hs.squarefree_of_dvd hdg).dvd_pow_iff_dvd hm).mp (Nat.gcd_dvd_right _ _)
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hd hdg) hg
  have hu' : u ≤ N := (Nat.div_le_self _ _).trans hN
  have hc : (row N d (k^m) x).card ≤ N/u + 1 := by
    rw [← card_range (N/u+1)]
    apply card_le_card_of_injOn (fun x => x/u)
    · intro y hy
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp hy).1).le))
    intro y hy z hz he
    have hm (y : ℕ) (hy : y ∈ row N d (k^m) x) : x ≡ y [MOD u] :=
      Nat.ModEq.cancel_left_div_gcd hd (show (k^m)*x ≡ (k^m)*y [MOD d] from
        (mem_filter.mp hy).2)
    have hh : y % u = z % u := (hm y hy).symm.trans (hm z hz)
    change y/u = z/u at he
    exact (Nat.mod_add_div y u).symm.trans (by rw [hh,he,Nat.mod_add_div])
  have hh : (N/u+1)*u ≤ 2*N := by
    rw [Nat.add_mul,one_mul]
    have h := Nat.div_mul_le_self N u
    omega
  rw [show 2*k*N = 2*N*k by ring]
  refine le_trans ?_ (Nat.mul_le_mul hh hgk)
  rw [mul_assoc,Nat.div_mul_cancel hdg]
  exact Nat.mul_le_mul_right d hc

private lemma moment_row {N d : ℕ} {w : ℂ} (hd : 0 < d) (hw : IsPrimitiveRoot w d)
    (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ = 1) (v x : ℕ) :
    ‖∑ y ∈ range N, ∑ r ∈ range d,
      (f x * (w^r)^(v*x)) * conj (f y * (w^r)^(v*y))‖ ≤ (row N d v x).card * (d:ℝ) := by
  rw [row,← nsmul_eq_mul,← sum_const,sum_filter]
  apply norm_sum_le_of_le
  intro y _
  have he (r : ℕ) :
      (f x * (w^r)^(v*x)) * conj (f y * (w^r)^(v*y)) =
        f x * conj (f y) * ((w^r)^(v*x) * conj ((w^r)^(v*y))) := by rw [map_mul]; ring
  simp_rw [he]
  rw [← mul_sum,character_sum hd hw]
  split <;> simp [hf]

private lemma moment {k N d : ℕ} {w : ℂ} (hk : 1 < k) (hd : 0 < d)
    (hs : Squarefree d) (hN : d ≤ N) (hw : IsPrimitiveRoot w d)
    (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ = 1) (m : ℕ) :
    ∑ r ∈ range d, ‖∑ x ∈ range N, f x * (w^r)^(k^m*x)‖^2 ≤ 2*k*(N:ℝ)^2 := by
  let F (r : ℕ) := ∑ x ∈ range N, f x * (w^r)^(k^m*x)
  have he : (∑ r ∈ range d, ‖F r‖^2) = ‖∑ r ∈ range d, F r * conj (F r)‖ := by
    simp_rw [Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_sum]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))]
  rw [he]
  simp only [F,map_sum,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  have hN' : 2*k*(N:ℝ)^2 = ∑ _ ∈ range N, 2*k*(N:ℝ) := by
    rw [sum_const,card_range,nsmul_eq_mul]
    ring
  rw [hN']
  apply norm_sum_le_of_le
  intro x _
  rw [sum_comm]
  refine (moment_row (N:=N) hd hw f hf (k^m) x).trans ?_
  exact_mod_cast row_bound hk hd hs hN m x

private lemma packet_moment {k b n d : ℕ} {w z : ℂ} (hk : 1 < k) (hd : 0 < d)
    (hs : Squarefree d) (hN : d ≤ k^n) (hw : IsPrimitiveRoot w d)
    (hz : ‖z‖ = 1) (m : ℕ) :
    ∑ r ∈ range d, ‖packet k b n (z^(b^m)) ((w^r)^(k^m))‖^2 ≤ 2*k*((k^n:ℕ):ℝ)^2 := by
  have hh := moment hk hd hs hN hw (fun x => (z^(b^m)) ^ digit k b x)
    (fun _ => by simp [norm_pow,hz]) m
  simpa only [packet,phase,pow_mul] using hh

private lemma packet_bound {k b n l d : ℕ} {w z : ℂ} {C : ℝ} (hk : 1 < k) (hd : 0 < d)
    (hs : Squarefree d) (hN : d ≤ k^n) (hw : IsPrimitiveRoot w d)
    (hz : ‖z‖ = 1) (hc : 0 ≤ C) (hp : ∀ t : ℂ, ‖t‖ = 1 → ‖packet k b l z t‖ ≤ C) :
    ∑ r ∈ range d, ‖packet k b (l+n+n) z (w^r)‖ ≤ C * (4*k*((k^n:ℕ):ℝ)^2) := by
  let F (m r : ℕ) := ‖packet k b n (z^(b^m)) ((w^r)^(k^m))‖
  have hh : (∑ r ∈ range d, F l r ^ 2) + (∑ r ∈ range d, F (l+n) r ^ 2) ≤
      4*k*((k^n:ℕ):ℝ)^2 := by
    refine (add_le_add (packet_moment (b:=b) hk hd hs hN hw hz l)
      (packet_moment (b:=b) hk hd hs hN hw hz (l+n))).trans_eq ?_
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hc)
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro r _
  rw [packet_split hk,packet_split hk,norm_mul,norm_mul,mul_assoc]
  have h₁ : 0 ≤ F l r := norm_nonneg _
  have h₂ : 0 ≤ F (l+n) r := norm_nonneg _
  have hu : F l r * F (l+n) r ≤ F l r ^ 2 + F (l+n) r ^ 2 := by
    nlinarith [sq_nonneg (F l r - F (l+n) r)]
  exact mul_le_mul (hp _ (by simp [norm_pow,hw.norm'_eq_one hd.ne'])) hu
    (mul_nonneg h₁ h₂) hc

private def twist (k b d : ℕ) (z : ℂ) (x : ℕ) := if d ∣ x then z^(digit k b x) else 0

private lemma Fourier {d : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w d) (k b x : ℕ) (z : ℂ) :
    (d:ℂ) * twist k b d z x = ∑ r ∈ range d, phase k b x z (w^r) := by
  rw [twist]
  simp only [phase,← mul_sum,orthog hw]
  split <;> ring

private lemma block_eq {k b : ℕ} (hk : 1 < k) (z t : ℂ) (n q : ℕ) :
    ∑ x ∈ range (k^n), phase k b (k^n*q + x) z t =
      packet k b n z t * phase k b q (z^(b^n)) (t^(k^n)) := by
  rw [packet,sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [add_comm]
  simp only [phase,digit_add hk n (mem_range.mp hx),pow_add,pow_mul]
  ring

private lemma block_bound {k b n l d : ℕ} {z : ℂ} {C : ℝ} (hk : 1 < k) (hd : 0 < d)
    (hs : Squarefree d) (hN : d ≤ k^n)
    (hz : ‖z‖ = 1) (hc : 0 ≤ C) (hp : ∀ t : ℂ, ‖t‖ = 1 → ‖packet k b l z t‖ ≤ C)
    (q : ℕ) :
    (d:ℝ) * ‖∑ x ∈ range (k^(l+n+n)), twist k b d z (k^(l+n+n)*q + x)‖ ≤
      C * (4*k*((k^n:ℕ):ℝ)^2) := by
  let w := Complex.exp (2 * Real.pi * Complex.I / d)
  have hw : IsPrimitiveRoot w d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hn : ‖(d:ℂ)‖ = (d:ℝ) := by simp
  rw [← hn,← norm_mul,mul_sum]
  simp_rw [Fourier hw]
  rw [sum_comm]
  refine le_trans ?_ (packet_bound hk hd hs hN hw hz hc hp)
  apply norm_sum_le_of_le
  intro r _
  rw [block_eq hk,norm_mul]
  simp [phase,norm_pow,hw.norm'_eq_one hd.ne',hz]

private lemma join_blocks {L : ℕ} {D B : ℝ} (hL : 0 < L) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (h : ∀ q : ℕ, D * ‖∑ x ∈ range L, f (L*q+x)‖ ≤ B * L) (X : ℕ) :
    D * ‖∑ x ∈ Icc 1 X, f x‖ ≤ B * X + 3*D*L := by
  have hs (q : ℕ) : D * ‖∑ x ∈ range (L*q), f x‖ ≤ B * (L*q:ℕ) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ,sum_range_add,Nat.cast_add,mul_add]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hD).trans ?_
      rw [mul_add]
      exact add_le_add ih (h q)
  have hp : D * ‖∑ x ∈ range X, f x‖ ≤ B * X + D*L := by
    have he : X = L*(X/L)+X%L := (Nat.div_add_mod X L).symm
    conv_lhs => enter [2,1,1,1]; rw [he]
    rw [sum_range_add]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hD).trans ?_
    rw [mul_add]
    refine add_le_add ((hs _).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.mul_div_le X L) hB)) (mul_le_mul_of_nonneg_left ?_ hD)
    refine le_trans (b:=∑ _ ∈ range (X%L), (1:ℝ)) ?_ ?_
    · apply norm_sum_le_of_le
      exact fun _ _ => hf _
    simpa using (show ((X%L:ℕ):ℝ) ≤ (L:ℝ) by exact_mod_cast (Nat.mod_lt X hL).le)
  have hr : range (X+1) = insert 0 (Icc 1 X) := by
    ext x
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  have he : ∑ x ∈ Icc 1 X, f x = (∑ x ∈ range X, f x) + f X - f 0 := by
    rw [← sum_range_succ,hr,sum_insert (by simp)]
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hD).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add ((norm_add_le _ _).trans
    (add_le_add_right (hf X) _)) (hf 0)) hD).trans ?_
  have hu : (1:ℝ) ≤ L := by exact_mod_cast hL
  linarith [mul_le_mul_of_nonneg_left hu hD]

private lemma joined_bound {k b j d : ℕ} {z : ℂ} {c : ℝ} (hk : 1 < k) (hd : 0 < d)
    (hs : Squarefree d) (hN : d ≤ k^(4*j)) (hz : ‖z‖ = 1) (hc : 0 ≤ c)
    (hp : ∀ t : ℂ, ‖t‖ = 1 → ‖packet k b (2*j) z t‖ ≤ c^j) (X : ℕ) :
    (d:ℝ) * ‖∑ x ∈ Icc 1 X, twist k b d z x‖ ≤
      (4*k*(c / (k:ℝ)^2)^j)*X + 3*d*(k:ℝ)^(10*j) := by
  have hk' : 0 < k := by omega
  have ht : ∀ x : ℕ, ‖twist k b d z x‖ ≤ 1 := by
    intro x
    unfold twist
    split <;> simp [norm_pow,hz]
  rw [← Nat.cast_pow (α:=ℝ) k (10*j)]
  refine join_blocks (by positivity) (by positivity) (by positivity) _ ht ?_ _
  intro q
  rw [show 10*j = 2*j+4*j+4*j by omega]
  refine (block_bound hk hd hs hN hz (by positivity) hp q).trans_eq ?_
  rw [Nat.cast_pow,Nat.cast_pow,div_pow,← pow_mul,pow_add,pow_add]
  field_simp
  ring

private lemma count_dvd (d X : ℕ) (hd : 0 < d) :
    ((Icc 1 X).filter (fun x => d ∣ x)).card = X/d := by
  have he : (Icc 1 X).filter (fun x => d ∣ x) = (Icc 1 (X/d)).image (d*·) := by
    ext x
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hx,⟨a,rfl⟩⟩
      obtain ⟨h,h'⟩ := mem_Icc.mp hx
      have ha : 0 < a := Nat.pos_of_mul_pos_left h
      exact ⟨a,mem_Icc.mpr ⟨ha,(Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact h')⟩,rfl⟩
    rintro ⟨a,ha,rfl⟩
    obtain ⟨h,h'⟩ := mem_Icc.mp ha
    exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hd h,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h'⟩,
      dvd_mul_right _ _⟩
  rw [he,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h)]
  simp

private lemma trivial_bound {d : ℕ} (hd : 0 < d) (k b X : ℕ) :
    ‖(d:ℂ) * (∑ x ∈ Icc 1 X, twist k b d 1 x) - X‖ ≤ (d:ℝ) := by
  have he : ∑ x ∈ Icc 1 X, twist k b d 1 x = ((X/d:ℕ):ℂ) := by
    simp only [twist,one_pow,← sum_filter,sum_const,count_dvd d X hd,nsmul_eq_mul,mul_one]
  have hh : (d:ℂ) * ((X/d:ℕ):ℂ) - X = -((X%d:ℕ):ℂ) := by
    have hu : (d:ℂ) * ((X/d:ℕ):ℂ) + ((X%d:ℕ):ℂ) = X := by exact_mod_cast Nat.div_add_mod X d
    rw [hu.symm]
    ring
  rw [he,hh,norm_neg,Complex.norm_natCast]
  exact_mod_cast (Nat.mod_lt X hd).le

private def delta (k b d X : ℕ) (z : ℂ) (s : ℕ) :=
  (d:ℂ) * (∑ x ∈ Icc 1 X, twist k b d (z^s) x) - (if s = 0 then (X:ℂ) else 0)
private def good (k b M d X : ℕ) :=
  (Icc 1 X).filter (fun x => d ∣ x ∧ M ∣ digit k b x)

private lemma sum_delta {M : ℕ} {z : ℂ} (hM : 0 < M) (hz : IsPrimitiveRoot z M)
    (k b d X : ℕ) :
    ∑ s ∈ range M, delta k b d X z s =
      (d:ℂ) * (good k b M d X).card * M - X := by
  simp only [delta,sum_sub_distrib,sum_ite_eq',if_pos (mem_range.mpr hM),← mul_sum]
  rw [sum_comm,mul_assoc]
  congr 2
  have h (x : ℕ) : ∑ s ∈ range M, twist k b d (z^s) x =
      if d ∣ x ∧ M ∣ digit k b x then (M:ℂ) else 0 := by
    unfold twist
    by_cases hd : d ∣ x
    · simp only [hd,if_true,true_and,orthog hz]
    simp [hd]
  simp only [h,← sum_filter,sum_const,nsmul_eq_mul]
  rfl

private lemma transfer {M d : ℕ} {z : ℂ} (hM : 0 < M) (hd : 0 < d) (hz : IsPrimitiveRoot z M)
    (k b X : ℕ) {E : ℝ} (h : ∀ s ∈ range M, ‖delta k b d X z s‖ ≤ E) :
    |((good k b M d X).card:ℝ) - (1/(M:ℝ)) * X / d| ≤ E / d := by
  have hh : ‖∑ s ∈ range M, delta k b d X z s‖ ≤ M * E := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      ((norm_sum_le _ _).trans (sum_le_sum h))
  rw [sum_delta hM hz] at hh
  let A := (good k b M d X).card
  have ht : |(d:ℝ)*A*M-X| ≤ M*E := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using
      (show ‖(((d:ℝ)*A*M-X:ℝ):ℂ)‖ ≤ M*E by simpa [A] using hh)
  have he : (A:ℝ) - 1/M * X/d = ((d:ℝ)*A*M-X)/(M*d) := by field_simp
  change |(A:ℝ) - 1/M * X/d| ≤ _
  rw [he,abs_div,abs_of_pos (by positivity : (0:ℝ) < M*d)]
  field_simp
  exact ht

private def rate (k : ℕ) (c : ℝ) (j : ℕ) :=
  4*k*(c / (k:ℝ)^2)^j + 3/(k:ℝ)^j

private lemma tail_bound {k d j X : ℕ} (hk : 1 < k) (hN : d ≤ k^(4*j))
    (hX : k^(15*j) ≤ X) : (d:ℝ)*(k:ℝ)^(10*j) ≤ X/(k:ℝ)^j := by
  have hk' : 0 < k := by omega
  rw [le_div_iff₀ (by positivity)]
  have hh : d * k^(10*j) * k^j ≤ X := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN)).trans ?_
    rw [← pow_add,← pow_add,show 4*j+10*j+j = 15*j by omega]
    exact hX
  exact_mod_cast hh

private lemma delta_bound {k b j X M d : ℕ} {z : ℂ} {c : ℝ}
    (hk : 1 < k) (hd : 0 < d) (hs : Squarefree d) (hN : d ≤ k^(4*j))
    (hX : k^(15*j) ≤ X) (hM : 0 < M) (hz : IsPrimitiveRoot z M)
    (hc : 0 ≤ c) (hp : ∀ z t : ℂ, z^M = 1 → z ≠ 1 → ‖z‖ = 1 → ‖t‖ = 1 →
        ∀ j : ℕ, (∏ i ∈ range (2*j), ‖∑ a ∈ range k, (z^(b^i) * t^(k^i))^a‖) ≤ c^j)
    (s : ℕ) (hs' : s ∈ range M) : ‖delta k b d X z s‖ ≤ rate k c j * X := by
  have hu := tail_bound hk hN hX
  rw [rate,add_mul,show (3:ℝ) / k^j * X = 3*(X/(k:ℝ)^j) by ring]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 3 by norm_num)) _)
  by_cases he : s = 0
  · simp only [delta,he,pow_zero,if_true]
    refine (trivial_bound hd k b X).trans ?_
    have hh : (1:ℝ) ≤ k := by exact_mod_cast hk.le
    have h₁ := mul_le_mul_of_nonneg_left (one_le_pow₀ hh (n:=10*j)) (Nat.cast_nonneg (α:=ℝ) d)
    have h₂ : (0:ℝ) ≤ 4*k*(c/(k:ℝ)^2)^j*X := by positivity
    linarith
  have hne : z^s ≠ 1 := fun h => he (hz.pow_inj (mem_range.mp hs') hM (h.trans (pow_zero z).symm))
  have hq : (z^s)^M = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  have hn : ‖z^s‖ = 1 := by rw [norm_pow,hz.norm'_eq_one hM.ne',one_pow]
  have hh (t : ℂ) (ht : ‖t‖ = 1) : ‖packet k b (2*j) (z^s) t‖ ≤ c^j := by
    rw [packet_prod hk]
    exact hp _ _ hq hne hn ht _
  rw [delta,if_neg he,sub_zero,norm_mul,Complex.norm_natCast]
  refine (joined_bound hk hd hs hN hn hc hh X).trans_eq ?_
  ring

private lemma prod_aux (T : Finset ℕ) (ht : ∀ p ∈ T, Nat.Prime p) (x : ℕ) :
    (∀ p ∈ T, p ∣ x) ↔ (∏ p ∈ T, p) ∣ x := by
  constructor
  · intro h
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p t hp ih =>
      have he (q) (hq : q ∈ t) := ht q (mem_insert_of_mem hq)
      have hc : p.Coprime (∏ q ∈ t, q) := by
        refine Nat.coprime_prod_right_iff.mpr fun q hq =>
          (Nat.coprime_primes (ht p (mem_insert_self _ _)) (he q hq)).mpr ?_
        rintro rfl
        exact hp hq
      rw [prod_insert hp]
      exact hc.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self _ _))
        (ih he (fun _ hq => h _ (mem_insert_of_mem hq)))
  intro h p hp
  exact (dvd_prod_of_mem (fun p => p) hp).trans h

private lemma rate_decay {k : ℕ} {c : ℝ} (hk : 1 < k) (hc : 0 ≤ c) (hc' : c < (k:ℝ)^2) :
    Tendsto (fun j : ℕ => rate k c j * ((30*Real.log k)*j)^6) atTop (nhds 0) := by
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ)^2 := by positivity
  have hu := tendsto_pow_const_mul_const_pow_of_lt_one 6 (div_nonneg hc hp.le)
    ((div_lt_one hp).mpr hc')
  have hv := tendsto_pow_const_div_const_pow_of_one_lt 6 hk'
  have hh := ((hu.const_mul (4*(k:ℝ))).add (hv.const_mul 3)).mul_const ((30*Real.log k)^6)
  simp only [mul_zero,add_zero,zero_mul] at hh
  refine hh.congr' (Eventually.of_forall fun j => ?_)
  dsimp [rate]
  ring

private lemma log_index {k : ℕ} (hk : 1 < k) :
    Tendsto (Nat.log (k^15)) atTop atTop := by
  have hp : 1 < k^15 := one_lt_pow₀ hk (by decide)
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop ((k^15)^j)] with X hx
  exact (Nat.log_pow hp j).symm.le.trans (Nat.log_mono_right hx)

private lemma lengths {X k j : ℕ} (hk : 1 < k) (hX : 1 < X)
    (hj : 15 ≤ j) (he : j = Nat.log (k^15) X) :
    k^(15*j) ≤ X ∧ Real.log X ≤ (30*Real.log k)*j ∧
    ∀ d : ℕ, d^4 ≤ X → d ≤ k^(4*j) := by
  have hp : 1 < k^15 := one_lt_pow₀ hk (by decide)
  have hu : X < k^(15*(j+1)) := by
    rw [pow_mul,he]
    exact Nat.lt_pow_succ_log_self hp X
  constructor
  · rw [pow_mul,he]
    exact Nat.pow_log_le_self _ (by omega)
  constructor
  · have hh : Real.log (X:ℝ) ≤ Real.log ((k:ℝ)^(15*(j+1))) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hu.le)
    rw [Real.log_pow] at hh
    push_cast at hh
    have h1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have hl : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk.le)
    linarith [mul_le_mul_of_nonneg_right h1 hl]
  intro d hd
  by_contra! h
  have hl : k^(15*(j+1)) ≤ (k^(4*j))^4 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact (hd.trans_lt (hu.trans_le hl)).not_ge (Nat.pow_le_pow_left h.le _)

private theorem result : OMA.R_oeis_a235923_R1_H2_R1.H3 := by
  intro k b hk _ _ _ T hT
  rintro ⟨c,hc,hc',hp⟩ ε hε
  let M := ∏ p ∈ T, p
  have hM : 0 < M := prod_pos (fun p h => (hT p h).1.pos)
  let z := Complex.exp (2 * Real.pi * Complex.I / M)
  have hz : IsPrimitiveRoot z M := Complex.isPrimitiveRoot_exp M hM.ne'
  have he : ∏ p ∈ T, 1/(p:ℝ) = 1/(M:ℝ) := by simp [M,one_div,prod_inv_distrib]
  have ht := (rate_decay hk hc hc').eventually (gt_mem_nhds hε)
  filter_upwards [eventually_gt_atTop 1,(log_index hk).eventually ht,
    (log_index hk).eventually (eventually_ge_atTop 15)] with X hX hεX hj
  let j := Nat.log (k^15) X
  obtain ⟨hl,hlog,hN⟩ := lengths (j:=j) hk hX hj rfl
  have hpos : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  have herr : rate k c j * (Real.log X)^6 ≤ ε := by
    refine le_trans ?_ (le_of_lt hεX)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hlog 6)
      (show 0 ≤ rate k c j by unfold rate; positivity)
  intro d hd hs hd'
  have hf : (Icc 1 X).filter (fun x => d ∣ x ∧
        ∀ p ∈ T, p ∣ Nat.ofDigits b (Nat.digits k x)) = good k b M d X := by
    ext x
    rw [good,mem_filter,mem_filter,prod_aux T (fun p h => (hT p h).1)]
    rfl
  rw [hf,he]
  refine (transfer hM hd hz k b X (delta_bound hk hd hs (hN d hd') hl hM hz hc hp)).trans ?_
  rw [div_right_comm (ε*X)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
  rw [le_div_iff₀ (by positivity),mul_right_comm]
  exact mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg X)

end DigitSieveTransfer
end

theorem OMA.solution : OMA.R_oeis_a235923_R1_H2_R1.H3 := by
  exact DigitSieveTransfer.result
