import OMAStatements.S_oeis_a287233

-- Credit: @GusEllerm
-- Adapted from `proofs/oeis-a287251.lean` in `lefttosolve2/open-math-agents`
-- (commit `5736c52a05df80e2b8e778d8aa14bddaaaf19e84`, PR #397069, author @kent234535 / Boyang Fan),
-- licensed under Apache-2.0.

/- The shifted-product construction is inspired by §3 of Pollack, Pomerance
and Thompson, Divisor-sum fibers. We use an elementary average over disjoint
blocks of primes to obtain the required progressions. -/
open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section
namespace Fibers

noncomputable def preimageCount (n : ℕ) : ℕ :=
  {m : ℕ | 0 < m ∧ ∑ d ∈ m.properDivisors, d = n}.ncard

abbrev seg (X : ℕ) := Icc 1 X
@[simp] lemma size (X : ℕ) : #(seg X) = X := by simp [seg]
def hit (m a n : ℕ) : ℝ := if n ≡ a [MOD m] then 1 else 0
structure Test where
  m : ℕ
  a : ℕ
  b : ℕ
  pos : 0 < m
  ca : a.Coprime m
  cb : b.Coprime m

def Test.w (t : Test) (n : ℕ) := hit t.m t.a n - hit t.m t.b n
lemma Test.small (t : Test) (n : ℕ) : |t.w n| ≤ 1 := by
  unfold Test.w hit
  split_ifs <;> norm_num

set_option maxHeartbeats 1200000 in
lemma hits {m : ℕ} (hm : 0 < m) (a X : ℕ) :
    |(∑ i ∈ seg X, hit m a i) - (↑((X+1)/m : ℕ) : ℝ)| ≤ 1 := by
  have h : (∑ i ∈ range (X+1), hit m a i) =
      (↑((X+1)/m : ℕ) : ℝ) + (if a % m < (X+1) % m then 1 else 0) := by
    simp only [hit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      ← count_eq_card_filter_range, count_modEq_card _ hm, Nat.cast_add, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  have e : range (X+1) = insert 0 (seg X) := by
    ext i
    simp [seg]
    omega
  rw [e, sum_insert (by simp [seg])] at h
  unfold hit at h
  unfold hit
  split_ifs at h <;> rw [abs_le] <;> constructor <;> linarith

lemma diff (t : Test) (X : ℕ) : |∑ i ∈ seg X, t.w i| ≤ 2 := by
  simp only [Test.w, sum_sub_distrib]
  have ha := abs_le.mp (hits t.pos t.a X)
  have hb := abs_le.mp (hits t.pos t.b X)
  rw [abs_le]; constructor <;> linarith

lemma reduceHit {m d : ℕ} (hm : 0 < m) (hd : d.Coprime m) (a : ℕ) :
    ∃ c, ∀ n, hit m a (n*d) = hit m c n := by
  have : NeZero m := ⟨hm.ne'⟩
  let c := ((a : ZMod m) * (d : ZMod m)⁻¹).val
  have hc : c*d ≡ a [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
    dsimp [c]
    rw [ZMod.natCast_zmod_val, mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr hd), mul_one]
  refine ⟨c, fun n => ?_⟩
  have he : n*d ≡ a [MOD m] ↔ n ≡ c [MOD m] :=
    ⟨fun h => (h.trans hc.symm).cancel_right_of_coprime hd.symm,
     fun h => (h.mul_right d).trans hc⟩
  simp only [hit, he]

lemma vanish {m a d : ℕ} (ha : a.Coprime m) (hd : ¬ d.Coprime m) (n : ℕ) :
    hit m a (n*d) = 0 := by
  refine if_neg fun h => hd ?_
  have : (n*d).Coprime m := h.gcd_eq.trans ha
  exact Nat.Coprime.of_dvd_left (dvd_mul_left d n) this

lemma Test.zero (t : Test) {d : ℕ} (hd : ¬ d.Coprime t.m) (n : ℕ) :
    t.w (n*d) = 0 := by rw [Test.w, vanish t.ca hd, vanish t.cb hd, sub_self]

lemma diffMul (t : Test) (d X : ℕ) : |∑ i ∈ seg X, t.w (i*d)| ≤ 2 := by
  by_cases hd : d.Coprime t.m
  · obtain ⟨a, ha⟩ := reduceHit t.pos hd t.a
    obtain ⟨b, hb⟩ := reduceHit t.pos hd t.b
    simp only [Test.w, ha, hb, sum_sub_distrib]
    have h := abs_le.mp (hits t.pos a X)
    have g := abs_le.mp (hits t.pos b X)
    rw [abs_le]; constructor <;> linarith
  · simp [t.zero hd]

set_option maxHeartbeats 1200000 in
lemma cross (t u : Test) (h : t.m.Coprime u.m) (d e X : ℕ) :
    |∑ i ∈ seg X, t.w (i*d) * u.w (i*e)| ≤ 4 := by
  by_cases hd : d.Coprime t.m
  · by_cases he : e.Coprime u.m
    · obtain ⟨a, ha⟩ := reduceHit t.pos hd t.a
      obtain ⟨b, hb⟩ := reduceHit t.pos hd t.b
      obtain ⟨c, hc⟩ := reduceHit u.pos he u.a
      obtain ⟨f, hf⟩ := reduceHit u.pos he u.b
      have r (x y i : ℕ) : hit t.m x i * hit u.m y i =
          hit (t.m*u.m) (Nat.chineseRemainder h x y).val i := by
        obtain ⟨z,hx,hy⟩ := Nat.chineseRemainder h x y
        have eq : i ≡ z [MOD t.m * u.m] ↔ i ≡ x [MOD t.m] ∧ i ≡ y [MOD u.m] := by
          rw [← Nat.modEq_and_modEq_iff_modEq_mul h]
          exact ⟨fun v => ⟨v.1.trans hx,v.2.trans hy⟩,fun v => ⟨v.1.trans hx.symm,v.2.trans hy.symm⟩⟩
        simp only [hit, eq]
        split_ifs <;> first | norm_num; done | tauto
      have k (x y : ℕ) := abs_le.mp (hits (Nat.mul_pos t.pos u.pos) (Nat.chineseRemainder h x y).val X)
      simp only [Test.w, ha, hb, hc, hf, sub_mul, mul_sub, r, sum_sub_distrib]
      rw [abs_le]; constructor <;> linarith [k a c,k a f,k b c,k b f]
    · simp [u.zero he]
  · simp [t.zero hd]


set_option maxHeartbeats 1200000 in
lemma weighted (f g : ℕ → ℝ) (C : ℝ) (hf : Monotone f) (h0 : f 0 = 0)
    (hg : ∀ n, |∑ i ∈ seg n, g i| ≤ C) (X : ℕ) :
    |∑ i ∈ seg X, f i * g i| ≤ 2 * C * f X := by
  have h (n : ℕ) : |f n * (∑ i ∈ seg n, g i) - ∑ i ∈ seg n, f i * g i| ≤ C * f n := by
    induction n with
    | zero => simp [h0, seg]
    | succ n ih =>
      have hn := sub_nonneg.mpr (hf (Nat.le_succ n))
      unfold seg at *
      rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega)]
      set G := ∑ i ∈ Icc 1 n, g i
      set F := ∑ i ∈ Icc 1 n, f i * g i
      rw [show f (n+1)*(G+g (n+1))-(F+f (n+1)*g (n+1)) =
          (f n*G-F)+(f (n+1)-f n)*G by ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_nonneg hn]
      linarith [mul_le_mul_of_nonneg_left (show |G| ≤ C from hg n) hn]
  have hp : 0 ≤ f X := h0 ▸ hf (Nat.zero_le X)
  specialize h X
  have u := mul_le_mul_of_nonneg_left (hg X) hp
  rw [← abs_of_nonneg hp, ← abs_mul] at u -- restore f X on the right
  rw [abs_of_nonneg hp] at u
  rw [abs_le] at h u ⊢
  constructor <;> linarith

abbrev AF := ArithmeticFunction ℝ
def cut (U : ℕ) (f : AF) : AF :=
  ⟨fun d => if d ≤ U then f d else 0, by simp⟩
def tailF (U : ℕ) (f : AF) := f - cut U f
lemma lo (U : ℕ) (f : AF) (d : ℕ) : cut U f d = if d ≤ U then f d else 0 := rfl
lemma afSub (f g : AF) (d : ℕ) : (f - g) d = f d - g d := rfl
lemma hi (U : ℕ) (f : AF) (d : ℕ) : tailF U f d = if U < d then f d else 0 := by
  simp only [tailF, afSub, lo]; split_ifs <;> first | (simp; done) | omega

abbrev L : AF := vonMangoldt
abbrev M : AF := (μ : AF)
abbrev Z : AF := (ζ : AF)
lemma mob (d : ℕ) : |M d| ≤ 1 := by
  simp only [M, intCoe_apply]
  exact_mod_cast (abs_moebius_le_one (n := d))

lemma vaughan (U : ℕ) :
    L = cut U L + cut U M * ArithmeticFunction.log -
      cut U M * (cut U L * Z) + (tailF U L * Z) * tailF U M := by
  have h : L * Z = ArithmeticFunction.log := vonMangoldt_mul_zeta
  have j : Z * M = 1 := coe_zeta_mul_coe_moebius
  rw [← h]
  unfold tailF
  linear_combination (cut U L - L) * j

def total (X : ℕ) (w : ℕ → ℝ) (f : AF) := ∑ n ∈ seg X, f n * w n
set_option maxHeartbeats 1200000 in
lemma convolution (X : ℕ) (w : ℕ → ℝ) (f g : AF) :
    total X w (f*g) = ∑ d ∈ seg X, f d * ∑ n ∈ seg (X/d), g n * w (d*n) := by
  unfold total
  simp only [mul_apply, sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2.1,x.2.2⟩) (fun y _ => ⟨y.1*y.2,(y.1,y.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k,d,n⟩ h
    simp only [mem_sigma, mem_Icc, mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨h1,h2⟩,rfl,-⟩ := h
    have hd : 0 < d := Nat.pos_of_ne_zero (by intro he; simp [he] at h1)
    have hn : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at h1)
    exact ⟨⟨hd,(Nat.le_mul_of_pos_right _ hn).trans h2⟩,hn,(Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩
  · rintro ⟨d,n⟩ h
    simp only [mem_sigma, mem_Icc, mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨hd,-⟩,hn,hx⟩ := h
    exact ⟨⟨Nat.mul_pos hd hn,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hx⟩,trivial,by positivity⟩
  · rintro ⟨k,d,n⟩ h
    simp only [mem_sigma, mem_divisorsAntidiagonal] at h
    rw [← h.2.1]
  · intro y _; rfl
  · rintro ⟨k,d,n⟩ h
    simp only [mem_sigma, mem_divisorsAntidiagonal] at h
    change f d * g n * w k = f d * (g n * w (d*n))
    rw [h.2.1,mul_assoc]

lemma cutoffSum (U X : ℕ) (f : AF) (w : ℕ → ℝ) (A B : ℝ)
    (ha : ∀ i, i ∈ seg (min X U) → |f i| ≤ A)
    (hb : ∀ i, i ∈ seg (min X U) → |w i| ≤ B) (hp : 0 ≤ A*B) :
    |∑ i ∈ seg X, cut U f i * w i| ≤ U * (A*B) := by
  have e : seg (min X U) = (seg X).filter (· ≤ U) := by ext; simp [seg, le_min, and_assoc]
  simp only [lo, ite_mul, zero_mul, ← sum_filter, ← e]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => A*B) fun i h => ?_).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (ha i h) (hb i h) (abs_nonneg _) ((abs_nonneg _).trans (ha i h))
  · rw [sum_const, size, nsmul_eq_mul]; gcongr; exact min_le_right .. 

lemma logInc : Monotone (fun n : ℕ => Real.log (n : ℝ)) := by
  intro i j hij
  by_cases h : i = 0
  · subst i; cases j <;> simp [Real.log_nonneg]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hij)

set_option maxHeartbeats 1200000 in
lemma mainError (t : Test) (X U : ℕ) (hu : 1 ≤ (U : ℝ)) (B : ℝ)
    (hb : 0 ≤ B) (hx : Real.log X ≤ B) :
    |total X t.w L - total X t.w (tailF U L * Z * tailF U M)| ≤ 7 * U^2 * B := by
  have lc (Y : ℕ) (hy : Y ≤ X) (i : ℕ) (hi' : i ∈ seg (min Y U)) : |L i| ≤ B :=
    (abs_of_nonneg vonMangoldt_nonneg).trans_le
      (vonMangoldt_le_log.trans ((logInc (((mem_Icc.mp hi').2.trans (min_le_left ..)).trans hy)).trans hx))
  have a : |total X t.w (cut U L)| ≤ U * (B*1) :=
    cutoffSum U X L t.w B 1 (lc X le_rfl) (fun i _ => t.small i) (by positivity)
  have b : |total X t.w (cut U M * ArithmeticFunction.log)| ≤ U * (1*(4*B)) := by
    rw [convolution]
    refine cutoffSum _ _ _ _ _ _ (fun i _ => mob i) ?_ (by positivity)
    intro d _
    simp only [log_apply, mul_comm d]
    refine (weighted _ _ 2 logInc (by simp) (diffMul t d) (X/d)).trans ?_
    linarith [show Real.log (↑(X/d) : ℝ) ≤ Real.log X from logInc (Nat.div_le_self X d)]
  have c : |total X t.w (cut U M * (cut U L * Z))| ≤ U * (1*(U*(B*2))) := by
    rw [convolution]
    refine cutoffSum _ _ _ _ _ _ (fun i _ => mob i) ?_ (by positivity)
    intro d _
    change |total (X/d) (fun n => t.w (d*n)) (cut U L * Z)| ≤ _
    rw [convolution]
    refine cutoffSum _ _ _ _ _ _ (lc _ (Nat.div_le_self ..)) ?_ (by positivity)
    intro e _
    have ee (Y : ℕ) : (∑ i ∈ seg Y, Z i * t.w (d*(e*i))) = ∑ i ∈ seg Y, t.w (i*(d*e)) := by
      apply sum_congr rfl
      intro i hi'
      have hn : i ≠ 0 := (show 0 < i from (mem_Icc.mp hi').1).ne'
      simp [Z, hn, mul_assoc, mul_comm, mul_left_comm]
    rw [ee]; apply diffMul
  have idn : total X t.w L = total X t.w (cut U L) + total X t.w (cut U M * ArithmeticFunction.log)
      - total X t.w (cut U M * (cut U L * Z)) + total X t.w (tailF U L * Z * tailF U M) := by
    conv_lhs => rw [vaughan U]
    simp only [total, ArithmeticFunction.add_apply, afSub, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  rw [abs_le] at a b c ⊢
  have k := mul_le_mul_of_nonneg_right (show (U:ℝ) ≤ U^2 by nlinarith) hb
  constructor <;> linarith


lemma Hbound {Y X : ℕ} (h : Y ≤ X) {B : ℝ} (hx : 1 + Real.log X ≤ B) :
    ∑ n ∈ seg Y, (n : ℝ)⁻¹ ≤ B := by
  have hh := harmonic_le_one_add_log Y
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  exact hh.trans ((add_le_add_right (logInc h) 1).trans hx)

lemma limMob (U d : ℕ) : |tailF U M d| ≤ 1 := by
  rw [hi]; split
  · apply mob
  · norm_num

def A (U : ℕ) := tailF U L * Z
lemma Alog (U n : ℕ) : |A U n| ≤ Real.log n := by
  rw [A, coe_mul_zeta_apply, ← vonMangoldt_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [hi]
  split
  · exact (abs_of_nonneg vonMangoldt_nonneg).le
  · rw [abs_zero]; exact vonMangoldt_nonneg
lemma Azero {U n : ℕ} (h : n ≤ U) : A U n = 0 := by
  rw [A, coe_mul_zeta_apply]
  apply sum_eq_zero
  intro i hi'
  rw [hi, if_neg (not_lt.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero
    (mem_divisors.mp hi').2) (mem_divisors.mp hi').1).trans h))]

def row (X U : ℕ) (t : Test) (n : ℕ) :=
  (t.m : ℝ) * ∑ d ∈ seg (min (X/U) (X/n)), tailF U M d * t.w (n*d)

lemma row_sum (X U : ℕ) (t : Test) (hu : 0 < U) :
    (t.m : ℝ) * total X t.w (A U * tailF U M) = ∑ n ∈ seg X, A U n * row X U t n := by
  rw [convolution, mul_sum]
  apply sum_congr rfl
  intro n _
  by_cases h : n ≤ U
  · simp [Azero h]
  rw [row, min_eq_right (Nat.div_le_div_left (Nat.le_of_not_ge h) hu), mul_left_comm]
  
set_option maxHeartbeats 1200000 in
lemma cnt (t : Test) {n Y : ℕ} (hy : t.m ≤ Y) :
    (t.m : ℝ) * (∑ d ∈ seg Y, |t.w (n*d)|) ≤ 6 * Y := by
  by_cases hn : n.Coprime t.m
  · obtain ⟨a, ha⟩ := reduceHit t.pos hn t.a
    obtain ⟨b, hb⟩ := reduceHit t.pos hn t.b
    have v : ∀ d, |t.w (n*d)| ≤ hit t.m a d + hit t.m b d := by
      intro d
      rw [mul_comm,Test.w,ha,hb]
      unfold hit; split_ifs <;> norm_num
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => v i)) (Nat.cast_nonneg _)).trans ?_
    rw [sum_add_distrib]
    have hm : (t.m : ℝ) * ↑((Y+1)/t.m : ℕ) ≤ ↑Y + (1:ℝ) := by
      exact_mod_cast Nat.mul_div_le (Y+1) t.m
    have h1 : (1:ℝ) ≤ Y := by exact_mod_cast t.pos.trans_le hy
    have h2 : (t.m:ℝ) ≤ Y := by exact_mod_cast hy
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hits t.pos a Y)).2 (Nat.cast_nonneg (α := ℝ) t.m),
      mul_le_mul_of_nonneg_left (abs_le.mp (hits t.pos b Y)).2 (Nat.cast_nonneg (α := ℝ) t.m)]
  · simp only [mul_comm n, t.zero hn, abs_zero, sum_const_zero, mul_zero]; positivity

set_option maxHeartbeats 1200000 in
lemma row_bound {X U : ℕ} {t : Test} (ht : t.m ≤ U) (n : ℕ) :
    |row X U t n| ≤ 6 * ((X:ℝ) / n) := by
  let Y := min (X/U) (X/n)
  rw [row, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  by_cases h : Y ≤ U
  · have z : ∀ d ∈ seg Y, tailF U M d * t.w (n*d) = 0 := by
      intro d hd
      rw [hi, if_neg (not_lt.mpr ((mem_Icc.mp hd).2.trans h)), zero_mul]
    rw [sum_eq_zero z, abs_zero, mul_zero]; positivity
  have l : (Y:ℝ) ≤ (X:ℝ)/n := le_trans (Nat.cast_le.mpr (min_le_right ..)) Nat.cast_div_le
  refine le_trans ?_ ((cnt (n := n) t (ht.trans (Nat.le_of_not_ge h))).trans (mul_le_mul_of_nonneg_left l (by norm_num)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (limMob ..)

lemma diag {X U : ℕ} {t : Test} (ht : t.m ≤ U) {B : ℝ} (hx : 1 + Real.log X ≤ B) :
    ∑ n ∈ seg X, (n:ℝ) * (row X U t n * row X U t n) ≤ 36 * X^2 * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Hbound le_rfl hx) (by positivity : 0 ≤ 36*(X:ℝ)^2))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
  rw [← sq, ← sq_abs]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (row_bound ht n) 2) hp.le).trans ?_
  field_simp; exact le_of_eq (by ring)

def cell (X U : ℕ) (t : Test) (n d : ℕ) :=
  if n ≤ X/d then tailF U M d * t.w (n*d) else 0
lemma row_expand (X U : ℕ) (t : Test) {n : ℕ} (hn : 0 < n) :
    row X U t n = (t.m:ℝ) * ∑ d ∈ seg (X/U), cell X U t n d := by
  unfold row cell
  congr 1
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [mem_filter,mem_Icc,le_min_iff]
  by_cases hd : 0 < d
  · rw [Nat.le_div_iff_mul_le hn, Nat.le_div_iff_mul_le hd,mul_comm n d]; tauto
  · simp [show d = 0 by omega]

set_option maxHeartbeats 1200000 in
lemma pair_bound {t u : Test} (h : t.m.Coprime u.m) (X U d e : ℕ) :
    |∑ n ∈ seg X, (n:ℝ) * (cell X U t n d * cell X U u n e)| ≤ 8 * ((X:ℝ)/d) := by
  let Y := min X (min (X/d) (X/e))
  have l : (Y:ℝ) ≤ (X:ℝ)/d :=
    le_trans (Nat.cast_le.mpr ((min_le_right ..).trans (min_le_left ..))) Nat.cast_div_le
  have eq : (∑ n ∈ seg X, (n:ℝ) * (cell X U t n d * cell X U u n e)) =
      (tailF U M d * tailF U M e) * ∑ n ∈ seg Y, (n:ℝ) * (t.w (n*d)*u.w (n*e)) := by
    have ys : seg Y = (seg X).filter (fun n => n ≤ X/d ∧ n ≤ X/e) := by
      ext n; simp [seg,Y,le_min,and_assoc]
    rw [ys, sum_filter, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold cell
    by_cases hd : n ≤ X/d <;> by_cases he : n ≤ X/e <;> (simp [hd,he]; try ring)
  rw [eq,abs_mul,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (limMob ..) (abs_nonneg _) (limMob ..))).trans ?_
  have hh := weighted (fun i => (i:ℝ)) _ 4 (by exact_mod_cast Nat.mono_cast) (by simp)
    (cross t u h d e) Y
  linarith

set_option maxHeartbeats 1200000 in
lemma off {t u : Test} (h : t.m.Coprime u.m) (X U : ℕ) {B : ℝ} (hx : 1 + Real.log X ≤ B) :
    ∑ n ∈ seg X, (n:ℝ) * (row X U t n * row X U u n) ≤
      (t.m:ℝ) * u.m * ((X:ℝ)/U * (8 * X * B)) := by
  let D := seg (X/U)
  have e : (∑ n ∈ seg X, (n:ℝ) * (row X U t n * row X U u n)) =
      (t.m:ℝ) * u.m * ∑ e ∈ D, ∑ d ∈ D, ∑ n ∈ seg X,
        (n:ℝ) * (cell X U t n d * cell X U u n e) := by
    simp_rw [← sum_product' (s := D) (t := D)]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [row_expand _ _ _ (mem_Icc.mp hn).1, row_expand _ _ _ (mem_Icc.mp hn).1, sum_product]
    simp only [← mul_sum, ← sum_mul, D]
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb := Hbound (Nat.div_le_self X U) hx
  refine (sum_le_card_nsmul _ _ (8 * (X:ℝ) * B) ?_).trans ?_
  · intro e' _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 8 * (X:ℝ)))
    rw [mul_sum]
    refine sum_le_sum fun d _ => (le_abs_self _).trans ((pair_bound h X U d e').trans ?_)
    rw [div_eq_mul_inv,mul_assoc]
  · have hp : 0 ≤ B := le_trans (sum_nonneg (fun _ _ => by positivity)) hb
    rw [nsmul_eq_mul, show #D = X/U from size _]
    exact mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)


set_option maxHeartbeats 1200000 in
lemma average {X U Q J : ℕ} (T : ℕ → Test) (B : ℝ)
    (hx : 1 + Real.log X ≤ B) (hp : 0 < (X:ℝ)) (hb : 1000 ≤ B)
    (hj : (J:ℝ) = B^10) (hq : 1 ≤ Q) (hu : J * Q^2 ≤ U)
    (ht : ∀ i ∈ seg J, (T i).m ≤ Q)
    (hc : ∀ i ∈ seg J, ∀ j ∈ seg J, i ≠ j → (T i).m.Coprime (T j).m) :
    ∃ i ∈ seg J, ((T i).m:ℝ) * total X (T i).w (A U * tailF U M) ≤ X / (10:ℝ) := by
  have b0 : 0 < B := by linarith
  have j0 : 0 < J := by exact_mod_cast (show 0 < (J:ℝ) by rw [hj]; positivity)
  have qu : Q ≤ U := le_trans (by nlinarith : Q ≤ J*Q^2) hu
  have u0 : (0:ℝ) < U := by exact_mod_cast (show 0 < U by omega)
  let G (n : ℕ) := ∑ i ∈ seg J, row X U (T i) n
  let E := (Q:ℝ) * Q * ((X:ℝ)/U * (8*X*B))
  have hE : (J:ℝ) * E ≤ 8 * X^2 * B := by
    have h : (J:ℝ)*Q^2 ≤ U := by exact_mod_cast hu
    unfold E
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (X : ℝ))]
  have v : (∑ n ∈ seg X, (n:ℝ) * (G n * G n)) ≤ (J:ℝ) * (44 * X^2 * B) := by
    have eq : (∑ n ∈ seg X, (n:ℝ) * (G n * G n)) =
        ∑ i ∈ seg J, ∑ j ∈ seg J, ∑ n ∈ seg X, (n:ℝ) * (row X U (T i) n * row X U (T j) n) := by
      simp only [G, sum_mul_sum]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    rw [eq]
    conv_rhs => rw [← size J, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi'
    refine (sum_le_sum (g := fun j => (if j = i then 36*(X:ℝ)^2*B else 0) + E) ?_).trans ?_
    · intro j hji
      by_cases hij : j = i
      · subst j; rw [if_pos rfl]
        exact (diag ((ht i hi').trans qu) hx).trans (le_add_of_nonneg_right (by unfold E; positivity))
      · rw [if_neg hij, zero_add]
        refine (off (hc i hi' j hji (Ne.symm hij)) X U hx).trans ?_
        unfold E
        gcongr <;> [exact ht i hi'; exact ht j hji]
    · rw [sum_add_distrib, sum_ite_eq', if_pos hi', sum_const, size, nsmul_eq_mul]
      linarith
  let W := B^4 * (X:ℝ)
  have w0 : 0 < W := by unfold W; positivity
  have ub : 2*W*(∑ n ∈ seg X, A U n * G n) ≤
      (J:ℝ)*(44*X^2*B) + W^2 * B^2 * B := by
    refine le_trans ?_ (add_le_add v (mul_le_mul_of_nonneg_left (Hbound le_rfl hx)
      (by positivity : 0 ≤ W^2*B^2)))
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
    have al : |A U n| ≤ B := (Alog ..).trans ((logInc (mem_Icc.mp hn).2).trans (by linarith))
    have a2 := pow_le_pow_left₀ (abs_nonneg _) al 2
    rw [sq_abs] at a2
    field_simp
    nlinarith only [sq_nonneg ((n:ℝ)*G n-W*A U n), mul_le_mul_of_nonneg_left a2 (sq_nonneg W)]
  by_contra! bad
  have lb : (J:ℝ) * (X / (10:ℝ)) < ∑ n ∈ seg X, A U n * G n := by
    simp only [G,mul_sum]
    rw [sum_comm]
    conv_lhs => rw [← size J, ← nsmul_eq_mul, ← sum_const]
    apply sum_lt_sum_of_nonempty (show (seg J).Nonempty from ⟨J,mem_Icc.mpr ⟨j0,le_rfl⟩⟩)
    intro i hi'
    rw [← row_sum _ _ _ (by omega)]
    exact bad i hi'
  have res := (mul_lt_mul_of_pos_left lb (by positivity : 0 < 2*W)).trans_le ub
  unfold W at res
  rw [hj] at res
  have bb : 225 ≤ B^3 := by nlinarith [show (1000:ℝ)^3 ≤ B^3 by gcongr]
  nlinarith only [res, mul_le_mul_of_nonneg_right bb (show 0 ≤ B^11*(X:ℝ)^2 by positivity)]


def mass (X m a : ℕ) := total X (hit m a) L

lemma mass_filter (X m a : ℕ) :
    mass X m a = ∑ n ∈ seg X with n ≡ a [MOD m], L n := by
  simp [mass,total,hit,sum_filter]
lemma mass_pos (X m a : ℕ) : 0 ≤ mass X m a := by
  rw [mass_filter]; exact sum_nonneg fun _ _ => vonMangoldt_nonneg

def pool (X Q : ℕ) := (seg X).filter fun n => n.Prime ∧ Q < n
lemma poolmem {X Q n : ℕ} : n ∈ pool X Q ↔ n.Prime ∧ Q < n ∧ n ≤ X := by
  simp only [pool, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2.2⟩,h.1,h.2.1⟩⟩

set_option maxHeartbeats 1200000 in
lemma removeSmall {X Q : ℕ} {B : ℝ} (hx : 1 + Real.log X ≤ B)
    (hp : 1 ≤ (X:ℝ)) (hb : 0 ≤ B) (s : Finset ℕ) (hs : s ⊆ seg X) :
    (∑ n ∈ s, L n) ≤ ∑ n ∈ s ∩ pool X Q, L n + Q*B + 2 * Real.sqrt X * B := by
  have h₁ : (∑ n ∈ s \ pool X Q, L n) ≤ (Q:ℝ)*B + 2 * Real.sqrt X * B := by
    rw [← sum_filter_add_sum_filter_not (s \ pool X Q) (fun n => n.Prime)]
    apply _root_.add_le_add
    · have sub : ((s \ pool X Q).filter fun n => n.Prime) ⊆ seg Q := by
        intro n hn
        obtain ⟨ha,hb'⟩ := mem_filter.mp hn
        obtain ⟨hc,hd⟩ := mem_sdiff.mp ha
        exact mem_Icc.mpr ⟨hb'.pos, le_of_not_gt fun h =>
          hd (mem_filter.mpr ⟨hs hc,hb',h⟩)⟩
      refine (sum_le_card_nsmul _ _ B ?_).trans ?_
      · intro n hn
        have hn' := hs (mem_sdiff.mp (mem_filter.mp hn).1).1
        exact vonMangoldt_le_log.trans ((logInc (mem_Icc.mp hn').2).trans (by linarith))
      · rw [nsmul_eq_mul]; gcongr; exact (card_le_card sub).trans (size _).le
    · have he := Chebyshev.psi_sub_theta_le hp
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at he
      refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_left (by linarith : Real.log X ≤ B) (by positivity)))
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
      intro n hn
      obtain ⟨ha,hb'⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_Ioc.mpr (mem_Icc.mp (hs (mem_sdiff.mp ha).1)),hb'⟩
  rw [← sum_inter_add_sum_sdiff s (pool X Q)]
  linarith

set_option maxHeartbeats 1200000 in
lemma abundant {X Q m : ℕ} {B : ℝ} (hx : 1 + Real.log X ≤ B)
    (hp : 1 ≤ (X:ℝ)) (hb : 0 ≤ B) (hm : 0 < m) (hq : m ≤ Q)
    (he : Q*B + 2 * Real.sqrt X * B ≤ (X:ℝ)/100) :
    ∃ a, a.Coprime m ∧ (X:ℝ)/2 ≤ m * mass X m a := by
  have hs : (∑ n ∈ seg X, L n) = Chebyshev.psi X := by
    rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast,← add_sum_Ioc_eq_sum_Icc (f := fun i => L i) (Nat.zero_le X)]
    rw [show Ioc 0 X = seg X by ext; simp [seg]; omega]
    simp [L]
  have ls := Chebyshev.psi_ge X
  have lx : Real.log ((X:ℝ)+1) ≤ B := by
    calc
      _ ≤ Real.log (2 * (X:ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ B := by rw [Real.log_mul (by norm_num) (by positivity)]; linarith [Real.log_two_lt_d9]
  have bb : B ≤ (X:ℝ)/100 := by
    have h1 : (1:ℝ) ≤ Q := by exact_mod_cast hm.trans_le hq
    nlinarith [show 0 ≤ 2*Real.sqrt X*B by positivity]
  have sp : pool X Q ⊆ seg X := filter_subset .. 
  have hh := removeSmall (Q := Q) hx hp hb (seg X) (Subset.refl _)
  rw [hs, inter_eq_right.mpr sp] at hh
  have large : (X:ℝ)/2 < ∑ n ∈ pool X Q, L n := by
    linarith [mul_le_mul_of_nonneg_left (Real.log_two_gt_d9.le) (Nat.cast_nonneg (α := ℝ) X)]
  by_contra! bad
  have part := sum_fiberwise_of_maps_to (s := pool X Q) (t := range m) (g := fun n => n%m)
    (fun i _ => mem_range.mpr (Nat.mod_lt i hm)) (fun n => L n)
  rw [← part] at large
  have ub : (∑ a ∈ range m, ∑ n ∈ pool X Q with n%m = a, L n) ≤ ∑ _a ∈ range m, (X:ℝ)/2/m := by
    refine sum_le_sum fun a ha => ?_
    by_cases h : ((pool X Q).filter fun n => n%m = a).Nonempty
    · obtain ⟨p, hpp⟩ := h
      obtain ⟨ph,pa⟩ := mem_filter.mp hpp
      obtain ⟨pr,gt,_⟩ := poolmem.mp ph
      have pm : p.Coprime m := pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm (hq.trans_lt gt))
      have ac : a.Coprime m := by rw [← pa]; exact (ZMod.coprime_mod_iff_coprime ..).mpr pm
      refine le_trans ?_ ((le_div_iff₀ (by positivity : (0:ℝ) < m)).mpr (by rw [mul_comm]; exact (bad a ac).le) : mass X m a ≤ _)
      rw [mass_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
      intro n hn
      obtain ⟨hn1,hn2⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨sp hn1, by unfold Nat.ModEq; rw [hn2, Nat.mod_eq_of_lt (mem_range.mp ha)]⟩
    · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]; positivity
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at ub
  exact large.not_ge ub


structure Scale (X Q U J : ℕ) (B : ℝ) : Prop where
  hp : 1 ≤ (X:ℝ)
  hq : 3 < Q
  hb : 1000 ≤ B
  hx : 1 + Real.log X ≤ B
  hj : (J:ℝ) = B^10
  hu : J * Q^2 ≤ U
  he : (Q:ℝ) * (Q*B + 2 * Real.sqrt X * B) ≤ (X:ℝ)/100
  hr : (Q:ℝ) * (7 * U^2 * B) ≤ (X:ℝ)/100

def prog (X Q m : ℕ) := (pool X Q).filter fun p => m ∣ p+3
def rich (X Q m : ℕ) (B : ℝ) := (X:ℝ)/4 ≤ m * ((#(prog X Q m):ℝ)*B)

set_option maxHeartbeats 1200000 in
lemma shortage {X Q U J m : ℕ} {B : ℝ} (s : Scale X Q U J B) (hm : 0 < m)
    (hc : (3:ℕ).Coprime m) (mq : m ≤ Q) (bad : ¬rich X Q m B) :
    ∃ t : Test, t.m = m ∧ (X:ℝ)/10 < t.m * total X t.w (A U * tailF U M) := by
  have b0 : 0 ≤ B := by linarith [s.hb]
  have ep : 0 ≤ (Q:ℝ)*B + 2*Real.sqrt X*B := by positivity
  have mle : (m:ℝ) ≤ Q := by exact_mod_cast mq
  have q1 : (1:ℝ) ≤ Q := by exact_mod_cast hm.trans_le mq
  obtain ⟨a,ha,hh⟩ := abundant s.hx s.hp b0 hm mq ((le_mul_of_one_le_left ep q1).trans s.he)
  have : NeZero m := ⟨hm.ne'⟩
  let b := (-(↑(3:ℕ) : ZMod m)).val
  have be : (b : ZMod m) = -(↑(3:ℕ) : ZMod m) := ZMod.natCast_zmod_val _
  have cb : b.Coprime m := by
    rw [← ZMod.isUnit_iff_coprime, be]
    exact ((ZMod.isUnit_iff_coprime ..).mpr hc).neg
  let t : Test := ⟨m,a,b,hm,ha,cb⟩
  refine ⟨t,rfl,?_⟩
  let R := (seg X).filter fun n => n ≡ b [MOD m]
  have eq : R ∩ pool X Q = prog X Q m := by
    ext n
    have ifp : n ≡ b [MOD m] ↔ m ∣ n+3 := by
      rw [← ZMod.natCast_eq_natCast_iff, be, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, eq_neg_iff_add_eq_zero]
    simp only [R, prog,mem_inter, mem_filter, ifp,pool]
    tauto
  have hh' := removeSmall (Q := Q) s.hx s.hp b0 R (filter_subset ..)
  rw [eq, ← mass_filter] at hh'
  have small : (∑ n ∈ prog X Q m, L n) ≤ (#(prog X Q m):ℝ) * B := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro n hn
    exact vonMangoldt_le_log.trans ((logInc (poolmem.mp (mem_filter.mp hn).1).2.2).trans (by linarith [s.hx]))
  have j0 : 0 < J := by
    have := s.hb
    exact_mod_cast (show (0:ℝ) < J by rw [s.hj]; positivity)
  have u1 : (1:ℝ) ≤ U := by
    exact_mod_cast (show 1 ≤ U from le_trans (by have := s.hq; exact Nat.mul_pos j0 (by positivity)) s.hu)
  have err := (abs_le.mp (mainError t X U u1 B b0 (by linarith [s.hx]))).2
  have idn : total X t.w L = mass X m a - mass X m b := by
    simp only [t, Test.w, mass,total,mul_sub,sum_sub_distrib]
  rw [idn] at err
  unfold rich at bad
  have hh₁ := mul_le_mul_of_nonneg_left (show mass X m b ≤ (#(prog X Q m):ℝ) * B +
      ((Q:ℝ)*B+2*Real.sqrt X*B) by linarith) (Nat.cast_nonneg (α := ℝ) m)
  change (X:ℝ)/10 < m * total X t.w (A U * tailF U M)
  change mass X m a - mass X m b - total X t.w (A U * tailF U M) ≤ _ at err
  linarith only [hh, hh₁, bad, s.hp,(mul_le_mul_of_nonneg_right mle ep).trans s.he,
    (mul_le_mul_of_nonneg_right mle (by positivity : 0 ≤ 7*(U:ℝ)^2*B)).trans s.hr,
    mul_le_mul_of_nonneg_left err (Nat.cast_nonneg (α := ℝ) m)]

set_option maxHeartbeats 1200000 in
lemma goodMod {X Q U J : ℕ} {B : ℝ} (s : Scale X Q U J B) (D : ℕ → ℕ)
    (hd : ∀ i ∈ seg J, 0 < D i ∧ D i ≤ Q ∧ (3:ℕ).Coprime (D i))
    (hc : ∀ i ∈ seg J, ∀ j ∈ seg J, i ≠ j → (D i).Coprime (D j)) :
    ∃ i ∈ seg J, ∀ m : ℕ, m ∣ D i → rich X Q m B := by
  by_contra! bad
  have h (i : ℕ) : ∃ t : Test, i ∈ seg J → t.m ∣ D i ∧
      (X:ℝ)/10 < t.m * total X t.w (A U * tailF U M) := by
    by_cases hi' : i ∈ seg J
    · obtain ⟨m,hm,hn⟩ := bad i hi'
      obtain ⟨x,y,z⟩ := hd i hi'
      obtain ⟨t,e,g⟩ := shortage s (Nat.pos_of_dvd_of_pos hm x) (z.of_dvd_right hm)
        ((Nat.le_of_dvd x hm).trans y) hn
      exact ⟨t, fun _ => ⟨e.symm ▸ hm,g⟩⟩
    · exact ⟨⟨1,1,1,by decide,by decide,by decide⟩,fun hi => (hi' hi).elim⟩
  choose T hT using h
  have ht (i) (hi : i ∈ seg J) := (Nat.le_of_dvd (hd i hi).1 (hT i hi).1).trans (hd i hi).2.1
  have hcop (i) (hi : i ∈ seg J) (j) (hj : j ∈ seg J) (ij : i ≠ j) :=
    ((hc i hi j hj ij).of_dvd_left (hT i hi).1).of_dvd_right (hT j hj).1
  obtain ⟨i,hi',hi₁⟩ := average T B s.hx (by linarith [s.hp]) s.hb s.hj
    (by have := s.hq; omega) s.hu ht hcop
  exact (hT i hi').2.not_ge hi₁


def modulus (S : Finset ℕ) := ∏ p ∈ S, p
def reject (X Q : ℕ) (S D : Finset ℕ) :=
  (S \ D).biUnion fun r => prog X Q (modulus D * r)
def clean (X Q : ℕ) (S D : Finset ℕ) := prog X Q (modulus D) \ reject X Q S D

set_option maxHeartbeats 1200000 in
lemma card_prog (X Q m : ℕ) : #(prog X Q m) * m ≤ X+3 := by
  have dvd (n) (h : n ∈ prog X Q m) := (mem_filter.mp h).2
  have u : #(prog X Q m) ≤ #(seg ((X+3)/m)) := by
    refine card_le_card_of_injOn (fun n => (n+3)/m) ?_ ?_
    · intro n hn
      have d := dvd n hn
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) d) (Nat.pos_of_dvd_of_pos d (by omega)),
        Nat.div_le_div_right (Nat.add_le_add_right (poolmem.mp (mem_filter.mp hn).1).2.2 _)⟩
    · intro n hn k hk eq
      have e := congrArg (· * m) (show (n+3)/m = (k+3)/m from eq)
      rw [Nat.div_mul_cancel (dvd n hn), Nat.div_mul_cancel (dvd k hk)] at e
      omega
  rw [size] at u
  exact (Nat.mul_le_mul_right _ u).trans (Nat.div_mul_le_self ..)

set_option maxHeartbeats 1200000 in
lemma lower_clean {X Q : ℕ} {B : ℝ} {S D : Finset ℕ}
    (hx : 3 ≤ X) (hb : 0 < B) (hS : 0 < #S)
    (big : ∀ r ∈ S, (#S:ℝ) * (16*B) ≤ r)
    (good : rich X Q (modulus D) B) :
    (X:ℝ)/8 ≤ modulus D * ((#(clean X Q S D):ℝ)*B) := by
  let m := modulus D
  have refuse : ((#(reject X Q S D):ℝ) * m * B) ≤ (X:ℝ)/8 := by
    have pos : (0:ℝ) < #S := by exact_mod_cast hS
    have cr : (#(reject X Q S D):ℝ) ≤ ∑ r ∈ S \ D, (#(prog X Q (m*r)):ℝ) := by
      exact_mod_cast (show #(reject X Q S D) ≤ ∑ r ∈ S \ D, #(prog X Q (m*r)) from card_biUnion_le)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cr (by positivity : 0 ≤ (m:ℝ))) hb.le).trans ?_
    rw [sum_mul,sum_mul]
    refine (sum_le_card_nsmul _ _ ((X:ℝ)/8/#S) ?_).trans ?_
    · intro r hr
      have u : (#(prog X Q (m*r)):ℝ) * (m*r : ℝ) ≤ (X:ℝ)+3 := by exact_mod_cast card_prog X Q (m*r)
      rw [le_div_iff₀ pos]
      have h := mul_le_mul_of_nonneg_left (big r (mem_sdiff.mp hr).1)
        (show 0 ≤ (#(prog X Q (m*r)):ℝ) * m by positivity)
      linarith only [h,u,show (3:ℝ) ≤ X by exact_mod_cast hx]
    · rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (sdiff_subset (s:=S) (t:=D)))) (by positivity : 0 ≤ (X:ℝ)/8/#S)).trans ?_
      rw [mul_div_cancel₀ _ pos.ne']
  have c : (#(prog X Q m):ℝ) ≤ (#(clean X Q S D):ℝ) + #(reject X Q S D) := by
    exact_mod_cast (show #(prog X Q m) ≤ #(clean X Q S D) + #(reject X Q S D) by
      unfold clean
      exact (card_sdiff_add_card_inter (prog X Q m) (reject X Q S D)).symm.le.trans
        (Nat.add_le_add_left (card_le_card inter_subset_right) _))
  unfold rich at good
  dsimp [m] at *
  linarith only [refuse,good,mul_le_mul_of_nonneg_right c (show 0 ≤ (modulus D:ℝ)*B by positivity)]

set_option maxHeartbeats 1200000 in
lemma pattern {X Q p : ℕ} {S D : Finset ℕ} (pr : ∀ r ∈ S, Nat.Prime r)
    (hd : D ⊆ S) (h : p ∈ clean X Q S D) : S.filter (fun r => r ∣ p+3) = D := by
  obtain ⟨hpm,hr⟩ := mem_sdiff.mp h
  have dm := (mem_filter.mp hpm).2
  ext r
  rw [mem_filter]
  refine ⟨fun ⟨hS,hp⟩ => ?_,fun he => ⟨hd he,dvd_trans (dvd_prod_of_mem (fun i => i) he) dm⟩⟩
  by_contra nr
  have cp : (modulus D).Coprime r := by
    refine Nat.coprime_prod_left_iff.mpr (fun i hi => (Nat.coprime_primes (pr i (hd hi)) (pr r hS)).mpr ?_)
    exact fun e => nr (e ▸ hi)
  exact hr (mem_biUnion.mpr ⟨r,mem_sdiff.mpr ⟨hS,nr⟩,
    mem_filter.mpr ⟨(mem_filter.mp hpm).1,cp.mul_dvd_of_dvd_of_dvd dm hp⟩⟩)

def pairs (X Q : ℕ) (S : Finset ℕ) :=
  S.powerset.biUnion (fun D => clean X Q S D ×ˢ clean X Q S (S \ D))
def key (z : ℕ × ℕ) := (z.1+3)*(z.2+3)

set_option maxHeartbeats 1200000 in
lemma lower_pairs {X Q : ℕ} {B : ℝ} {S : Finset ℕ}
    (hx : 3 ≤ X) (hb : 0 < B) (hS : 0 < #S) (pr : ∀ r ∈ S, Nat.Prime r)
    (big : ∀ r ∈ S, (#S:ℝ) * (16*B) ≤ r)
    (good : ∀ m : ℕ, m ∣ modulus S → rich X Q m B) :
    2^(#S) * ((X:ℝ)/8)^2 ≤ (#(pairs X Q S):ℝ) * ((modulus S:ℝ)*B^2) := by
  have low (D) (hd : D ⊆ S) := lower_clean (D:=D) hx hb hS big (good _ (prod_dvd_prod_of_subset D S (fun p => p) hd))
  have pd : (↑S.powerset : Set (Finset ℕ)).PairwiseDisjoint
      (fun D => clean X Q S D ×ˢ clean X Q S (S \ D)) := by
    intro D hd E he de
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact de ((pattern pr (mem_powerset.mp hd) (mem_product.mp hz).1).symm.trans
      (pattern pr (mem_powerset.mp he) (mem_product.mp hz').1))
  unfold pairs
  rw [card_biUnion pd, Nat.cast_sum, sum_mul]
  have e : 2^(#S) * ((X:ℝ)/8)^2 = ∑ _D ∈ S.powerset, ((X:ℝ)/8)^2 := by
    rw [sum_const, card_powerset,nsmul_eq_mul]; push_cast; rfl
  rw [e]
  apply sum_le_sum
  intro D hd
  have de := mem_powerset.mp hd
  have eq : modulus S = modulus (S \ D) * modulus D := (prod_sdiff de).symm
  rw [card_product, eq,Nat.cast_mul,Nat.cast_mul,sq]
  refine (mul_le_mul (low D de) (low (S \ D) sdiff_subset) (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

set_option maxHeartbeats 1200000 in
lemma pair_info {X Q : ℕ} {S : Finset ℕ} {z : ℕ × ℕ}
    (hS : 0 < #S) (pr : ∀ r ∈ S, Nat.Prime r) (h : z ∈ pairs X Q S) :
    z.1 ∈ pool X Q ∧ z.2 ∈ pool X Q ∧ z.1 ≠ z.2 ∧ modulus S ∣ key z := by
  obtain ⟨D,hd,hz⟩ := mem_biUnion.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp hz
  have pd := mem_filter.mp (mem_sdiff.mp hp).1
  have qd := mem_filter.mp (mem_sdiff.mp hq).1
  have de := mem_powerset.mp hd
  refine ⟨pd.1,qd.1,?_,?_⟩
  · intro eq
    have a := pattern pr de hp
    rw [eq,pattern pr sdiff_subset hq] at a
    obtain ⟨r,hr⟩ := card_pos.mp hS
    have : r ∈ S \ D ↔ r ∈ D := by rw [a]
    simp [hr] at this
  · have eq : modulus S = modulus (S \ D) * modulus D := (prod_sdiff de).symm
    rw [eq, mul_comm]
    exact mul_dvd_mul pd.2 qd.2


def fiber (n : ℕ) := {m : ℕ | 0 < m ∧ ∑ d ∈ m.properDivisors, d = n}

set_option maxHeartbeats 1200000 in
lemma finite_fiber {n : ℕ} (hn : 1 < n) : (fiber n).Finite := by
  refine (Set.finite_Iic (n*n)).subset ?_
  rintro m ⟨hm,he⟩
  change m ≤ n*n
  by_cases h : m = 1
  · subst m; exact Nat.mul_pos (by omega) (by omega)
  have np : ¬m.Prime := fun hp => by
    have e := Nat.sum_properDivisors_eq_one_iff_prime.mpr hp
    omega
  obtain ⟨a,b,ha,hb,rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ m)).mp np
  have bd (k : ℕ) (hk : k ∣ a*b) (h' : k < a*b) : k ≤ n := by
    rw [← he]
    exact single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le i) (mem_properDivisors.mpr ⟨hk,h'⟩)
  exact Nat.mul_le_mul (bd _ (dvd_mul_right ..) ha) (bd _ (dvd_mul_left ..) hb)

set_option maxHeartbeats 1200000 in
lemma formula {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ep : 2 < p) (eq : 2 < q) (ne : p ≠ q) :
    2 * (p*q) ∈ fiber (key (p,q)-6) := by
  have cp : (2:ℕ).Coprime (p*q) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes prime_two hp).mpr ep.ne,(Nat.coprime_primes prime_two hq).mpr eq.ne⟩
  have f (r : ℕ) (hr : r.Prime) : ∑ d ∈ r.divisors, d = 1+r := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,Nat.sum_properDivisors_eq_one_iff_prime.mpr hr]
  have e := cp.sum_divisors_mul
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,
      ((Nat.coprime_primes hp hq).mpr ne).sum_divisors_mul,f 2 prime_two,f p hp,f q hq] at e
  refine ⟨by positivity,?_⟩
  change _ = (p+3)*(q+3)-6
  have ee : (∑ d ∈ (2*(p*q)).properDivisors, d) + 6 = (p+3)*(q+3) := by nlinarith only [e]
  omega

set_option maxHeartbeats 1200000 in
lemma fiber_count {X Q y : ℕ} {S : Finset ℕ} (hS : 0 < #S) (pr : ∀ r ∈ S, Nat.Prime r)
    (hq : 3 < Q) (hy : 1 < y-6) :
    #((pairs X Q S).filter fun z => key z = y) ≤ preimageCount (y-6) * 2 := by
  let F := (finite_fiber hy).toFinset
  have cf : #F = preimageCount (y-6) := by
    change #F = (fiber (y-6)).ncard
    rw [← Set.ncard_coe_finset, show (F:Set ℕ) = fiber (y-6) by simp [F]]
  rw [← cf, show 2 = #(univ : Finset Bool) by decide, ← card_product]
  refine card_le_card_of_injOn (fun z => (2*(z.1*z.2),decide (z.1 ≤ z.2))) ?_ ?_
  · rintro ⟨p,q⟩ hz
    obtain ⟨h,e⟩ := mem_filter.mp hz
    obtain ⟨hp,hq',ne,_⟩ := pair_info hS pr h
    obtain ⟨a,b,_⟩ := poolmem.mp hp
    obtain ⟨c,d,_⟩ := poolmem.mp hq'
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    simp only [F, Set.Finite.mem_toFinset]
    rw [← e]
    exact formula a c (lt_trans (by omega) b) (lt_trans (by omega) d) ne
  · rintro ⟨p,q⟩ ha ⟨r,s⟩ hb e
    obtain ⟨hp,_,ne,_⟩ := pair_info hS pr (mem_filter.mp ha).1
    obtain ⟨hr,hs,_,_⟩ := pair_info hS pr (mem_filter.mp hb).1
    have pp : p.Prime := (poolmem.mp hp).1
    have rp : r.Prime := (poolmem.mp hr).1
    have sp : s.Prime := (poolmem.mp hs).1
    change p ≠ q at ne
    simp only [Prod.mk.injEq, Nat.mul_right_inj (by decide : (2:ℕ) ≠ 0), decide_eq_decide] at e
    have h : p ∣ r*s := e.1 ▸ (dvd_mul_right p q)
    rcases pp.dvd_mul.mp h with pr'|ps
    · have eq := (Nat.prime_dvd_prime_iff_eq pp rp).mp pr'
      subst r
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left pp.pos e.1)
    · have eq := (Nat.prime_dvd_prime_iff_eq pp sp).mp ps
      subst s
      rw [mul_comm r] at e
      have := Nat.eq_of_mul_eq_mul_left pp.pos e.1
      omega

set_option maxHeartbeats 1200000 in
lemma many {X Q : ℕ} {B : ℝ} {S : Finset ℕ} (hx : 3 ≤ X) (hq : 3 < Q)
    (hb : 0 < B) (hS : 0 < #S) (pr : ∀ r ∈ S, Nat.Prime r)
    (big : ∀ r ∈ S, (#S:ℝ) * (16*B) ≤ r)
    (good : ∀ m : ℕ, m ∣ modulus S → rich X Q m B) :
    ∃ n : ℕ, Q ≤ n ∧ Even n ∧ n ≤ 4*X^2 ∧
      (2:ℝ)^(#S) ≤ 512 * preimageCount n * B^2 := by
  let P := pairs X Q S
  let K := P.image key
  have lo' := lower_pairs hx hb hS pr big good
  have nz : P.Nonempty := by
    by_contra h
    change _ ≤ (#P:ℝ) * _ at lo'
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul] at lo'
    exact (by positivity : (0:ℝ) < 2^(#S) * ((X:ℝ)/8)^2).not_ge lo'
  have bounds (y : ℕ) (hy : y ∈ K) : modulus S ∣ y ∧ Q+6 ≤ y ∧ y ≤ 4*X^2 ∧ Even (y-6) := by
    obtain ⟨⟨p,q⟩,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨hp,hq',_,dv⟩ := pair_info hS pr hz
    obtain ⟨a,b,c⟩ := poolmem.mp hp
    obtain ⟨d,e,f⟩ := poolmem.mp hq'
    change Q < p at b
    change Q < q at e
    change p ≤ X at c
    change q ≤ X at f
    have evenp : Even (p+3) := (a.odd_of_ne_two (by omega)).add_odd (by decide)
    refine ⟨dv,?_,?_, (evenp.mul_right (q+3)).tsub (show Even (6 : ℕ) by decide)⟩
    · change Q + 6 ≤ (p+3)*(q+3); nlinarith
    · change (p+3)*(q+3) ≤ _
      nlinarith [Nat.mul_le_mul (by omega : p+3 ≤ 2*X) (by omega : q+3 ≤ 2*X)]
  have kc : #K * modulus S ≤ 4*X^2 := by
    have hc : #K ≤ #(seg (4*X^2/modulus S)) := by
      refine card_le_card_of_injOn (fun y => y/modulus S) ?_ ?_
      · intro y hy
        obtain ⟨dv,l,u,_⟩ := bounds y hy
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) dv) (Nat.pos_of_dvd_of_pos dv (by omega)),
          Nat.div_le_div_right u⟩
      · intro x hx' y hy' eq
        have e := congrArg (· * modulus S) (show x/modulus S = y/modulus S from eq)
        rwa [Nat.div_mul_cancel (bounds x hx').1,Nat.div_mul_cancel (bounds y hy').1] at e
    rw [size] at hc
    exact (Nat.mul_le_mul_right _ hc).trans (Nat.div_mul_le_self ..)
  obtain ⟨y,hy,hm⟩ := exists_max_image K (fun k => #(P.filter fun z => key z = k)) (nz.image key)
  obtain ⟨_,l,u,ev⟩ := bounds y hy
  refine ⟨y-6,by omega,ev,by omega,?_⟩
  have ub : #P ≤ #K * (preimageCount (y-6)*2) := by
    have h : Set.MapsTo key (↑P) (↑K) := fun z hz => mem_image_of_mem _ hz
    rw [card_eq_sum_card_fiberwise h, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun j hj => (hm j hj).trans (fiber_count hS pr hq (by omega))
  have out : (#P : ℝ) * modulus S ≤ 4 * (X:ℝ)^2 * (preimageCount (y-6)*2) := by
    exact_mod_cast (calc
      #P * modulus S ≤ (#K * (preimageCount (y-6)*2)) * modulus S := Nat.mul_le_mul_right _ ub
      _ = #K * modulus S * (preimageCount (y-6)*2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ kc)
  change _ ≤ (#P:ℝ) * _ at lo'
  apply le_of_mul_le_mul_right _ (show 0 < (X:ℝ)^2 by positivity)
  linarith only [lo',mul_le_mul_of_nonneg_right out (sq_nonneg B)]


set_option maxHeartbeats 1200000 in
lemma blocks {t W J : ℕ} (hw : 1000 * t ≤ W) (ht : 1 ≤ t)
    (hlog : Real.log W ≤ 40 * (t:ℝ)) (hj : J*t ≤ W) :
    ∃ S : ℕ → Finset ℕ, (∀ i ∈ seg J, #(S i) = t ∧
      ∀ r ∈ S i, r.Prime ∧ W < r ∧ r ≤ W^2) ∧
      ∀ i ∈ seg J, ∀ j ∈ seg J, i ≠ j → Disjoint (S i) (S j) := by
  let G := primesLE (W^2) \ seg W
  have w1 : (1:ℝ) < W := by exact_mod_cast (show 1 < W by omega)
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have w2 : (1000:ℝ) * t ≤ W := by exact_mod_cast hw
  have large : 2 * W ≤ #(primesLE (W^2)) := by
    rw [primesLE_card_eq_primeCounting]
    suffices (2:ℝ) * W ≤ (primeCounting (W^2):ℝ) by exact_mod_cast this
    refine le_trans ?_ (Chebyshev.pi_ge _)
    push_cast
    rw [le_div_iff₀ (Real.log_pos (by nlinarith : 1 < (W:ℝ)^2))]
    have l : Real.log ((W:ℝ)^2+1) ≤ 1 + 80*(t:ℝ) := by
      refine (Real.log_le_log (by positivity) (by nlinarith : (W:ℝ)^2+1 ≤ 2*W^2)).trans ?_
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; linarith [Real.log_two_lt_d9]
    rw [Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (sq_nonneg (W:ℝ)),
      mul_le_mul_of_nonneg_left w2 (Nat.cast_nonneg (α:=ℝ) W)]
  have cg : J*t ≤ #G := by
    have h : #(primesLE (W^2)) ≤ #G + #(seg W) := card_le_card_sdiff_add_card
    rw [size] at h
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥(seg J) × Fin t) ≤ Fintype.card ↥G by simpa using cg)
  let S (i : ℕ) := if h : i ∈ seg J then univ.image (fun j : Fin t => (f (⟨i,h⟩,j)).val) else ∅
  refine ⟨S,?_,?_⟩
  · intro i hi'
    simp only [S, dif_pos hi']
    constructor
    · rw [card_image_of_injective _ (by
        intro a b h
        exact (Prod.mk.inj (f.injective (Subtype.ext h))).2), Finset.card_univ,Fintype.card_fin]
    · intro r hr
      obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      obtain ⟨hg,nb⟩ := mem_sdiff.mp (f (⟨i,hi'⟩,j)).property
      obtain ⟨le,pr⟩ := mem_primesLE.mp hg
      exact ⟨pr,lt_of_not_ge fun h => nb (mem_Icc.mpr ⟨pr.pos,h⟩),le⟩
  · intro i hi' j hj' ne
    simp only [S,dif_pos hi',dif_pos hj']
    apply Finset.disjoint_left.mpr
    intro p a b
    obtain ⟨k,_,rfl⟩ := mem_image.mp a
    obtain ⟨l,_,e⟩ := mem_image.mp b
    exact ne (congrArg Subtype.val (Prod.mk.inj (f.injective (Subtype.ext e.symm))).1)

set_option maxHeartbeats 1200000 in
lemma scale_build {Q J : ℕ} {B : ℝ} (hQ : J ≤ Q) (hB : B ≤ Q) (hb : 1000 ≤ B)
    (hj : (J:ℝ) = B^10) (hx : 1 + Real.log (↑(Q^20 : ℕ) : ℝ) ≤ B) :
    Scale (Q^20) Q (Q^4) J B := by
  have hq : (1000:ℝ) ≤ Q := hb.trans hB
  have q : 1000 ≤ Q := by exact_mod_cast hq
  have q1 : (1:ℝ) ≤ Q := by linarith
  have q0 : 0 < Q := by omega
  have b0 : 0 < B := by linarith
  refine ⟨by exact_mod_cast (show 1 ≤ Q^20 from Nat.pow_pos q0),by omega,hb,hx,hj,?_,?_,?_⟩
  · calc
      _ ≤ Q * Q^2 := by gcongr
      _ = Q^3 := by ring
      _ ≤ Q^4 := Nat.pow_le_pow_right q0 (by decide)
  · push_cast
    rw [show (Q:ℝ)^20 = ((Q:ℝ)^10)^2 by ring,Real.sqrt_sq (by positivity)]
    have v : (Q:ℝ) ≤ (Q:ℝ)^10 := le_self_pow₀ q1 (by decide)
    calc
      _ ≤ (Q:ℝ) * (Q^10 * (Q:ℝ) + 2 * Q^10 * (Q:ℝ)) := by gcongr
      _ = 3*(Q:ℝ)^12 := by ring
      _ ≤ ((Q:ℝ)^10)^2/100 := by
        have h : (1000:ℝ) ≤ (Q:ℝ)^8 := hq.trans (le_self_pow₀ q1 (by decide))
        linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (Q:ℝ)^12 by positivity),
          show 0 ≤ (Q:ℝ)^12 by positivity]
  · push_cast
    calc
      _ ≤ (Q:ℝ) * (7 * (Q^4)^2 * (Q:ℝ)) := by gcongr
      _ = 7 * (Q:ℝ)^10 := by ring
      _ ≤ (Q:ℝ)^20/100 := by
        have h : (1000:ℝ) ≤ (Q:ℝ)^10 := hq.trans (le_self_pow₀ q1 (by decide))
        linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (Q:ℝ)^10 by positivity),
          show 0 ≤ (Q:ℝ)^10 by positivity]

/- 每组取 t 个满足 t^40 < p ≤ t^80 的素数。搜索范围上界的对数为 O(t log t)，
而将这些素数分配给两个因子的方式共有 2^t 种。 -/
set_option maxHeartbeats 1200000 in
lemma large_fiber {t : ℕ} (ht : 2000 ≤ t) :
    ∃ n : ℕ, t ≤ n ∧ Even n ∧ Real.log n ≤ (t:ℝ)^4 ∧
      (2:ℝ)^t ≤ 512 * preimageCount n * ((t:ℝ)^3)^2 := by
  let W := t^40
  let J := t^30
  let Q := (W^2)^t
  let X := Q^20
  let B := (t:ℝ)^3
  have t1 : 1 ≤ t := by omega
  have tr : (2000:ℝ) ≤ t := by exact_mod_cast ht
  have tr1 : (1:ℝ) ≤ t := by linarith
  have tr2 : (1:ℝ) ≤ (t:ℝ)^2 := one_le_pow₀ tr1
  have tW : t ≤ W := le_self_pow₀ t1 (by decide : 40 ≠ 0)
  have W1 : 1 ≤ W := t1.trans tW
  have WQ : W ≤ Q := calc
    W ≤ W^2 := le_self_pow₀ W1 (by decide)
    _ ≤ (W^2)^t := le_self_pow₀ (one_le_pow₀ W1) (by omega)
  have tQ := tW.trans WQ
  have QX : Q ≤ X := le_self_pow₀ (t1.trans tQ) (by decide : 20 ≠ 0)
  have hw : 1000 * t ≤ W := calc
    1000*t ≤ t*t := Nat.mul_le_mul_right t (by omega)
    _ = t^2 := (sq t).symm
    _ ≤ t^40 := Nat.pow_le_pow_right t1 (by decide)
  have jt : J*t ≤ W := by
    unfold J W
    rw [← pow_succ]
    exact Nat.pow_le_pow_right t1 (by decide)
  have lw : Real.log W ≤ 40 * (t:ℝ) := by
    unfold W
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < t by linarith)]
  have lx : 1 + Real.log X ≤ B := by
    unfold X Q B
    push_cast
    rw [Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left lw (Nat.cast_nonneg (α:=ℝ) t),
      mul_le_mul_of_nonneg_right tr (sq_nonneg (t:ℝ)), tr2]
  have jq : J ≤ Q := (Nat.pow_le_pow_right t1 (by decide : 30 ≤ 40)).trans WQ
  have bq : B ≤ Q := by
    have : t^3 ≤ Q := (Nat.pow_le_pow_right t1 (by decide : 3 ≤ 40)).trans WQ
    unfold B
    exact_mod_cast this
  have hb : 1000 ≤ B := by
    have : (t:ℝ) ≤ B := le_self_pow₀ tr1 (by decide : 3 ≠ 0)
    linarith
  have je : (J:ℝ) = B^10 := by
    unfold B J
    rw [Nat.cast_pow, ← pow_mul]
  have sc : Scale X Q (Q^4) J B := scale_build jq bq hb je lx
  obtain ⟨S, hs, dis⟩ := blocks hw t1 lw jt
  have hd (i : ℕ) (hi : i ∈ seg J) :
      0 < modulus (S i) ∧ modulus (S i) ≤ Q ∧ (3:ℕ).Coprime (modulus (S i)) := by
    obtain ⟨c,h⟩ := hs i hi
    unfold modulus
    refine ⟨Finset.prod_pos (fun p hp => (h p hp).1.pos), ?_, ?_⟩
    · calc
        _ ≤ ∏ _p ∈ S i, W^2 := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
            (fun p hp => (h p hp).2.2)
        _ = Q := by rw [prod_const, c]
    · refine Nat.coprime_prod_right_iff.mpr fun p hp =>
        (Nat.coprime_primes (by decide) (h p hp).1).mpr ?_
      have := (h p hp).2.1
      omega
  have hc (i : ℕ) (hi : i ∈ seg J) (j : ℕ) (hj : j ∈ seg J) (ne : i ≠ j) :
      (modulus (S i)).Coprime (modulus (S j)) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp =>
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes ((hs i hi).2 p hp).1 ((hs j hj).2 q hq).1).mpr ?_
    intro e
    subst q
    exact Finset.disjoint_left.mp (dis i hi j hj ne) hp hq
  obtain ⟨i, hi, good⟩ := goodMod sc (fun j => modulus (S j)) hd hc
  obtain ⟨c,h⟩ := hs i hi
  have big (r : ℕ) (hr : r ∈ S i) : (#(S i):ℝ) * (16*B) ≤ r := by
    rw [c]
    unfold B
    exact_mod_cast (calc
      t * (16*t^3) = 16*t^4 := by ring
      _ ≤ t*t^4 := Nat.mul_le_mul_right _ (by omega)
      _ = t^5 := by ring
      _ ≤ t^40 := Nat.pow_le_pow_right t1 (by decide)
      _ ≤ r := (h r hr).2.1.le)
  obtain ⟨n, hn, ev, up, lb⟩ := many (X:=X) (Q:=Q) (by omega) sc.hq
    (by linarith : 0 < B) (by omega : 0 < #(S i)) (fun r hr => (h r hr).1) big good
  rw [c] at lb
  refine ⟨n,tQ.trans hn,ev,?_,lb⟩
  have un : (n:ℝ) ≤ 2^2 * (X:ℝ)^2 := by
    rw [show (2:ℝ)^2 = 4 by norm_num]
    exact_mod_cast up
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine (Real.log_le_log np un).trans ?_
  have xp : 0 < (X:ℝ) := lt_of_lt_of_le zero_lt_one sc.hp
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  unfold B at lx hb
  linarith only [Real.log_two_lt_d9, lx, hb,
    mul_le_mul_of_nonneg_right tr (show 0 ≤ (t:ℝ)^3 by positivity)]

end Fibers
end

open Filter


private theorem disproof_core :
    ¬ ∃ k : ℝ, 0 < k ∧ ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (Fibers.preimageCount n : ℝ) ≤ C * (Real.log n) ^ k := by
  rintro ⟨k, hk, C, N, h⟩
  obtain ⟨K,hK⟩ := exists_nat_ge k
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt (4*K+6)
    (show (1:ℝ) < 2 by norm_num)).const_mul (512 * |C|)
  have small := (tendsto_order.mp lim).2 1 (by simp)
  obtain ⟨t, ht, htN, bd⟩ := ((eventually_ge_atTop (2000:ℕ)).and
    ((eventually_ge_atTop N).and small)).exists
  change 512 * |C| * ((t:ℝ)^(4*K+6) / 2^t) < 1 at bd
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at bd
  obtain ⟨n,hn,ev,lg,lb⟩ := Fibers.large_fiber ht
  have tl : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have lp : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have ub : (Fibers.preimageCount n : ℝ) ≤ |C| * ((t:ℝ)^4)^K := calc
    _ ≤ C * Real.log n ^ k := h n (htN.trans hn) ev
    _ ≤ |C| * Real.log n ^ k :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg lp k)
    _ ≤ |C| * ((t:ℝ)^4)^k :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow lp lg hk.le) (abs_nonneg C)
    _ ≤ |C| * ((t:ℝ)^4)^(K:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ tl) hK) (abs_nonneg C)
    _ = _ := by rw [Real.rpow_natCast]
  apply bd.not_ge
  calc
    _ ≤ _ := lb
    _ ≤ 512 * (|C| * ((t:ℝ)^4)^K) * ((t:ℝ)^3)^2 := by gcongr
    _ = _ := by rw [pow_add, pow_mul]; ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a287233.main) := by
  rintro ⟨k, hk, hO⟩
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hEv⟩ := hO
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨M, hM⟩ := hEv
  refine disproof_core ⟨k, hk, C, 2 * max M 1, fun n hn hev => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := by
    obtain ⟨m, rfl⟩ := hev
    exact ⟨m, by omega⟩
  have hmM : M ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hbm := hM m hmM
  have hlog : 0 ≤ Real.log (2 * (m : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  have hpow : 0 ≤ Real.log (2 * (m : ℝ)) ^ k := Real.rpow_nonneg hlog k
  have hset : {x : ℕ | 0 < x ∧ ∑ d ∈ x.properDivisors, d = 2 * m} =
      {x : ℕ | OMA.S_oeis_a287233.s x = 2 * m} := by
    ext x
    simp only [Set.mem_setOf_eq, OMA.S_oeis_a287233.s]
    constructor
    · exact fun hx => hx.2
    · intro hx
      refine ⟨Nat.pos_of_ne_zero ?_, hx⟩
      rintro rfl
      simp at hx
      omega
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpow] at hbm
  simpa only [Fibers.preimageCount, hset, Nat.cast_mul, Nat.cast_ofNat] using hbm
