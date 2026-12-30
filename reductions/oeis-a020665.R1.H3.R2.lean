import OMAReductions.R_oeis_a020665_R1

-- Reduction oeis-a020665.R1.H3.R2 of step oeis-a020665.R1.H3
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a020665_R1_H3_R2

/-!
## A020665 for odd multiples of five

Robert Israel recorded the 0625 obstruction for bases 65 modulo 80.
Chai Wah Wu gave further examples. See https://oeis.org/A020665.
The parent reduction is by @Value-DD. @Falcury uses reflection of
fractional parts in a separate reduction and observes that exponents
divisible by four give the same obstruction for large powers.

Here criterion169 proves the exact limits of every fixed suffix test.
For odd multiples of five, the least sufficient width is four for
b = 1 modulo 16 and five for b = 31 modulo 32. In either family
the maximum zero-free exponent is at most three. The bound is attained
by 65 and 95 respectively. No other base in this step admits a fixed
width. For these other bases plentiful169 gives short intervals always
containing an odd exponent with the prescribed number of nonzero final
digits. Theorem count169 quantifies branching by bounding runs of fives.
No 40 exponents in arithmetic progression can all give zero-free powers,
by fast169. The remaining questions concern higher digits at the
three possible multiplicities of two in b^2-1.
-/
open Finset

/-- For the smallest multiplicity there are three possible exponent classes. -/
def H1 : Prop :=
  ∀ b : ℕ, 1 < b → ¬ 2 ∣ b → 5 ∣ b → b^2 ≡ 1 [MOD 8] → ¬ b^2 ≡ 1 [MOD 16] →
  (∀ D K : ℕ, ∃ k : ℕ, max K D ≤ k ∧ k < max K D + 2*2^(D-3) ∧ k%2=1 ∧
     ∀ i < D, b^k/10^i%10 ≠ 0) →
  (∀ a d : ℕ, 0 < d → ∃ i < 40, 0 ∈ Nat.digits 10 (b^(a+d*i))) →
  ∃ T : ℕ, ∀ k ≥ T, k%4 ≠ 0 → 0 ∈ Nat.digits 10 (b^k)

/-- At the two remaining multiplicities only odd exponents need be considered. -/
def H2 : Prop :=
  ∀ b : ℕ, 1 < b → ¬ 2 ∣ b → 5 ∣ b → b%16 ≠ 1 → b%32 ≠ 31 →
  ∀ m : ℕ, 4 ≤ m → m ≤ 5 → b^2 ≡ 1 [MOD 2^m] → ¬ b^2 ≡ 1 [MOD 2^(m+1)] →
  (∀ D K : ℕ, ∃ k : ℕ, max K D ≤ k ∧ k < max K D + 2*2^(D-m) ∧ k%2=1 ∧
     ∀ i < D, b^k/10^i%10 ≠ 0) →
  (∀ a d : ℕ, 0 < d → ∃ i < 40, 0 ∈ Nat.digits 10 (b^(a+d*i))) →
  ∃ T : ℕ, ∀ k ≥ T, k%2 = 1 → 0 ∈ Nat.digits 10 (b^k)

lemma genericTwo169 (r x a n : ℕ) (hr : 1 < r) (odd : ¬2 ∣ r)
    (cls : 4 ∣ r-1) (vx : emultiplicity 2 (r-1) = x) :
    r^n ≡ 1 [MOD 2^(x+a)] ↔ 2^a ∣ n := by
  have v : emultiplicity (2:ℤ) ((r:ℤ)-1) = x := by
    rw [← Int.natCast_emultiplicity] at vx
    simpa only [Int.ofNat_sub hr.le, Nat.cast_one, Nat.cast_ofNat] using vx
  have cl : (4:ℤ) ∣ (r:ℤ)-1 := by
    have d := (by decide : 4 ∣ 4).trans cls
    rw [← Int.natCast_dvd_natCast, Int.ofNat_sub hr.le] at d
    exact d
  have nd : ¬(2:ℤ) ∣ (r:ℤ) := by exact_mod_cast odd
  have e := Int.two_pow_sub_pow' n cl nd
  rw [one_pow, v] at e
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_pow, Nat.cast_one, pow_dvd_iff_le_emultiplicity, e, Nat.cast_add,
    ENat.add_le_add_iff_left (ENat.natCast_ne_top x)]
  rw [← Int.natCast_dvd_natCast, Nat.cast_pow, Nat.cast_ofNat, pow_dvd_iff_le_emultiplicity]

lemma shiftPower165 (P Q a t : ℕ) (unit : Nat.Coprime Q a) (cop : Nat.Coprime Q t)
    (test : ∀ n : ℕ, t^n ≡ 1 [MOD Q] ↔ P ∣ n) (i j : ℕ) :
    a*t^i ≡ a*t^j [MOD Q] ↔ i ≡ j [MOD P] := by
  have step (u v : ℕ) (le : u ≤ v) : a*t^u ≡ a*t^v [MOD Q] ↔ u ≡ v [MOD P] := by
    have can := unit.mul_right (cop.pow_right u)
    have eq : a*t^u*(t^(v-u)) = a*t^v := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le le]
    rw [Nat.modEq_iff_dvd' le, ← test]
    constructor
    · intro he
      apply Nat.ModEq.cancel_left_of_coprime can
      rw [mul_one,eq]
      exact he.symm
    · intro he
      have h := he.mul_left (a*t^u)
      rw [mul_one,eq] at h
      exact h.symm
  rcases le_total i j with le | le
  · exact step i j le
  · rw [Nat.ModEq.comm, step j i le, Nat.ModEq.comm]

lemma same167 (d i x y : ℕ) (e : x ≡ y [MOD 10^d]) (hi : i < d) :
    x / 10^i % 10 = y / 10^i % 10 := by
  have div : 10^i * 10 ∣ 10^d := by rw [← pow_succ]; exact pow_dvd_pow _ hi
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y]
  exact congrArg (· / 10^i) (show x % (10^i * 10) = y % (10^i * 10) from e.of_dvd div)


lemma vanish169 (b k m : ℕ) (five : 5 ∣ b) (le : m ≤ k) :
    b^k ≡ 0 [MOD 5^m] :=
  Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow _ le).trans (pow_dvd_pow_of_dvd five _))

theorem period169 (b : ℕ) (pos : 1 < b) (odd : ¬2 ∣ b) (five : 5 ∣ b) :
    ∃ m : ℕ, 3 ≤ m ∧ b^2 ≡ 1 [MOD 2^m] ∧ ¬ b^2 ≡ 1 [MOD 2^(m+1)] ∧
      ∀ a t i j : ℕ, m+a ≤ t →
        (b^(t+2*i) ≡ b^(t+2*j) [MOD 10^(m+a)] ↔ i ≡ j [MOD 2^a]) := by
  let m := multiplicity 2 (b^2-1)
  have ht : 1 < b^2 := one_lt_pow₀ pos (by decide)
  have pr : Nat.Prime 2 := by decide
  have cop := pr.coprime_iff_not_dvd.mpr odd
  have div : 2^3 ∣ b^2-1 := by
    have chk : ∀ i : Fin 8, ¬ 2 ∣ i.val → i.val^2 ≡ 1 [MOD 8] := by decide
    have h : b^2 ≡ 1 [MOD 8] := ((Nat.mod_modEq b 8).symm.pow 2).trans
      (chk ⟨b%8,by omega⟩ (by change ¬2 ∣ b%8; omega))
    exact h.symm.dvd'
  have fin := Nat.finiteMultiplicity_iff.mpr ⟨pr.ne_one, Nat.sub_pos_of_lt ht⟩
  have eq (s : ℕ) : b^2 ≡ 1 [MOD 2^s] ↔ s ≤ m := by
    rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' ht.le,fin.pow_dvd_iff_le_multiplicity]
  refine ⟨m, fin.pow_dvd_iff_le_multiplicity.mp (by simpa using div),
    (eq _).mpr le_rfl, fun c => (Nat.not_succ_le_self m) ((eq _).mp c), ?_⟩
  intro a t i j high
  have test := genericTwo169 (b^2) m a
  have eq2 := shiftPower165 (2^a) (2^(m+a)) (b^t) (b^2)
    (cop.pow _ _) (cop.pow _ _) (fun n => test n ht
      (pr.coprime_iff_not_dvd.mp (cop.pow_right 2)) ((by decide : 4 ∣ 2^3).trans div) fin.emultiplicity_eq_multiplicity) i j
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add] at eq2
  rw [show (10:ℕ)^(m+a) = 5^(m+a)*2^(m+a) from mul_pow 5 2 _, ←
    Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 5 2)), eq2]
  exact and_iff_right ((vanish169 b _ _ five (by omega)).trans
    (vanish169 b _ _ five (by omega)).symm)

theorem tailFour169 (b k : ℕ) (five : 5 ∣ b) (near : b%16=1) (hk : 4 ≤ k) :
    b^k/10^3%10 = 0 := by
  have two : b^k ≡ 625 [MOD 16] := by
    have h : b ≡ 1 [MOD 16] := near
    exact (h.pow k).trans (by rw [one_pow]; decide)
  have div : 625 ∣ b^k := (pow_dvd_pow 5 hk).trans (pow_dvd_pow_of_dvd five _)
  have crt : b^k ≡ 625 [MOD 16*625] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16 625)).mp
      ⟨two, (Nat.modEq_zero_iff_dvd.mpr div).trans (by decide)⟩
  have eq : b^k % (10^3*10) = 625 := crt
  rw [← Nat.mod_mul_right_div_self, eq]
  decide

theorem tailFive169 (b k : ℕ) (five : 5 ∣ b) (near : b%32=31) (hk : 5 ≤ k) :
    ∃ i < 5, b^k/10^i%10 = 0 := by
  have two : b^k ≡ 1 [MOD 32] ∨ b^k ≡ 31 [MOD 32] := by
    have h : b ≡ 31 [MOD 32] := near
    have sq : b^2 ≡ 1 [MOD 32] := (h.pow 2).trans (by decide)
    have even : b^(2*(k/2)) ≡ 1 [MOD 32] := by
      rw [pow_mul]
      simpa only [one_pow] using sq.pow (k/2)
    rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with e|e
    · exact Or.inl (e.symm ▸ even)
    · right
      rw [e, pow_succ]
      simpa only [one_mul] using even.mul h
  have div : 3125 ∣ b^k := (pow_dvd_pow 5 hk).trans (pow_dvd_pow_of_dvd five _)
  have five' : b^k ≡ 0 [MOD 3125] := Nat.modEq_zero_iff_dvd.mpr div
  rcases two with h|h
  · have crt : b^k ≡ 90625 [MOD 32*3125] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 3125)).mp
        ⟨h.trans (by decide), five'.trans (by decide)⟩
    refine ⟨3, by decide, ?_⟩
    have eq : b^k % 10000 = 625 := crt.of_dvd (by decide : 10000 ∣ 32*3125)
    rw [← Nat.mod_mul_right_div_self]
    change b^k%10000/1000 = 0
    rw [eq]
  · have crt : b^k ≡ 9375 [MOD 32*3125] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 3125)).mp
        ⟨h.trans (by decide), five'.trans (by decide)⟩
    refine ⟨4, by decide, ?_⟩
    have eq : b^k % (10^4*10) = 9375 := crt
    rw [← Nat.mod_mul_right_div_self, eq]
    decide

theorem force169 (b k : ℕ) (five : 5 ∣ b) (near : b%16=1 ∨ b%32=31) (hk : 5 ≤ k) :
    0 ∈ Nat.digits 10 (b^k) := by
  have big : 10 ≤ b := by omega
  have hit : ∃ i < 5, b^k/10^i%10 = 0 := by
    rcases near with h|h
    · exact ⟨3, by decide, tailFour169 b k five h (by omega)⟩
    · exact tailFive169 b k five h hk
  obtain ⟨i, hi, zero⟩ := hit
  have size : 10^i ≤ b^k := (Nat.pow_le_pow_right (by decide) (hi.le.trans hk)).trans
    (Nat.pow_le_pow_left big _)
  have ix := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr size
  refine List.mem_iff_getElem.mpr ⟨i, ix, ?_⟩
  rw [← List.getD_eq_getElem _ 0 ix, Nat.getD_digits _ _ (by decide : 2 ≤ 10)]
  exact zero

theorem small169 (b : ℕ) (near : ¬ (b%16=1 ∨ b%32=31)) : ¬ b^2 ≡ 1 [MOD 2^6] := by
  have test : ∀ r : Fin 64, r.val^2%64 = 1 → r.val%16 = 1 ∨ r.val%32 = 31 := by
    decide +kernel
  intro h
  rw [Nat.ModEq, Nat.pow_mod] at h
  have eq := test ⟨b%64, Nat.mod_lt _ (by decide)⟩ h
  change b%64%16 = 1 ∨ b%64%32 = 31 at eq
  omega

lemma seed169 (b m k : ℕ) (five : 5 ∣ b) (root : b^2 ≡ 1 [MOD 2^m])
    (sm : m ≤ 5) (kodd : k%2=1) (high : m ≤ k)
    (free : ¬ ((4 ≤ m ∧ b%16=1) ∨ (5 ≤ m ∧ b%32=31))) :
    ∀ i < m, b^k/10^i%10 ≠ 0 := by
  have check : ∀ d : Fin 6, ∀ r : Fin 32, r.val^2 ≡ 1 [MOD 2^d.val] →
      ¬ ((4 ≤ d.val ∧ r.val%16=1) ∨ (5 ≤ d.val ∧ r.val=31)) →
      ∃ v : Fin 32, r.val ≡ 5^d.val*v.val [MOD 2^d.val] ∧
        ∀ i : Fin d.val, (5^d.val*v.val)/10^i.val%10 ≠ 0 := by decide +kernel
  have low : b%32 ≡ b [MOD 2^m] :=
    (Nat.mod_modEq b 32).of_dvd (pow_dvd_pow _ sm)
  obtain ⟨v,res,ok⟩ := check ⟨m,by omega⟩ ⟨b%32,by omega⟩ ((low.pow 2).trans root)
    (by change ¬ ((4 ≤ m ∧ b%32%16=1) ∨ (5 ≤ m ∧ b%32=31))
        rwa [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 32)])
  have eq : b^k ≡ 5^m*v.val [MOD 10^m] := by
    rw [show (10:ℕ)^m = 5^m*2^m from mul_pow 5 2 _]
    apply (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 5 2))).mp
    refine ⟨(vanish169 b k m five high).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm,?_⟩
    rw [show k = 1+2*(k/2) by omega,pow_add,pow_one,pow_mul]
    exact ((root.pow _).mul_left b).trans (by rw [one_pow,mul_one];exact low.symm.trans res)
  intro i hi
  rw [same167 _ _ _ _ eq hi]
  exact ok ⟨i,hi⟩

lemma flip169 (b m k r t : ℕ)
    (shift : ∀ a t i j : ℕ, m+a ≤ t →
      (b^(t+2*i) ≡ b^(t+2*j) [MOD 10^(m+a)] ↔ i ≡ j [MOD 2^a]))
    (large : m+r.succ ≤ k) :
    b^(k+2*(t+2^r)) ≡ b^(k+2*t) [MOD 10^(m+r)] ∧
    b^(k+2*(t+2^r))/10^(m+r)%10 ≠ b^(k+2*t)/10^(m+r)%10 := by
  have eq : k+2*(t+2^r) = k+2*t+2*2^r := by ring
  have low : b^(k+2*(t+2^r)) ≡ b^(k+2*t) [MOD 10^(m+r)] := by
    rw [eq]
    simpa only [mul_zero,add_zero] using
      (shift r (k+2*t) (2^r) 0 (by omega)).mpr (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  refine ⟨low,fun h => ?_⟩
  have high : b^(k+2*(t+2^r)) ≡ b^(k+2*t) [MOD 10^(m+r.succ)] := by
    rw [Nat.ModEq] at low
    rw [Nat.add_succ,pow_succ,Nat.ModEq,Nat.mod_mul,Nat.mod_mul,h,low]
  rw [eq] at high
  have e := (shift r.succ (k+2*t) (2^r) 0 (by omega)).mp (by
    simpa only [mul_zero,add_zero] using high)
  have := Nat.le_of_dvd (by positivity : 0 < (2:ℕ)^r) (Nat.modEq_zero_iff_dvd.mp e)
  rw [pow_succ] at this
  have : 0 < (2:ℕ)^r := by positivity
  omega

lemma advance169 (b m k r t : ℕ)
    (shift : ∀ a t i j : ℕ, m+a ≤ t →
      (b^(t+2*i) ≡ b^(t+2*j) [MOD 10^(m+a)] ↔ i ≡ j [MOD 2^a]))
    (ht : t < 2^r) (ok : ∀ i < m+r, b^(k+2*t)/10^i%10 ≠ 0)
    (n : ℕ) (rn : r ≤ n) (large : m+n ≤ k) :
    ∃ a < 2^n, a ≡ t [MOD 2^r] ∧ ∀ i < m+n, b^(k+2*a)/10^i%10 ≠ 0 := by
  induction n, rn using Nat.le_induction with
  | base => exact ⟨t,ht,Nat.ModEq.refl _,ok⟩
  | succ n le ih =>
    obtain ⟨a,ha,eq,valid⟩ := ih (by omega)
    rw [pow_succ]
    by_cases zero : b^(k+2*a)/10^(m+n)%10 = 0
    · obtain ⟨low,diff⟩ := flip169 b m k n a shift large
      refine ⟨a+2^n,by omega,?_,fun i hi => ?_⟩
      · have d : 2^n ≡ 0 [MOD 2^r] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ le)
        simpa only [add_zero] using eq.add d
      by_cases last : i = m+n
      · subst i
        rwa [zero] at diff
      rw [same167 _ _ _ _ low (by omega)]
      exact valid i (by omega)
    · refine ⟨a,by omega,eq,fun i hi => ?_⟩
      by_cases last : i = m+n
      · exact last.symm ▸ zero
      exact valid i (by omega)

theorem extend169 (b m k : ℕ)
    (shift : ∀ a t i j : ℕ, m+a ≤ t →
      (b^(t+2*i) ≡ b^(t+2*j) [MOD 10^(m+a)] ↔ i ≡ j [MOD 2^a]))
    (ok : ∀ i < m, b^k/10^i%10 ≠ 0) (n : ℕ) (large : m+n ≤ k) :
    ∃ t < 2^n, ∀ i < m+n, b^(k+2*t)/10^i%10 ≠ 0 := by
  obtain ⟨t,ht,_,valid⟩ := advance169 b m k 0 0 shift (by decide)
    (by simpa only [mul_zero,add_zero] using ok) n (Nat.zero_le _) large
  exact ⟨t,ht,valid⟩

theorem plentiful169 (b m D K : ℕ) (five : 5 ∣ b)
    (root : b^2 ≡ 1 [MOD 2^m])
    (shift : ∀ a t i j : ℕ, m+a ≤ t →
      (b^(t+2*i) ≡ b^(t+2*j) [MOD 10^(m+a)] ↔ i ≡ j [MOD 2^a]))
    (free : ¬ ((4 ≤ D ∧ b%16=1) ∨ (5 ≤ D ∧ b%32=31))) :
    ∃ k : ℕ, max K D ≤ k ∧ k < max K D + 2*2^(D-m) ∧ k%2=1 ∧
      ∀ i < D, b^k/10^i%10 ≠ 0 := by
  have sm : min m D ≤ 5 := by
    by_contra! h
    exact small169 b (by omega) (root.of_dvd (pow_dvd_pow _ (by omega)))
  let k := max K D + 1 - max K D % 2
  have lo : max K D ≤ k := by unfold k; omega
  have hi : k < max K D + 2 := by unfold k; omega
  have odd : k%2=1 := by unfold k; omega
  have ok := seed169 b (min m D) k five (root.of_dvd (pow_dvd_pow _ (min_le_left _ _)))
    sm odd (by omega) (by omega)
  rcases le_total D m with low|high
  · rw [min_eq_right low] at ok
    rw [Nat.sub_eq_zero_of_le low,pow_zero,mul_one]
    exact ⟨k,lo,hi,odd,ok⟩
  rw [min_eq_left high] at ok
  obtain ⟨t,ht,good⟩ := extend169 b m k shift ok (D-m) (by omega)
  rw [Nat.add_sub_of_le high] at good
  exact ⟨k+2*t,by omega,by omega,by omega,good⟩

theorem criterion169 (b D : ℕ) (pos : 1 < b) (odd : ¬2 ∣ b) (five : 5 ∣ b) :
    (∃ K : ℕ, ∀ k ≥ K, ∃ i < D, b^k/10^i%10 = 0) ↔
      (4 ≤ D ∧ b%16=1) ∨ (5 ≤ D ∧ b%32=31) := by
  constructor
  · rintro ⟨K,bad⟩
    by_contra free
    obtain ⟨m,_,root,_,shift⟩ := period169 b pos odd five
    obtain ⟨k,hk,_,_,clear⟩ := plentiful169 b m D K five root shift free
    obtain ⟨i,hi,z⟩ := bad k (by omega)
    exact clear i hi z
  · rintro (⟨hs,near⟩ | ⟨hl,near⟩)
    · exact ⟨4,fun k hk => ⟨3,by omega,tailFour169 b k five near hk⟩⟩
    · refine ⟨5, fun k hk => ?_⟩
      obtain ⟨i,hi,z⟩ := tailFive169 b k five near hk
      exact ⟨i,hi.trans_le hl,z⟩

lemma fastGap169 (m : ℕ) (f : ℕ → ℕ)
    (div : ∀ i, 5^(m+4) ∣ f i)
    (same : ∀ i, f i ≡ f 0 [MOD 2^m])
    (sep : ∀ i < 16, ∀ j < 16, f i ≡ f j [MOD 2^(m+4)] → i = j) :
    ∃ i < 16, f i % 10^(m+4) < 10^(m+3) := by
  let B := 2^m*5^(m+4)
  have bp : 0 < B := by unfold B; positivity
  have shape : 10^(m+4) = 16*B := by
    change (2*5)^(m+4) = 2^4*(2^m*5^(m+4))
    rw [mul_pow, pow_add 2 m 4]
    ring
  have short : B ≤ 10^(m+3) := by
    have e : B = 625*10^m := by
      change 2^m*5^(m+4) = 5^4*(2*5)^m
      rw [mul_pow, pow_add]
      ring
    rw [e, pow_add]
    omega
  let h (i : ℕ) := f i % 10^(m+4)
  have res (i : ℕ) : h i ≡ f 0 [MOD B] := by
    have d : B ∣ 10^(m+4) := by rw [shape]; exact dvd_mul_left _ _
    apply ((Nat.mod_modEq _ _).of_dvd d).trans
    apply (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5))).mp
    exact ⟨same i, (Nat.modEq_zero_iff_dvd.mpr (div i)).trans
      (Nat.modEq_zero_iff_dvd.mpr (div 0)).symm⟩
  let g (i : Fin 16) : Fin 16 := ⟨h i / B, (Nat.div_lt_iff_lt_mul bp).mpr
    (by rw [← shape]; exact Nat.mod_lt _ (by positivity))⟩
  have inj : Function.Injective g := by
    intro i j he
    have q : h i / B = h j / B := congrArg Fin.val he
    have r : h i % B = h j % B := (res i).trans (res j).symm
    have eq : h i = h j := by
      calc
        _ = h i % B + B*(h i/B) := (Nat.mod_add_div _ _).symm
        _ = h j := by rw [q, r, Nat.mod_add_div]
    apply Fin.ext
    apply sep i i.isLt j j.isLt
    exact Nat.ModEq.of_dvd (pow_dvd_pow_of_dvd (by decide : 2 ∣ (10:ℕ)) (m+4)) eq
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj 0
  have qi : h i / B = 0 := congrArg Fin.val hi
  have small := (Nat.div_lt_iff_lt_mul bp).mp (show h i / B < 1 by omega)
  rw [one_mul] at small
  exact ⟨i, i.isLt, small.trans_le short⟩

lemma fastLift169 (b d : ℕ) (pos : 1 < b) (odd : ¬2 ∣ b) (five : 5 ∣ b)
    (hd : 0 < d) (far : ¬ b^2 ≡ 1 [MOD 2^6]) :
    ∃ m : ℕ, m+4 ≤ 9*d ∧ 10^(m+3) ≤ b^(9*d) ∧
      (b^2)^d ≡ 1 [MOD 2^m] ∧
      ∀ n : ℕ, ((b^2)^d)^n ≡ 1 [MOD 2^(m+4)] ↔ 16 ∣ n := by
  have ht : 1 < b^2 := one_lt_pow₀ pos (by decide)
  have nod : ¬ 2 ∣ b^2 := fun h => odd (Nat.prime_two.dvd_of_dvd_pow h)
  have dv : 4 ∣ b^2-1 := by
    have check : ∀ i : Fin 4, ¬ 2 ∣ i.val → i.val^2 ≡ 1 [MOD 4] := by decide
    have eq : b^2 ≡ 1 [MOD 4] := by
      apply ((Nat.mod_modEq b 4).symm.pow 2).trans
      exact check ⟨b%4, by omega⟩ (by change ¬2 ∣ b%4; omega)
    exact eq.symm.dvd'
  let y := multiplicity 2 (b^2-1)
  let z := multiplicity 2 d
  have fy := Nat.finiteMultiplicity_iff.mpr ⟨Nat.prime_two.ne_one, Nat.sub_pos_of_lt ht⟩
  have fz := Nat.finiteMultiplicity_iff.mpr ⟨Nat.prime_two.ne_one, hd⟩
  have root (u : ℕ) (le : u ≤ y) : b^2 ≡ 1 [MOD 2^u] :=
    ((Nat.modEq_iff_dvd' ht.le).mpr (fy.pow_dvd_iff_le_multiplicity.mpr le)).symm
  have le : y ≤ 5 := by
    by_contra! h
    exact far (root 6 h)
  have dz : 2^z ∣ d := fz.pow_dvd_iff_le_multiplicity.mpr le_rfl
  have small : z < d := z.lt_two_pow_self.trans_le (Nat.le_of_dvd hd dz)
  let m := y+z
  have cap : m+4 ≤ 9*d := by unfold m; omega
  have showLength : 10^(m+3) ≤ b^(9*d) := by
    by_cases large : 10 ≤ b
    · exact (Nat.pow_le_pow_right (by decide : 0 < 10) (show m+3 ≤ 9*d by omega)).trans
        (Nat.pow_le_pow_left large _)
    have hb : b = 5 := by omega
    have tiny : y ≤ 3 := by
      by_contra! h
      have c := root 4 h
      rw [hb] at c
      exact (by decide : ¬(5:ℕ)^2 ≡ 1 [MOD 2^4]) c
    calc
      _ ≤ 10^(6*d) := Nat.pow_le_pow_right (by decide) (by unfold m; omega)
      _ = (10^6)^d := pow_mul _ _ _
      _ ≤ (b^9)^d := Nat.pow_le_pow_left (by rw [hb]; decide) _
      _ = b^(9*d) := (pow_mul _ _ _).symm
  have step (a n : ℕ) := genericTwo169 (b^2) y a n ht nod dv fy.emultiplicity_eq_multiplicity
  refine ⟨m, cap, showLength, (step z d).mpr dz, ?_⟩
  intro n
  unfold m
  rw [← pow_mul, Nat.add_assoc, step]
  change 2^(z+4) ∣ d*n ↔ 2^4 ∣ n
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity,
    emultiplicity_mul Nat.prime_two.prime, fz.emultiplicity_eq_multiplicity,
    Nat.cast_add, ENat.add_le_add_iff_left (ENat.natCast_ne_top z)]

theorem fast169 (b a d : ℕ) (pos : 1 < b) (odd : ¬2 ∣ b) (five : 5 ∣ b) (hd : 0 < d) :
    ∃ i < 40, 0 ∈ Nat.digits 10 (b^(a+d*i)) := by
  by_cases near : b%16=1 ∨ b%32=31
  · exact ⟨5, by decide, force169 b _ five near (by nlinarith)⟩
  obtain ⟨m, cap, low, base, test⟩ := fastLift169 b d pos odd five hd (small169 b near)
  let f (i : ℕ) := b^(a+d*(9+2*i))
  have form (i : ℕ) : f i = b^(a+9*d)*((b^2)^d)^i := by
    unfold f
    rw [← pow_mul, ← pow_mul, ← pow_add]
    ring_nf
  have dv (i : ℕ) : 5^(m+4) ∣ f i := by
    apply (pow_dvd_pow_of_dvd five _).trans
    apply pow_dvd_pow
    nlinarith
  have same (i : ℕ) : f i ≡ f 0 [MOD 2^m] := by
    rw [form i, form 0, pow_zero]
    simpa only [one_pow] using (base.pow i).mul_left (b^(a+9*d))
  have sep (i : ℕ) (hi : i < 16) (j : ℕ) (hj : j < 16)
      (e : f i ≡ f j [MOD 2^(m+4)]) : i = j := by
    rw [form i, form j] at e
    have cp := Nat.prime_two.coprime_iff_not_dvd.mpr odd
    have eq := (shiftPower165 16 (2^(m+4)) (b^(a+9*d)) ((b^2)^d)
      (Nat.Coprime.pow _ _ cp) (((cp.pow_right 2).pow_right d).pow_left _) test i j).mp e
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at eq
  obtain ⟨i, hi, h⟩ := fastGap169 m f dv same sep
  have shown : 10^(m+3) ≤ f i := low.trans
    (Nat.pow_le_pow_right (by omega) (by nlinarith))
  have len : m+3 < (Nat.digits 10 (f i)).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr shown
  refine ⟨9+2*i, by omega, List.mem_iff_getElem.mpr ⟨m+3, len, ?_⟩⟩
  rw [← List.getD_eq_getElem _ 0 len, Nat.getD_digits _ _ (by decide : 2 ≤ 10),
    ← Nat.mod_mul_right_div_self, ← pow_succ]
  exact Nat.div_eq_of_lt h


lemma displayed169 (b k : ℕ) (five : 5 ∣ b) (res : b^k ≡ 1 [MOD 16])
    (hk : 4 ≤ k) (sz : 10^3 ≤ b^k) : 0 ∈ Nat.digits 10 (b^k) := by
  have div : 625 ∣ b^k := (pow_dvd_pow 5 hk).trans (pow_dvd_pow_of_dvd five _)
  have crt : b^k ≡ 625 [MOD 16*625] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16 625)).mp
      ⟨res.trans (by decide), (Nat.modEq_zero_iff_dvd.mpr div).trans (by decide)⟩
  have eq : b^k % (10^3*10) = 625 := crt
  have ix := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr sz
  refine List.mem_iff_getElem.mpr ⟨3,ix,?_⟩
  rw [← List.getD_eq_getElem _ 0 ix,Nat.getD_digits _ _ (by decide : 2 ≤ 10),
    ← Nat.mod_mul_right_div_self,eq]
  decide

theorem reach169 (b k : ℕ) (five : 5 ∣ b) (near : b%16=1 ∨ b%32=31) (hk : 4 ≤ k) :
    0 ∈ Nat.digits 10 (b^k) := by
  rcases hk.eq_or_lt with rfl|high
  · have check : ∀ i : Fin 32, i.val%16 = 1 ∨ i.val=31 → i.val^4 ≡ 1 [MOD 16] := by decide
    have low : b^4 ≡ 1 [MOD 16] :=
      (((Nat.mod_modEq b 32).symm.of_dvd (by decide : 16 ∣ 32)).pow 4).trans
        (check ⟨b%32,by omega⟩ (by change b%32%16=1 ∨ b%32=31; omega))
    exact displayed169 b 4 five low le_rfl ((by decide : 10^3 ≤ (10:ℕ)^4).trans
      (Nat.pow_le_pow_left (by omega) _))
  exact force169 b k five near high

theorem restrict169 (b m k : ℕ) (pos : 1 < b) (odd : ¬2 ∣ b) (five : 5 ∣ b)
    (p : b^2 ≡ 1 [MOD 2^m]) (hk : 5 ≤ k) (clear : 0 ∉ Nat.digits 10 (b^k)) :
    k%4 ≠ 0 ∧ (4 ≤ m → k%2=1) := by
  have bad : ¬ b^k ≡ 1 [MOD 16] := by
    intro low
    have sz : 10^3 ≤ b^k := (by decide : 10^3 ≤ (5:ℕ)^5).trans
      ((Nat.pow_le_pow_left (by omega : 5 ≤ b) _).trans (Nat.pow_le_pow_right (by omega) hk))
    exact clear (displayed169 b k five low (by omega) sz)
  constructor
  · intro h
    have check : ∀ x : Fin 16, ¬ 2 ∣ x.val → x.val^4 ≡ 1 [MOD 16] := by decide
    have root : b^4 ≡ 1 [MOD 16] := ((Nat.mod_modEq b 16).symm.pow 4).trans
      (check ⟨b%16,by omega⟩ (by change ¬2 ∣ b%16; omega))
    apply bad
    rw [show k=4*(k/4) by omega,pow_mul]
    simpa only [one_pow] using root.pow (k/4)
  · intro high
    by_contra h
    apply bad
    rw [show k=2*(k/2) by omega,pow_mul]
    have two : b^2 ≡ 1 [MOD 16] := p.of_dvd (pow_dvd_pow _ high)
    simpa only [one_pow] using two.pow (k/2)

theorem sharp169 : 0 ∉ Nat.digits 10 (65^3) ∧ 0 ∉ Nat.digits 10 (95^3) := by
  decide +kernel

lemma skip169 (x d e : ℕ) (wide : 93*d+93 ≤ 65*e) (div : 5^e ∣ x) :
    ∃ i : ℕ, d ≤ i ∧ i < e ∧ x / 10^i % 10 ≠ 5 := by
  by_contra! h
  have eq (j : ℕ) (lo : d ≤ j) (hi : j ≤ e) :
      9*(x%10^j)+5*10^d = 9*(x%10^d)+5*10^j := by
    induction j,lo using Nat.le_induction with
    | base => rfl
    | succ j dj ih =>
      rw [pow_succ,Nat.mod_mul,h j dj (by omega)]
      specialize ih (by omega)
      omega
  have dv : 5^e ∣ 10^e := pow_dvd_pow_of_dvd (by decide) _
  have low : 5^e ∣ x%10^e := (Nat.dvd_mod_iff dv).mpr div
  have upper : 9*10^d ≤ 5^e := by
    have cap : (10:ℕ)^65 ≤ 5^93 := by decide +kernel
    have sq : (9*10^d)^65 ≤ (5^e)^65 := calc
      _ = 9^65*(10^65)^d := by rw [mul_pow,← pow_mul,mul_comm d,pow_mul]
      _ ≤ 5^93*(5^93)^d := Nat.mul_le_mul
        ((Nat.pow_le_pow_left (by decide : 9 ≤ 10) _).trans cap) (Nat.pow_le_pow_left cap _)
      _ = 5^(93*d+93) := by rw [pow_add,pow_mul,mul_comm]
      _ ≤ 5^(65*e) := Nat.pow_le_pow_right (by decide) wide
      _ = _ := by rw [mul_comm,pow_mul]
    exact le_of_not_gt (fun h => sq.not_gt (Nat.pow_lt_pow_left h (by decide)))
  have sm := Nat.mod_lt x (by positivity : 0 < (10:ℕ)^d)
  have same := congrArg (· % 5^e) (eq e (by omega) le_rfl)
  simp only [Nat.add_mod (9*_) (5*_) (5^e),
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right low 9),
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right dv 5),add_zero,zero_add,Nat.mod_mod] at same
  rw [Nat.mod_eq_of_lt (by omega : 5*10^d < 5^e),
    Nat.mod_eq_of_lt (by omega : 9*(x%10^d) < 5^e)] at same
  have one : (10:ℕ)^d ≡ 1 [MOD 3] := by
    simpa using (by decide : (10:ℕ) ≡ 1 [MOD 3]).pow d
  rw [Nat.ModEq] at one
  omega

lemma safe169 (x y d : ℕ) (xd : 5^(d+1) ∣ x) (yd : 5^(d+1) ∣ y)
    (low : y ≡ x [MOD 10^d]) (nz : x / 10^d % 10 ≠ 0) (nf : x / 10^d % 10 ≠ 5) :
    y / 10^d % 10 ≠ 0 := by
  intro zero
  have div : 5^(d+1) ∣ 10^(d+1) := pow_dvd_pow_of_dvd (by decide) _
  have hx := (Nat.dvd_mod_iff div).mpr xd
  have hy := (Nat.dvd_mod_iff div).mpr yd
  rw [pow_succ 10,Nat.mod_mul] at hx hy
  rw [Nat.ModEq] at low
  rw [zero,mul_zero,add_zero,low] at hy
  have hd := (Nat.dvd_add_iff_right hy).mpr hx
  rw [pow_succ,show (10:ℕ)^d = 5^d*2^d from mul_pow 5 2 d,mul_assoc (5^d)] at hd
  have hit := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < (5:ℕ)^d) hd
  have dv := ((by decide : Nat.Coprime 5 2).pow_right d).dvd_of_dvd_mul_left hit
  rw [← show (10:ℕ)^d = 5^d*2^d from mul_pow 5 2 d] at dv
  omega

lemma branch169 (b m k r n t : ℕ) (five : 5 ∣ b)
    (shift : ∀ a t i j : ℕ, m+a ≤ t →
      (b^(t+2*i) ≡ b^(t+2*j) [MOD 10^(m+a)] ↔ i ≡ j [MOD 2^a]))
    (wide : 93*(m+r)+93 ≤ 65*(m+n)) (large : m+n ≤ k)
    (ht : t < 2^r) (ok : ∀ i < m+r, b^(k+2*t)/10^i%10 ≠ 0) :
    ∃ S : Finset ℕ, S.card = 2 ∧ ∀ a ∈ S, a < 2^n ∧ a ≡ t [MOD 2^r] ∧
      ∀ i < m+n, b^(k+2*a)/10^i%10 ≠ 0 := by
  obtain ⟨a,ha,eq,valid⟩ := advance169 b m k r t shift ht ok n (by omega) large
  let f (z : ℕ) := b^(k+2*z)
  have dv (z : ℕ) : 5^(m+n) ∣ f z :=
    (pow_dvd_pow_of_dvd five _).trans (pow_dvd_pow b (by omega))
  obtain ⟨i,lo,hi,skip⟩ := skip169 (f a) (m+r) (m+n) wide (dv a)
  let d := i-m
  have ide : m+d = i := by unfold d;omega
  have dr : r ≤ d := by omega
  have dn : d.succ ≤ n := by omega
  rw [← ide] at skip hi
  obtain ⟨low,diff⟩ := flip169 b m k d a shift (by omega)
  let v := a + 2^d
  let z := v%2^d.succ
  have zz : z ≡ v [MOD 2^d.succ] := Nat.mod_modEq _ _
  have zf : f z ≡ f v [MOD 10^(m+d.succ)] :=
    (shift d.succ k z v (by omega)).mpr zz
  have pass : ∀ j < m+d.succ, b^(k+2*z)/10^j%10 ≠ 0 := by
    intro j hj
    rw [same167 _ _ _ _ zf hj]
    by_cases last : j = m+d
    · subst j
      have sub : 5^(m+d+1) ∣ 5^(m+n) := pow_dvd_pow _ hi
      exact safe169 _ _ _ (sub.trans (dv a)) (sub.trans (dv v)) low
        (valid _ hi) skip
    rw [same167 _ _ _ _ low (by omega)]
    exact valid _ (by omega)
  obtain ⟨w,hw,weq,good⟩ := advance169 b m k d.succ z shift
    (Nat.mod_lt _ (by positivity)) pass n dn large
  have near : w ≡ v [MOD 2^d.succ] := weq.trans zz
  have ne : a ≠ w := by
    intro he
    have same : f v ≡ f a [MOD 10^(m+d.succ)] :=
      (shift d.succ k v a (by omega)).mpr (by rw [he];exact near.symm)
    exact diff (same167 _ _ _ _ same (by omega))
  have congr : w ≡ t [MOD 2^r] := by
    have vt : v ≡ t [MOD 2^r] := by
      have add : 2^d ≡ 0 [MOD 2^r] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ dr)
      simpa only [add_zero] using eq.add add
    exact (near.of_dvd (pow_dvd_pow _ (by omega : r ≤ d.succ))).trans vt
  refine ⟨{a,w},by simp [ne],?_⟩
  intro u hu
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact ⟨ha,eq,valid⟩
  · exact ⟨hw,congr,good⟩

theorem count169 (b m k : ℕ) (five : 5 ∣ b)
    (shift : ∀ a t i j : ℕ, m+a ≤ t →
      (b^(t+2*i) ≡ b^(t+2*j) [MOD 10^(m+a)] ↔ i ≡ j [MOD 2^a]))
    (ok : ∀ i < m, b^k/10^i%10 ≠ 0) (l n : ℕ)
    (size : 93^l*(m+7) ≤ 65^l*(m+n+7)) (large : m+n ≤ k) :
    ∃ S : Finset ℕ, S.card = 2^l ∧ ∀ t ∈ S, t < 2^n ∧
      ∀ i < m+n, b^(k+2*t)/10^i%10 ≠ 0 := by
  induction l generalizing n with
  | zero =>
    obtain ⟨t,ht,good⟩ := extend169 b m k shift ok n large
    exact ⟨{t},by simp,fun x hx => by
      obtain rfl := mem_singleton.mp hx
      exact ⟨ht,good⟩⟩
  | succ l ih =>
    let r := (65*(m+n)-93)/93 - m
    rw [pow_succ 93,pow_succ 65,mul_assoc,mul_assoc (65^l)] at size
    have left := (Nat.mul_le_mul_right (93*(m+7))
      (Nat.pow_le_pow_left (by decide : 65 ≤ 93) l)).trans size
    have bound := Nat.le_of_mul_le_mul_left left (by positivity : 0 < (65:ℕ)^l)
    have wide : 93*(m+r)+93 ≤ 65*(m+n) := by unfold r; omega
    have li : 93^l*(m+7) ≤ 65^l*(m+r+7) := by
      apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 93)
      rw [mul_assoc, mul_assoc (65^l),mul_comm (m+7),mul_comm (m+r+7)]
      exact size.trans (Nat.mul_le_mul_left _ (by unfold r; omega))
    obtain ⟨S,card,valid⟩ := ih r li (by omega)
    choose! T count passes using fun t ht =>
      branch169 b m k r n t five shift wide large (valid t ht).1 (valid t ht).2
    have dis : Set.PairwiseDisjoint (↑S : Set ℕ) T := by
      intro i hi j hj ne
      apply disjoint_left.mpr
      intro a ai aj
      have eq := (passes i hi a ai).2.1.symm.trans (passes j hj a aj).2.1
      exact ne (eq.eq_of_lt_of_lt (valid i hi).1 (valid j hj).1)
    refine ⟨S.biUnion T,?_,?_⟩
    · rw [card_biUnion dis, sum_congr (s₂ := S) (g := fun _ => 2) rfl count]
      simp only [sum_const,card,smul_eq_mul,pow_succ]
    intro a ha
    obtain ⟨t,ht,at'⟩ := mem_biUnion.mp ha
    exact ⟨(passes _ ht a at').1,(passes _ ht a at').2.2⟩

theorem unbounded169 (b m : ℕ) (five : 5 ∣ b)
    (shift : ∀ a t i j : ℕ, m+a ≤ t →
      (b^(t+2*i) ≡ b^(t+2*j) [MOD 10^(m+a)] ↔ i ≡ j [MOD 2^a]))
    (L : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ m+n, (∀ i < m, b^k/10^i%10 ≠ 0) →
    ∃ S : Finset ℕ, L ≤ S.card ∧ ∀ t ∈ S, t < 2^n ∧
      ∀ i < m+n, b^(k+2*t)/10^i%10 ≠ 0 := by
  refine ⟨(2*L+1)*(m+7),?_⟩
  intro n hn k large ok
  let l := Nat.log 2 (L+1)
  have lower : 2^l ≤ L+1 := Nat.pow_log_le_self _ (by omega)
  have upper : L+1 < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have fit : 93^(l+1)*(m+7) ≤ 65^(l+1)*(m+n+7) := by
    calc
      _ ≤ (65*2)^(l+1)*(m+7) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ = 65^(l+1)*(2^(l+1)*(m+7)) := by rw [mul_pow,mul_assoc]
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        have le : 2^(l+1) ≤ (2*L+1)+1 := by rw [pow_succ];omega
        exact (Nat.mul_le_mul_right _ le).trans (by rw [add_mul,one_mul];omega)
  obtain ⟨S,card,good⟩ := count169 b m k five shift ok (l+1) n fit large
  exact ⟨S,by omega,good⟩

theorem main : H1 → H2 → OMA.R_oeis_a020665_R1.H3 := by
  intro low high b pos two zero _
  have odd : ¬ 2 ∣ b := by omega
  have five := Nat.dvd_of_mod_eq_zero zero
  suffices ∃ T : ℕ, ∀ k ≥ T, 0 ∈ Nat.digits 10 (b^k) by
    obtain ⟨T,hit⟩ := this
    apply (Set.finite_Iio T).subset
    intro k ok
    exact lt_of_not_ge (fun h => ok 0 (hit k h) rfl)
  by_cases near : b%16=1 ∨ b%32=31
  · exact ⟨4,fun k => reach169 b k five near⟩
  obtain ⟨m,hm,p,q,shift⟩ := period169 b pos odd five
  have cap : m ≤ 5 := by
    by_contra! h
    exact small169 b near (p.of_dvd (pow_dvd_pow _ (by omega)))
  have many := fun D K => plentiful169 b m D K five p shift (by omega)
  have gaps := fun a d => fast169 b a d pos odd five
  by_cases depth : m = 3
  · subst m
    obtain ⟨T,hit⟩ := low b pos odd five p q many gaps
    refine ⟨max 5 T,fun k hk => ?_⟩
    by_contra ok
    exact ok (hit k (by omega) (restrict169 b 3 k pos odd five p (by omega) ok).1)
  obtain ⟨T,hit⟩ := high b pos odd five (by omega) (by omega) m (by omega) cap p q many gaps
  refine ⟨max 5 T,fun k hk => ?_⟩
  by_contra ok
  exact ok (hit k (by omega) ((restrict169 b m k pos odd five p (by omega) ok).2 (by omega)))

end OMA.R_oeis_a020665_R1_H3_R2
