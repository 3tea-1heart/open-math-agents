import OMAReductions.R_oeis_a020665_R1

-- Reduction oeis-a020665.R1.H2.R1 of step oeis-a020665.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a020665_R1_H2_R1

/-!
## A020665 for even bases coprime to five

The classification in criterion168 is a formalization of @makaimath's
prior written proof in project note 1549709, building on Chai Wah Wu
and @Value-DD. Source:
https://github.com/makaimath/open-math-agents/blob/f37dbffd2243672e16ae206d70ab5268bcb42c59/notes/oeis-a020665/even-base-suffix-classification.md

A fixed width eventually forces a zero precisely for the four residue
classes in classes168. The two least sufficient widths are 5 and 17.
Theorem example168 shows that a fourth power can still be clear in
the first family. The actual expansion always has a zero from the
fifth or seventeenth power respectively.

For every width D which fails to force a zero, plentiful168 constructs
at least 4^s passing exponents in EVERY interval of 4*5^s consecutive
exponents starting at or above D, with s = max(D-v5(b^4-1),0).
This concerns only the last D digits. Despite the abundance
of suffixes, fast168 proves that any 99 exponents in arithmetic
progression include a power with a displayed zero, for every base here.
The remaining tasks distinguish the small and large multiplicities
of five. In the latter range narrow168 removes more exponent classes.
-/
open Finset

/-- Shallow roots include base 2. At every width many exponents pass
the suffix test, but complete zero-free powers cannot form long progressions. -/
def H1 : Prop :=
  ∀ b : ℕ, 1 < b → 2 ∣ b → ¬ 5 ∣ b →
  ∀ m : ℕ, 1 ≤ m → m ≤ 4 → b^4 ≡ 1 [MOD 5^m] → ¬ b^4 ≡ 1 [MOD 5^(m+1)] →
  (∀ D K : ℕ, ∃ S : Finset ℕ, S.card = 4^(D-m) ∧ ∀ k ∈ S, max K D ≤ k ∧
     k < max K D + 4*5^(D-m) ∧ ∀ i < D, b^k/10^i%10 ≠ 0) →
  (∀ a d : ℕ, 0 < d → ∃ i < 99, 0 ∈ Nat.digits 10 (b^(a+d*i))) →
  ∃ T : ℕ, ∀ k ≥ T, 0 ∈ Nat.digits 10 (b^k)

/-- At greater depths only odd exponents survive, and from depth 7
only those with the indicated last residue modulo five survive. -/
def H2 : Prop :=
  ∀ b : ℕ, 1 < b → 2 ∣ b → ¬ 5 ∣ b → ¬ b^2 ≡ 1 [MOD 5^5] →
  ∀ m : ℕ, 5 ≤ m → m ≤ 16 → b^4 ≡ 1 [MOD 5^m] → ¬ b^4 ≡ 1 [MOD 5^(m+1)] →
  (∀ D K : ℕ, ∃ S : Finset ℕ, S.card = 4^(D-m) ∧ ∀ k ∈ S, max K D ≤ k ∧
     k < max K D + 4*5^(D-m) ∧ ∀ i < D, b^k/10^i%10 ≠ 0) →
  (∀ a d : ℕ, 0 < d → ∃ i < 99, 0 ∈ Nat.digits 10 (b^(a+d*i))) →
  ∃ T : ℕ, ∀ k ≥ T, k%2 = 1 → (7 ≤ m → b^k%5 = 2) → 0 ∈ Nat.digits 10 (b^k)

lemma genericFive165 (r y a n : ℕ) (hr : 1 < r) (unit : ¬5 ∣ r)
    (cls : 5 ∣ r-1) (vy : emultiplicity 5 (r-1) = y) :
    r^n ≡ 1 [MOD 5^(y+a)] ↔ 5^a ∣ n := by
  have e := Nat.emultiplicity_pow_sub_pow (by decide : Nat.Prime 5)
    (by decide) cls unit n
  rw [one_pow,vy] at e
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero n (Nat.zero_lt_of_lt hr).ne')), pow_dvd_iff_le_emultiplicity,
    e, Nat.cast_add, ENat.add_le_add_iff_left (ENat.natCast_ne_top y),
    pow_dvd_iff_le_emultiplicity]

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

lemma lowFive167 (x y m : ℕ) (cls : x ≡ y [MOD 5]) (unit : ¬ 5 ∣ y)
    (eq : x^4 ≡ y^4 [MOD 5^m]) : x ≡ y [MOD 5^m] := by
  have cl : (↑(5 : ℕ) : ℤ) ∣ (y:ℤ)-x := cls.dvd
  have nd : ¬ (↑(5 : ℕ) : ℤ) ∣ (y:ℤ) := by
    rwa [Int.natCast_dvd_natCast]
  rw [Nat.modEq_iff_dvd, Nat.cast_pow, pow_dvd_iff_le_emultiplicity]
  rw [Nat.modEq_iff_dvd, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    pow_dvd_iff_le_emultiplicity,
    Int.emultiplicity_pow_sub_pow (by decide : Nat.Prime 5) (by decide) cl nd 4,
    emultiplicity_eq_zero.mpr (by decide : ¬(5:ℕ) ∣ 4), add_zero] at eq
  exact eq

lemma same167 (d i x y : ℕ) (e : x ≡ y [MOD 10^d]) (hi : i < d) :
    x / 10^i % 10 = y / 10^i % 10 := by
  have div : 10^i * 10 ∣ 10^d := by rw [← pow_succ]; exact pow_dvd_pow _ hi
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y]
  exact congrArg (· / 10^i) (show x % (10^i * 10) = y % (10^i * 10) from e.of_dvd div)


lemma vanish168 (b k m : ℕ) (even : 2 ∣ b) (le : m ≤ k) :
    b^k ≡ 0 [MOD 2^m] :=
  Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow _ le).trans (pow_dvd_pow_of_dvd even _))

theorem period168 (b : ℕ) (pos : 1 < b) (even : 2 ∣ b) (unit : ¬5 ∣ b) :
    ∃ m : ℕ, 1 ≤ m ∧ b^4 ≡ 1 [MOD 5^m] ∧ ¬ b^4 ≡ 1 [MOD 5^(m+1)] ∧
      ∀ a t i j : ℕ, m+a ≤ t →
        (b^(t+4*i) ≡ b^(t+4*j) [MOD 10^(m+a)] ↔ i ≡ j [MOD 5^a]) := by
  let m := multiplicity 5 (b^4-1)
  have ht : 1 < b^4 := one_lt_pow₀ pos (by decide)
  have pr : Nat.Prime 5 := by decide
  have cop := pr.coprime_iff_not_dvd.mpr unit
  have div : 5 ∣ b^4-1 :=
    (Nat.ModEq.pow_card_sub_one_eq_one pr cop.symm).symm.dvd'
  have fin := Nat.finiteMultiplicity_iff.mpr ⟨pr.ne_one, Nat.sub_pos_of_lt ht⟩
  have eq (s : ℕ) : b^4 ≡ 1 [MOD 5^s] ↔ s ≤ m := by
    rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' ht.le,fin.pow_dvd_iff_le_multiplicity]
  refine ⟨m, fin.pow_dvd_iff_le_multiplicity.mp (by simpa using div),
    (eq _).mpr le_rfl, fun c => (Nat.not_succ_le_self m) ((eq _).mp c), ?_⟩
  intro a t i j high
  have test := genericFive165 (b^4) m a
  have eq5 := shiftPower165 (5^a) (5^(m+a)) (b^t) (b^4)
    (cop.pow _ _) (cop.pow _ _) (fun n => test n ht
      (pr.coprime_iff_not_dvd.mp (cop.pow_right 4)) div fin.emultiplicity_eq_multiplicity) i j
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add] at eq5
  rw [show (10:ℕ)^(m+a) = 2^(m+a)*5^(m+a) from mul_pow 2 5 _, ←
    Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)), eq5]
  exact and_iff_right ((vanish168 b _ _ even (by omega)).trans
    (vanish168 b _ _ even (by omega)).symm)

lemma special168 (b m : ℕ) (root : b^4 ≡ 1 [MOD 5^m]) (high : 5 ≤ m)
    (non : ¬ b^2 ≡ 1 [MOD 5^5]) : ∃ r < 4, b^r ≡ 2 [MOD 5] := by
  have check : ∀ i : Fin 5, i.val^4%5 = 1 → i.val^2%5 ≠ 1 → ∃ j : Fin 4,
      i.val^j.val%5 = 2 := by decide
  have rt : (b%5)^4%5 = 1 := by
    have e := root.of_dvd (dvd_pow_self 5 (show m ≠ 0 by omega))
    rw [Nat.ModEq,Nat.pow_mod] at e
    exact e
  have n2 : (b%5)^2%5 ≠ 1 := by
    intro h
    apply non
    apply lowFive167 _ 1 _
    · rw [Nat.ModEq,Nat.pow_mod]
      exact h
    · decide
    · rw [one_pow]
      have h' := root.pow 2
      rw [← pow_mul,one_pow] at h'
      rw [← pow_mul]
      exact h'.of_dvd (pow_dvd_pow _ high)
  obtain ⟨j,h⟩ := check ⟨b%5,Nat.mod_lt _ (by decide)⟩ rt n2
  exact ⟨j.val,j.isLt,by rw [Nat.ModEq,Nat.pow_mod];exact h⟩

lemma start168 (b m : ℕ) (even : 2 ∣ b) (root : b^4 ≡ 1 [MOD 5^m]) (small : m ≤ 16)
    (side : m ≤ 4 ∨ ¬ b^2 ≡ 1 [MOD 5^5]) :
    ∃ r < 4, ∀ T : ℕ, m ≤ r+4*T → ∀ i < m, b^(r+4*T)/10^i%10 ≠ 0 := by
  have key (r x L : ℕ) (bound : m ≤ L) (dx : 2^L ∣ x)
      (hx : b^r ≡ x [MOD 5^m]) (ok : ∀ i : Fin L, x/10^i.val%10 ≠ 0)
      (T : ℕ) (ht : m ≤ r+4*T) (i : ℕ) (hi : i < m) :
      b^(r+4*T)/10^i%10 ≠ 0 := by
    have eq : b^(r+4*T) ≡ x [MOD 10^m] := by
      rw [show (10:ℕ)^m = 2^m*5^m from mul_pow 2 5 _]
      apply (Nat.modEq_and_modEq_iff_modEq_mul
        (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5))).mp
      refine ⟨(vanish168 b _ _ even ht).trans (Nat.modEq_zero_iff_dvd.mpr
        ((pow_dvd_pow _ bound).trans dx)).symm,?_⟩
      rw [pow_add,pow_mul]
      exact ((root.pow T).mul_left (b^r)).trans (by rw [one_pow,mul_one];exact hx)
    rw [same167 _ _ _ _ eq hi]
    exact ok ⟨i,hi.trans_le bound⟩
  by_cases low : m ≤ 4
  · have eq : b^0 ≡ 9376 [MOD 5^m] := by
      rw [pow_zero]
      exact (by decide : 1 ≡ 9376 [MOD 5^4]).of_dvd (pow_dvd_pow _ low)
    exact ⟨0,by decide,key 0 9376 4 low (by decide) eq (by decide)⟩
  obtain ⟨r,hr,cls⟩ := special168 b m root (by omega) (side.resolve_left low)
  have eq : b^r ≡ 3263499879186432 [MOD 5^m] := by
    apply lowFive167 _ _ _ (cls.trans (by decide)) (by decide)
    rw [pow_right_comm]
    have big : 1 ≡ 3263499879186432^4 [MOD 5^16] := by decide +kernel
    exact (root.pow r).trans (by rw [one_pow];exact big.of_dvd (pow_dvd_pow _ small))
  exact ⟨r,hr,key _ _ 16 small (by decide) eq (by decide +kernel)⟩

lemma tailCheck168 (x m e n : ℕ) (hm : 1 ≤ m) (even : 2^m ∣ x)
    (test : x^e ≡ 1 [MOD 5^m]) (near : x^4 ≡ 1 [MOD 5^m]) (C : Fin n → ℕ)
    (table : ∀ r : Fin 5, r.val^e%5 = 1 → ∃ j : Fin n, C j %5 = r.val ∧ ¬5 ∣ C j ∧
      2^m ∣ C j ∧ (C j)^4 ≡ 1 [MOD 5^m] ∧ ∃ i : Fin m, C j/10^i.val%10 = 0) :
    ∃ i < m, x/10^i%10 = 0 := by
  have low : (x%5)^e%5 = 1 := by
    have h := test.of_dvd (dvd_pow_self _ (by omega : m ≠ 0))
    rw [Nat.ModEq, Nat.pow_mod] at h
    exact h
  obtain ⟨j, cls, unit, dj, hj, i, hi⟩ := table ⟨x%5, Nat.mod_lt _ (by decide)⟩ low
  have crt : x ≡ C j [MOD 10^m] := by
    rw [show (10:ℕ)^m = 2^m * 5^m from mul_pow 2 5 m]
    apply (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5))).mp
    exact ⟨(Nat.modEq_zero_iff_dvd.mpr even).trans (Nat.modEq_zero_iff_dvd.mpr dj).symm,
      lowFive167 _ _ _ cls.symm unit (near.trans hj.symm)⟩
  have dv : 10^i.val * 10 ∣ 10^m := by
    rw [← pow_succ]
    exact pow_dvd_pow _ i.isLt
  refine ⟨i.val, i.isLt, ?_⟩
  rw [← Nat.mod_mul_right_div_self] at hi ⊢
  exact (congrArg (· / 10^i.val)
    (show x % (10^i.val*10) = C j % (10^i.val*10) from crt.of_dvd dv)).trans hi

theorem tail168 (x : ℕ) (even : 2^17 ∣ x) (near : x^4 ≡ 1 [MOD 5^17]) :
    ∃ i < 17, x/10^i%10 = 0 := by
  exact tailCheck168 x 17 4 4 (by decide) even near near
    (fun j => [3263499879186432, 43740081787109376,
      56259918212890624, 96736500120813568].getD j.val 0) (by decide +kernel)

theorem tailShort168 (x : ℕ) (even : 2^5 ∣ x) (near : x^2 ≡ 1 [MOD 5^5]) :
    ∃ i < 5, x/10^i%10 = 0 := by
  have root : x^4 ≡ 1 [MOD 5^5] := by
    simpa only [← pow_mul, one_pow] using near.pow 2
  exact tailCheck168 x 5 2 2 (by decide) even near root
    (fun j => [9376, 90624].getD j.val 0) (by decide +kernel)

lemma display168 (b k m : ℕ) (hb : 10 ≤ b) (hk : m ≤ k)
    (hit : ∃ i < m, b^k/10^i%10 = 0) : 0 ∈ Nat.digits 10 (b^k) := by
  obtain ⟨i, hi, zero⟩ := hit
  have size : 10^i ≤ b^k := (Nat.pow_le_pow_right (by decide) (hi.le.trans hk)).trans
    (Nat.pow_le_pow_left hb _)
  have ix := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr size
  refine List.mem_iff_getElem.mpr ⟨i, ix, ?_⟩
  rw [← List.getD_eq_getElem _ 0 ix, Nat.getD_digits _ _ (by decide : 2 ≤ 10)]
  exact zero

theorem force168 (b k : ℕ) (even : 2 ∣ b) (near : b^4 ≡ 1 [MOD 5^17])
    (hk : 17 ≤ k) : 0 ∈ Nat.digits 10 (b^k) := by
  have hb : 10 ≤ b := by
    by_contra! h
    have check : ∀ j : Fin 10, 2 ∣ j.val → ¬ j.val^4 ≡ 1 [MOD 5^17] := by decide +kernel
    exact check ⟨b,h⟩ even near
  apply display168 b k 17 hb hk
  apply tail168 _ ((pow_dvd_pow _ hk).trans (pow_dvd_pow_of_dvd even _))
  rw [pow_right_comm]
  simpa only [one_pow] using near.pow k

theorem forceShort168 (b k : ℕ) (even : 2 ∣ b) (near : b^2 ≡ 1 [MOD 5^5])
    (hk : 5 ≤ k) : 0 ∈ Nat.digits 10 (b^k) := by
  have hb : 10 ≤ b := by
    by_contra! h
    have check : ∀ j : Fin 10, 2 ∣ j.val → ¬ j.val^2 ≡ 1 [MOD 5^5] := by decide +kernel
    exact check ⟨b,h⟩ even near
  apply display168 b k 5 hb hk
  apply tailShort168 _ ((pow_dvd_pow _ hk).trans (pow_dvd_pow_of_dvd even _))
  rw [pow_right_comm]
  simpa only [one_pow] using near.pow k

lemma offspring168 (b m k n : ℕ)
    (shift : ∀ a t i j : ℕ, m+a ≤ t →
      (b^(t+4*i) ≡ b^(t+4*j) [MOD 10^(m+a)] ↔ i ≡ j [MOD 5^a]))
    (large : m+n.succ ≤ k) (t : ℕ) :
    ∃ z ∈ range 5, ∀ j ∈ (range 5).erase z,
      b^(k+4*(t+j*5^n))/10^(m+n)%10 ≠ 0 := by
  let f (j : ℕ) := b^(k+4*(t+j*5^n))
  have low (j : ℕ) : f j ≡ b^(k+4*t) [MOD 10^(m+n)] := by
    unfold f
    rw [show k+4*(t+j*5^n) = k+4*t+4*(j*5^n) by ring]
    have h := (shift n (k+4*t) (j*5^n) 0 (by omega)).mpr
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
    simpa only [mul_zero,add_zero] using h
  by_cases bad : ∃ z ∈ range 5, f z/10^(m+n)%10 = 0
  · obtain ⟨z,hz,zero⟩ := bad
    refine ⟨z,hz,?_⟩
    intro j hj
    obtain ⟨ne,jr⟩ := mem_erase.mp hj
    change f j/10^(m+n)%10 ≠ 0
    intro zero'
    have h : f j ≡ f z [MOD 10^(m+n.succ)] := by
      have eq := (low j).trans (low z).symm
      rw [Nat.ModEq] at eq
      rw [Nat.add_succ, pow_succ, Nat.ModEq, Nat.mod_mul, Nat.mod_mul, zero', zero, eq]
    unfold f at h
    have step (i : ℕ) : k+4*(t+i*5^n) = k+4*t+4*(i*5^n) := by ring
    rw [step,step] at h
    have hit := (shift n.succ (k+4*t) (j*5^n) (z*5^n) (by omega)).mp h
    have small (i : ℕ) (hi : i ∈ range 5) : i*5^n < 5^n.succ := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) (by positivity)
    exact ne (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (5:ℕ)^n)
      (hit.eq_of_lt_of_lt (small _ jr) (small _ hz)))
  · exact ⟨0,by simp,fun j hj h => bad ⟨j,(mem_erase.mp hj).2,h⟩⟩

theorem many168 (b m k : ℕ)
    (shift : ∀ a t i j : ℕ, m+a ≤ t →
      (b^(t+4*i) ≡ b^(t+4*j) [MOD 10^(m+a)] ↔ i ≡ j [MOD 5^a]))
    (ok : ∀ i < m, b^k/10^i%10 ≠ 0) (n K : ℕ) (large : m+n ≤ k) :
    ∃ S : Finset ℕ, S.card = 4^n ∧ ∀ t ∈ S, K ≤ t ∧ t < K+5^n ∧
      ∀ i < m+n, b^(k+4*t)/10^i%10 ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨{K},by simp,?_⟩
    intro t ht
    obtain rfl := mem_singleton.mp ht
    refine ⟨le_rfl,by simp,fun i hi => ?_⟩
    have h := (shift 0 k t 0 large).mpr (Nat.modEq_zero_iff_dvd.mpr (by simp))
    simp only [mul_zero,add_zero] at h
    rw [same167 _ _ _ _ h hi]
    exact ok _ hi
  | succ n ih =>
    obtain ⟨S,count,valid⟩ := ih (by omega)
    choose z hz ext using offspring168 b m k n shift large
    let A (t : ℕ) := ((range 5).erase (z t)).image (fun j => t+j*5^n)
    have each (t : ℕ) : (A t).card = 4 := by
      unfold A
      rw [card_image_of_injOn,card_erase_of_mem (hz t),card_range]
      intro i _ j _ eq
      exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (5:ℕ)^n)
        (Nat.add_left_cancel eq)
    have dis : Set.PairwiseDisjoint (↑S : Set ℕ) A := by
      intro t ht v hv ne
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,eq⟩ := mem_image.mp hb
      obtain ⟨tl,th,_⟩ := valid t ht
      obtain ⟨vl,vh,_⟩ := valid v hv
      rcases lt_trichotomy i j with lt | rfl | gt
      · have d := Nat.mul_le_mul_right (5^n) (show i+1 ≤ j from lt)
        rw [add_mul,one_mul] at d
        omega
      · exact ne (Nat.add_right_cancel eq.symm)
      · have d := Nat.mul_le_mul_right (5^n) (show j+1 ≤ i from gt)
        rw [add_mul,one_mul] at d
        omega
    refine ⟨S.biUnion A,?_,?_⟩
    · rw [card_biUnion dis]
      simp only [each,sum_const,count,smul_eq_mul,pow_succ]
    intro a ha
    obtain ⟨t,ht,at'⟩ := mem_biUnion.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp at'
    obtain ⟨lo,hi,good⟩ := valid t ht
    have jlt := mem_range.mp (mem_erase.mp hj).2
    have d := Nat.mul_le_mul_right (5^n) (show j+1 ≤ 5 from jlt)
    rw [add_mul,one_mul,← pow_succ'] at d
    refine ⟨by omega,by omega,fun i h => ?_⟩
    by_cases last : i = m+n
    · subst i
      exact ext t j hj
    have e : b^(k+4*(t+j*5^n)) ≡ b^(k+4*t) [MOD 10^(m+n)] := by
      rw [show k+4*(t+j*5^n) = k+4*t+4*(j*5^n) by ring]
      have h := (shift n (k+4*t) (j*5^n) 0 (by omega)).mpr
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
      simpa only [mul_zero,add_zero] using h
    rw [same167 _ _ _ _ e (by omega)]
    exact good _ (by omega)

theorem plentiful168 (b m D K : ℕ) (even : 2 ∣ b)
    (root : b^4 ≡ 1 [MOD 5^m])
    (shift : ∀ a t i j : ℕ, m+a ≤ t →
      (b^(t+4*i) ≡ b^(t+4*j) [MOD 10^(m+a)] ↔ i ≡ j [MOD 5^a]))
    (free : ¬ ((5 ≤ D ∧ b^2 ≡ 1 [MOD 5^5]) ∨ (17 ≤ D ∧ b^4 ≡ 1 [MOD 5^17]))) :
    ∃ S : Finset ℕ, S.card = 4^(D-m) ∧ ∀ k ∈ S, max K D ≤ k ∧
      k < max K D + 4*5^(D-m) ∧ ∀ i < D, b^k/10^i%10 ≠ 0 := by
  have sm : min m D ≤ 16 := by
    by_contra! h
    exact free (.inr ⟨by omega, root.of_dvd (pow_dvd_pow _ (by omega))⟩)
  have cond : min m D ≤ 4 ∨ ¬ b^2 ≡ 1 [MOD 5^5] := by
    by_cases h : min m D ≤ 4
    · exact .inl h
    exact .inr (fun bad => free (.inl ⟨by omega,bad⟩))
  obtain ⟨r,hr,h⟩ := start168 b (min m D) even
    (root.of_dvd (pow_dvd_pow _ (min_le_left _ _))) sm cond
  let T := (max K D+3-r)/4
  let k := r+4*T
  have hk : max K D ≤ k ∧ k < max K D + 4 := by unfold k T; omega
  have ok : ∀ i < min m D, b^k/10^i%10 ≠ 0 := h T (by change min m D ≤ k; omega)
  rcases le_total D m with low | high
  · rw [min_eq_right low] at ok
    rw [Nat.sub_eq_zero_of_le low,pow_zero,pow_zero,mul_one]
    exact ⟨{k},by simp,fun x hx => by
      rw [Finset.mem_singleton] at hx
      exact hx.symm ▸ (show max K D ≤ k ∧ k < max K D + 4 ∧ ∀ i < D, b^k/10^i%10 ≠ 0 from
        ⟨hk.1,hk.2,ok⟩)⟩
  rw [min_eq_left high] at ok
  obtain ⟨s,size,good⟩ := many168 b m k shift ok (D-m) 0 (by omega)
  let f (t : ℕ) := k+4*t
  have inj : Function.Injective f := by intro x y he; change k+4*x = k+4*y at he; omega
  refine ⟨s.image f,(Finset.card_image_of_injective s inj).trans size,?_⟩
  intro x hx
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨_,lt,pass⟩ := good t ht
  rw [Nat.add_sub_of_le high] at pass
  exact ⟨by unfold f; omega,by unfold f; omega,pass⟩

theorem criterion168 (b D : ℕ) (pos : 1 < b) (even : 2 ∣ b) (unit : ¬5 ∣ b) :
    (∃ K : ℕ, ∀ k ≥ K, ∃ i < D, b^k/10^i%10 = 0) ↔
      (5 ≤ D ∧ b^2 ≡ 1 [MOD 5^5]) ∨ (17 ≤ D ∧ b^4 ≡ 1 [MOD 5^17]) := by
  constructor
  · rintro ⟨K,bad⟩
    by_contra free
    obtain ⟨m,_,root,_,shift⟩ := period168 b pos even unit
    obtain ⟨S,sz,good⟩ := plentiful168 b m D K even root shift free
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (by rw [sz]; positivity : 0 < S.card)
    obtain ⟨lo,_,safe⟩ := good k hk
    obtain ⟨i,hi,z⟩ := bad k (by omega)
    exact safe i hi z
  · rintro (⟨hs,near⟩ | ⟨hl,near⟩)
    · refine ⟨5, fun k hk => ?_⟩
      have h : (b^k)^2 ≡ 1 [MOD 5^5] := by
        rw [pow_right_comm]
        simpa only [one_pow] using near.pow k
      obtain ⟨i,hi,z⟩ := tailShort168 _ (Nat.modEq_zero_iff_dvd.mp (vanish168 b k 5 even hk)) h
      exact ⟨i,hi.trans_le hs,z⟩
    · refine ⟨17, fun k hk => ?_⟩
      have h : (b^k)^4 ≡ 1 [MOD 5^17] := by
        rw [pow_right_comm]
        simpa only [one_pow] using near.pow k
      obtain ⟨i,hi,z⟩ := tail168 _ (Nat.modEq_zero_iff_dvd.mp (vanish168 b k 17 even hk)) h
      exact ⟨i,hi.trans_le hl,z⟩

theorem narrow168 (b m k : ℕ) (even : 2 ∣ b) (root : b^4 ≡ 1 [MOD 5^m])
    (hm : 5 ≤ m) (hk : 7 ≤ k) (clear : 0 ∉ Nat.digits 10 (b^k)) :
    k%2 = 1 ∧ (7 ≤ m → b^k%5 = 2) := by
  have sm : b^4 ≡ 1 [MOD 5^5] := root.of_dvd (pow_dvd_pow _ hm)
  have size : 10 ≤ b := by
    by_contra! h
    have check : ∀ i : Fin 10, 2 ∣ i.val → ¬ i.val^4 ≡ 1 [MOD 5^5] := by decide
    exact check ⟨b,h⟩ even sm
  constructor
  · by_contra bad
    have h : (b^k)^2 ≡ 1 [MOD 5^5] := by
      rw [← pow_mul,show k*2 = 4*(k/2) by omega,pow_mul]
      simpa only [one_pow] using sm.pow (k/2)
    exact clear (display168 b k 5 size (by omega)
      (tailShort168 _ ((pow_dvd_pow _ (by omega : 5 ≤ k)).trans (pow_dvd_pow_of_dvd even _)) h))
  intro deep
  by_contra fail
  let x := b^k
  have dx : 2^7 ∣ x := (pow_dvd_pow _ hk).trans (pow_dvd_pow_of_dvd even _)
  have hx : x^4 ≡ 1 [MOD 5^7] := by
    unfold x
    rw [pow_right_comm]
    simpa only [one_pow] using (root.of_dvd (pow_dvd_pow _ deep)).pow k
  let C (j : Fin 3) : ℕ := [7109376,2890624,813568].getD j.val 0
  have check : ∀ i : Fin 5, i.val^4%5 = 1 → i.val ≠ 2 → ∃ j : Fin 3,
      C j % 5 = i.val ∧ ¬ 5 ∣ C j ∧ 2^7 ∣ C j ∧ (C j)^4 ≡ 1 [MOD 5^7] ∧
      ∃ s : Fin 7, C j / 10^s.val % 10 = 0 := by decide +kernel
  have rt : (x%5)^4%5 = 1 := by
    have h := hx.of_dvd (by decide : 5 ∣ 5^7)
    rw [Nat.ModEq,Nat.pow_mod] at h
    exact h
  obtain ⟨j,cls,hj,div,test,s,zero⟩ :=
    check ⟨x%5,Nat.mod_lt _ (by decide)⟩ rt fail
  have eq : x ≡ C j [MOD 10^7] := by
    rw [show (10:ℕ)^7 = 2^7*5^7 by decide]
    apply (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5))).mp
    exact ⟨(Nat.modEq_zero_iff_dvd.mpr dx).trans (Nat.modEq_zero_iff_dvd.mpr div).symm,
      lowFive167 _ _ _ cls.symm hj (hx.trans test.symm)⟩
  exact clear (display168 b k 7 size hk
    ⟨s.val,s.isLt,(same167 _ _ _ _ eq s.isLt).trans zero⟩)

theorem classes168 (b : ℕ) :
    (b^2 ≡ 1 [MOD 5^5] ↔ b%3125=1 ∨ b%3125=3124) ∧
    (b^4 ≡ 1 [MOD 5^17] ∧ ¬ b^2 ≡ 1 [MOD 5^5] ↔
      b%762939453125=407838170807 ∨ b%762939453125=355101282318) := by
  have lift (m y : ℕ) (p : b^4 ≡ 1 [MOD 5^m]) (cls : b%5 = y%5)
      (unit : ¬5 ∣ y) (rt : y^4 ≡ 1 [MOD 5^m]) (lt : y < 5^m) : b%5^m = y :=
    Eq.trans (lowFive167 b y m cls unit (p.trans rt.symm)) (Nat.mod_eq_of_lt lt)
  have pair : b^2 ≡ 1 [MOD 5^5] ↔ b%3125=1 ∨ b%3125=3124 := by
    constructor
    · intro p
      have root : b^4 ≡ 1 [MOD 5^5] := by
        simpa only [← pow_mul, one_pow] using p.pow 2
      have r := p.of_dvd (by decide : 5 ∣ 5^5)
      rw [Nat.ModEq, Nat.pow_mod] at r
      have test : ∀ x : Fin 5, x.val^2%5 = 1 → x.val = 1 ∨ x.val = 4 := by decide
      rcases test ⟨b%5, Nat.mod_lt _ (by decide)⟩ r with h|h
      · exact Or.inl (lift 5 1 root h (by decide) (by decide) (by decide))
      · exact Or.inr (lift 5 3124 root h (by decide) (by decide) (by decide))
    · intro h
      rw [Nat.ModEq, Nat.pow_mod]
      change (b%3125)^2%3125 = 1
      rcases h with h|h <;> rw [h]
  refine ⟨pair, ?_, ?_⟩
  · rintro ⟨p, np⟩
    have low := p.of_dvd (by decide : 5^5 ∣ 5^17)
    have h1 : b%5 ≠ 1 := fun h =>
      np (pair.mpr (Or.inl (lift 5 1 low h (by decide) (by decide) (by decide))))
    have h4 : b%5 ≠ 4 := fun h =>
      np (pair.mpr (Or.inr (lift 5 3124 low h (by decide) (by decide) (by decide))))
    have h0 : b%5 ≠ 0 := by
      intro h
      have r := p.of_dvd (by decide : 5 ∣ 5^17)
      rw [Nat.ModEq, Nat.pow_mod, h] at r
      exact (by decide : ¬ ((0:ℕ)^4%5 = 1%5)) r
    rcases (show b%5 = 2 ∨ b%5 = 3 by omega) with h|h
    · exact Or.inl (lift 17 407838170807 p h (by decide) (by decide) (by decide))
    · exact Or.inr (lift 17 355101282318 p h (by decide) (by decide) (by decide))
  · intro h
    rw [pair, Nat.ModEq, Nat.pow_mod]
    change (b%762939453125)^4%762939453125 = 1 ∧ ¬(b%3125=1 ∨ b%3125=3124)
    rw [← Nat.mod_mod_of_dvd b (by decide : 3125 ∣ 762939453125)]
    rcases h with h|h <;> rw [h] <;> decide

theorem example168 : 28126^2 ≡ 1 [MOD 5^5] ∧ 0 ∉ Nat.digits 10 (28126^4) := by
  refine ⟨by decide, ?_⟩
  have check : ∀ i : Fin 18, 28126^4 / 10^i.val%10 ≠ 0 := by decide +kernel
  intro h
  obtain ⟨i, hi, hz⟩ := List.mem_iff_getElem.mp h
  have len := (Nat.digits_length_le_iff (by decide : 1 < 10) (28126^4)).mpr
    (by decide : (28126:ℕ)^4 < 10^18)
  apply check ⟨i, hi.trans_le len⟩
  change 28126^4 / 10^i%10 = 0
  rw [← Nat.getD_digits _ _ (by decide : 2 ≤ 10), List.getD_eq_getElem _ 0 hi, hz]

lemma fastGap168 (m : ℕ) (f : ℕ → ℕ)
    (div : ∀ i, 2^(m+2) ∣ f i)
    (same : ∀ i, f i ≡ f 0 [MOD 5^m])
    (sep : ∀ i < 25, ∀ j < 25, f i ≡ f j [MOD 5^(m+2)] → i = j) :
    ∃ i < 24, f i % 10^(m+2) < 10^(m+1) := by
  let B := 2^(m+2)*5^m
  have bp : 0 < B := by unfold B; positivity
  have shape : 10^(m+2) = 25*B := by
    change (2*5)^(m+2) = 5^2*(2^(m+2)*5^m)
    rw [mul_pow, pow_add 5 m 2]
    ring
  have short : 2*B ≤ 10^(m+1) := by
    have e : B = 4*10^m := by
      change 2^(m+2)*5^m = 2^2*(2*5)^m
      rw [mul_pow, pow_add]
      ring
    rw [e, pow_succ]
    omega
  let h (i : ℕ) := f i % 10^(m+2)
  have res (i : ℕ) : h i ≡ f 0 [MOD B] := by
    have d : B ∣ 10^(m+2) := by rw [shape]; exact dvd_mul_left _ _
    apply ((Nat.mod_modEq _ _).of_dvd d).trans
    apply (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5))).mp
    exact ⟨(Nat.modEq_zero_iff_dvd.mpr (div i)).trans
      (Nat.modEq_zero_iff_dvd.mpr (div 0)).symm, same i⟩
  let g (i : Fin 25) : Fin 25 := ⟨h i / B, (Nat.div_lt_iff_lt_mul bp).mpr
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
    exact Nat.ModEq.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ (10:ℕ)) (m+2)) eq
  have sur := Finite.surjective_of_injective inj
  obtain ⟨i, hi⟩ := sur 0
  obtain ⟨j, hj⟩ := sur 1
  have qi : h i / B = 0 := congrArg Fin.val hi
  have qj : h j / B = 1 := congrArg Fin.val hj
  have diff : i.val ≠ j.val := by
    intro he
    rw [he] at qi
    omega
  by_cases sm : i.val < 24
  · exact ⟨i, sm, ((Nat.div_lt_iff_lt_mul bp).mp
      (show h i / B < 2 by omega)).trans_le short⟩
  · exact ⟨j, by omega, ((Nat.div_lt_iff_lt_mul bp).mp
      (show h j / B < 2 by omega)).trans_le short⟩

lemma fastLift168 (b d t : ℕ) (pos : 1 < b) (even : 2 ∣ b) (unit : ¬5 ∣ b)
    (hd : 0 < d) (far : ¬ b^4 ≡ 1 [MOD 5^17]) (ht : 6*d ≤ t)
    (ht2 : (d=1 ∨ d=2) → b^4 ≡ 1 [MOD 5^5] → 18 ≤ t) (extra : b=2 → 7 ≤ t) :
    ∃ m : ℕ, m+2 ≤ t ∧ 10^(m+1) ≤ b^t ∧
      (b^4)^d ≡ 1 [MOD 5^m] ∧
      ∀ n : ℕ, ((b^4)^d)^n ≡ 1 [MOD 5^(m+2)] ↔ 25 ∣ n := by
  have pr : Nat.Prime 5 := by decide
  have ht4 : 1 < b^4 := one_lt_pow₀ pos (by decide)
  have big : 1 < (b^4)^d := one_lt_pow₀ ht4 hd.ne'
  have nod : ¬ 5 ∣ b^4 := fun h => unit (pr.dvd_of_dvd_pow h)
  have dv : 5 ∣ b^4-1 :=
    (Nat.ModEq.pow_card_sub_one_eq_one pr (pr.coprime_iff_not_dvd.mpr unit).symm).symm.dvd'
  let y := multiplicity 5 (b^4-1)
  let z := multiplicity 5 d
  have fy := Nat.finiteMultiplicity_iff.mpr ⟨pr.ne_one, Nat.sub_pos_of_lt ht4⟩
  have fz := Nat.finiteMultiplicity_iff.mpr ⟨pr.ne_one, hd⟩
  have root (u : ℕ) (le : u ≤ y) : b^4 ≡ 1 [MOD 5^u] :=
    ((Nat.modEq_iff_dvd' ht4.le).mpr (fy.pow_dvd_iff_le_multiplicity.mpr le)).symm
  have le : y ≤ 16 := by
    by_contra! h
    exact far (root 17 h)
  have dz : 5^z ≤ d := Nat.le_of_dvd hd (fz.pow_dvd_iff_le_multiplicity.mpr le_rfl)
  have small : z < d := (z.lt_pow_self pr.one_lt).trans_le dz
  have vy : 1 ≤ y := fy.pow_dvd_iff_le_multiplicity.mp (by simpa using dv)
  let m := y+z
  have cap : m+2 ≤ t := by
    unfold m
    by_cases h : d ≤ 3
    · have zero : z = 0 := by
        by_contra! hn
        have lo := Nat.pow_le_pow_right (by decide : 0 < 5) (show 1 ≤ z by omega)
        rw [pow_one] at lo
        omega
      by_cases sh : d=1 ∨ d=2
      · by_cases near : 5 ≤ y
        · have := ht2 sh (root 5 near)
          omega
        · omega
      · omega
    · omega
  have showLength : 10^(m+1) ≤ b^t := by
    by_cases large : 10 ≤ b
    · exact (Nat.pow_le_pow_right (by decide : 0 < 10) (show m+1 ≤ t by omega)).trans
        (Nat.pow_le_pow_left large t)
    have tiny : y ≤ 1 := by
      have check : ∀ i : Fin 10, 2 ∣ i.val → ¬ i.val^4 ≡ 1 [MOD 5^2] := by decide +kernel
      by_contra! h
      exact check ⟨b, by omega⟩ even (root 2 h)
    have md : m ≤ d := by unfold m; omega
    by_cases two : b=2
    · have h7 := extra two
      have square : (10^(m+1))^2 ≤ (b^t)^2 := by
        calc
          _ = (10^2)^(m+1) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
          _ ≤ (b^7)^(m+1) := Nat.pow_le_pow_left (by rw [two]; decide) _
          _ ≤ (b^t)^2 := by
            rw [← pow_mul, ← pow_mul]
            exact Nat.pow_le_pow_right (by omega) (by omega)
      by_contra! h
      exact square.not_gt (Nat.pow_lt_pow_left h (by decide))
    · calc
        _ ≤ 10^(2*d) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (10^2)^d := pow_mul _ _ _
        _ ≤ (b^6)^d := Nat.pow_le_pow_left
          ((by decide : 10^2 ≤ (3:ℕ)^6).trans (Nat.pow_le_pow_left (by omega : 3 ≤ b) _)) _
        _ ≤ b^t := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) ht
  have vm : emultiplicity 5 ((b^4)^d-1) = m := by
    have h := Nat.emultiplicity_pow_sub_pow pr (by decide) dv nod d
    rw [one_pow, fy.emultiplicity_eq_multiplicity, fz.emultiplicity_eq_multiplicity,
      ← Nat.cast_add] at h
    exact h
  have dm : 5^m ∣ (b^4)^d-1 := by rw [pow_dvd_iff_le_emultiplicity, vm]
  have ds : 5 ∣ (b^4)^d-1 := (dvd_pow_self 5 (show m ≠ 0 by unfold m; omega)).trans dm
  exact ⟨m, cap, showLength, ((Nat.modEq_iff_dvd' big.le).mpr dm).symm,
    fun n => genericFive165 _ m 2 n big (fun h => nod (pr.dvd_of_dvd_pow h)) ds vm⟩

lemma fastWindow168 (b d t : ℕ) (pos : 1 < b) (even : 2 ∣ b) (unit : ¬5 ∣ b)
    (hd : 0 < d) (far : ¬ b^4 ≡ 1 [MOD 5^17]) (ht : 6*d ≤ t)
    (ht2 : (d=1 ∨ d=2) → b^4 ≡ 1 [MOD 5^5] → 18 ≤ t) (extra : b=2 → 7 ≤ t) :
    ∃ i < 24, 0 ∈ Nat.digits 10 (b^(t+4*d*i)) := by
  obtain ⟨m, cap, low, base, test⟩ := fastLift168 b d t pos even unit hd far ht ht2 extra
  let f (i : ℕ) := b^(t+4*d*i)
  have form (i : ℕ) : f i = b^t*((b^4)^d)^i := by
    unfold f
    rw [← pow_mul, ← pow_mul, ← pow_add, mul_assoc 4 d i]
  have dv (i : ℕ) : 2^(m+2) ∣ f i := by
    apply (pow_dvd_pow_of_dvd even _).trans
    apply pow_dvd_pow
    nlinarith
  have same (i : ℕ) : f i ≡ f 0 [MOD 5^m] := by
    rw [form i, form 0, pow_zero]
    simpa only [one_pow] using (base.pow i).mul_left (b^(t))
  have sep (i : ℕ) (hi : i < 25) (j : ℕ) (hj : j < 25)
      (e : f i ≡ f j [MOD 5^(m+2)]) : i = j := by
    rw [form i, form j] at e
    have cp := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr unit
    have eq := (shiftPower165 25 (5^(m+2)) (b^(t)) ((b^4)^d)
      (Nat.Coprime.pow _ _ cp) (((cp.pow_right 4).pow_right d).pow_left _) test i j).mp e
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at eq
  obtain ⟨i, hi, h⟩ := fastGap168 m f dv same sep
  have shown : 10^(m+1) ≤ f i := low.trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right t (4*d*i)))
  have len : m+1 < (Nat.digits 10 (f i)).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr shown
  refine ⟨i, hi, List.mem_iff_getElem.mpr ⟨m+1, len, ?_⟩⟩
  rw [← List.getD_eq_getElem _ 0 len, Nat.getD_digits _ _ (by decide : 2 ≤ 10),
    ← Nat.mod_mul_right_div_self, ← pow_succ]
  exact Nat.div_eq_of_lt h

theorem fast168 (b a d : ℕ) (pos : 1 < b) (even : 2 ∣ b) (unit : ¬5 ∣ b) (hd : 0 < d) :
    ∃ i < 99, 0 ∈ Nat.digits 10 (b^(a+d*i)) := by
  by_cases near : b^4 ≡ 1 [MOD 5^17]
  · exact ⟨17, by decide, force168 b _ even near (by nlinarith)⟩
  by_cases pair : d=2
  · subst d
    obtain ⟨i, hi, hit⟩ := fastWindow168 b 1 (a+18) pos even unit (by decide) near
      (by omega) (by intros; omega) (by intros; omega)
    refine ⟨9+2*i, by omega, ?_⟩
    rwa [show a+2*(9+2*i) = a+18+4*1*i by omega]
  by_cases close : d=1 ∧ b^4 ≡ 1 [MOD 5^5]
  · obtain ⟨rfl, root⟩ := close
    have h := forceShort168 (b^2) ((a+10+a%2)/2)
      (even.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)))
      (by rw [← pow_mul]; exact root) (by omega)
    rw [← pow_mul] at h
    refine ⟨10+a%2, by omega, ?_⟩
    rwa [show a+1*(10+a%2) = 2*((a+10+a%2)/2) by omega]
  by_cases tiny : b=2 ∧ a+6*d < 7
  · obtain ⟨rfl, h⟩ := tiny
    have ha : a=0 := by omega
    have he : d=1 := by omega
    subst a d
    exact ⟨10, by decide, by decide +kernel⟩
  obtain ⟨i, hi, hit⟩ := fastWindow168 b d (a+6*d) pos even unit hd near
    (by omega) (fun u v => (close ⟨by omega, v⟩).elim) (by omega)
  refine ⟨6+4*i, by omega, ?_⟩
  rwa [show a+d*(6+4*i) = a+6*d+4*d*i by ring]


theorem main : H1 → H2 → OMA.R_oeis_a020665_R1.H2 := by
  intro shallow deep b pos evenMod h5 _
  have even := Nat.dvd_of_mod_eq_zero evenMod
  have unit : ¬ 5 ∣ b := fun h => h5 (Nat.mod_eq_zero_of_dvd h)
  suffices ∃ T : ℕ, ∀ k ≥ T, 0 ∈ Nat.digits 10 (b^k) by
    obtain ⟨T,hit⟩ := this
    apply (Set.finite_Iio T).subset
    intro k ok
    exact lt_of_not_ge (fun h => ok 0 (hit k h) rfl)
  by_cases near : b^2 ≡ 1 [MOD 5^5]
  · exact ⟨5,fun k => forceShort168 b k even near⟩
  by_cases high : b^4 ≡ 1 [MOD 5^17]
  · exact ⟨17,fun k => force168 b k even high⟩
  obtain ⟨m,hm,p,q,shift⟩ := period168 b pos even unit
  have cap : m ≤ 16 := by
    by_contra! h
    exact high (p.of_dvd (pow_dvd_pow _ (by omega)))
  have many := fun D K => plentiful168 b m D K even p shift
    (by rintro (⟨_,h⟩ | ⟨_,h⟩); exact near h; exact high h)
  have gaps := fun a d => fast168 b a d pos even unit
  by_cases low : m ≤ 4
  · exact shallow b pos even unit m hm low p q many gaps
  obtain ⟨T,hit⟩ := deep b pos even unit near m (by omega) cap p q many gaps
  refine ⟨max 7 T,fun k hk => ?_⟩
  by_contra ok
  have res := narrow168 b m k even p (by omega) (by omega) ok
  exact ok (hit k (by omega) res.1 res.2)

end OMA.R_oeis_a020665_R1_H2_R1
