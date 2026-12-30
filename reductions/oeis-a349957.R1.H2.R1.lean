import OMAReductions.R_oeis_a349957_R1

-- Reduction oeis-a349957.R1.H2.R1 of step oeis-a349957.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a349957_R1_H2_R1

open OMA.S_oeis_a349957
open scoped Classical

-- Set r = n - x^4. For w = 0 the residual is 60r - 11. For w = 1 divide the
-- equation by four to get 15r - 44. The lemma criterion below gives the exact
-- test for either residual using congruences and primes with odd valuation.
--
-- H1 asks for a prime first residual, a second residual passing its test,
-- or enough shifts passing the first test up to the cutoff p^2 ≤ 30n.
def H1 : Prop := ∀ n : ℕ, 10000 < n →
    (∃ x : ℕ, x ^ 4 < n ∧ (60 * (n - x ^ 4) - 11).Prime) ∨
    (∃ x : ℕ, 3 ≤ n - x ^ 4 ∧ (n - x ^ 4) % 4 ≠ 2 ∧
      ∀ p : ℕ, p.Prime → p ^ 2 ≤ 15 * n → Odd ((15 * (n - x ^ 4) - 44).factorization p) →
        (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ))) ∨
    (let X := Nat.sqrt (Nat.sqrt (n - 1))
     (X + 1) / Nat.log 2 X < ((Finset.range n).filter fun x => x ^ 4 < n ∧
      ∀ p : ℕ, p.Prime → p ^ 2 ≤ 30 * n → Odd ((60 * (n - x ^ 4) - 11).factorization p) →
        (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ))).card)

-- H2 bounds the number of distinct primes above the cutoff that divide a
-- first residual and are smaller than its square root. Here X is the fourth
-- root of n - 1 rounded down. Both divisions and the base-two logarithm are integral.
def H2 : Prop := ∀ n : ℕ, 10000 < n →
    let X := Nat.sqrt (Nat.sqrt (n - 1))
    ((Finset.range (60 * n)).filter fun p => p.Prime ∧ 30 * n < p ^ 2 ∧
      ¬(p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)) ∧
      ∃ x : ℕ, x ^ 4 < n ∧ p ^ 2 < 60 * (n - x ^ 4) - 11 ∧ p ∣ 60 * (n - x ^ 4) - 11).card ≤ (X + 1) / Nat.log 2 X

-- The rectangular pigeonhole argument for w = 0 was suggested in the earlier
-- desk note. We use it on both odd squarefree cores, including the case
-- where the original squarefree part is twice an odd number.
-- uses note #2930986
lemma boxBounds (m : ℕ) (hm : 0 < m) :
    let X := Nat.sqrt (4 * m)
    let Y := Nat.sqrt (m/4)
    m < (X + 1) * (Y + 1) ∧ X ^ 2 + 15 * Y ^ 2 < 8 * m := by
  intro X Y
  have hx : 4 * m < (X + 1) ^ 2 := by simpa [sq, X] using Nat.lt_succ_sqrt (4 * m)
  have hy : m < 4 * (Y + 1) ^ 2 := by
    have h : m/4 < (Y + 1) ^ 2 := by simpa [sq, Y] using Nat.lt_succ_sqrt (m/4)
    omega
  constructor
  · apply (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp
    have he := Nat.mul_lt_mul_of_lt_of_lt hx hy
    rw [mul_pow]
    nlinarith
  · have sx : X ^ 2 ≤ 4 * m := by simpa [sq, X] using Nat.sqrt_le (4 * m)
    have sy : Y ^ 2 ≤ m/4 := by simpa [sq, Y] using Nat.sqrt_le (m/4)
    omega

-- Two equal residues in the box give a nonzero norm divisible by m and below 8m.
lemma shortNorm {m : ℕ} (hm : 0 < m) (r : ZMod m) (hr : r ^ 2 + 15 = 0) :
    ∃ a b k : ℕ, 0 < k ∧ k < 8 ∧ a ^ 2 + 15 * b ^ 2 = m * k := by
  let X := Nat.sqrt (4 * m)
  let Y := Nat.sqrt (m/4)
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨hcard, hbound⟩ := boxBounds m hm
  let f : Fin (X + 1) × Fin (Y + 1) → ZMod m := fun p => p.1.val - r * p.2.val
  obtain ⟨p, q, hpq, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hcard)
  let a := (p.1.val : ℤ) - q.1.val
  let b := (p.2.val : ℤ) - q.2.val
  have hab : (a : ZMod m) = r * (b : ZMod m) := by
    dsimp [a, b]
    push_cast
    dsimp [f] at hf
    linear_combination hf
  have hd : (m : ℤ) ∣ a ^ 2 + 15 * b ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hab]
    linear_combination (b : ZMod m) ^ 2 * hr
  have hn : m ∣ a.natAbs ^ 2 + 15 * b.natAbs ^ 2 := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    simpa only [sq_abs] using hd
  obtain ⟨k, hk⟩ := hn
  have hp : 0 < a.natAbs ^ 2 + 15 * b.natAbs ^ 2 := by
    by_cases ha : a.natAbs = 0
    · have hb : b.natAbs ≠ 0 := by
        intro hb
        apply hpq
        dsimp [a] at ha
        dsimp [b] at hb
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      positivity
    · positivity
  have hx : a.natAbs ≤ X := by dsimp [a]; omega
  have hy : b.natAbs ≤ Y := by dsimp [b]; omega
  refine ⟨a.natAbs, b.natAbs, k, Nat.pos_of_mul_pos_left (hk ▸ hp), ?_, hk⟩
  apply Nat.lt_of_mul_lt_mul_left (a := m)
  rw [← hk, mul_comm m 8]
  apply lt_of_le_of_lt _ hbound
  change _ ≤ X ^ 2 + 15 * Y ^ 2
  gcongr

lemma oddNormInfo (a b : ℕ) :
    (a ^ 2 + 15 * b ^ 2) % 4 ≠ 2 ∧
    ((a ^ 2 + 15 * b ^ 2) % 8 = 4 → a % 2 = 0 ∧ b % 2 = 0) := by
  have ht : ∀ x y : Fin 8, ((x.val ^ 2 + 15 * y.val ^ 2) % 8) % 4 ≠ 2 ∧
      ((x.val ^ 2 + 15 * y.val ^ 2) % 8 = 4 → x.val % 2 = 0 ∧ y.val % 2 = 0) := by decide
  have hh := ht ⟨a % 8, by omega⟩ ⟨b % 8, by omega⟩
  dsimp only at hh
  have hq : (a ^ 2 + 15 * b ^ 2) % 8 = ((a % 8) ^ 2 + 15 * (b % 8) ^ 2) % 8 := by
    simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [← hq] at hh
  omega

lemma smallFactors (m a b k : ℕ) (ho : m % 2 = 1) (lo : 0 < k) (hi : k < 8)
    (he : a ^ 2 + 15 * b ^ 2 = m * k) :
    ((m % 15 = 1 ∨ m % 15 = 4) → k = 1 ∨ k = 4) ∧
    ((m % 15 = 2 ∨ m % 15 = 8) → k = 3 ∨ k = 5) := by
  have h4 := (oddNormInfo a b).1
  rw [he, Nat.mul_mod] at h4
  have hc : (m % 15 * k) % 15 = (a % 15) ^ 2 % 15 := by
    calc
      _ = m * k % 15 := by simp only [Nat.mul_mod, Nat.mod_mod]
      _ = _ := by rw [← he]; simp [sq, Nat.add_mod, Nat.mul_mod]
  have hs : ∀ x : Fin 15, x.val ^ 2 % 15 = 0 ∨ x.val ^ 2 % 15 = 1 ∨ x.val ^ 2 % 15 = 4 ∨
      x.val ^ 2 % 15 = 6 ∨ x.val ^ 2 % 15 = 9 ∨ x.val ^ 2 % 15 = 10 := by decide
  have h := hs ⟨a % 15, by omega⟩
  dsimp only at h
  rw [← hc] at h
  have hodd : m % 4 = 1 ∨ m % 4 = 3 := by omega
  constructor <;> rintro (h1|h1) <;> rw [h1] at h <;>
    rcases hodd with h2|h2 <;> rw [h2] at h4 <;> omega

-- The multipliers 1 and 4 yield m directly. For 3 and 5 first represent m by
-- 3x^2 + 5y^2, then use (3x + 5y)^2 + 15(x - y)^2 = 8m.
lemma normOfRoot (m : ℕ) (ho : m % 2 = 1) (r : ZMod m) (hr : r ^ 2 + 15 = 0) :
    ((m % 15 = 1 ∨ m % 15 = 4) → ∃ a b : ℕ, a ^ 2 + 15 * b ^ 2 = m) ∧
    ((m % 15 = 2 ∨ m % 15 = 8) → ∃ a b : ℕ, a ^ 2 + 15 * b ^ 2 = 8 * m) := by
  obtain ⟨a, b, k, hl, hh, he⟩ := shortNorm (by omega : 0 < m) r hr
  obtain ⟨h₁, h₂⟩ := smallFactors m a b k ho hl hh he
  constructor
  · intro hm
    rcases h₁ hm with rfl|rfl
    · exact ⟨a, b, by simpa using he⟩
    obtain ⟨ha, hb⟩ := (oddNormInfo a b).2 (by rw [he]; omega)
    refine ⟨a/2, b/2, ?_⟩
    have hma : a = 2 * (a/2) := by omega
    have hmb : b = 2 * (b/2) := by omega
    rw [hma, hmb] at he
    nlinarith
  · intro hm
    have ht : ∃ x y : ℕ, 3 * x ^ 2 + 5 * y ^ 2 = m := by
      rcases h₂ hm with rfl|rfl
      · have ha : 3 ∣ a ^ 2 := by omega
        obtain ⟨x, hx⟩ := Nat.prime_three.dvd_of_dvd_pow ha
        rw [hx] at he
        exact ⟨x, b, by nlinarith⟩
      · have ha : 5 ∣ a ^ 2 := by omega
        obtain ⟨y, hy⟩ := (show Nat.Prime 5 by decide).dvd_of_dvd_pow ha
        rw [hy] at he
        exact ⟨b, y, by nlinarith⟩
    obtain ⟨x, y, hxy⟩ := ht
    refine ⟨3 * x + 5 * y, ((x:ℤ) - y).natAbs, ?_⟩
    rw [← hxy]
    zify
    simp only [sq_abs]
    ring

-- The four allowed residue classes and the Chinese remainder theorem give
-- a square root of -15 modulo the squarefree core.
lemma rootAtPrime (p : ℕ) (hp : p.Prime) (hs : (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ))) :
    ∃ r : ZMod p, r ^ 2 + 15 = 0 := by
  rcases hp.eq_two_or_odd with rfl | ho
  · exact ⟨1, by decide⟩
  have : Fact p.Prime := ⟨hp⟩
  have hj : jacobiSym (-15) p = 1 := by
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr ho)]
    change jacobiSym (-15) (p % 60) = 1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    have hm : p % 60 = 1 ∨ p % 60 = 17 ∨ p % 60 = 19 ∨ p % 60 = 23 ∨
        p % 60 = 31 ∨ p % 60 = 47 ∨ p % 60 = 49 ∨ p % 60 = 53 := by omega
    rcases hm with h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj
  push_cast at hr
  exact ⟨r, by rw [sq, ← hr]; ring⟩

lemma rootSquarefree (m : ℕ) (hs : Squarefree m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ))) : ∃ r : ZMod m, r ^ 2 + 15 = 0 := by
  induction m using Nat.recOnMul with
  | zero => exact (hs.ne_zero rfl).elim
  | one => exact ⟨0, Subsingleton.elim _ _⟩
  | prime p hp => exact rootAtPrime p hp (h p hp (dvd_refl p))
  | mul a b ha hb =>
    obtain ⟨x, hx⟩ := ha hs.of_mul_left (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b))
    obtain ⟨y, hy⟩ := hb hs.of_mul_right (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a))
    let e := ZMod.chineseRemainder (Nat.coprime_of_squarefree_mul hs)
    refine ⟨e.symm (x, y), e.injective ?_⟩
    rw [map_add, map_pow, e.apply_symm_apply, map_ofNat, map_zero]
    exact Prod.ext hx hy

lemma splitMul (x y : ℕ) (hy : (y % 15 ∈ ({1, 2, 4, 8} : Finset ℕ))) :
    ((x * y) % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)) ↔ (x % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)) := by
  have tab : ∀ a b : Fin 15, (b.val % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)) →
      (((a.val * b.val) % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)) ↔ (a.val % 15 ∈ ({1, 2, 4, 8} : Finset ℕ))) := by
    decide
  have h := tab ⟨x % 15, by omega⟩ ⟨y % 15, by omega⟩
  simpa only [Nat.mul_mod, Nat.mod_mod] using (h (by simpa only [Nat.mod_mod] using hy))

lemma splitOfFactors (s : ℕ) (hs : s ≠ 0)
    (h :
    ∀ p : ℕ, p.Prime → p ∣ s →
          (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ))) : (s % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)) := by
  induction s using Nat.recOnMul with
  | zero => exact (hs rfl).elim
  | one => decide
  | prime p hp => exact h p hp (dvd_refl p)
  | mul a b ha hb =>
    have h₁ := ha (left_ne_zero_of_mul hs) (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b))
    have h₂ := hb (right_ne_zero_of_mul hs) (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a))
    exact (splitMul a b h₂).mpr h₁

lemma oddCore (s d p : ℕ) (hd : d ≠ 0) (hs : Squarefree s) (hp : p.Prime) :
    Odd ((d ^ 2 * s).factorization p) ↔ p ∣ s := by
  have hu := (Nat.squarefree_iff_factorization_le_one hs.ne_zero).mp hs p
  rw [Nat.factorization_mul (pow_ne_zero _ hd) hs.ne_zero, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.odd_iff,
    hp.dvd_iff_one_le_factorization hs.ne_zero]
  omega

lemma factorsOfCore (s d : ℕ) (hd : d ≠ 0) (hs : Squarefree s)
    (h : (∀ p : ℕ, p.Prime → Odd ((d ^ 2 * s).factorization p) →
          (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)))) : ∀ p : ℕ, p.Prime → p ∣ s → (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)) :=
  fun p hp hps => h p hp ((oddCore s d p hd hs hp).mpr hps)

lemma coreResidue (d s : ℕ) (h : d ^ 2 * s % 15 = 1 ∨ d ^ 2 * s % 15 = 4) :
    s % 15 = 1 ∨ s % 15 = 4 := by
  have tab : ∀ x y : Fin 15, (x.val ^ 2 * y.val % 15 = 1 ∨ x.val ^ 2 * y.val % 15 = 4) →
      y.val = 1 ∨ y.val = 4 := by decide
  apply tab ⟨d % 15, by omega⟩ ⟨s % 15, by omega⟩
  dsimp only
  simpa only [sq, Nat.mul_mod, Nat.mod_mod] using h

-- A single exceptional prime in the squarefree part is impossible because
-- multiplication by an allowed class preserves the set of allowed classes.
lemma twoObstructions (m : ℕ) (hr : m % 15 = 1 ∨ m % 15 = 4)
    (h : ¬(∀ p : ℕ, p.Prime → Odd (m.factorization p) → (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)))) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ¬(p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)) ∧
      ¬(q % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)) ∧
      Odd (m.factorization p) ∧ Odd (m.factorization q) ∧ p * q ∣ m := by
  obtain ⟨s, d, rfl, hs⟩ := Nat.sq_mul_squarefree m
  have hd : d ≠ 0 := by rintro rfl; norm_num at hr
  have cls : (s % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)) := by
    rcases coreResidue d s hr with h|h <;> rw [h] <;> decide
  simp only [not_forall] at h
  obtain ⟨p, hp, hpo, hpn⟩ := h
  obtain ⟨t, rfl⟩ := (oddCore s d p hd hs hp).mp hpo
  have hn : ¬ (∀ q : ℕ, q.Prime → q ∣ t → (q % 15 ∈ ({1, 2, 4, 8} : Finset ℕ))) := by
    intro hall
    exact hpn ((splitMul p t (splitOfFactors t hs.of_mul_right.ne_zero hall)).mp cls)
  simp only [not_forall] at hn
  obtain ⟨q, hq, hqt, hqn⟩ := hn
  have hne : p ≠ q := by
    rintro rfl
    exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (mul_dvd_mul_left p hqt)
  have hqo := (oddCore (p * t) d q hd hs hq).mpr (dvd_mul_of_dvd_right hqt p)
  exact ⟨p, q, hp, hq, hne, hpn, hqn, hpo, hqo, dvd_mul_of_dvd_right (mul_dvd_mul_left p hqt) _⟩

lemma smallOffender (m : ℕ) (hm : 0 < m) (hr : m % 15 = 1 ∨ m % 15 = 4)
    (h : ¬(∀ p : ℕ, p.Prime → Odd (m.factorization p) → (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)))) :
    ∃ p : ℕ, p.Prime ∧ ¬(p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)) ∧ Odd (m.factorization p) ∧ p ∣ m ∧ p ^ 2 < m := by
  obtain ⟨p, q, hp, hq, hne, hpn, hqn, hpo, hqo, hd⟩ := twoObstructions m hr h
  have hle := Nat.le_of_dvd hm hd
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact ⟨p, hp, hpn, hpo,(dvd_mul_right p q).trans hd,
      lt_of_lt_of_le (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hl hp.pos) hle⟩
  · refine ⟨q, hq, hqn, hqo,(dvd_mul_left q p).trans hd, ?_⟩
    exact lt_of_lt_of_le (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hl hq.pos) hle

lemma secondaryAdmissible (n r : ℕ) (hr : 3 ≤ r) (h : r ≤ n)
    (hs : ∀ p : ℕ, p.Prime → p ^ 2 ≤ 15 * n → Odd ((15 * r - 44).factorization p) →
          (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ))) :
    (∀ p : ℕ, p.Prime → Odd ((15 * r - 44).factorization p) → (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ))) := by
  by_contra hb
  obtain ⟨p, hp, hpn, hpo, _, hlt⟩ := smallOffender (15 * r - 44) (by omega) (by omega) hb
  exact hpn (hs p hp (by omega) hpo)

-- Restore the discarded square factor. If the squarefree part is 2m,
-- the square factor is divisible by four and the representation of 8m applies.
lemma normCriterion (n : ℕ) (hr : n % 15 = 1 ∨ n % 15 = 4) (h4 : n % 4 ≠ 2)
    (h : (∀ p : ℕ, p.Prime → Odd (n.factorization p) → (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)))) :
    ∃ x y : ℕ, x ^ 2 + 15 * y ^ 2 = n := by
  obtain ⟨s, d, rfl, hs⟩ := Nat.sq_mul_squarefree n
  have hd : d ≠ 0 := by rintro rfl; norm_num at hr
  have cls := coreResidue d s hr
  have good := factorsOfCore s d hd hs h
  by_cases ho : s % 2 = 1
  · obtain ⟨r, hr⟩ := rootSquarefree s hs good
    obtain ⟨x, y, hxy⟩ := (normOfRoot s ho r hr).1 cls
    refine ⟨d * x, d * y, ?_⟩
    rw [← hxy]
    ring
  · obtain ⟨m, rfl⟩ : 2 ∣ s := by omega
    have hmo : m % 2 = 1 := by
      have ht := (Nat.squarefree_iff_prime_squarefree.mp hs) 2 Nat.prime_two
      omega
    obtain ⟨e, he⟩ : 2 ∣ d := by
      by_contra hn
      have ht : (2 * m) % 4 = 2 := by omega
      rw [Nat.mul_mod, ht, Nat.pow_mod] at h4
      have he : d % 4 = 1 ∨ d % 4 = 3 := by omega
      rcases he with he|he <;> rw [he] at h4 <;> norm_num at h4
    obtain ⟨r, hr⟩ := rootSquarefree m hs.of_mul_right
      (fun p hp hp' => good p hp (dvd_mul_of_dvd_right hp' 2))
    obtain ⟨x, y, hxy⟩ := (normOfRoot m hmo r hr).2 (by omega)
    refine ⟨e * x, e * y, ?_⟩
    rw [he]
    linear_combination (e:ℕ) ^ 2 * hxy

lemma evenSecond (a b : ℕ) (h : (a ^ 2 + 15 * b ^ 2) % 4 = 1) : 2 ∣ b := by
  have tab : ∀ x y : Fin 4, (x.val ^ 2 + 15 * y.val ^ 2) % 4 = 1 → 2 ∣ y.val := by decide
  have h₂ : 2 ∣ b % 4 := by
    apply tab ⟨a % 4, by omega⟩ ⟨b % 4, by omega⟩
    dsimp only
    simpa only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using h
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/proofs/oeis-a349957.R1.H1.lean#L10035-L10044 (via LTS Wiki)
theorem fin (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ((Set.finite_Iic (60 * (n + 1))).prod ((Set.finite_Iic (60 * (n + 1))).prod
    ((Set.finite_Iic (60 * (n + 1))).prod (Set.finite_Iic (60 * (n + 1)))))).subset
  rintro ⟨x, y, z, w⟩ h
  simp only [Set.mem_ofPred_eq, P] at h
  have f0 := Nat.le_self_pow (by norm_num : (4 : ℕ) ≠ 0) x
  have f1 := Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) y
  have f2 := Nat.le_self_pow (by norm_num : (2 : ℕ) ≠ 0) z
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

lemma positive {n x y z w : ℕ} (h : P n x y z w) : 0 < a n :=
  (Set.ncard_pos (fin n)).mpr ⟨(x, y, z, w), h⟩

lemma ofCover (n x : ℕ)
    (h : (0 < n - x ^ 4 ∧
        (∀ p : ℕ, p.Prime → Odd ((60 * (n - x ^ 4) - 11).factorization p) →
          (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)))) ∨
      (3 ≤ n - x ^ 4 ∧ (n - x ^ 4) % 4 ≠ 2 ∧
        (∀ p : ℕ, p.Prime → Odd ((15 * (n - x ^ 4) - 44).factorization p) →
          (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ))))) : 0 < a n := by
  rcases h with ⟨hp, hs⟩|⟨hp, hmod, hs⟩
  · obtain ⟨z, b, he⟩ := normCriterion _ (by omega) (by omega) hs
    obtain ⟨y, hy⟩ := evenSecond z b (by rw [he]; omega)
    rw [hy, mul_pow] at he
    apply positive (x := x) (y := y) (z := z) (w := 0)
    refine ⟨Or.inl rfl, ?_, ?_⟩ <;> norm_num <;> omega
  · obtain ⟨z, y, he⟩ := normCriterion _ (by omega) (by omega) hs
    apply positive (x := x) (y := y) (z := 2 * z) (w := 1)
    refine ⟨Or.inr rfl, ?_, ?_⟩ <;> rw [mul_pow] <;> norm_num <;> omega

-- Conversely, a prime outside these classes dividing a norm coprime to 15
-- divides both coordinates. Descent removes two powers at a time.
lemma inertAtPrime (p : ℕ) (hp : p.Prime) (h : ¬(p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ))) (h₃ : ¬3 ∣ p)
    (h₅ : ¬5 ∣ p) : ¬IsSquare (-15 : ZMod p) := by
  have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by rintro rfl; exact h (by decide))
  have hj : jacobiSym (-15) p = -1 := by
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr ho)]
    change jacobiSym (-15) (p % 60) = -1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    have hm : p % 60 = 7 ∨ p % 60 = 11 ∨ p % 60 = 13 ∨ p % 60 = 29 ∨
        p % 60 = 37 ∨ p % 60 = 41 ∨ p % 60 = 43 ∨ p % 60 = 59 := by
      have hp3 : p % 3 ≠ 0 := fun he => h₃ (Nat.dvd_of_mod_eq_zero he)
      have hp5 : p % 5 ≠ 0 := fun he => h₅ (Nat.dvd_of_mod_eq_zero he)
      have ht : p % 15 = 7 ∨ p % 15 = 11 ∨ p % 15 = 13 ∨ p % 15 = 14 := by
        have h3 : p % 15 % 3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 15)]; exact hp3
        have h5 : p % 15 % 5 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 15)]; exact hp5
        have he : p % 15 < 15 := Nat.mod_lt _ (by decide)
        interval_cases p % 15 <;> omega
      omega
    rcases hm with h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num
  simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hj

lemma inertNorm (x y p : ℕ) (hp : p.Prime) (h : ¬IsSquare (-15 : ZMod p))
    (hd : p ∣ x ^ 2 + 15 * y ^ 2) : p ∣ x ∧ p ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have he : (x : ZMod p) ^ 2 + 15 * (y : ZMod p) ^ 2 = 0 := by
    have hh := (ZMod.natCast_eq_zero_iff (x ^ 2 + 15 * y ^ 2) p).mpr hd
    push_cast at hh
    exact hh
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    apply h
    refine ⟨(x : ZMod p) / y, ?_⟩
    field_simp
    linear_combination -he
  have hx : (x : ZMod p) = 0 := by
    simpa [hy] using he
  exact ⟨(ZMod.natCast_eq_zero_iff x p).mp hx, (ZMod.natCast_eq_zero_iff y p).mp hy⟩

lemma necessity (n : ℕ) (hr : n % 15 = 1 ∨ n % 15 = 4)
    (h : ∃ x y : ℕ, x ^ 2 + 15 * y ^ 2 = n) :
    (∀ p : ℕ, p.Prime → Odd (n.factorization p) → (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ))) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp hpo
    by_contra hns
    have hn : n ≠ 0 := by omega
    have hdp := (hp.dvd_iff_one_le_factorization hn).mpr (by rw [Nat.odd_iff] at hpo; omega)
    have hn₃ : ¬3 ∣ p := by intro h; have := h.trans hdp; omega
    have hn₅ : ¬5 ∣ p := by intro h; have := h.trans hdp; omega
    obtain ⟨x, y, hxy⟩ := h
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := inertNorm x y p hp (inertAtPrime p hp hns hn₃ hn₅)
      (by rw [hxy]; exact hdp)
    let m := u ^ 2 + 15 * v ^ 2
    have he : n = p ^ 2 * m := by rw [← hxy]; dsimp [m]; ring
    have hm : m ≠ 0 := by rintro h; simp [h] at he; contradiction
    have hlt : m < n := by
      rw [he]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm) (one_lt_pow₀ hp.one_lt (by decide))
    rw [he] at hr hpo
    have ho : Odd (m.factorization p) := by
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm, Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.odd_iff] at hpo
      rw [Nat.odd_iff]
      omega
    exact hns (ih m hlt (coreResidue p m hr) ⟨u, v, rfl⟩ p hp ho)

-- Exact representation criterion. The side condition on r modulo four in
-- the second branch comes from the norm being unequal to 2 modulo four.
lemma criterion (n : ℕ) : 0 < a n ↔ ∃ x : ℕ,
      (0 < n - x ^ 4 ∧
        (∀ p : ℕ, p.Prime → Odd ((60 * (n - x ^ 4) - 11).factorization p) →
          (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)))) ∨
      (3 ≤ n - x ^ 4 ∧ (n - x ^ 4) % 4 ≠ 2 ∧
        (∀ p : ℕ, p.Prime → Odd ((15 * (n - x ^ 4) - 44).factorization p) →
          (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)))) := by
  constructor
  · intro hn
    obtain ⟨⟨x, y, z, w⟩, hxyz⟩ := (Set.ncard_pos (fin n)).mp hn
    change P n x y z w at hxyz
    obtain ⟨hw, hd, he⟩ := hxyz
    refine ⟨x, ?_⟩
    rcases hw with rfl|rfl
    · norm_num at hd he
      exact .inl ⟨by omega, necessity _ (by omega) ⟨z, 2 * y, by rw [mul_pow]; norm_num; omega⟩⟩
    · norm_num at hd he
      obtain ⟨v, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ z ^ 2)
      rw [mul_pow] at he hd
      norm_num at he hd
      have hq : v ^ 2 + 15 * y ^ 2 = 15 * (n - x ^ 4) - 44 := by omega
      have h4 := (oddNormInfo v y).1
      exact .inr ⟨by omega, by omega, necessity _ (by omega) ⟨v, y, hq⟩⟩
  · rintro ⟨x, hx⟩
    exact ofCover n x hx

-- A prime above the cutoff cannot divide residuals at distinct shifts.
-- It exceeds both positive factors of the difference of fourth powers.
lemma uniqueContact (n p x y : ℕ) (hn : 10000 < n) (hp : p.Prime)
    (hlarge : 15 * n < p ^ 2) (hx : x ^ 4 < n) (hy : y ^ 4 < n)
    (hdx : p ∣ 60 * (n - x ^ 4) - 11) (hdy : p ∣ 60 * (n - y ^ 4) - 11) : x = y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this y x hy hx hdy hdx (by omega)).symm
  by_contra hne
  have hx' : x ^ 2 < y ^ 2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr (by omega)
  have hsum : y ^ 2 + x ^ 2 < p := by
    apply (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp
    have hlt : (y ^ 2 + x ^ 2) ^ 2 ≤ (2 * y ^ 2) ^ 2 := by gcongr; omega
    nlinarith
  have p60 : 60 < p := by
    apply (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp
    omega
  have hf : p ∣ 60 * ((y ^ 2 - x ^ 2) * (y ^ 2 + x ^ 2)) := by
    have hi : (y ^ 2 - x ^ 2) * (y ^ 2 + x ^ 2) = y ^ 4 - x ^ 4 := by
      rw [Nat.sub_mul]
      ring_nf
      omega
    rw [hi, Nat.mul_sub]
    have he : 60 * y ^ 4 - 60 * x ^ 4 = (60 * (n - x ^ 4) - 11) - (60 * (n - y ^ 4) - 11) := by omega
    rw [he]
    exact Nat.dvd_sub hdx hdy
  rcases hp.dvd_mul.mp hf with h|h
  · exact (not_le_of_gt p60) (Nat.le_of_dvd (by decide) h)
  rcases hp.dvd_mul.mp h with h|h
  · have := Nat.le_of_dvd (by omega : 0 < y ^ 2 - x ^ 2) h
    omega
  · exact (not_le_of_gt hsum) (Nat.le_of_dvd (by omega) h)

-- In the absence of a representation, send each surviving shift to a
-- distinct obstructing prime. The smaller of two obstructions lies strictly
-- below the square root, so it belongs to the upper estimate.
lemma countBound (n : ℕ) (hn : 10000 < n) (h : ¬0 < a n) :
    ((Finset.range n).filter fun x => x ^ 4 < n ∧
      ∀ p : ℕ, p.Prime → p ^ 2 ≤ 30 * n → Odd ((60 * (n - x ^ 4) - 11).factorization p) →
        (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ))).card ≤
    ((Finset.range (60 * n)).filter fun p => p.Prime ∧ 30 * n < p ^ 2 ∧ ¬(p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)) ∧
      ∃ x : ℕ, x ^ 4 < n ∧ p ^ 2 < 60 * (n - x ^ 4) - 11 ∧ p ∣ 60 * (n - x ^ 4) - 11).card := by
  let S := ((Finset.range n).filter fun x => x ^ 4 < n ∧
      ∀ p : ℕ, p.Prime → p ^ 2 ≤ 30 * n → Odd ((60 * (n - x ^ 4) - 11).factorization p) →
        (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)))
  let T := ((Finset.range (60 * n)).filter fun p => p.Prime ∧ 30 * n < p ^ 2 ∧
      ¬(p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ)) ∧
      ∃ x : ℕ, x ^ 4 < n ∧ p ^ 2 < 60 * (n - x ^ 4) - 11 ∧ p ∣ 60 * (n - x ^ 4) - 11)
  have hh (x : ℕ) (hx : x ∈ S) :
      ∃ p : ℕ, p ∈ T ∧ p ∣ 60 * (n - x ^ 4) - 11 := by
    obtain ⟨_, hx4, hsmall⟩ := Finset.mem_filter.mp hx
    have hb : ¬(∀ p : ℕ, p.Prime → Odd ((60 * (n - x ^ 4) - 11).factorization p) →
          (p % 15 ∈ ({1, 2, 4, 8} : Finset ℕ))) :=
      fun ha => h ((criterion n).mpr ⟨x,.inl ⟨by omega, ha⟩⟩)
    obtain ⟨p, hp, hpn, hpo, hd, hlt⟩ := smallOffender _ (by omega) (by omega) hb
    have hlarge : 30 * n < p ^ 2 := lt_of_not_ge (fun he => hpn (hsmall p hp he hpo))
    have hpm := Nat.le_self_pow (by decide : 2 ≠ 0) p
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      hp, hlarge, hpn, x, hx4, hlt, hd⟩, hd⟩
  choose! f hf hd using hh
  refine Finset.card_le_card_of_injOn f (fun x hx => hf x hx) ?_
  intro x hx y hy he
  obtain ⟨_, hp, hlarge, _⟩ := Finset.mem_filter.mp (hf x hx)
  exact uniqueContact n (f x) x y hn hp (by omega)
    (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1 (hd x hx)
    (by rw [he]; exact hd y hy)

lemma primaryPrime (n x : ℕ) (hx : x ^ 4 < n) (h : (60 * (n - x ^ 4) - 11).Prime) :
    0 < a n := by
  apply (criterion n).mpr
  refine ⟨x,.inl ⟨by omega, ?_⟩⟩
  by_contra hbad
  obtain ⟨p, hp, _, _, hd, hlt⟩ :=
    smallOffender (60 * (n - x ^ 4) - 11) h.pos (by omega) hbad
  have he := (Nat.prime_dvd_prime_iff_eq hp h).mp hd
  have := Nat.le_self_pow (by decide : 2 ≠ 0) p
  omega

theorem main : H1 → H2 → OMA.R_oeis_a349957_R1.H2 := by
  intro h₁ h₂ n hn
  rcases h₁ n hn with ⟨x, hx, hp⟩|⟨x, hr, h4, hs⟩|hlo
  · exact primaryPrime n x hx hp
  · exact (criterion n).mpr
      ⟨x,.inr ⟨hr, h4, secondaryAdmissible n (n - x ^ 4) hr (by omega) hs⟩⟩
  · by_contra hb
    exact (not_lt_of_ge ((countBound n hn hb).trans (h₂ n hn))) hlo

end OMA.R_oeis_a349957_R1_H2_R1
