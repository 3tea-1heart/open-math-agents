import OMAReductions.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H1_R1_H2_R1

-- Step wp-agrawal-s-conjecture.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction wp-agrawal-s-conjecture.R1.H4.R1.H1.R1.H1.R1.H2.R1
-- Credit: @CainMinami

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then (acc * b) % m else acc
      powModAux m k ((b * b) % m) (e / 2) acc'

private lemma powModAux_mod (m : ℕ) :
    ∀ k b e acc : ℕ, e < 2 ^ k →
      powModAux m k b e acc % m = (acc * b ^ e) % m := by
  intro k
  induction k with
  | zero =>
    intro b e acc he
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | succ k ih =>
    intro b e acc he
    simp only [powModAux]
    split_ifs with he0 hodd
    · subst he0
      simp
    · have hhalf : e / 2 < 2 ^ k := by
        rw [pow_succ] at he
        omega
      rw [ih _ _ _ hhalf]
      have hsq : ((b * b) % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      rw [Nat.mul_mod, Nat.mod_mod, hsq, ← Nat.mul_mod, mul_assoc, ← pow_succ']
      have heq : 2 * (e / 2) + 1 = e := by omega
      rw [heq]
    · have hhalf : e / 2 < 2 ^ k := by
        rw [pow_succ] at he
        omega
      rw [ih _ _ _ hhalf]
      have hsq : ((b * b) % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      rw [Nat.mul_mod, hsq, ← Nat.mul_mod]
      have heq : 2 * (e / 2) = e := by omega
      rw [heq]

private def checkRange : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let p := 301 + 2 * k
    (powModAux (p * p) 10 2 p 1 % (p * p) != 2) && checkRange k

private lemma checkRange_true : checkRange 150 = true := by
  decide

private lemma checkRange_spec : ∀ n : ℕ, checkRange n = true →
    ∀ k < n, powModAux ((301 + 2 * k) * (301 + 2 * k)) 10 2 (301 + 2 * k) 1 %
      ((301 + 2 * k) * (301 + 2 * k)) ≠ 2 := by
  intro n
  induction n with
  | zero =>
    intro _ k hk
    omega
  | succ n ih =>
    intro h k hk
    simp only [checkRange, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p j hlo hhi hp hp2 hj heq
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at heq
  rcases heq with ⟨q, hq⟩
  have heval := congrArg (Polynomial.eval (-1 : ZMod (p ^ 2))) hq
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one] at heval
  have heven : Even (2 ^ j) := Even.pow_of_ne_zero even_two (by omega)
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hm1_even : (-1 : ZMod (p ^ 2)) ^ (2 ^ j) = 1 := heven.neg_one_pow
  have hm1_odd : (-1 : ZMod (p ^ 2)) ^ p = -1 := hodd.neg_one_pow
  have hm2 : (-1 - 1 : ZMod (p ^ 2)) = -(2 : ZMod (p ^ 2)) := by ring
  rw [hm1_even, hm1_odd, hm2, hodd.neg_pow] at heval
  have hpow : (2 : ZMod (p ^ 2)) ^ p = 2 := by
    have h0 : -((2 : ZMod (p ^ 2)) ^ p) + 2 = 0 := by
      calc
        -((2 : ZMod (p ^ 2)) ^ p) + 2 = -((2 : ZMod (p ^ 2)) ^ p) - -(2 : ZMod (p ^ 2)) := by ring
        _ = (1 - 1) * Polynomial.eval (-1) q := heval
        _ = 0 := by ring
    exact neg_add_eq_zero.mp h0
  have hcast : ((2 ^ p : ℕ) : ZMod (p ^ 2)) = ((2 : ℕ) : ZMod (p ^ 2)) := by
    push_cast
    exact hpow
  rw [ZMod.natCast_eq_natCast_iff'] at hcast
  have hlt2 : 2 < p ^ 2 := by nlinarith
  rw [Nat.mod_eq_of_lt hlt2, sq] at hcast
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp hodd
  let k := (p - 301) / 2
  have hk_lt : k < 150 := by omega
  have hk_eq : 301 + 2 * k = p := by omega
  have hne := checkRange_spec 150 checkRange_true k hk_lt
  rw [hk_eq] at hne
  have hpm := powModAux_mod (p * p) 10 2 p 1 (by omega)
  simp only [one_mul] at hpm
  rw [hpm] at hne
  exact hne hcast
