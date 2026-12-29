import OMAReductions.R_RationalDistanceProblem_rational_distance_problem_R1_H2_R1
import Mathlib

-- Credit: @vika527

-- Credit: @bigdegenenergy

namespace OMA.P_RationalDistanceProblem_rational_distance_problem_R1_H2_R1_H2

open Nat ZMod

private theorem odd_of_mod_eight {n r : ℕ} (hr : Odd r) (h : n % 8 = r) :
    Odd n := by
  rw [Nat.odd_iff] at *
  omega

-- Prescribe the residue at eight and at every odd prime dividing the scale.
private theorem pick_residue (m r : ℕ) (hm : m ≠ 0) (hr : Odd r) (hr8 : r < 8)
    (f : ℕ → ℕ) (hf : ∀ p ∈ m.primeFactors, p ≠ 2 → ¬ p ∣ f p) :
    ∃ n : ℕ, n.Coprime (8 * m) ∧ n % 8 = r ∧
      ∀ p ∈ m.primeFactors, p ≠ 2 → n ≡ f p [MOD p] := by
  classical
  let indices := insert 2 m.primeFactors
  let modulus (p : ℕ) := if p = 2 then 8 else p
  let residue (p : ℕ) := if p = 2 then r else f p
  have prime_index {p : ℕ} (hp : p ∈ indices) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hp
  have nonzero : ∀ p ∈ indices, modulus p ≠ 0 := by
    intro p hp
    by_cases h : p = 2 <;> simp [modulus, h, (prime_index hp).ne_zero]
  have coprime : Set.Pairwise (↑indices) (fun p q => (modulus p).Coprime (modulus q)) := by
    intro p hp q hq hpq
    have h := (Nat.coprime_primes (prime_index hp) (prime_index hq)).2 hpq
    by_cases p2 : p = 2
    · subst p
      have q2 : q ≠ 2 := Ne.symm hpq
      simpa [modulus, q2] using h.pow_left 3
    · by_cases q2 : q = 2
      · subst q
        simpa [modulus, p2] using h.pow_right 3
      · simpa [modulus, p2, q2] using h
  obtain ⟨n, hn⟩ := Nat.chineseRemainderOfFinset residue modulus indices nonzero coprime
  have h8 : n % 8 = r := by
    simpa [modulus, residue, Nat.ModEq, Nat.mod_eq_of_lt hr8] using
      hn 2 (Finset.mem_insert_self 2 _)
  have hodd := odd_of_mod_eight hr h8
  have hmod (p : ℕ) (hp : p ∈ m.primeFactors) (hp2 : p ≠ 2) :
      n ≡ f p [MOD p] := by
    simpa [modulus, residue, hp2] using hn p (Finset.mem_insert_of_mem hp)
  refine ⟨n, ?_, h8, hmod⟩
  by_contra hnc
  obtain ⟨p, hp, hpn, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hp2 : p ≠ 2 := by
    intro e
    subst p
    rw [Nat.dvd_iff_mod_eq_zero] at hpn
    have := Nat.odd_iff.mp hodd
    omega
  have hp8 : ¬p ∣ 8 := by
    intro hd
    have hpow : p ∣ (2 : ℕ) ^ 3 := hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpow))
  have hpd : p ∣ m := (hp.dvd_mul.mp hpm).resolve_left hp8
  have hmem := hp.mem_primeFactors hpd hm
  exact hf p hmem hp2 (Nat.modEq_zero_iff_dvd.mp ((hmod p hmem hp2).symm.trans hpn.modEq_zero_nat))

private theorem jacobi_factorization {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    jacobiSym k n = ∏ p ∈ k.primeFactors, jacobiSym p n ^ k.factorization p := by
  let char : ℕ →* ℤ :=
    { toFun := fun v => jacobiSym v n
      map_one' := jacobiSym.one_left n
      map_mul' := fun x y => by push_cast; exact jacobiSym.mul_left _ _ _ }
  change char k = ∏ p ∈ k.primeFactors, char p ^ k.factorization p
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hk]
  simp only [map_prod, map_pow]

private theorem odd_exponent {k : ℕ} (hk : k ≠ 0) (h : ¬ IsSquare k) :
    ∃ q ∈ k.primeFactors, Odd (k.factorization q) := by
  classical
  by_contra! hn
  have he p (hp : p ∈ k.primeFactors) : Even (k.factorization p) :=
    Nat.not_odd_iff_even.mp (hn p hp)
  apply h
  refine ⟨∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hk]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_add]
  have := Nat.even_iff.mp (he p hp)
  congr 1
  omega

private theorem jacobi_congr_left {p n r : ℕ} (h : n ≡ r [MOD p]) :
    jacobiSym n p = jacobiSym r p := by
  apply jacobiSym.mod_left'
  exact_mod_cast h

private theorem gcd_one {a : ℤ} {n : ℕ} (h : a.natAbs.Coprime n) :
    a.gcd n = 1 := by
  simpa [Int.gcd_eq_natAbs] using h

private theorem positive_witness {k m : ℕ} (hm : m ≠ 0) (hkm : k ∣ m)
    (hk : k ≠ 0) (h : ¬ IsSquare k) :
    ∃ n : ℕ, n.Coprime (8 * m) ∧ n % 4 = 1 ∧ jacobiSym k n = -1 := by
  classical
  obtain ⟨q, hq, hqo⟩ := odd_exponent hk h
  have hqp := Nat.prime_of_mem_primeFactors hq
  have prime_mem (p : ℕ) (hp : p ∈ k.primeFactors) : p ∈ m.primeFactors :=
    (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
      ((Nat.dvd_of_mem_primeFactors hp).trans hkm) hm
  let r := if q = 2 then 5 else 1
  have hr : Odd r := by dsimp [r]; split <;> decide
  have hr8 : r < 8 := by dsimp [r]; split <;> decide
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℕ, ¬q ∣ u ∧ (q ≠ 2 → jacobiSym u q = -1) := by
    by_cases h2 : q = 2
    · exact ⟨1, fun hd => hqp.not_dvd_one hd, fun hne => (hne h2).elim⟩
    · let _ : Fact q.Prime := ⟨hqp⟩
      let _ : NeZero q := ⟨hqp.ne_zero⟩
      obtain ⟨z, hz⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by simpa [ZMod.ringChar_zmod_n])
      refine ⟨z.val, ?_, fun _ => nonsquare_iff_jacobiSym_eq_neg_one.mpr ?_⟩
      · intro hd
        have hz0 : z = 0 := by rw [← ZMod.natCast_zmod_val z, ZMod.natCast_eq_zero_iff]; exact hd
        exact hz ⟨0, by simp [hz0]⟩
      · simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hz
  let f (p : ℕ) := if p = q then u else 1
  obtain ⟨n, hnc, hn8, hnmod⟩ := pick_residue m r hm hr hr8 f (by
    intro p hp _
    by_cases e : p = q
    · simpa [f, e] using hu0
    · simpa [f, e] using (Nat.prime_of_mem_primeFactors hp).not_dvd_one)
  have hodd := odd_of_mod_eight hr hn8
  have hn4 : n % 4 = 1 := by
    dsimp [r] at hn8
    split at hn8 <;> omega
  have hfactor (p : ℕ) (hp : p ∈ k.primeFactors) :
      jacobiSym p n = if p = q then -1 else 1 := by
    by_cases hp2 : p = 2
    · subst p
      rw [Nat.cast_two, jacobiSym.at_two hodd, χ₈_nat_eq_if_mod_eight, hn8]
      have hpar := Nat.odd_iff.mp hodd
      rw [hpar]
      by_cases e : q = 2 <;> simp [r, e, eq_comm]
    · have hpodd := (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd'.resolve_left hp2
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hpodd hn4,
        jacobi_congr_left (hnmod p (prime_mem p hp) hp2)]
      by_cases e : p = q
      · subst p
        simpa [f] using hu hp2
      · simp [f, e]
  refine ⟨n, hnc, hn4, ?_⟩
  rw [jacobi_factorization hk]
  calc
    _ = jacobiSym q n ^ k.factorization q := by
      apply Finset.prod_eq_single q
      · intro p hp hne
        simp [hfactor p hp, hne]
      · exact fun hnq => (hnq hq).elim
    _ = -1 := by simp [hfactor q hq, hqo]

private theorem witness {a : ℤ} {m : ℕ} (hm : m ≠ 0) (ham : a.natAbs ∣ m)
    (ha : ¬ IsSquare a) : ∃ n : ℕ, n.Coprime (8 * m) ∧ jacobiSym a n = -1 := by
  have ha0 : a.natAbs ≠ 0 := by
    intro hz
    have : a = 0 := by simpa using hz
    exact ha ⟨0, by simp [this]⟩
  by_cases hs : IsSquare a.natAbs
  · have he : a = -(a.natAbs : ℤ) := by
      rcases Int.natAbs_eq a with h | h
      · obtain ⟨k, hk⟩ := hs
        have hk' : (a.natAbs : ℤ) = (k : ℤ) * k := by exact_mod_cast hk
        exact (ha ⟨(k : ℤ), h.trans hk'⟩).elim
      · exact h
    obtain ⟨n, hnc, hn8, _⟩ := pick_residue m 7 hm (by decide) (by decide) (fun _ => 1)
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).not_dvd_one)
    have hodd := odd_of_mod_eight (by decide : Odd 7) hn8
    have hn4 : n % 4 = 3 := by omega
    obtain ⟨k, hk⟩ := hs
    have he' : a = -((k : ℤ) ^ 2) := by
      have hk' : (a.natAbs : ℤ) = (k : ℤ) ^ 2 := by exact_mod_cast (show a.natAbs = k ^ 2 by simpa [sq] using hk)
      linarith
    have hkn : k.Coprime n := by
      apply (hnc.of_dvd_right (ham.trans (dvd_mul_left m 8))).symm.of_dvd_left
      rw [hk]
      exact dvd_mul_right k k
    refine ⟨n, hnc, ?_⟩
    rw [he', jacobiSym.neg _ hodd, jacobiSym.sq_one' (gcd_one (a := (k : ℤ)) (by simpa using hkn)),
      χ₄_nat_three_mod_four hn4, mul_one]
  · obtain ⟨n, hnc, hn4, hj⟩ := positive_witness hm ham ha0 hs
    refine ⟨n, hnc, ?_⟩
    rcases Int.natAbs_eq a with he | he
    · rwa [he]
    · have hodd : Odd n := by rw [Nat.odd_iff]; omega
      nth_rw 1 [he]
      rw [jacobiSym.neg _ hodd, χ₄_nat_one_mod_four hn4, hj, one_mul]

-- Combine two sign witnesses before applying Dirichlet's theorem.
theorem simultaneous (a b : ℤ) (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    ∃ p : ℕ, p.Prime ∧ ¬ IsSquare (a : ZMod p) ∧ ¬ IsSquare (b : ZMod p) := by
  let m := a.natAbs * b.natAbs
  have nonzero (c : ℤ) (hc : ¬ IsSquare c) : c.natAbs ≠ 0 := by
    simpa using (fun e : c = 0 => hc ⟨0, by simp [e]⟩)
  have hm : m ≠ 0 := mul_ne_zero (nonzero a ha) (nonzero b hb)
  have da : a.natAbs ∣ m := dvd_mul_right _ _
  have db : b.natAbs ∣ m := dvd_mul_left _ _
  have symbol_sign (c : ℤ) (dc : c.natAbs ∣ m) (n : ℕ) (hn : n.Coprime (8 * m)) :
      jacobiSym c n = 1 ∨ jacobiSym c n = -1 :=
    jacobiSym.eq_one_or_neg_one (gcd_one (hn.of_dvd_right (dc.trans (dvd_mul_left m 8))).symm)
  have odd_coprime (n : ℕ) (hn : n.Coprime (8 * m)) : Odd n := by
    rw [Nat.odd_iff]
    have h2 : ¬ 2 ∣ n := Nat.prime_two.coprime_iff_not_dvd.mp
      (hn.of_dvd_right (show 2 ∣ 8 * m from (by decide : 2 ∣ 8).trans (dvd_mul_right 8 m))).symm
    rw [Nat.dvd_iff_mod_eq_zero] at h2
    omega
  obtain ⟨x, hx, hxa⟩ := witness hm da ha
  obtain ⟨y, hy, hyb⟩ := witness hm db hb
  obtain ⟨n, hn, hna, hnb⟩ :
      ∃ n : ℕ, n.Coprime (8 * m) ∧ jacobiSym a n = -1 ∧ jacobiSym b n = -1 := by
    rcases symbol_sign b db x hx with hxb | hxb
    · rcases symbol_sign a da y hy with hya | hya
      · have hx0 := (odd_coprime x hx).pos.ne'
        have hy0 := (odd_coprime y hy).pos.ne'
        refine ⟨x * y, hx.mul_left hy, ?_, ?_⟩
        · rw [jacobiSym.mul_right' _ hx0 hy0, hxa, hya, mul_one]
        · rw [jacobiSym.mul_right' _ hx0 hy0, hxb, hyb, one_mul]
      · exact ⟨y, hy, hya, hyb⟩
    · exact ⟨x, hx, hxa, hxb⟩
  obtain ⟨p, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 2 (mul_ne_zero (by decide) hm) hn
  have hpodd := hp.eq_two_or_odd'.resolve_left (by omega)
  have transfer (c : ℤ) (dc : c.natAbs ∣ m) (hc : jacobiSym c n = -1) :
      ¬ IsSquare (c : ZMod p) := by
    have hdiv : 4 * c.natAbs ∣ 8 * m := Nat.mul_dvd_mul (by decide) dc
    apply nonsquare_of_jacobiSym_eq_neg_one
    rw [jacobiSym.mod_right c hpodd, (hmod.of_dvd hdiv : p % _ = n % _),
      ← jacobiSym.mod_right c (odd_coprime n hn), hc]
  exact ⟨p, hp, transfer a da hna, transfer b db hnb⟩

end OMA.P_RationalDistanceProblem_rational_distance_problem_R1_H2_R1_H2

theorem OMA.solution : OMA.R_RationalDistanceProblem_rational_distance_problem_R1_H2_R1.H2 := by
  exact OMA.P_RationalDistanceProblem_rational_distance_problem_R1_H2_R1_H2.simultaneous
