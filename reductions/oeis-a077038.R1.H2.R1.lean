import OMAReductions.R_oeis_a077038_R1

-- Reduction oeis-a077038.R1.H2.R1 of step oeis-a077038.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a077038_R1_H2_R1

/-!
# Sifting the two cubics and separating the parity estimates

Let x = r + Mk. First remove indices at which either cubic value has a
prime factor at most z. For T = L z! and a ≤ z ≤ L, local admissibility
gives at least L indices in [T, 2T) after this first sieve. We prove this
by the Chinese remainder theorem and an injection into the interval.

Now increase the cutoff to x at each k. Call the survivors S. For large
T, both values lie strictly between 1 and (x+1)^3. Each therefore has
one or two prime factors with multiplicity. Write s(n) = (-1)^Ω(n).
The proof below gives an exact count P of simultaneous prime hits in S,

    4P = |S| - ∑ (s(u) + s(v)) + ∑ s(u)s(v),

where u = x^3 - a and v = x^3 + b. All sums run over S.

H1 asks for square-root retention along a sequence of blocks. This
would give at least z survivors there. H2 bounds the sum of the marginal
signs from above. H3 bounds the correlation from below. For example,
opposite signs everywhere would meet H2 but fail H3, while two positive
signs everywhere would meet H3 but fail H2. Both sign estimates allow an
empty S. In combination they give 16P ≥ |S| ≥ z on the selected blocks.

These three analytic estimates remain open here. The finite sieve alone
does not establish the prime-value prediction of Schinzel's hypothesis H
for this pair. See also the public discussion of the case (a,b) = (2,4)
on the parent step.
-/
open Finset Polynomial
open scoped Classical

theorem wheel_lower {a b M r z L : ℕ} (hM : 0 < M) (ha : a ≤ z) (hz : z ≤ L)
    (hadm : ∀ p : ℕ, p.Prime → ∃ k : ℕ, ((r + M*k : ℕ) : ZMod p)^3 ≠ (a : ZMod p) ∧
      ((r + M*k : ℕ) : ZMod p)^3 ≠ -(b : ZMod p)) :
    let T := L * z.factorial
    let x := fun k => r + M*k
    L ≤ ((Ico T (2*T)).filter fun k =>
      ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ (x k)^3 - a ∧ ¬ p ∣ (x k)^3 + b).card := by
  intro T x
  have hloc : ∀ p : ℕ, ∃ k : ℕ, p.Prime →
      ((r + M*k : ℕ) : ZMod p)^3 ≠ (a : ZMod p) ∧
      ((r + M*k : ℕ) : ZMod p)^3 ≠ -(b : ZMod p) := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨k, hk⟩ := hadm p hp
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose c hc using hloc
  obtain ⟨w, hw⟩ := Nat.chineseRemainderOfFinset c id z.primesLE
    (fun p hp => (Nat.mem_primesLE.mp hp).2.ne_zero)
    (fun _ hp _ hq hpq => (Nat.coprime_primes (Nat.mem_primesLE.mp hp).2
      (Nat.mem_primesLE.mp hq).2).mpr hpq)
  let j := w % z.factorial
  have hf := Nat.factorial_pos z
  have hj : j < z.factorial := Nat.mod_lt _ hf
  have ht : L ≤ T := Nat.le_mul_of_pos_right _ hf
  rw [← card_range L]
  refine card_le_card_of_injOn (fun i => T + j + i * z.factorial) ?_ ?_
  · intro i hi
    let k := T + j + i * z.factorial
    have hi' : (i+1) * z.factorial ≤ T :=
      Nat.mul_le_mul_right _ (mem_range.mp hi)
    rw [Nat.add_mul, one_mul] at hi'
    have hk : T ≤ k ∧ k < 2*T := by unfold k; omega
    refine mem_filter.mpr ⟨mem_Ico.mpr hk, ?_⟩
    intro p hp hpz
    have hd : p ∣ z.factorial := hp.dvd_factorial.mpr hpz
    have hkmod : k ≡ c p [MOD p] := by
      have ht0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd L)
      have hi0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd i)
      have h0 : j ≡ w [MOD p] := (Nat.mod_modEq w z.factorial).of_dvd hd
      have h1 : k ≡ w [MOD p] := by
        simpa only [k, T, zero_add, add_zero] using (ht0.add h0).add hi0
      exact h1.trans (hw p (Nat.mem_primesLE.mpr ⟨hpz, hp⟩))
    have hcast : (x k : ZMod p) = ((r + M*c p : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((hkmod.mul_left M).add_left r)
    have hx : k ≤ x k := (Nat.le_mul_of_pos_left _ hM).trans (Nat.le_add_left _ _)
    have hax : a ≤ x k ^ 3 :=
      ha.trans (hz.trans (ht.trans (hk.1.trans (hx.trans (Nat.le_self_pow (by decide) _)))))
    change (¬ p ∣ x k ^ 3 - a) ∧ (¬ p ∣ x k ^ 3 + b)
    constructor
    · intro hdv
      have h := (ZMod.natCast_eq_zero_iff _ p).mpr hdv
      rw [Nat.cast_sub hax, Nat.cast_pow, hcast] at h
      exact (hc p hp).1 (sub_eq_zero.mp h)
    · intro hdv
      have h := (ZMod.natCast_eq_zero_iff _ p).mpr hdv
      rw [Nat.cast_add, Nat.cast_pow, hcast] at h
      exact (hc p hp).2 (eq_neg_of_add_eq_zero_left h)
  · intro i _ i' _ h
    exact Nat.eq_of_mul_eq_mul_right hf (Nat.add_left_cancel h)

theorem lower_prod (l : List ℕ) (m : ℕ) (h : ∀ p ∈ l, m ≤ p) :
    m ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

theorem rough_sign {n x : ℕ} (h₁ : 1 < n) (h₃ : n < (x+1)^3)
    (hrough : ∀ p : ℕ, p.Prime → p ≤ x → ¬ p ∣ n) :
    (if Even n.primeFactorsList.length then (1 : ℤ) else -1) =
      (if n.Prime then -1 else 1) := by
  have hn : n ≠ 0 := by omega
  have hprod := Nat.prod_primeFactorsList hn
  have hlength : n.primeFactorsList.length < 3 := by
    by_contra! h
    have hl := lower_prod n.primeFactorsList (x+1) (by
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := (Nat.mem_primeFactorsList hn).mp hp
      exact Nat.lt_of_not_le (fun hpx => hrough p hp₁ hpx hp₂))
    rw [hprod] at hl
    exact h₃.not_ge ((Nat.pow_le_pow_right (by omega : 0 < x+1) h).trans hl)
  by_cases hp : n.Prime
  · simp [hp, Nat.primeFactorsList_prime hp]
  rw [if_neg hp]
  have hn₂ : n.primeFactorsList.length = 2 := by
    have hn₀ : n.primeFactorsList.length ≠ 0 := by
      intro h
      rw [List.length_eq_zero_iff.mp h, List.prod_nil] at hprod
      omega
    have hn₁ : n.primeFactorsList.length ≠ 1 := by
      intro h
      obtain ⟨p, hl⟩ := List.length_eq_one_iff.mp h
      have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hl])
      rw [hl, List.prod_singleton] at hprod
      exact hp (hprod ▸ hpp)
    omega
  simp [hn₂]

theorem pair_count {S : Finset ℕ} (u v : ℕ → ℕ)
    (f : ℕ → ℤ) (hf : ∀ k ∈ S, f (u k) = (if (u k).Prime then -1 else 1))
    (hg : ∀ k ∈ S, f (v k) = (if (v k).Prime then -1 else 1)) :
    4 * ((S.filter fun k => (u k).Prime ∧ (v k).Prime).card : ℤ) =
      S.card - (∑ k ∈ S, (f (u k) + f (v k))) + ∑ k ∈ S, f (u k) * f (v k) := by
  calc
    _ = ∑ k ∈ S, if (u k).Prime ∧ (v k).Prime then (4 : ℤ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ k ∈ S, ((1 : ℤ) - (f (u k) + f (v k)) + f (u k) * f (v k)) := by
      refine sum_congr rfl ?_
      intro k hk
      rw [hf k hk, hg k hk]
      by_cases h₁ : (u k).Prime <;> by_cases h₂ : (v k).Prime <;> norm_num [h₁, h₂]
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib]; simp

/-- The sieve up to the moving cutoff retains at least the square root
of the number of admissible candidates at the short cutoff. -/
def H1 : Prop :=
  ∀ a b M r : ℕ, (a = 2 ∨ a = 3) → 0 < b → Even (a + b) → 4 < a + b → 0 < M →
    let f : ℚ[X] := C (M : ℚ) * X + C (r : ℚ)
    Irreducible (f ^ 3 - C (a : ℚ)) → Irreducible (f ^ 3 + C (b : ℚ)) →
    (∀ p : ℕ, p.Prime → ∃ k : ℕ, ((r + M*k : ℕ) : ZMod p)^3 ≠ (a : ZMod p) ∧
      ((r + M*k : ℕ) : ZMod p)^3 ≠ -(b : ZMod p)) →
    ∀ N : ℕ, ∃ z L : ℕ, N ≤ z ∧ z^2 ≤ L ∧
    let T := L * z.factorial
    let x := fun k => r + M*k
    let u := fun k => (x k)^3 - a
    let v := fun k => (x k)^3 + b
    let S := (Ico T (2*T)).filter fun k =>
      ∀ p : ℕ, p.Prime → p ≤ x k → ¬ p ∣ u k ∧ ¬ p ∣ v k
    let W := (Ico T (2*T)).filter fun k =>
      ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ u k ∧ ¬ p ∣ v k
    W.card ≤ S.card ^ 2

/-- Upper bound on the sum of the two marginal Liouville sums. -/
def H2 : Prop :=
  ∀ a b M r : ℕ, (a = 2 ∨ a = 3) → 0 < b → Even (a + b) → 4 < a + b → 0 < M →
    let f : ℚ[X] := C (M : ℚ) * X + C (r : ℚ)
    Irreducible (f ^ 3 - C (a : ℚ)) → Irreducible (f ^ 3 + C (b : ℚ)) →
    (∀ p : ℕ, p.Prime → ∃ k : ℕ, ((r + M*k : ℕ) : ZMod p)^3 ≠ (a : ZMod p) ∧
      ((r + M*k : ℕ) : ZMod p)^3 ≠ -(b : ZMod p)) →
    ∃ N : ℕ, ∀ T : ℕ, N ≤ T →
    let x := fun k => r + M*k
    let u := fun k => (x k)^3 - a
    let v := fun k => (x k)^3 + b
    let S := (Ico T (2*T)).filter fun k =>
      ∀ p : ℕ, p.Prime → p ≤ x k → ¬ p ∣ u k ∧ ¬ p ∣ v k
    let sgn := fun n : ℕ => if Even n.primeFactorsList.length then (1 : ℤ) else -1
    2 * (∑ k ∈ S, (sgn (u k) + sgn (v k))) ≤ (S.card : ℤ)

/-- Lower bound on the two-point Liouville correlation. -/
def H3 : Prop :=
  ∀ a b M r : ℕ, (a = 2 ∨ a = 3) → 0 < b → Even (a + b) → 4 < a + b → 0 < M →
    let f : ℚ[X] := C (M : ℚ) * X + C (r : ℚ)
    Irreducible (f ^ 3 - C (a : ℚ)) → Irreducible (f ^ 3 + C (b : ℚ)) →
    (∀ p : ℕ, p.Prime → ∃ k : ℕ, ((r + M*k : ℕ) : ZMod p)^3 ≠ (a : ZMod p) ∧
      ((r + M*k : ℕ) : ZMod p)^3 ≠ -(b : ZMod p)) →
    ∃ N : ℕ, ∀ T : ℕ, N ≤ T →
    let x := fun k => r + M*k
    let u := fun k => (x k)^3 - a
    let v := fun k => (x k)^3 + b
    let S := (Ico T (2*T)).filter fun k =>
      ∀ p : ℕ, p.Prime → p ≤ x k → ¬ p ∣ u k ∧ ¬ p ∣ v k
    let sgn := fun n : ℕ => if Even n.primeFactorsList.length then (1 : ℤ) else -1
    (-(S.card : ℤ)) ≤ 4 * (∑ k ∈ S, sgn (u k) * sgn (v k))


theorem main : H1 → H2 → H3 → OMA.R_oeis_a077038_R1.H2 := by
  intro hs hm hc a b M r ha hb he hg hM f h₁ h₂ hadm
  specialize hs a b M r ha hb he hg hM h₁ h₂ hadm
  obtain ⟨N, hm⟩ := hm a b M r ha hb he hg hM h₁ h₂ hadm
  obtain ⟨N', hc⟩ := hc a b M r ha hb he hg hM h₁ h₂ hadm
  apply Set.infinite_of_forall_exists_gt
  intro D
  obtain ⟨z, L, hz, hL, hsize⟩ := hs (D + N + N' + a + b + 5)
  let T := L * z.factorial
  let x := fun k => r + M*k
  let u := fun k => (x k)^3 - a
  let v := fun k => (x k)^3 + b
  let S := (Ico T (2*T)).filter fun k =>
    ∀ p : ℕ, p.Prime → p ≤ x k → ¬ p ∣ u k ∧ ¬ p ∣ v k
  let sgn := fun n : ℕ => if Even n.primeFactorsList.length then (1 : ℤ) else -1
  have hzL : z ≤ L := (Nat.le_self_pow (by decide : 2 ≠ 0) z).trans hL
  have hzT : z ≤ T := hzL.trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  have hcard : z ≤ S.card := by
    have hW := wheel_lower hM (by omega : a ≤ z) hzL hadm
    have hle : z^2 ≤ S.card^2 := hL.trans (hW.trans hsize)
    by_contra! h
    exact hle.not_gt (Nat.pow_lt_pow_left h (by decide))
  have hsign : ∀ k ∈ S, (sgn (u k) = if (u k).Prime then -1 else 1) ∧
      (sgn (v k) = if (v k).Prime then -1 else 1) := by
    intro k hk
    obtain ⟨hI, hR⟩ := mem_filter.mp hk
    have hzx : z ≤ x k := hzT.trans ((mem_Ico.mp hI).1.trans
      ((Nat.le_mul_of_pos_left k hM).trans (Nat.le_add_left _ _)))
    have hpow := Nat.le_self_pow (by decide : 3 ≠ 0) (x k)
    have hhigh : (x k)^3 + b < (x k + 1)^3 := by
      have hb' : b ≤ x k := by omega
      nlinarith [Nat.zero_le (x k ^ 2)]
    constructor
    · exact rough_sign (x := x k) (by unfold u; omega) (by unfold u; omega)
        (fun p hp hpx => (hR p hp hpx).1)
    · exact rough_sign (x := x k) (by unfold v; omega) hhigh
        (fun p hp hpx => (hR p hp hpx).2)
  let P := S.filter fun k => (u k).Prime ∧ (v k).Prime
  have hcount : 4 * (P.card : ℤ) = (S.card : ℤ) -
      (∑ k ∈ S, (sgn (u k) + sgn (v k))) + ∑ k ∈ S, sgn (u k) * sgn (v k) :=
    pair_count u v sgn (fun k hk => (hsign k hk).1) (fun k hk => (hsign k hk).2)
  have hm' : 2 * (∑ k ∈ S, (sgn (u k) + sgn (v k))) ≤ (S.card : ℤ) :=
    hm T (by omega)
  have hc' : -(S.card : ℤ) ≤ 4 * (∑ k ∈ S, sgn (u k) * sgn (v k)) :=
    hc T (by omega)
  have hquant : (S.card : ℤ) ≤ 16 * (P.card : ℤ) := by linarith only [hm', hc', hcount]
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  obtain ⟨hkS, hp⟩ := mem_filter.mp hk
  have hTk : T ≤ k := (mem_Ico.mp (mem_filter.mp hkS).1).1
  exact ⟨k, hp, by omega⟩

end OMA.R_oeis_a077038_R1_H2_R1
