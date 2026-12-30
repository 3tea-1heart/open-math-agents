import OMAReductions.R_Erdos770_erdos_770_parts_ii_R2_H2_R1

/-!
# Prime fields for the prime-power step of Erdős 770(ii)

The odd-exponent obstruction uses consecutive quotients of the common divisor
minus one. Both remaining existence questions are phrased in terms of roots
of the small prime residues.
-/

-- Reduction Erdos770.erdos_770.parts.ii.R2.H2.R1.H2.R1 of step Erdos770.erdos_770.parts.ii.R2.H2.R1.H2
-- Credit: @GTXFerrari

namespace OMA.R_Erdos770_erdos_770_parts_ii_R2_H2_R1_H2_R1

/-- For large initial segments, find one prime field in which each small
prime has all odd-index roots. -/
def H1 : Prop :=
  ∀ M : ℕ, 65537 ≤ M → ∃ q : ℕ, q.Prime ∧ M < q ∧
    ∀ a : ℕ, a.Prime → a ≤ M → ∀ r : ℕ, Nat.Coprime 2 r → ∃ x : ZMod q, x ^ r = a

/-- At odd p, use the cofinal scale 2K³ and the necessary size bound K⁷.
Only exponents r coprime to p need be considered. -/
def H2 : Prop :=
  ∀ K p : ℕ, 2 ≤ K → p.Prime → Odd p →
    ∃ q : ℕ, q.Prime ∧ K ^ 7 < q ∧
      ∀ a : ℕ, a.Prime → a ≤ 2 * K ^ 3 →
        ∀ r : ℕ, p.Coprime r → ∃ x : ZMod q, x ^ r = a

/-- Subtracting one from a nonzero residue subtracts one from its representative. -/
lemma residue_step {v t : ℕ} (ht : 0 < t) (hv : v % t ≠ 0) :
    (v + (t - 1)) % t + 1 = v % t := by
  have h : 0 < v := by by_contra! e; simp [show v = 0 by omega] at hv
  have e : v + (t - 1) = (v - 1) + t := by omega
  rw [e, Nat.add_mod_right]
  have hv' : v % t = ((v - 1) % t + 1) % t := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel h]
  have hm := Nat.mod_lt (v - 1) ht
  rcases lt_or_eq_of_le (show (v - 1) % t + 1 ≤ t by omega) with hh | hh
  · exact ((Nat.mod_eq_of_lt hh).symm.trans hv'.symm)
  · rw [hh, Nat.mod_self] at hv'
    contradiction

/-- A jump of t or t−1 strictly decreases the lexicographic rank of the
two residues, provided both starting residues are nonzero. -/
lemma rank_drop {v w t : ℕ} (ht : 1 ≤ t) (hv : v % t ≠ 0) (hv' : v % (t + 1) ≠ 0)
    (lo : v + (t - 1) ≤ w) (hi : w ≤ v + t) :
    w % t * (t + 1) + w % (t + 1) < v % t * (t + 1) + v % (t + 1) := by
  rcases show w = v + (t - 1) ∨ w = v + t by omega with rfl | rfl
  · have a := congrArg (fun z => z * (t + 1)) (residue_step ht hv)
    rw [Nat.add_mul, one_mul] at a
    have b := Nat.mod_lt (v + (t - 1)) (show 0 < t + 1 by omega)
    omega
  · have a := residue_step (Nat.succ_pos t) hv'
    change (v + t) % (t + 1) + 1 = v % (t + 1) at a
    rw [Nat.add_mod_right]
    omega

/-- If D lies between two successive quadratic envelopes then the two
adjacent quotients differ by exactly k or k+1. -/
lemma quotient_jump {D m k : ℕ} (hm : 0 < m)
    (lo : k * (m + 1) ^ 2 ≤ D) (hi : D < (k + 1) * m ^ 2) :
    D / (m + 1) + k ≤ D / m ∧ D / m ≤ D / (m + 1) + (k + 1) := by
  let v := D / (m + 1)
  have a : k * m ≤ v := (Nat.le_div_iff_mul_le (by omega)).2 (by
    nlinarith [Nat.zero_le (k * m)])
  have b : v < (k + 1) * m := (Nat.div_lt_iff_lt_mul (by omega)).2 (by
    nlinarith [Nat.zero_le (k * m)])
  constructor
  · apply (Nat.le_div_iff_mul_le hm).2
    change (v + k) * m ≤ D
    have h : v * (m + 1) ≤ D := Nat.div_mul_le_self _ _
    nlinarith
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hm).2
    have h : D < (m + 1) * (v + 1) := Nat.lt_mul_div_succ _ (by omega)
    change D < (v + (k + 1) + 1) * m
    nlinarith

/-- A small divisor of a small quotient would write D+1 in the forbidden form. -/
lemma forbid_quotient {M D m j : ℕ}
    (avoid : ∀ a b c d : ℕ, 1 ≤ a → a ≤ M → 1 ≤ b → b ≤ M →
      1 ≤ c → c ≤ M → 1 ≤ d → d ≤ M → a * (b * c) + d ≠ D + 1)
    (hm : 1 ≤ m) (hm' : m ≤ M) (hD : M ≤ D)
    (hj : 1 ≤ j) (hj' : j ≤ M) (small : D / m ≤ j * M) :
    D / m % j ≠ 0 := by
  intro h
  obtain ⟨c, he⟩ := Nat.dvd_of_mod_eq_zero h
  have hc : 1 ≤ c := by
    have hpos := Nat.div_pos (hm'.trans hD) hm
    by_contra! bad
    rw [he, show c = 0 by omega, mul_zero] at hpos
    omega
  have hc' := Nat.le_of_mul_le_mul_left (he ▸ small : j * c ≤ j * M) hj
  have hr := Nat.mod_lt D (show 0 < m from hm)
  apply avoid m j c (D % m + 1) hm hm' hj hj' hc hc' (by omega) (by omega)
  rw [← he, ← Nat.add_assoc, Nat.div_add_mod]

/-- On an interval where each quotient changes by k or k+1, the ranks
strictly increase as the denominator increases. -/
lemma rank_interval {A B D k : ℕ}
    (hab : A ≤ B) (ha : 1 ≤ A)
    (lo : k * B ^ 2 ≤ D) (hi : D < (k + 1) * A ^ 2)
    (avoid : ∀ m : ℕ, A ≤ m → m ≤ B →
      D / m % (k + 1) ≠ 0 ∧ D / m % (k + 2) ≠ 0) :
    B - A < (k + 1) * (k + 2) := by
  let rank (m : ℕ) := D / m % (k + 1) * (k + 2) + D / m % (k + 2)
  have inc (m : ℕ) (h : A ≤ m) (h' : m < B) : rank m < rank (m + 1) := by
    obtain ⟨one, two⟩ := avoid (m + 1) (by omega) h'
    have l := (Nat.mul_le_mul_left k (Nat.pow_le_pow_left (show m+1 ≤ B by omega) 2)).trans lo
    have u := hi.trans_le (Nat.mul_le_mul_left (k+1) (Nat.pow_le_pow_left h 2))
    obtain ⟨x,y⟩ := quotient_jump (by omega) l u
    exact rank_drop (Nat.succ_pos k) one two x y
  have f (m : ℕ) (h : A ≤ m) (h' : m ≤ B) : m - A ≤ rank m := by
    induction m, h using Nat.le_induction with
    | base => simp
    | succ m h ih =>
      have h₁ := inc m h h'
      have h₂ := ih (by omega)
      omega
  have u := Nat.mod_lt (D / B) (show 0 < k + 1 by omega)
  have v := Nat.mod_lt (D / B) (show 0 < k + 2 by omega)
  have w := Nat.mul_le_mul_right (k + 2) (show D / B % (k + 1) + 1 ≤ k + 1 from u)
  rw [Nat.add_mul, one_mul] at w
  apply lt_of_le_of_lt (f B hab le_rfl)
  unfold rank
  omega

/-- Iterating the interval obstruction. At step k+1 we spend at most
(k+1)³ − k³ consecutive denominators to gain one unit of slope. -/
lemma product_sum_bound {M D : ℕ} (hD : M ≤ D)
    (avoid : ∀ a b c d : ℕ, 1 ≤ a → a ≤ M → 1 ≤ b → b ≤ M →
      1 ≤ c → c ≤ M → 1 ≤ d → d ≤ M → a * (b * c) + d ≠ D + 1) :
    ∀ K : ℕ, K + 1 ≤ M → K ^ 3 < M → K * (M - K ^ 3) ^ 2 ≤ D := by
  intro K
  induction K with
  | zero => simp
  | succ k ih =>
    intro hk hM
    change k + 1 + 1 ≤ M at hk
    change (k + 1) ^ 3 < M at hM
    by_contra! hi
    have hpow := Nat.pow_le_pow_left (Nat.le_succ k) 3
    change k ^ 3 ≤ (k + 1) ^ 3 at hpow
    let A := M - (k + 1) ^ 3
    let B := M - k ^ 3
    have ha : 1 ≤ A := by unfold A; omega
    have hab : A ≤ B := by unfold A B; omega
    have hb : B ≤ M := Nat.sub_le _ _
    have hquot (m : ℕ) (h : A ≤ m) (h' : m ≤ B) (j : ℕ)
        (hj : k + 1 ≤ j) (hj' : j ≤ M) : D / m % j ≠ 0 := by
      apply forbid_quotient avoid (ha.trans h) (h'.trans hb) hD (by omega) hj'
      apply Nat.le_of_lt
      apply (Nat.div_lt_iff_lt_mul (ha.trans h)).2
      apply lt_of_lt_of_le hi
      rw [sq, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul hj (by omega)) h
    by_cases hz : k = 0
    · have a := hquot A le_rfl hab (k + 1) le_rfl (by omega)
      rw [hz] at a
      exact a (Nat.mod_one _)
    have len := rank_interval hab ha (ih (by omega) (by omega)) hi (fun m h h' =>
      ⟨hquot m h h' _ le_rfl (by omega), hquot m h h' _ (by omega) (by omega)⟩)
    have width : k ^ 3 + (k + 1) * (k + 2) ≤ (k + 1) ^ 3 := by
      nlinarith [show 1 ≤ k by omega]
    unfold A B at len
    omega

/-- In odd degree a product of three roots and one further root cannot
sum to zero modulo a number larger than two. -/
lemma odd_bound {M q n : ℕ} (hm : 2 ≤ M) (hq : M < q) (hn : Odd n)
    (roots : ∀ a : ℕ, 1 ≤ a → a ≤ M → (a : ZMod q) ^ n = 1)
    (K : ℕ) (hk : K + 1 ≤ M) (hM : K ^ 3 < M) :
    K * (M - K ^ 3) ^ 2 < q := by
  have hq' : q - 1 + 1 = q := by omega
  suffices K * (M - K ^ 3) ^ 2 ≤ q - 1 by omega
  refine product_sum_bound (by omega) ?_ K hk hM
  intro a b c d ha ha' hb hb' hc hc' hd hd' h
  rw [hq'] at h
  have hz : (a : ZMod q) * (b * (c : ZMod q)) = -(d : ZMod q) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, h, ZMod.natCast_self]
  have he := congrArg (fun z : ZMod q => z ^ n) hz
  simp only [mul_pow, roots a ha ha', roots b hb hb', roots c hc hc', hn.neg_pow,
    roots d hd hd', one_mul] at he
  have ht : (↑(2 : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]
    exact eq_neg_iff_add_eq_zero.mp he
  have bad := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).mp ht)
  omega

/-- Convert between divisibility of a natural subtraction and a root equation. -/
lemma root_iff {a n q : ℕ} (ha : 1 ≤ a) :
    q ∣ a ^ n - 1 ↔ (a : ZMod q) ^ n = 1 := by
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow n a ha), ← ZMod.natCast_eq_natCast_iff,
    Nat.cast_pow, Nat.cast_one, eq_comm]

/-- The Fermat prime 65537 supplies a single dyadic certificate for the full
interval through 65536. -/
theorem dyadic_initial (M : ℕ) (hm : M < 65537) :
    ∃ k d : ℕ, 1 < d ∧ ∀ a : ℕ, 2 ≤ a → a ≤ M → d ∣ a ^ (2 ^ k) - 1 := by
  have : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  refine ⟨16, 65537, by decide, ?_⟩
  intro a ha h
  apply (root_iff (by omega : 1 ≤ a)).mpr
  have nz : (a : ZMod 65537) ≠ 0 := by
    intro he
    have := Nat.le_of_dvd (by omega : 0 < a) ((ZMod.natCast_eq_zero_iff _ _).mp he)
    omega
  exact ZMod.pow_card_sub_one_eq_one nz

/-- A p-power root of unity has an r-th root in the same ring whenever
r is coprime to p. The inverse exponent lives modulo p^k. -/
lemma lift_root {q p k : ℕ} (hp : p.Prime) (z : ZMod q) (hz : z ^ (p ^ k) = 1)
    (r : ℕ) (hr : p.Coprime r) : ∃ x : ZMod q, x ^ r = z := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let t := ((r : ZMod (p ^ k))⁻¹).val
  have h : t * r ≡ 1 [MOD p ^ k] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold t
    rw [Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val, mul_comm]
    exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr (hr.symm.pow_right k))
  exact ⟨z ^ t, by rw [← pow_mul, pow_eq_pow_of_modEq h hz, pow_one]⟩

/-- One prime factor of a witness works for every base and must exceed M. -/
lemma common_prime {M n d : ℕ} (hn : 0 < n) (hd : 1 < d)
    (h : ∀ i : ℕ, 2 ≤ i → i ≤ M → d ∣ i ^ n - 1) :
    ∃ q : ℕ, q ∣ d ∧ q.Prime ∧ M < q ∧ ∀ a : ℕ, 1 ≤ a → a ≤ M → (a : ZMod q) ^ n = 1 := by
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hd.ne'
  have root (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ M) : (a : ZMod q) ^ n = 1 := by
    rcases ha.eq_or_lt with hh | hh
    · simp [← hh]
    exact (root_iff ha).mp (hqd.trans (h a hh ha'))
  refine ⟨q,hqd,hq,?_,root⟩
  by_contra! le
  have : Fact q.Prime := ⟨hq⟩
  have bad := root q hq.pos le
  simp [zero_pow hn.ne'] at bad

/-- For any odd exponent, every nontrivial common divisor for the first
2K³ bases is larger than K⁷. No primality assumption on d or n is needed. -/
theorem odd_common_bound {K n d : ℕ} (hk : 2 ≤ K) (hn : Odd n) (hd : 1 < d)
    (h : ∀ i : ℕ, 2 ≤ i → i ≤ 2 * K ^ 3 → d ∣ i ^ n - 1) : K ^ 7 < d := by
  obtain ⟨q,hqd,_,hm,roots⟩ := common_prime hn.pos hd h
  have hK : K ≤ K ^ 3 := Nat.le_self_pow (by decide) _
  have big := odd_bound (by omega) hm hn roots K (by omega) (by omega)
  rw [show 2 * K ^ 3 - K ^ 3 = K ^ 3 by omega, show K * (K ^ 3) ^ 2 = K ^ 7 by ring] at big
  exact big.trans_le (Nat.le_of_dvd (by omega) hqd)

/-- Every witness supplies the two types of root data required above.
In particular the cutoff K⁷ follows from the odd-exponent obstruction. -/
theorem necessary (h : ∀ M p : ℕ, p.Prime → ∃ k d : ℕ, 1 < d ∧
    ∀ i : ℕ, 2 ≤ i → i ≤ M → d ∣ i ^ (p ^ k) - 1) : H1 ∧ H2 := by
  constructor
  · intro M _
    obtain ⟨k,d,hd,h⟩ := h M 2 Nat.prime_two
    obtain ⟨q,_,hq,hm,roots⟩ := common_prime (by positivity) hd h
    exact ⟨q,hq,hm,fun a ha ha' => lift_root Nat.prime_two _ (roots a ha.pos ha')⟩
  · intro K p hk hp ho
    obtain ⟨k,d,hd,h⟩ := h (2 * K ^ 3) p hp
    obtain ⟨q,_,hq,hm,roots⟩ := common_prime (pow_pos hp.pos k) hd h
    have big := odd_common_bound hk (ho.pow : Odd (p ^ k)) hq.one_lt
      (fun i hi hi' => (root_iff (by omega : 1 ≤ i)).mpr (roots i (by omega) hi'))
    exact ⟨q,hq,big,fun a ha ha' => lift_root hp _ (roots a ha.pos ha')⟩

/-- The part of q−1 coprime to p is the one root index needed for sufficiency.
It leaves a common exponent p^k, even though the roots vary with the prime base. -/
lemma suffice_roots {M p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hm : M < q)
    (roots : ∀ a : ℕ, a.Prime → a ≤ M → ∀ r : ℕ, p.Coprime r → ∃ x : ZMod q, x ^ r = a) :
    ∃ k : ℕ, ∀ i : ℕ, 2 ≤ i → i ≤ M → q ∣ i ^ (p ^ k) - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k,r,hr,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show q - 1 ≠ 0 by have := hq.two_le; omega) p hp.ne_one
  have small (a : ℕ) (ha : a.Prime) (ha' : a ≤ M) : (a : ZMod q) ^ (p ^ k) = 1 := by
    obtain ⟨x,hx⟩ := roots a ha ha' r (hp.coprime_iff_not_dvd.mpr hr)
    have hn : (a : ZMod q) ≠ 0 := by
      intro bad
      exact (ha'.trans_lt hm).not_ge (Nat.le_of_dvd ha.pos ((ZMod.natCast_eq_zero_iff _ _).mp bad))
    have hr0 : r ≠ 0 := fun h => hr (h ▸ dvd_zero _)
    have hx0 : x ≠ 0 := fun h => hn (by rw [← hx, h, zero_pow hr0])
    rw [← hx, ← pow_mul, mul_comm, ← he, ZMod.pow_card_sub_one_eq_one hx0]
  have all (i : ℕ) : 1 ≤ i → i ≤ M → (i : ZMod q) ^ (p ^ k) = 1 := by
    induction i using induction_on_primes with
    | zero => omega
    | one => simp
    | prime_mul a b ha ih =>
      intro h h'
      have hb : 1 ≤ b := Nat.pos_of_mul_pos_left h
      have ha' := (Nat.le_mul_of_pos_right a hb).trans h'
      have hb' := (Nat.le_mul_of_pos_left b ha.pos).trans h'
      rw [Nat.cast_mul, mul_pow, small a ha ha', ih hb hb', one_mul]
  exact ⟨k,fun i hi hi' => (root_iff (by omega : 1 ≤ i)).mpr (all i (by omega) hi')⟩

theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_parts_ii_R2_H2_R1.H2 := by
  intro h₁ h₂ M p hp
  rcases hp.eq_two_or_odd' with rfl | ho
  · by_cases hs : M < 65537
    · exact dyadic_initial M hs
    obtain ⟨q,hq,hm,roots⟩ := h₁ M (by omega)
    obtain ⟨k,hk⟩ := suffice_roots hp hq hm roots
    exact ⟨k,q,hq.one_lt,hk⟩
  let K := max 2 M
  have hk : 2 ≤ K := le_max_left _ _
  obtain ⟨q,hq,hbig,roots⟩ := h₂ K p hk hp ho
  have ha : K ≤ K ^ 3 := Nat.le_self_pow (by decide) _
  have hb : K * K ^ 3 ≤ K ^ 7 := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hm : 2 * K ^ 3 < q := lt_of_le_of_lt ((Nat.mul_le_mul_right _ hk).trans hb) hbig
  obtain ⟨k,hk'⟩ := suffice_roots hp hq hm roots
  have : M ≤ K := le_max_right _ _
  exact ⟨k,q,hq.one_lt,fun i hi hi' => hk' i hi (by omega)⟩

end OMA.R_Erdos770_erdos_770_parts_ii_R2_H2_R1_H2_R1
