import OMAReductions.R_oeis_a398403_R1_H2_R1

-- Step oeis-a398403.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a398403.R1.H2.R1
-- Credit: @yidakra
-- H1 := ∀ bound : ℕ, 104850 < bound → bound ≤ 105150 → ∃ r s t u v : ℕ,     bound < r ∧ r.Prime ∧ s.Prime ∧ t.Prime ∧ u.Prime ∧ v.Prime ∧     3 * s = r ^ 2 + 2 ∧ 3 * t = s ^ 2 + 2 ∧     2 * u = r ^ 2 + 1 ∧ 2 * v = s ^ 2 + 1

namespace OMA.A398403g
/-- `n` is below `(K + 1) ^ 2` and coprime to `K !`. -/
def g (K n : ℕ) : Bool :=
  Nat.blt n ((K + 1) ^ 2) && Nat.beq (n.gcd K.factorial) 1
lemma G {K n : ℕ} (h1 : 1 < n) (h : g K n = true) : n.Prime := by
  simp only [g, Bool.and_eq_true, Nat.blt_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h1, fun m a b d => ?_⟩
  have hb := Nat.le_sqrt.1 b
  have h3 := Nat.dvd_gcd d (Nat.dvd_factorial (by omega) (by nlinarith [h.1] : m ≤ K))
  rw [Nat.eq_of_beq_eq_true h.2, Nat.dvd_one] at h3
  omega
/-- A sound primality test; it finds the primes below 390625. -/
def pb (n : ℕ) : Bool :=
  Nat.blt 1 n && (g 624 n || g 24 n || g 4 n || g 1 n)
lemma L {n : ℕ} (h : pb n = true) : n.Prime := by
  simp only [pb, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h⟩ := h
  rcases h with ((h | h) | h) | h <;> exact G h1 h
def pw (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | f + 1, a, e => if e = 0 then 1 % p else pw p f (a ^ 256 % p) (e / 256) * a ^ (e % 256) % p

lemma W (p : ℕ) : ∀ f a e, e < 256 ^ f → pw p f a e = a ^ e % p
  | 0, a, e, h => by simp [pw, show e = 0 by simpa using h]
  | f + 1, a, e, h => by
    rw [pw]
    split_ifs with he
    · simp [he]
    · rw [W p f _ _ (by rw [pow_succ] at h; omega), ← Nat.pow_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_add,
        Nat.div_add_mod]

lemma W' (p a e : ℕ) : pw p e a e = a ^ e % p := W p e a e (Nat.lt_pow_self (by norm_num))

lemma D {p r q w a : ℕ} (hr : r.Prime) (hrp : r ∣ p) (hq : q.Prime) (hw : 0 < w) (hQ : q ^ w ∣ p - 1)
    (h1 : a ^ (p - 1) % p = 1) (h2 : Nat.gcd (a ^ ((p - 1) / q) % p - 1) p = 1) : q ^ w ∣ r - 1 := by
  haveI := Fact.mk hr; haveI := Fact.mk hq
  have c : ∀ x, ((x % p : ℕ) : ZMod r) = x := fun x => by
    rw [← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ hrp, ZMod.natCast_mod]
  obtain ⟨m, hm⟩ := hQ
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have e1 : (p - 1) / q = q ^ v * m := by
    rw [hm, pow_succ, mul_right_comm, Nat.mul_div_cancel _ hq.pos]
  have y1 : ((a : ZMod r) ^ m) ^ q ^ (v + 1) = 1 := by
    rw [← pow_mul, mul_comm, ← hm, ← Nat.cast_pow, ← c, h1, Nat.cast_one]
  have y2 : ¬ ((a : ZMod r) ^ m) ^ q ^ v = 1 := by
    rw [← pow_mul, mul_comm, ← e1, ← Nat.cast_pow, ← c]
    intro h
    have h0 : 0 < a ^ ((p - 1) / q) % p := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have : r ∣ a ^ ((p - 1) / q) % p - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h0, h]; simp
    exact hr.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h2 this hrp)
  rw [← orderOf_eq_prime_pow y2 y1]
  exact ZMod.orderOf_dvd_card_sub_one fun h => by
    rw [h, zero_pow (pow_pos hq.pos _).ne'] at y1; exact zero_ne_one y1

def vq (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => if m % q = 0 then vq q f (m / q) + 1 else 0

def gd (p F q : ℕ) : Bool :=
  Nat.blt 0 (vq q 40 (p - 1)) && Nat.beq ((p - 1) % q ^ vq q 40 (p - 1)) 0 && Nat.blt 0 (F % q) && pb q &&
    [2, 3, 5, 7, 11, 13, 17, 19, 23].any fun a =>
      Nat.beq (pw p (p - 1) a (p - 1)) 1 && Nat.beq (Nat.gcd (pw p ((p - 1) / q) a ((p - 1) / q) - 1) p) 1

lemma GF {p : ℕ} : ∀ (L : List ℕ) F, (∀ r, r.Prime → r ∣ p → F ∣ r - 1) → ∀ r, r.Prime → r ∣ p →
    L.foldl (fun F q => if gd p F q then F * q ^ vq q 40 (p - 1) else F) F ∣ r - 1
  | [], F, h => h
  | q :: L, F, h => GF L _ fun r hr hrp => by
    dsimp only
    split_ifs with hg
    · simp only [gd, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.any_eq_true, W'] at hg
      obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, a, -, h4, h5⟩ := hg
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (((Nat.Prime.coprime_iff_not_dvd (_root_.OMA.A398403g.L h3)).2
        fun d => h2.ne' (Nat.mod_eq_zero_of_dvd d)).pow_left _).symm (h r hr hrp)
        (D hr hrp (_root_.OMA.A398403g.L h3) h0 (Nat.dvd_of_mod_eq_zero h1) h4 h5)
    · exact h r hr hrp

def fo (p : ℕ) (L : List ℕ) : ℕ := L.foldl (fun F q => if gd p F q then F * q ^ vq q 40 (p - 1) else F) 1

def pc (p : ℕ) (L : List ℕ) : Bool :=
  Nat.blt 1 p && Nat.beq (pw p (p - 1) 2 (p - 1)) 1 && Nat.blt p (fo p L * fo p L)

lemma K {p L} (h : pc p L = true) : p.Prime := by
  simp only [pc, Bool.and_eq_true, Nat.blt_eq] at h
  by_contra hp
  have hr := Nat.minFac_prime (show p ≠ 1 by omega)
  have h3 := Nat.le_of_dvd (by have := hr.two_le; omega) (GF L 1 (fun _ _ _ => one_dvd _) _ hr (Nat.minFac_dvd p))
  have h4 := Nat.minFac_sq_le_self (by omega) hp
  have := Nat.mul_self_lt_mul_self (show p.minFac - 1 < p.minFac by have := hr.two_le; omega)
  rw [sq] at h4
  exact lt_irrefl p (h.2.trans_le ((Nat.mul_self_le_mul_self h3).trans (this.le.trans h4)))

/-- The prime factors of `r - 1` and `r + 1` for `r = 376759`. -/
def Q : List ℕ := [2, 3, 5, 6977, 9419]
lemma Z : (pb 376759 && pc 47315781361 Q && pc 746261055267318337441 Q && pc 70973672041 Q && pc 1119391582900977506161 Q) = true := by
  decide +kernel

end OMA.A398403g

open OMA.A398403g in
theorem OMA.solution : OMA.R_oeis_a398403_R1_H2_R1.H1 := by
  intro bound h1 h2
  have h := Z
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hr, hs⟩, ht⟩, hu⟩, hv⟩ := h
  exact ⟨376759, 47315781361, 746261055267318337441, 70973672041, 1119391582900977506161, by omega, L hr, K hs, K ht, K hu, K hv,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
