import OMAReductions.R_oeis_a349661_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a349661.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a349661.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a349661_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem capMod149 (n x y r k : ℕ) (hn : n % 64 = 56)
    (eq : n ≡ x^4 + y^2 + 2*r^2 + 2*4^k [MOD 64]) : k ≤ 2 := by
  by_contra! h
  have div : 64 ∣ 4^k := (show 64 ∣ 4^3 by decide).trans (Nat.pow_dvd_pow 4 h)
  have reduced : (x^4 + y^2 + 2*r^2) % 64 = 56 := by
    unfold Nat.ModEq at eq
    omega
  have xt : ∀ a : Fin 64, a.val^4 % 64 = 0 ∨ a.val^4 % 64 = 16 ∨
      a.val^4 % 8 = 1 := by decide
  have yt : ∀ a : Fin 64, a.val^2 % 64 = 0 ∨ a.val^2 % 64 = 4 ∨
      a.val^2 % 64 = 16 ∨ a.val^2 % 64 = 36 ∨ a.val^2 % 8 = 1 := by decide
  have rt : ∀ a : Fin 64, 2*a.val^2 % 64 = 0 ∨ 2*a.val^2 % 64 = 8 ∨
      2*a.val^2 % 64 = 32 ∨ 2*a.val^2 % 8 = 2 := by decide
  have hx := xt ⟨x%64, Nat.mod_lt _ (by decide)⟩
  have hy := yt ⟨y%64, Nat.mod_lt _ (by decide)⟩
  have hr := rt ⟨r%64, Nat.mod_lt _ (by decide)⟩
  dsimp only at hx hy hr
  have ex := (Nat.mod_modEq x 64).pow 4
  have ey := (Nat.mod_modEq y 64).pow 2
  have er := ((Nat.mod_modEq r 64).pow 2).mul_left 2
  have d : 8 ∣ 64 := by decide
  have ex' := ex.of_dvd d
  have ey' := ey.of_dvd d
  have er' := er.of_dvd d
  unfold Nat.ModEq at ex ey er ex' ey' er'
  rw [ex, ex'] at hx
  rw [ey, ey'] at hy
  rw [er, er'] at hr
  clear ex ey er ex' ey' er' eq hn div
  omega

theorem cap149 (n x y r k : ℕ) (hn : n % 64 = 56)
    (eq : n = x^4 + y^2 + 2*r^2 + 2*4^k) : k ≤ 2 :=
  capMod149 n x y r k hn (by rw [eq])

theorem evenFourth149 (x : ℕ) (even : 2 ∣ x) :
    (x%4 = 0 ∧ x^4%256 = 0) ∨ (x%4 = 2 ∧ x^4%256 = 16) := by
  obtain ⟨t, rfl⟩ := even
  have tab : ∀ i : Fin 16, (i.val%2 = 0 ∧ i.val^4%16 = 0) ∨
      (i.val%2 = 1 ∧ i.val^4%16 = 1) := by decide
  have h := tab ⟨t%16, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have eq := (Nat.mod_modEq t 16).pow 4
  unfold Nat.ModEq at eq
  rw [eq] at h
  rw [mul_pow, show (2:ℕ)^4 = 16 by decide]
  omega

theorem seed256_149 (a x k : ℕ) (ha : a%64 = 56) (even : 2 ∣ x)
    (hk : k = 0 ∨ k = 2 ∨ (k = 1 ∧
      (a%256 = 56 ∨ (a%256 = 120 ∧ x%4 = 2) ∨ (a%256 = 184 ∧ x%4 = 0)))) :
    ∃ y r : ℕ, x^4 + y^2 + 2*r^2 + 2*4^k ≡ a [MOD 256] := by
  have cls : a%256 = 56 ∨ a%256 = 120 ∨ a%256 = 184 ∨ a%256 = 248 := by omega
  have hx := evenFourth149 x even
  rcases hk with rfl | rfl | ⟨rfl, h⟩
  · rcases cls with h | h | h | h <;> rcases hx with hx | hx
    · exact ⟨2, 5, by unfold Nat.ModEq; omega⟩
    · exact ⟨6, 1, by unfold Nat.ModEq; omega⟩
    · exact ⟨10, 3, by unfold Nat.ModEq; omega⟩
    · exact ⟨2, 7, by unfold Nat.ModEq; omega⟩
    · exact ⟨10, 13, by unfold Nat.ModEq; omega⟩
    · exact ⟨2, 9, by unfold Nat.ModEq; omega⟩
    · exact ⟨2, 11, by unfold Nat.ModEq; omega⟩
    · exact ⟨6, 15, by unfold Nat.ModEq; omega⟩
  · rcases cls with h | h | h | h <;> rcases hx with hx | hx
    · exact ⟨4, 2, by unfold Nat.ModEq; omega⟩
    · exact ⟨0, 2, by unfold Nat.ModEq; omega⟩
    · exact ⟨4, 6, by unfold Nat.ModEq; omega⟩
    · exact ⟨0, 6, by unfold Nat.ModEq; omega⟩
    · exact ⟨12, 2, by unfold Nat.ModEq; omega⟩
    · exact ⟨8, 6, by unfold Nat.ModEq; omega⟩
    · exact ⟨4, 10, by unfold Nat.ModEq; omega⟩
    · exact ⟨0, 10, by unfold Nat.ModEq; omega⟩
  · rcases h with h | h | h
    · rcases hx with hx | hx
      · exact ⟨4, 4, by unfold Nat.ModEq; omega⟩
      · exact ⟨0, 4, by unfold Nat.ModEq; omega⟩
    · exact ⟨8, 4, by unfold Nat.ModEq; omega⟩
    · exact ⟨12, 4, by unfold Nat.ModEq; omega⟩

theorem norm16_149 (y r : ℕ) :
    let m := (y^2 + 2*r^2) % 16
    m ≠ 7 ∧ m ≠ 10 ∧ m ≠ 14 ∧ m ≠ 15 ∧ (m = 0 → 4 ∣ y ∧ 4 ∣ r) := by
  have yt : ∀ a : Fin 16, (a.val^2 % 16 = 0 ∧ 4 ∣ a.val) ∨ a.val^2 % 16 = 1 ∨
      a.val^2 % 16 = 4 ∨ a.val^2 % 16 = 9 := by decide
  have rt : ∀ a : Fin 16, (2*a.val^2 % 16 = 0 ∧ 4 ∣ a.val) ∨ 2*a.val^2 % 16 = 2 ∨
      2*a.val^2 % 16 = 8 := by decide
  have hy := yt ⟨y%16, Nat.mod_lt _ (by decide)⟩
  have hr := rt ⟨r%16, Nat.mod_lt _ (by decide)⟩
  dsimp only at hy hr ⊢
  have ey := (Nat.mod_modEq y 16).pow 2
  have er := ((Nat.mod_modEq r 16).pow 2).mul_left 2
  unfold Nat.ModEq at ey er
  rw [ey] at hy
  rw [er] at hr
  clear ey er
  omega

theorem compat149 (a x k : ℕ) (ha : a%64 = 56) :
    (∃ y r : ℕ, x^4 + y^2 + 2*r^2 + 2*4^k ≡ a [MOD 256]) ↔
    2 ∣ x ∧ (k = 0 ∨ k = 2 ∨ (k = 1 ∧
      (a%256 = 56 ∨ (a%256 = 120 ∧ x%4 = 2) ∨ (a%256 = 184 ∧ x%4 = 0)))) := by
  refine ⟨?_, fun h => seed256_149 a x k ha h.1 h.2⟩
  rintro ⟨y,r,h⟩
  have hk := capMod149 a x y r k ha (h.symm.of_dvd (by decide))
  have even : 2 ∣ x := by
    have low := h.of_dvd (by decide : 8 ∣ 256)
    unfold Nat.ModEq at low
    have xt : ∀ i : Fin 8, 2 ∣ i.val ∨ i.val^4%8 = 1 := by decide
    have yt : ∀ i : Fin 8, i.val^2%8 = 0 ∨ i.val^2%8 = 1 ∨ i.val^2%8 = 4 := by decide
    have rt : ∀ i : Fin 8, 2*i.val^2%8 = 0 ∨ 2*i.val^2%8 = 2 := by decide
    have hx := xt ⟨x%8, Nat.mod_lt _ (by decide)⟩
    have hy := yt ⟨y%8, Nat.mod_lt _ (by decide)⟩
    have hr := rt ⟨r%8, Nat.mod_lt _ (by decide)⟩
    dsimp only at hx hy hr
    have ex := (Nat.mod_modEq x 8).pow 4
    have ey := (Nat.mod_modEq y 8).pow 2
    have er := ((Nat.mod_modEq r 8).pow 2).mul_left 2
    unfold Nat.ModEq at ex ey er
    rw [ex] at hx
    rw [ey] at hy
    rw [er] at hr
    clear ex ey er h
    interval_cases k <;> omega
  refine ⟨even, ?_⟩
  rcases (show k = 0 ∨ k = 2 ∨ k = 1 by omega) with e | e | rfl
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  refine Or.inr (Or.inr ⟨rfl, ?_⟩)
  have hx := evenFourth149 x even
  unfold Nat.ModEq at h
  obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := (norm16_149 y r).2.2.2.2 (by omega)
  rw [show x^4 + (4*u)^2 + 2*(4*v)^2 + 2*4^1 = x^4 + 16*(u^2+2*v^2) + 8 by ring] at h
  have bad := norm16_149 u v
  dsimp only at bad
  omega


private theorem split149 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (good : p % 8 = 1 ∨ p % 8 = 3) : ∃ a b : ℕ, p = a^2 + 2*b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).2 good
  -- A collision in the square gives a positive norm less than 3p.
  let f : Fin (p.sqrt + 1) × Fin (p.sqrt + 1) → ZMod p :=
    fun z => (z.1.val : ZMod p) + t * (z.2.val : ZMod p)
  obtain ⟨u, v, huv, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact Nat.lt_succ_sqrt p)
  let a := (u.1.val : ℤ) - v.1.val
  let b := (u.2.val : ℤ) - v.2.val
  have hz : (a : ZMod p) + t * (b : ZMod p) = 0 := by
    dsimp [a, b]
    push_cast
    dsimp [f] at he
    linear_combination he
  have div : p ∣ a.natAbs^2 + 2*b.natAbs^2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    have cs (x : ℤ) : (x.natAbs : ZMod p)^2 = (x : ZMod p)^2 := by
      have h := congrArg (fun z : ℤ => (z : ZMod p)) (Int.natAbs_sq x)
      simpa only [Int.cast_pow, Int.cast_natCast] using h
    push_cast
    rw [cs, cs]
    linear_combination ((a : ZMod p) - t * b) * hz - (b : ZMod p)^2 * ht
  have low : 0 < a.natAbs^2 + 2*b.natAbs^2 := by
    have nz : 0 < a.natAbs ∨ 0 < b.natAbs := by
      by_contra! h
      apply huv
      dsimp [a, b] at h
      apply Prod.ext <;> apply Fin.ext <;> omega
    rcases nz with h | h <;> positivity
  have small : p.sqrt^2 < p := by
    refine lt_of_le_of_ne (Nat.sqrt_le' p) ?_
    intro e
    exact hp.not_isSquare ⟨p.sqrt, by rw [← sq, e]⟩
  have ha : a.natAbs ≤ p.sqrt := by dsimp [a]; omega
  have hb : b.natAbs ≤ p.sqrt := by dsimp [b]; omega
  have high : a.natAbs^2 + 2*b.natAbs^2 < p*3 := by
    have h1 := Nat.pow_le_pow_left ha 2
    have h2 := Nat.pow_le_pow_left hb 2
    omega
  obtain ⟨k, hk⟩ := div
  rw [hk] at high low
  have hk3 := Nat.lt_of_mul_lt_mul_left high
  have hk0 := Nat.pos_of_mul_pos_left low
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact ⟨a.natAbs, b.natAbs, by omega⟩
  -- If the norm is 2p, halve its even square coordinate and exchange the roles.
  · have ev : 2 ∣ a.natAbs := Nat.prime_two.dvd_of_dvd_pow
      (show 2 ∣ a.natAbs^2 by omega)
    obtain ⟨y, hy⟩ := ev
    rw [hy] at hk
    exact ⟨b.natAbs, y, by nlinarith⟩

private theorem mulNorm149 (a b : ℕ) (ha : ∃ y r : ℕ, a = y^2 + 2*r^2)
    (hb : ∃ y r : ℕ, b = y^2 + 2*r^2) : ∃ y r : ℕ, a*b = y^2 + 2*r^2 := by
  obtain ⟨x, y, rfl⟩ := ha
  obtain ⟨u, v, rfl⟩ := hb
  refine ⟨((x : ℤ)*u - 2*y*v).natAbs, x*v + y*u, ?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  rw [sq_abs]
  ring

theorem norm149 (m : ℕ)
    (hm : ∀ p : ℕ, Nat.Prime p → p%8 = 5 ∨ p%8 = 7 → Even (m.factorization p)) :
    ∃ y r : ℕ, m = y^2 + 2*r^2 := by
  by_cases zero : m = 0
  · exact ⟨0, 0, by simp [zero]⟩
  let R : ℕ → Prop := fun n => ∃ y r : ℕ, n = y^2 + 2*r^2
  have unit : R 1 := ⟨1, 0, by norm_num⟩
  have pow (p : ℕ) (h : R p) (e : ℕ) : R (p^e) := by
    induction e with
    | zero => simpa only [pow_zero] using unit
    | succ e ih =>
      rw [pow_succ]
      exact mulNorm149 _ _ ih h
  change R m
  rw [Nat.prod_primeFactors_pow_factorization zero]
  refine Finset.prod_induction _ R mulNorm149 unit ?_
  intro p h
  have hp := (Nat.mem_primeFactors.mp h).1
  by_cases bad : p % 8 = 5 ∨ p % 8 = 7
  · obtain ⟨k, hk⟩ := hm p hp bad
    exact ⟨p^k, 0, by simp [hk, pow_add, sq]⟩
  apply pow
  by_cases h2 : p = 2
  · exact ⟨0, 1, by norm_num [h2]⟩
  have odd := hp.mod_two_eq_one_iff_ne_two.mpr h2
  exact split149 hp h2 (by omega)

theorem norm149_converse (m : ℕ) (rep : ∃ y r : ℕ, m = y^2 + 2*r^2) :
    ∀ p : ℕ, Nat.Prime p → p%8 = 5 ∨ p%8 = 7 → Even (m.factorization p) := by
  intro p hp bad
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases zero : m = 0
    · simp [zero]
    by_cases div : p ∣ m
    · obtain ⟨a, b, hm⟩ := rep
      have hz := (ZMod.natCast_eq_zero_iff m p).2 div
      rw [hm] at hz
      push_cast at hz
      have hb : (b : ZMod p) = 0 := by
        by_contra hb
        have sqr : IsSquare (-2 : ZMod p) := by
          refine ⟨(a : ZMod p) / b, ?_⟩
          rw [← sq, div_pow]
          apply (eq_div_iff (pow_ne_zero 2 hb)).2
          linear_combination -hz
        have := (ZMod.exists_sq_eq_neg_two_iff hp2).1 sqr
        omega
      have ha : (a : ZMod p) = 0 := by
        rw [hb] at hz
        simpa using hz
      obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff _ _).1 ha
      obtain ⟨v, hv⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hb
      let t := u^2 + 2*v^2
      have mt : m = p^2*t := by rw [hm, hu, hv]; dsimp [t]; ring
      have tn : t ≠ 0 := fun h => zero (by rw [mt, h, mul_zero])
      have lt : t < m := by
        have h1 : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
        rw [mt]
        simpa using Nat.mul_lt_mul_of_pos_right h1 (Nat.pos_of_ne_zero tn)
      have ev := ih t lt ⟨u, v, rfl⟩
      rw [mt, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) tn,
        Finsupp.add_apply, Nat.factorization_pow_self hp]
      exact Even.add (by decide) ev
    · rw [Nat.factorization_eq_zero_of_not_dvd div]
      exact ⟨0, rfl⟩

theorem normOdd149 (y r a b : ℕ) (e : y^2+2*r^2=2^a*b) (odd : Odd b) :
    b%8=1 ∨ b%8=3 := by
  induction a generalizing y r with
  | zero =>
    rw [pow_zero, one_mul] at e
    have sq (x : ℕ) : x^2%8 = 0 ∨ x^2%8 = 1 ∨ x^2%8 = 4 := by
      have residues : ∀ t : Fin 8, t.val^2%8 = 0 ∨ t.val^2%8 = 1 ∨ t.val^2%8 = 4 := by
        decide
      have h := residues ⟨x%8, Nat.mod_lt _ (by decide)⟩
      have eq := (Nat.mod_modEq x 8).pow 2
      unfold Nat.ModEq at eq
      dsimp only at h
      rwa [eq] at h
    have hy := sq y
    have hr := sq r
    rw [Nat.odd_iff] at odd
    omega
  | succ a ih =>
    rw [pow_succ' 2 a, mul_assoc] at e
    obtain ⟨t, ht⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ y^2 by omega)
    rw [ht] at e
    exact ih r t (by nlinarith)

theorem small149 (m : ℕ)
    (h2 : ∀ a b : ℕ, m = 2^a*b → Odd b → b%8=1 ∨ b%8=3)
    (hm : ∀ p : ℕ, Nat.Prime p → p*p ≤ m → p%8 = 5 ∨ p%8 = 7 →
      Even (m.factorization p)) :
    ∀ p : ℕ, Nat.Prime p → p%8 = 5 ∨ p%8 = 7 → Even (m.factorization p) := by
  intro p hp bad
  by_cases zero : m = 0
  · simp [zero]
  by_cases small : p*p ≤ m
  · exact hm p hp small bad
  by_cases div : p ∣ m
  · obtain ⟨k, rfl⟩ := div
    have kn : k ≠ 0 := fun h => zero (by rw [h, mul_zero])
    have kp : k < p := lt_of_not_ge (fun h => small (Nat.mul_le_mul_left _ h))
    have ev (q : ℕ) (hq : q.Prime) (bq : q%8 = 5 ∨ q%8 = 7) :
        Even (k.factorization q) := by
      by_cases qk : q ∣ k
      · have le := Nat.le_of_dvd (Nat.pos_of_ne_zero kn) qk
        have ne : q ≠ p := by omega
        have nd : ¬ q ∣ p := fun h => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
        have eq := hm q hq (Nat.mul_le_mul (by omega) le) bq
        rwa [Nat.factorization_mul hp.ne_zero kn, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd nd, zero_add] at eq
      rw [Nat.factorization_eq_zero_of_not_dvd qk]
      exact ⟨0, rfl⟩
    obtain ⟨y, r, rep⟩ := norm149 k ev
    obtain ⟨a, b, odd, eq⟩ := Nat.exists_eq_two_pow_mul_odd kn
    have good := normOdd149 y r a b (rep.symm.trans eq) odd
    have po : Odd p := Nat.odd_iff.mpr (by omega)
    have out := h2 a (p*b) (by rw [eq]; ring) (po.mul odd)
    rw [Nat.mul_mod] at out
    rcases bad with h | h <;> rcases good with g | g <;> norm_num [h,g] at out
  rw [Nat.factorization_eq_zero_of_not_dvd div]
  exact ⟨0, rfl⟩

-- H1 confines the finite computation to 41 fourth powers and four shifts.
def H1 : Prop :=
  ∀ n : ℕ, 1000000150 < n → n ≤ 1033554582 → n%4 = 0 → n%16 ≠ 0 →
    ∃ x y r k : ℕ, x ≤ 40 ∧ k ≤ 3 ∧ n = x^4+y^2+2*r^2+2*4^k

-- The progression with at most three shifts. In the last subclass, 248 mod
-- 256, just k = 0 and k = 2 are available. The filter is exact modulo 256.
def H2 : Prop :=
  ∀ n : ℕ, 1033554582 < n → n%64 = 56 →
    ∃ x k : ℕ, 2 ∣ x ∧ (k = 0 ∨ k = 2 ∨ (k = 1 ∧
      (n%256 = 56 ∨ (n%256 = 120 ∧ x%4 = 2) ∨ (n%256 = 184 ∧ x%4 = 0)))) ∧
    x^4 + 2*4^k ≤ n ∧
    let m := n - (x^4 + 2*4^k)
    (∀ a b : ℕ, m = 2^a*b → Odd b → b%8 = 1 ∨ b%8 = 3) ∧
    ∀ p : ℕ, Nat.Prime p → p*p ≤ m → p%8 = 5 ∨ p%8 = 7 → Even (m.factorization p)

-- All other progressions. Only primes up to the square root are tested.
def H3 : Prop :=
  ∀ n : ℕ, 1033554582 < n → n%4 = 0 → n%16 ≠ 0 → n%64 ≠ 56 →
    ∃ x k : ℕ, x^4 + 2*4^k ≤ n ∧
    let m := n - (x^4 + 2*4^k)
    (∀ a b : ℕ, m = 2^a*b → Odd b → b%8 = 1 ∨ b%8 = 3) ∧
    ∀ p : ℕ, Nat.Prime p → p*p ≤ m → p%8 = 5 ∨ p%8 = 7 → Even (m.factorization p)

theorem test149 (n x k : ℕ) :
    (∃ y r : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k) ↔
    x^4 + 2*4^k ≤ n ∧
    let m := n - (x^4 + 2*4^k)
    (∀ a b : ℕ, m = 2^a*b → Odd b → b%8 = 1 ∨ b%8 = 3) ∧
    ∀ p : ℕ, Nat.Prime p → p*p ≤ m → p%8 = 5 ∨ p%8 = 7 → Even (m.factorization p) := by
  constructor
  · rintro ⟨y,r,h⟩
    refine ⟨by omega, ?_⟩
    have e : n - (x^4 + 2*4^k) = y^2 + 2*r^2 := by omega
    exact ⟨fun a b eq => normOdd149 y r a b (e.symm.trans eq),
      fun p hp _ => norm149_converse _ ⟨y,r,e⟩ p hp⟩
  · rintro ⟨le,h⟩
    obtain ⟨y,r,e⟩ := norm149 _ (small149 _ h.1 h.2)
    exact ⟨y,r,by omega⟩

theorem finiteShifts149 : H2 ↔ ∀ n : ℕ, 1033554582 < n → n%64 = 56 →
    ∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k := by
  constructor
  · intro h n hn cls
    obtain ⟨x,k,_,_,terms⟩ := h n hn cls
    obtain ⟨y,r,e⟩ := (test149 n x k).mpr terms
    exact ⟨x,y,r,k,e⟩
  · intro h n hn cls
    obtain ⟨x,y,r,k,e⟩ := h n hn cls
    have pair := (compat149 n x k cls).mp ⟨y,r,by rw [e]⟩
    exact ⟨x,k,pair.1,pair.2,(test149 n x k).mp ⟨y,r,e⟩⟩

theorem otherShifts149 : H3 ↔ ∀ n : ℕ, 1033554582 < n → n%4 = 0 →
    n%16 ≠ 0 → n%64 ≠ 56 → ∃ x y r k : ℕ, n = x^4 + y^2 + 2*r^2 + 2*4^k := by
  constructor
  · intro h n hn h4 h16 cls
    obtain ⟨x,k,terms⟩ := h n hn h4 h16 cls
    obtain ⟨y,r,e⟩ := (test149 n x k).mpr terms
    exact ⟨x,y,r,k,e⟩
  · intro h n hn h4 h16 cls
    obtain ⟨x,y,r,k,e⟩ := h n hn h4 h16 cls
    exact ⟨x,k,(test149 n x k).mp ⟨y,r,e⟩⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a349661_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro small hard other n hn h4 h16
  by_cases le : n ≤ 1033554582
  · obtain ⟨x,y,r,k,_,_,e⟩ := small n hn le h4 h16
    exact ⟨x,y,r,k,e⟩
  by_cases cls : n%64 = 56
  · exact finiteShifts149.mp hard n (by omega) cls
  exact otherShifts149.mp other n (by omega) h4 h16 cls

end OMA.R_oeis_a349661_R1_H2_R1_H2_R1_H2_R1_H2_R1
