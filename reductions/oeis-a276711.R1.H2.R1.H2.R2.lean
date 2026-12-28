import OMAReductions.R_oeis_a276711_R1_H2_R1

-- Reduction oeis-a276711.R1.H2.R1.H2.R2 of step oeis-a276711.R1.H2.R1.H2
-- Credit: @QX-410

/-!
Sun's first conjecture in OEIS A276711, restricted to the tail above 5200.
A prime difference of squares must come from consecutive squares. For the
remaining inputs it suffices to search bases up to the cube root of n-2
and prime exponents up to log base two of n-2. The converse below proves
that neither bound strengthens the conjecture.
-/
namespace OMA.R_oeis_a276711_R1_H2_R1_H2_R2

/-- Nonsquares left over after testing every square, including zero and one. -/
def H1 : Prop :=
  ∀ n : ℕ, 5200 < n → n ≠ 11 ^ 6 → (∀ b : ℕ, n ≠ (b+1)^2) →
    (∀ y : ℕ, ¬ Nat.Prime (n - y^2)) →
    ∃ x r : ℕ, 2 ≤ x ∧ r.Prime ∧ 3 ≤ r ∧ x^3 ≤ n-2 ∧ 2^r ≤ n-2 ∧
      Nat.Prime (n - x^r)

/-- Squares need only one primality test before the higher-power search. -/
def H2 : Prop :=
  ∀ b : ℕ, 5200 < (b+1)^2 → (b+1)^2 ≠ 11 ^ 6 → ¬ Nat.Prime (2*b+1) →
    ∃ x r : ℕ, 2 ≤ x ∧ r.Prime ∧ 3 ≤ r ∧ x^3 ≤ (b+1)^2-2 ∧
      2^r ≤ (b+1)^2-2 ∧ Nat.Prime ((b+1)^2 - x^r)

lemma square_gap (b : ℕ) :
    (∃ y : ℕ, Nat.Prime ((b+1)^2 - y^2)) ↔ Nat.Prime (2*b+1) := by
  constructor
  · rintro ⟨y, hp⟩
    have hpos := hp.two_le
    have hy : y ≤ b := by
      by_contra! h
      have hs : (b+1)^2 ≤ y^2 := Nat.pow_le_pow_left h 2
      omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hy
    have hf : (y+d+1)^2 - y^2 = (d+1)*(2*y+d+1) := by
      apply Nat.sub_eq_of_eq_add
      ring
    rw [hf] at hp
    have hd : d = 0 := by
      rcases hp.eq_one_or_self_of_dvd (d+1) (dvd_mul_right _ _) with h | h
      · omega
      · nlinarith
    simpa [hd] using hp
  · intro hp
    refine ⟨b, ?_⟩
    have hf : (b+1)^2 - b^2 = 2*b+1 := by
      apply Nat.sub_eq_of_eq_add
      ring
    rwa [hf]

lemma normalize (n : ℕ) (h : ∀ y : ℕ, ¬ Nat.Prime (n-y^2))
    (w : ∃ p x k : ℕ, p.Prime ∧ 2 ≤ k ∧ p+x^k=n) :
    ∃ x r : ℕ, 2 ≤ x ∧ r.Prime ∧ 3 ≤ r ∧ x^3 ≤ n-2 ∧ 2^r ≤ n-2 ∧
      Nat.Prime (n-x^r) := by
  obtain ⟨p, a, k, hp, hk, he⟩ := w
  obtain ⟨r, hr, d, hd⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  rw [hd, Nat.mul_comm r d, pow_mul] at he
  let x := a^d
  change p + x^r = n at he
  have hprime : Nat.Prime (n-x^r) := by
    rwa [← he, Nat.add_sub_cancel]
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    by_contra! hlt
    have hr2 : r = 2 := by omega
    rw [hr2] at hprime
    exact h x hprime
  have hx : 2 ≤ x := by
    by_contra! hlt
    have eq : x^r = x^2 := by
      rcases (show x = 0 ∨ x = 1 by omega) with e | e <;> simp [e, zero_pow hr.ne_zero]
    rw [eq] at hprime
    exact h x hprime
  have hle : x^r ≤ n-2 := by have := hp.two_le; omega
  exact ⟨x, r, hx, hr, hr3, (Nat.pow_le_pow_right (by omega : 0 < x) hr3).trans hle,
    (Nat.pow_le_pow_left hx r).trans hle, hprime⟩

theorem converse (w : OMA.R_oeis_a276711_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn he _ h
    exact normalize n h (w n hn he)
  · intro b hb he h
    apply normalize _ _ (w _ hb he)
    exact fun y hp => h ((square_gap b).mp ⟨y, hp⟩)

lemma restore {n x k : ℕ} (hk : 2 ≤ k) (h : Nat.Prime (n-x^k)) :
    ∃ p y r : ℕ, p.Prime ∧ 2 ≤ r ∧ p+y^r=n := by
  have := h.two_le
  exact ⟨n-x^k, x, k, h, hk, Nat.sub_add_cancel (by omega)⟩

theorem main : H1 → H2 → OMA.R_oeis_a276711_R1_H2_R1.H2 := by
  intro h1 h2 n hn he
  by_cases hs : ∃ y : ℕ, Nat.Prime (n-y^2)
  · obtain ⟨y, hy⟩ := hs
    exact restore (by decide : 2 ≤ 2) hy
  push Not at hs
  by_cases sq : ∃ b : ℕ, n = (b+1)^2
  · obtain ⟨b, rfl⟩ := sq
    have h : ¬ Nat.Prime (2*b+1) := by
      intro hp
      obtain ⟨y, hy⟩ := (square_gap b).mpr hp
      exact hs y hy
    obtain ⟨x, r, _, hr, _, _, _, hp⟩ := h2 b hn he h
    exact restore hr.two_le hp
  · push Not at sq
    obtain ⟨x, r, _, hr, _, _, _, hp⟩ := h1 n hn he sq hs
    exact restore hr.two_le hp

end OMA.R_oeis_a276711_R1_H2_R1_H2_R2
