import OMAReductions.R_oeis_a063535_R2

/-!
# A063535 via sparse sums of squared adjacent gap products

An exception forces a jump in the integer part of the square root of twice
the starting prime. Such jumps are sparse, regardless of either hypothesis.
Bertrand's postulate also excludes rises that at least double the gap.
-/

-- Reduction oeis-a063535.R2.H2.R1 of step oeis-a063535.R2.H2
-- Credit: @GTXFerrari

namespace OMA.R_oeis_a063535_R2_H2_R1

/-- Dyadic product moment for rises of two, restricted to level crossings. -/
def H1 : Prop :=
  ∀ r : ℕ,
    let X := 2 ^ r
    let p := Nat.nth Nat.Prime
    let g := fun k => p (k + 1) - p k
    let s := (Finset.range (2 * X)).filter fun k =>
      X ≤ p k ∧ p k < 2 * X ∧ (2 * p k).sqrt < (2 * p (k + 1)).sqrt ∧
      g (k + 1) = g k + 2 ∧ g (k + 1) < 2 * g k
    ∑ k ∈ s, (g k * g (k + 1)) ^ 2 ≤ (2 * X) ^ 2

/-- Dyadic product moment for rises of at least four, restricted to level crossings. -/
def H2 : Prop :=
  ∀ r : ℕ,
    let X := 2 ^ r
    let p := Nat.nth Nat.Prime
    let g := fun k => p (k + 1) - p k
    let s := (Finset.range (2 * X)).filter fun k =>
      X ≤ p k ∧ p k < 2 * X ∧ (2 * p k).sqrt < (2 * p (k + 1)).sqrt ∧
      g k + 4 ≤ g (k + 1) ∧ g (k + 1) < 2 * g k
    ∑ k ∈ s, (g k * g (k + 1)) ^ 2 ≤ (4 * X) ^ 2

lemma strict : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Bertrand's postulate gives a local bound for the first gap. -/
lemma bertrand (k : ℕ) : Nat.nth Nat.Prime (k + 1) ≤ 2 * Nat.nth Nat.Prime k := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul _
    (Nat.prime_nth_prime k).ne_zero
  have he := Nat.nth_count hp
  have h : k < Nat.count Nat.Prime p := strict.lt_iff_lt.mp (by rw [he]; exact hlo)
  exact (strict.monotone (show k + 1 ≤ Nat.count Nat.Prime p from h)).trans (he.le.trans hhi)

/-- An arithmetic exception forces both a large first gap and a moderate rise. -/
lemma shape {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) (hbc : b < c)
    (hu : b ≤ 2 * a) (hr : 2 * b + 2 ≤ c + a) (bad : a * c ≤ b ^ 2) :
    2 * a < (b - a) ^ 2 ∧ c - b < 2 * (b - a) := by
  have h : a * c < b ^ 2 := by
    refine bad.lt_of_ne (fun he => ?_)
    have dvd : a ∣ b ^ 2 := he ▸ dvd_mul_right a c
    exact hab.ne ((Nat.prime_dvd_prime_iff_eq ha hb).mp (ha.dvd_of_dvd_pow dvd))
  obtain ⟨d,hd⟩ : ∃ d, b = a + d := ⟨b-a, by omega⟩
  subst b
  rw [Nat.add_sub_cancel_left]
  constructor
  · nlinarith [Nat.mul_le_mul_left a hr]
  · by_contra! big
    have gt : a + 3 * d ≤ c := by omega
    have le : d ≤ a := by omega
    nlinarith [Nat.mul_le_mul_left a gt, Nat.mul_le_mul_right d le]

/-- The square-root level is strictly larger at the next prime. -/
lemma crossing {a b : ℕ} (hab : a < b) (h : 2 * a < (b - a) ^ 2) :
    (2 * a).sqrt < (2 * b).sqrt := by
  have hs : (2 * a).sqrt < b - a := Nat.sqrt_lt.mpr (by rwa [← sq])
  have hl := Nat.sqrt_le (2 * a)
  apply (Nat.le_sqrt (m := (2 * a).sqrt + 1)).mpr
  have hd : (2 * a).sqrt + a < b := by omega
  nlinarith

/-- A positive second difference at an odd prime is at least two. -/
lemma even_rise (k : ℕ) (hk : 0 < k)
    (h : 2 * Nat.nth Nat.Prime (k+1) < Nat.nth Nat.Prime (k+2) + Nat.nth Nat.Prime k) :
    2 * Nat.nth Nat.Prime (k+1) + 2 ≤ Nat.nth Nat.Prime (k+2) + Nat.nth Nat.Prime k ∧
    (Nat.nth Nat.Prime (k+2) - Nat.nth Nat.Prime (k+1) =
      Nat.nth Nat.Prime (k+1) - Nat.nth Nat.Prime k + 2 ∨
      Nat.nth Nat.Prime (k+1) - Nat.nth Nat.Prime k + 4 ≤
      Nat.nth Nat.Prime (k+2) - Nat.nth Nat.Prime (k+1)) := by
  have odd (i : ℕ) (hi : 0 < i) : Nat.nth Nat.Prime i % 2 = 1 := by
    have ht := strict hi
    rw [Nat.nth_prime_zero_eq_two] at ht
    exact (Nat.prime_nth_prime i).eq_two_or_odd.resolve_left ht.ne'
  have h₁ := odd k hk
  have h₂ := odd (k + 2) (by omega)
  have h₃ := strict (show k < k + 1 by omega)
  have h₄ := strict (show k + 1 < k + 2 by omega)
  omega

/-- Independent of the two moment conjectures, every exceptional index
crosses a level and the second gap fails to double. -/
lemma exception (k : ℕ)
    (rise : 2 * Nat.nth Nat.Prime (k+1) < Nat.nth Nat.Prime (k+2) + Nat.nth Nat.Prime k)
    (bad : Nat.nth Nat.Prime k * Nat.nth Nat.Prime (k+2) ≤ Nat.nth Nat.Prime (k+1) ^ 2) :
    0 < k ∧ (2 * Nat.nth Nat.Prime k).sqrt < (2 * Nat.nth Nat.Prime (k+1)).sqrt ∧
      Nat.nth Nat.Prime (k+2) - Nat.nth Nat.Prime (k+1) <
        2 * (Nat.nth Nat.Prime (k+1) - Nat.nth Nat.Prime k) := by
  have hk : 0 < k := by
    by_contra! zero
    rw [show k = 0 by omega] at bad
    simp only [Nat.reduceAdd, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five] at bad
    omega
  have hab := strict (show k < k+1 by omega)
  have hbc := strict (show k+1 < k+2 by omega)
  obtain ⟨h,u⟩ := shape (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) hab hbc
    (bertrand k) (even_rise k hk rise).1 bad
  exact ⟨hk,crossing hab h,u⟩

/-- Count any set of exceptions whose starting primes lie in [L,U].
Each starting level occurs at most once. -/
theorem sparse {s : Finset ℕ} {L U : ℕ}
    (bounds : ∀ k ∈ s, L ≤ Nat.nth Nat.Prime k ∧ Nat.nth Nat.Prime k ≤ U)
    (rises : ∀ k ∈ s, 2 * Nat.nth Nat.Prime (k+1) <
      Nat.nth Nat.Prime (k+2) + Nat.nth Nat.Prime k)
    (bad : ∀ k ∈ s, Nat.nth Nat.Prime k * Nat.nth Nat.Prime (k+2) ≤
      Nat.nth Nat.Prime (k+1) ^ 2) :
    s.card ≤ (2 * U).sqrt + 1 - (2 * L).sqrt := by
  let f (k : ℕ) := (2 * Nat.nth Nat.Prime k).sqrt
  have inc (k j : ℕ) (hk : k ∈ s) (hlt : k < j) : f k < f j := by
    have jump := (exception k (rises k hk) (bad k hk)).2.1
    exact jump.trans_le (Nat.sqrt_le_sqrt
      (Nat.mul_le_mul_left _ (strict.monotone (show k + 1 ≤ j from hlt))))
  rw [← Nat.card_Icc]
  apply Finset.card_le_card_of_injOn f
  · intro k hk
    obtain ⟨lo,hi⟩ := bounds k hk
    exact Finset.mem_Icc.mpr ⟨Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ lo),
      Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ hi)⟩
  · intro k hk j hj he
    rcases lt_trichotomy k j with h|h|h
    · exact ((inc k j hk h).ne he).elim
    · exact h
    · exact ((inc j k hj h).ne he.symm).elim

/-- A weak upper bound on the moment suffices because the product of
two rising gaps strictly exceeds the square of the first. -/
lemma moment {s : Finset ℕ} {k : ℕ} {g : ℕ → ℕ} {B : ℕ}
    (hs : ∑ i ∈ s, (g i * g (i + 1)) ^ 2 ≤ B ^ 2)
    (hk : k ∈ s) (hpos : 0 < g k) (hr : g k < g (k+1)) : g k ^ 2 < B := by
  have h : (g k * g (k+1)) ^ 2 ≤ B ^ 2 :=
    (Finset.single_le_sum (f := fun i => (g i * g (i+1)) ^ 2)
      (fun _ _ => Nat.zero_le _) hk).trans hs
  rw [sq (g k)]
  exact (Nat.mul_lt_mul_of_pos_left hr hpos).trans_le
    ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h)

theorem main : H1 → H2 → OMA.R_oeis_a063535_R2.H2 := by
  rintro h₁ h₂ _ ⟨k,rfl,h⟩
  refine ⟨k,rfl,?_⟩
  by_contra! bad
  let p := Nat.nth Nat.Prime
  let g (i : ℕ) := p (i+1) - p i
  have rise : 2 * p (k+1) < p (k+2) + p k := by unfold p; omega
  obtain ⟨hk,jump,small⟩ := exception k rise bad
  have hab : p k < p (k+1) := strict (by omega)
  have hbc : p (k+1) < p (k+2) := strict (by omega)
  have pos : 0 < g k := Nat.sub_pos_of_lt hab
  have larger : g k < g (k+1) := by
    change p (k+1) - p k < p (k+2) - p (k+1)
    omega
  let X := 2 ^ (p k).log2
  have lo : X ≤ p k := Nat.log2_self_le (Nat.prime_nth_prime k).ne_zero
  have hi : p k < 2 * X := by
    unfold X
    rw [← pow_succ']
    exact Nat.lt_log2_self
  have range : k ∈ Finset.range (2 * X) :=
    Finset.mem_range.mpr ((strict.id_le k).trans_lt hi)
  have large (t : ℕ) (ht : g k + t ≤ g (k + 1)) : t * X ≤ g k ^ 2 := by
    change p (k+1) - p k + t ≤ p (k+2) - p (k+1) at ht
    change p k * p (k+2) ≤ p (k+1) ^ 2 at bad
    have hc : 2 * p (k+1) + t ≤ p (k+2) + p k := by omega
    apply le_trans (Nat.mul_le_mul_left t lo)
    have hd : p (k+1) = p k + g k := by unfold g; omega
    rw [hd] at bad hc
    nlinarith [Nat.mul_le_mul_left (p k) hc]
  rcases (even_rise k hk rise).2 with htwo | hfour
  · have hsmall : g k ^ 2 < 2 * X := moment (g := g) (h₁ (p k).log2)
      (Finset.mem_filter.mpr ⟨range,lo,hi,jump,htwo,small⟩) pos larger
    exact hsmall.not_ge (large 2 htwo.ge)
  · have hsmall : g k ^ 2 < 4 * X := moment (g := g) (h₂ (p k).log2)
      (Finset.mem_filter.mpr ⟨range,lo,hi,jump,hfour,small⟩) pos larger
    exact hsmall.not_ge (large 4 hfour)

end OMA.R_oeis_a063535_R2_H2_R1
