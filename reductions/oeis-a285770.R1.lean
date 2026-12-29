import OMAStatements.S_oeis_a285770

-- Reduction of OEIS A285770 to one-factor and two-factor parity estimates.
-- Credit: @a458312
-- Source of the question: https://oeis.org/A285770
-- Both estimates are open. After sifting, each form has one or two prime
-- factors with multiplicity. For signs a,b,c the linear statistic a+b+c
-- can be smaller than the pair statistic ab+bc+ca only at (-1,-1,-1).
-- The common threshold -1/4 lets each estimate tolerate some bias.
-- Neither inequality alone forces an all-prime pattern.

namespace OMA.R_oeis_a285770_R1

open ArithmeticFunction Filter

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/911085011af6f57b8a88e5d0ebeab0af5e7651fc/reductions/oeis-a341658.R2.H3.R1.lean#L20-L43 (via LTS Wiki)
private lemma rough_sign {n : ℕ} (hn : 1 < n) (rough : n < n.minFac ^ 3) :
    (-1 : ℤ) ^ n.primeFactorsList.length = if n.Prime then -1 else 1 := by
  have prod := Nat.prod_primeFactorsList (n := n) (by omega)
  have lower := List.pow_card_le_prod n.primeFactorsList n.minFac
    (fun p hp => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp))
  rw [prod] at lower
  have small : n.primeFactorsList.length < 3 := by
    by_contra! bad
    exact rough.not_ge ((Nat.pow_le_pow_right (Nat.minFac_pos n) bad).trans lower)
  by_cases pr : n.Prime
  · simp [pr, Nat.primeFactorsList_prime pr]
  have nonempty : n.primeFactorsList ≠ [] := by
    rw [Ne, Nat.primeFactorsList_eq_nil]
    omega
  have many : n.primeFactorsList.length ≠ 1 := by
    intro one
    obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp one
    have prime : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hp])
    rw [hp, List.prod_singleton] at prod
    exact pr (prod ▸ prime)
  have pos := List.length_pos_iff.mpr nonempty
  rw [if_neg pr, show n.primeFactorsList.length = 2 by omega]
  norm_num

private lemma sign_value {t : ℕ} (ht : 1 < t) (h : t < t.minFac ^ 3) :
    liouville t = if t.Prime then -1 else 1 := by
  rw [liouville_apply (by omega : t ≠ 0), cardFactors_apply, rough_sign ht h]

private lemma detect {p q r : ℕ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (sp : p < p.minFac ^ 3) (sq : q < q.minFac ^ 3) (sr : r < r.minFac ^ 3)
    (h : 1 + 4 * (liouville p + liouville q + liouville r) <
      1 + 4 * (liouville (p * q) + liouville (q * r) + liouville (r * p))) :
    p.Prime ∧ q.Prime ∧ r.Prime := by
  simp only [liouville_apply_mul, sign_value hp sp, sign_value hq sq, sign_value hr sr] at h
  split_ifs at h <;> norm_num at h
  all_goals exact ⟨by assumption, by assumption, by assumption⟩

private lemma shift_not_dvd {m q : ℕ} (hq : q.Prime) (hr : (m + 2 * q).Prime) :
    ¬ q ∣ m := by
  intro hd
  have he := (Nat.dvd_prime hr).mp (dvd_add hd (dvd_mul_left q 2))
  have := hq.two_le
  omega

/-- A negative first moment of Liouville on the sifted triples. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let q := fun p : ℕ => 2 * n + 1 - 2 * p
    let r := fun p : ℕ => 2 * n + 1 + 2 * q p
    let s := (Finset.Icc 2 (n - 1)).filter fun p =>
      p < p.minFac ^ 3 ∧ q p < (q p).minFac ^ 3 ∧ r p < (r p).minFac ^ 3
    (∑ p ∈ s, (1 + 4 * (liouville p + liouville (q p) + liouville (r p)))) < 0

/-- A lower bound for the pair correlations on the same sifted set. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let q := fun p : ℕ => 2 * n + 1 - 2 * p
    let r := fun p : ℕ => 2 * n + 1 + 2 * q p
    let s := (Finset.Icc 2 (n - 1)).filter fun p =>
      p < p.minFac ^ 3 ∧ q p < (q p).minFac ^ 3 ∧ r p < (r p).minFac ^ 3
    0 ≤ ∑ p ∈ s, (1 + 4 * (liouville (p * q p) + liouville (q p * r p) +
      liouville (r p * p)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285770.main := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h₁.and h₂)
  apply (Set.finite_Iio N).subset
  rintro n ⟨_, hz⟩
  change n < N
  apply lt_of_not_ge
  intro hn
  obtain ⟨ha, hb⟩ := hN n hn
  obtain ⟨p, hmem, hlt⟩ := Finset.exists_lt_of_sum_lt (lt_of_lt_of_le ha hb)
  obtain ⟨hI, sp, sq, sr⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hp0, hp1⟩ := Finset.mem_Icc.mp hI
  let q := 2 * n + 1 - 2 * p
  have he : 2 * n + 1 = q + 2 * p := by dsimp [q]; omega
  have hq0 : 1 < q := by omega
  obtain ⟨hp, hq, hr⟩ := detect hp0 hq0 (by omega : 1 < 2 * n + 1 + 2 * q) sp sq sr hlt
  exact hz q ⟨hq, shift_not_dvd hq hr, p, hp, he⟩ (by rwa [add_right_comm])

end OMA.R_oeis_a285770_R1
