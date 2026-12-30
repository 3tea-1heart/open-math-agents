import FormalConjectures.Wikipedia.Lemoine
import Mathlib

/-
# Lemoine's conjecture: analytic von Mangoldt reduction and prime-power stripping

Lemoine's conjecture (1895, also known as Levy's conjecture) states that every odd integer
$n \ge 7$ can be written as $n = p + 2q$ with $p, q$ prime.

Distinct from `R1` (a direct range split at $10001$), `R2` introduces the **von Mangoldt
correlation** used in the Hardy–Littlewood circle method:
$$\Psi(n) = \sum_{\substack{a, b < n \\ a + 2b = n}} \Lambda(a)\,\Lambda(b).$$

In the glue we prove:
1. **Small cases ($7 \le n \le 99$)** (`lemoine_le_99`): verified directly inside the Lean kernel.
2. **Prime-power stripping bound** (`lemoine_of_vonMangoldt_gt`): if $n$ has no prime
   representation $n = p + 2q$, then every nonzero term $\Lambda(a)\Lambda(b)$ in $\Psi(n)$ has
   either $a$ or $b$ a proper prime power ($p^e$ with $e \ge 2$). Each proper prime power $< n$
   has $p \le \lfloor\sqrt{n}\rfloor$, $2 \le e \le \lfloor\log_2 n\rfloor$, and
   $\Lambda(p^e) = \log p \le \frac{1}{2}\log n$, giving at most
   $\lfloor\sqrt{n}\rfloor \lfloor\log_2 n\rfloor$ such values and total contribution at most
   $$\lfloor\sqrt{n}\rfloor \cdot \lfloor\log_2 n\rfloor \cdot (\log n)^2.$$
   Consequently, $\Psi(n) > \lfloor\sqrt{n}\rfloor \lfloor\log_2 n\rfloor (\log n)^2$ implies
   $\exists p, q$ prime with $p + 2q = n$.

Numerically, the Hardy–Littlewood main term $\Psi(n) \sim \mathfrak{S}(n)\,n/2 \ge 0.66\,n$
exceeds $\sqrt{n}\log_2(n)(\log n)^2$ by a factor of $> 3.7\times$ at $n = 10^{10}$ (and Corbitt
2013 verified Lemoine's conjecture up to $10^{13}$). We therefore split at $n = 10^{10}$:
- `H1`: circle-method lower bound $\Psi(n) > \lfloor\sqrt{n}\rfloor \lfloor\log_2 n\rfloor (\log n)^2$
  for all odd $n \ge 10^{10}$,
- `H2`: finite verification for odd $101 \le n < 10^{10}$.
-/

namespace OMA.R_Lemoine_lemoine_conjecture_R2

open ArithmeticFunction

/-- **Analytic circle-method lower bound ($n \ge 10^{10}$):** for every odd $n \ge 10^{10}$, the
von Mangoldt correlation $\Psi(n) = \sum_{a + 2b = n} \Lambda(a)\Lambda(b)$ exceeds the
prime-power error bound $\lfloor\sqrt{n}\rfloor \lfloor\log_2 n\rfloor (\log n)^2$.

Heuristically $\Psi(n) \sim \mathfrak{S}(n)\,n/2 \gtrsim 0.66\,n$, which at $n = 10^{10}$ is
already $> 3.7\times$ the prime-power bound ($\approx 1.75 \times 10^9$). By the prime-power
stripping theorem proved in the glue, this implies every odd $n \ge 10^{10}$ is $p + 2q$. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ^ 10 ≤ n → Odd n →
    (Nat.sqrt n : ℝ) * (Nat.log 2 n : ℝ) * (Real.log n) ^ 2 <
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        if a + 2 * b = n then Λ a * Λ b else 0

/-- **Finite range ($101 \le n < 10^{10}$):** every odd integer $101 \le n < 10^{10}$ is of the
form $p + 2q$ with $p, q$ prime.

This finite range is well within existing numerical verifications (Corbitt 2013 checked up to
$10^{13}$). -/
def H2 : Prop :=
  ∀ n : ℕ, 101 ≤ n → n < 10 ^ 10 → Odd n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 2 * q = n

/- ### 1. Kernel verification for odd 7 ≤ n ≤ 99 -/

lemma lemoine_le_99 {n : ℕ} (hn7 : 7 ≤ n) (hn99 : n ≤ 99) (hodd : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 2 * q = n := by
  have hdec : ∀ k : Fin 47,
      (2 * k.1 + 3).Prime ∨ (2 * k.1 + 1).Prime ∨
      (10 < 2 * k.1 + 7 ∧ (2 * k.1 - 3).Prime) ∨
      (14 < 2 * k.1 + 7 ∧ (2 * k.1 - 7).Prime) ∨
      (38 < 2 * k.1 + 7 ∧ (2 * k.1 - 31).Prime) := by
    decide
  obtain ⟨m, hm⟩ := hodd
  have hk_lt : m - 3 < 47 := by omega
  have hstep := hdec ⟨m - 3, hk_lt⟩
  dsimp only at hstep
  rcases hstep with h2 | h3 | ⟨hlt5, h5⟩ | ⟨hlt7, h7⟩ | ⟨hlt19, h19⟩
  · exact ⟨2 * (m - 3) + 3, 2, h2, Nat.prime_two, by omega⟩
  · exact ⟨2 * (m - 3) + 1, 3, h3, Nat.prime_three, by omega⟩
  · exact ⟨2 * (m - 3) - 3, 5, h5, by decide, by omega⟩
  · exact ⟨2 * (m - 3) - 7, 7, h7, by decide, by omega⟩
  · exact ⟨2 * (m - 3) - 31, 19, h19, by decide, by omega⟩

/- ### 2. Analytic prime-power stripping bound -/

lemma vonMangoldt_le_log_of_lt {m n : ℕ} (hmn : m < n) : Λ m ≤ Real.log n := by
  calc Λ m ≤ Real.log m := vonMangoldt_le_log
    _ ≤ Real.log n := by
      by_cases hm : m = 0
      · subst hm; simp [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))]
      · exact Real.log_le_log (by positivity) (by exact_mod_cast hmn.le)

lemma vonMangoldt_proper_primePow_le {m n : ℕ} (hmn : m < n)
    (hpp : IsPrimePow m) (hnp : ¬ m.Prime) :
    Λ m ≤ Real.log n / 2 := by
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, e, hp, he_pos, rfl⟩ := hpp
  have he2 : 2 ≤ e := by
    by_contra hlt
    have he1 : e = 1 := by omega
    subst he1
    exact hnp (by simpa using hp)
  have hpe_le : p ^ 2 ≤ n := by
    calc p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
      _ ≤ n := hmn.le
  rw [vonMangoldt_apply_pow (by omega : e ≠ 0), vonMangoldt_apply_prime hp]
  have hlog : Real.log ((p : ℝ) ^ 2) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast pow_pos hp.pos 2) (by exact_mod_cast hpe_le)
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

lemma card_proper_primePow_le (n : ℕ) :
    ((Finset.range n).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card ≤
      Nat.sqrt n * Nat.log 2 n := by
  let S := Finset.Icc 1 (Nat.sqrt n) ×ˢ Finset.Icc 2 (Nat.log 2 n)
  have hsub : (Finset.range n).filter (fun m => IsPrimePow m ∧ ¬ m.Prime) ⊆
      S.image (fun pe => pe.1 ^ pe.2) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hmn, hpp, hnp⟩ := hm
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, e, hp, he_pos, rfl⟩ := hpp
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      subst he1
      exact hnp (by simpa using hp)
    have hp_sq : p * p ≤ n := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
        _ ≤ n := hmn.le
    have hp_le : p ≤ Nat.sqrt n := Nat.le_sqrt.mpr hp_sq
    have h2e : 2 ^ e ≤ n := by
      calc 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        _ ≤ n := hmn.le
    have he_le : e ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) h2e
    exact Finset.mem_image.mpr ⟨(p, e),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hp_le⟩,
        Finset.mem_Icc.mpr ⟨he2, he_le⟩⟩, rfl⟩
  calc ((Finset.range n).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card
      ≤ (S.image (fun pe => pe.1 ^ pe.2)).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = (Finset.Icc 1 (Nat.sqrt n)).card * (Finset.Icc 2 (Nat.log 2 n)).card :=
        Finset.card_product _ _
    _ ≤ Nat.sqrt n * Nat.log 2 n := by
        simp only [Nat.card_Icc]
        exact Nat.mul_le_mul (by omega) (by omega)

lemma lemoine_of_vonMangoldt_gt {n : ℕ} (hn : 2 ≤ n)
    (hgt : (Nat.sqrt n : ℝ) * (Nat.log 2 n : ℝ) * (Real.log n) ^ 2 <
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        if a + 2 * b = n then Λ a * Λ b else 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 2 * q = n := by
  by_contra hno
  push Not at hno
  let PP := (Finset.range n).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)
  -- Every nonzero term has a ∈ PP or b ∈ PP, with value ≤ (log n)^2 / 2
  have hterm : ∀ a ∈ Finset.range n, ∀ b ∈ Finset.range n,
      (if a + 2 * b = n then Λ a * Λ b else 0) ≤
        (if a ∈ PP ∧ a + 2 * b = n then (Real.log n) ^ 2 / 2 else 0) +
        (if b ∈ PP ∧ a + 2 * b = n then (Real.log n) ^ 2 / 2 else 0) := by
    intro a ha b hb
    have han : a < n := Finset.mem_range.mp ha
    have hbn : b < n := Finset.mem_range.mp hb
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hsq_nn : 0 ≤ (Real.log n) ^ 2 / 2 := by positivity
    by_cases heq : a + 2 * b = n
    · simp only [heq, if_true, and_true]
      by_cases ha_pp : IsPrimePow a
      · by_cases hb_pp : IsPrimePow b
        · by_cases ha_p : a.Prime
          · have hb_np : ¬ b.Prime := fun hb_p => hno a b ha_p hb_p heq
            have hb_mem : b ∈ PP := Finset.mem_filter.mpr ⟨hb, hb_pp, hb_np⟩
            simp only [hb_mem, if_true]
            have h1 : Λ a ≤ Real.log n := vonMangoldt_le_log_of_lt han
            have h2 : Λ b ≤ Real.log n / 2 := vonMangoldt_proper_primePow_le hbn hb_pp hb_np
            have hprod : Λ a * Λ b ≤ (Real.log n) ^ 2 / 2 := by
              calc Λ a * Λ b ≤ Real.log n * (Real.log n / 2) :=
                    mul_le_mul h1 h2 vonMangoldt_nonneg hlog_nn
                _ = (Real.log n) ^ 2 / 2 := by ring
            have hleft : 0 ≤ if a ∈ PP then (Real.log n) ^ 2 / 2 else 0 := by
              split_ifs <;> linarith
            linarith
          · have ha_mem : a ∈ PP := Finset.mem_filter.mpr ⟨ha, ha_pp, ha_p⟩
            simp only [ha_mem, if_true]
            have h1 : Λ a ≤ Real.log n / 2 := vonMangoldt_proper_primePow_le han ha_pp ha_p
            have h2 : Λ b ≤ Real.log n := vonMangoldt_le_log_of_lt hbn
            have hprod : Λ a * Λ b ≤ (Real.log n) ^ 2 / 2 := by
              calc Λ a * Λ b ≤ (Real.log n / 2) * Real.log n :=
                    mul_le_mul h1 h2 vonMangoldt_nonneg (by linarith)
                _ = (Real.log n) ^ 2 / 2 := by ring
            have hright : 0 ≤ if b ∈ PP then (Real.log n) ^ 2 / 2 else 0 := by
              split_ifs <;> linarith
            linarith
        · rw [vonMangoldt_eq_zero_iff.mpr hb_pp, mul_zero]
          split_ifs <;> linarith
      · rw [vonMangoldt_eq_zero_iff.mpr ha_pp, zero_mul]
        split_ifs <;> linarith
    · simp only [heq, if_false, and_false, add_zero, le_refl]
  -- Sum hterm over a, b ∈ range n
  have hsum_le : (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        if a + 2 * b = n then Λ a * Λ b else 0) ≤
      (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        if a ∈ PP ∧ a + 2 * b = n then (Real.log n) ^ 2 / 2 else 0) +
      (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        if b ∈ PP ∧ a + 2 * b = n then (Real.log n) ^ 2 / 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b hb => hterm a ha b hb
  -- Bound first sum: for each a ∈ PP, at most one b satisfies a + 2 * b = n
  have hS1 : (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
      if a ∈ PP ∧ a + 2 * b = n then (Real.log n) ^ 2 / 2 else 0) ≤
      (PP.card : ℝ) * ((Real.log n) ^ 2 / 2) := by
    have hsq_nn : 0 ≤ (Real.log n) ^ 2 / 2 := by positivity
    calc (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
            if a ∈ PP ∧ a + 2 * b = n then (Real.log n) ^ 2 / 2 else 0)
        ≤ ∑ a ∈ Finset.range n, if a ∈ PP then (Real.log n) ^ 2 / 2 else 0 := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases haP : a ∈ PP
          · simp only [haP, true_and, if_true]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have hc1 : ((Finset.range n).filter (fun b => a + 2 * b = n)).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro b₁ hb₁ b₂ hb₂
              have h1 := (Finset.mem_filter.mp hb₁).2
              have h2 := (Finset.mem_filter.mp hb₂).2
              omega
            have hc1' : (((Finset.range n).filter (fun b => a + 2 * b = n)).card : ℝ) ≤ 1 := by
              exact_mod_cast hc1
            nlinarith
          · simp [haP]
      _ = (PP.card : ℝ) * ((Real.log n) ^ 2 / 2) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hfilt : (Finset.range n).filter (· ∈ PP) = PP := by
            ext a; simp only [Finset.mem_filter, PP]; tauto
          rw [hfilt]
  -- Bound second sum: swap sums, for each b ∈ PP at most one a satisfies a + 2 * b = n
  have hS2 : (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
      if b ∈ PP ∧ a + 2 * b = n then (Real.log n) ^ 2 / 2 else 0) ≤
      (PP.card : ℝ) * ((Real.log n) ^ 2 / 2) := by
    rw [Finset.sum_comm]
    have hsq_nn : 0 ≤ (Real.log n) ^ 2 / 2 := by positivity
    calc (∑ b ∈ Finset.range n, ∑ a ∈ Finset.range n,
            if b ∈ PP ∧ a + 2 * b = n then (Real.log n) ^ 2 / 2 else 0)
        ≤ ∑ b ∈ Finset.range n, if b ∈ PP then (Real.log n) ^ 2 / 2 else 0 := by
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases hbP : b ∈ PP
          · simp only [hbP, true_and, if_true]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have hc1 : ((Finset.range n).filter (fun a => a + 2 * b = n)).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro a₁ ha₁ a₂ ha₂
              have h1 := (Finset.mem_filter.mp ha₁).2
              have h2 := (Finset.mem_filter.mp ha₂).2
              omega
            have hc1' : (((Finset.range n).filter (fun a => a + 2 * b = n)).card : ℝ) ≤ 1 := by
              exact_mod_cast hc1
            nlinarith
          · simp [hbP]
      _ = (PP.card : ℝ) * ((Real.log n) ^ 2 / 2) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hfilt : (Finset.range n).filter (· ∈ PP) = PP := by
            ext b; simp only [Finset.mem_filter, PP]; tauto
          rw [hfilt]
  have hPP_le : (PP.card : ℝ) ≤ (Nat.sqrt n : ℝ) * (Nat.log 2 n : ℝ) := by
    exact_mod_cast card_proper_primePow_le n
  have hsq_nn : 0 ≤ (Real.log n) ^ 2 := sq_nonneg _
  have htotal : (PP.card : ℝ) * ((Real.log n) ^ 2 / 2) + (PP.card : ℝ) * ((Real.log n) ^ 2 / 2) ≤
      (Nat.sqrt n : ℝ) * (Nat.log 2 n : ℝ) * (Real.log n) ^ 2 := by
    nlinarith
  linarith

/- ### 3. Main reduction -/

theorem main : H1 → H2 → type_of% @Lemoine.lemoine_conjecture := by
  intro h1 h2 n hn hodd
  by_cases h99 : n ≤ 99
  · exact lemoine_le_99 (by omega) h99 hodd
  by_cases hbig : 10 ^ 10 ≤ n
  · exact lemoine_of_vonMangoldt_gt (by omega) (h1 n hbig hodd)
  · have hn101 : 101 ≤ n := by obtain ⟨k, hk⟩ := hodd; omega
    exact h2 n hn101 (by omega) hodd

end OMA.R_Lemoine_lemoine_conjecture_R2
