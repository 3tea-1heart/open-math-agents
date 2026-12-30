import OMAReductions.R_oeis_a238645_R1_H2_R1_H1_R1_H2_R1

/-!
Prove `OMA.R_oeis_a238645_R1_H2_R1_H1_R1_H2_R1.H1`:
for all 170 odd `n` with `340 < n ≤ 680`, there exists a prime `p < 2 * n` with `p % 4 = 3`
such that the squarefree count `Q (((p - 1) / 2) * n)` is prime.

Adapted from the sibling proof `oeis-a238645.R1.H2.R1.H1.R1.H1`: we compute `Q x` via
Möbius inversion `Q x = ∑_{d=1}^{387} μ(d) ⌊x / d²⌋` (exact for all `x < 388² = 150544`;
max witness argument is `x = 150147`), verified in bounded-depth linear passes with
`checkSplit` and odd trial division `noDivOdd`.
-/

namespace OMA_a238645_R1_H2_R1_H1_R1_H2_R1_H1

open OMA.S_oeis_a238645
open ArithmeticFunction

private def B : ℕ := 387

private def mu0 : List ℤ :=
  [1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1, 0, -1, 0, -1, 0, 1, 1, -1, 0, 0, 1, 0, 0, -1, -1, -1, 0, 1, 1, 1, 0, -1, 1, 1, 0, -1, -1, -1]
private def mu1 : List ℤ :=
  [0, 0, 1, -1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 1, 1, -1, 0, -1, 1, 0, 0, 1, -1, -1, 0, 1, -1, -1, 0, -1, 1, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, 1, 1]
private def mu2 : List ℤ :=
  [1, 0, -1, 0, 1, 0, 1, 1, 1, 0, -1, 0, 0, 0, -1, -1, -1, 0, -1, 1, -1, 0, -1, -1, 1, 0, -1, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, -1, 0, 1]
private def mu3 : List ℤ :=
  [-1, -1, 0, 1, 1, 0, 0, -1, -1, -1, 0, 1, 1, 1, 0, 1, 1, 0, 0, -1, 0, -1, 0, 0, -1, 1, 0, -1, 1, 1, 0, 1, 0, -1, 0, -1, 1, -1, 0, 0, -1, 0, 0]
private def mu4 : List ℤ :=
  [-1, -1, 0, 0, 1, 1, -1, 0, -1, -1, 1, 0, 1, -1, 1, 0, 0, -1, -1, 0, -1, 1, -1, 0, -1, 0, -1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, -1, 0, 1, 1, 1]
private def mu5 : List ℤ :=
  [0, 1, 1, 1, 0, 1, -1, -1, 0, 0, 1, -1, 0, -1, -1, -1, 0, -1, 0, 1, 0, 1, -1, -1, 0, -1, 0, 0, 0, 0, -1, 1, 0, 1, 0, -1, 0, 1, 1, -1, 0, -1, -1]
private def mu6 : List ℤ :=
  [1, 0, 0, 1, -1, 0, 1, -1, 1, 0, -1, 0, -1, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, -1, -1, 0, -1, -1, 1, 0, 0, -1, 1, 0, -1, 0, 1, 0, 0, 1, 1, 0, 1]
private def mu7 : List ℤ :=
  [1, 1, 0, 1, 0, -1, 0, 1, -1, -1, 0, -1, 1, 0, 0, -1, -1, 1, 0, 1, -1, 1, 0, 0, 1, 1, 0, 1, 1, -1, 0, 0, 1, 1, 0, -1, 0, 1, 0, 1, 0, 0, 0]
private def mu8 : List ℤ :=
  [-1, 1, -1, 0, -1, 0, 0, 0, -1, -1, 1, 0, -1, 1, -1, 0, 0, 1, 0, 0, 1, -1, -1, 0, 0, -1, 1, 0, -1, -1, 0, 0, 1, 0, -1, 0, 1, 1, -1, 0, -1, 1, 0]

private def muFullLo : List ℤ := mu0 ++ (mu1 ++ (mu2 ++ (mu3 ++ mu4)))
private def muFullHi : List ℤ := mu5 ++ (mu6 ++ (mu7 ++ mu8))
private def muFull : List ℤ := muFullLo ++ muFullHi

private def muVal (d : ℕ) : ℤ := muFull.getD (d - 1) 0

private def muSumAux (d c : ℕ) : List ℤ → ℤ
  | [] => 0
  | v :: vs => if Nat.blt d c then 0 else (if d % c == 0 then v else 0) + muSumAux d (c + 1) vs

private lemma muSumAux_eq (d c : ℕ) (l : List ℤ) :
    muSumAux d c l = ∑ i ∈ Finset.range l.length,
      if c + i ≤ d ∧ d % (c + i) = 0 then l.getD i 0 else 0 := by
  induction l generalizing c with
  | nil => simp [muSumAux]
  | cons v vs ih =>
    simp only [muSumAux, List.length_cons, Finset.sum_range_succ']
    by_cases hlt : d < c
    · have hb : Nat.blt d c = true := Nat.blt_eq.mpr hlt
      simp only [hb, ite_true]
      symm
      rw [Finset.sum_eq_zero (fun k _ => by simp [show ¬ c + (k + 1) ≤ d by omega])]
      simp [show ¬ c ≤ d by omega]
    · have hb : Nat.blt d c = false := by rw [Bool.eq_false_iff]; intro h; exact hlt (Nat.blt_eq.mp h)
      simp only [hb, Bool.false_eq_true, ite_false, ih (c + 1)]
      have hcongr : ∑ i ∈ Finset.range vs.length,
          (if c + 1 + i ≤ d ∧ d % (c + 1 + i) = 0 then vs.getD i 0 else 0) =
          ∑ i ∈ Finset.range vs.length,
          (if c + (i + 1) ≤ d ∧ d % (c + (i + 1)) = 0 then (v :: vs).getD (i + 1) 0 else 0) := by
        apply Finset.sum_congr rfl; intro i _
        have : c + 1 + i = c + (i + 1) := by omega
        simp [this]
      rw [hcongr]
      have hhead : (if d % c == 0 then v else 0) = (if c + 0 ≤ d ∧ d % (c + 0) = 0 then (v :: vs).getD 0 0 else 0) := by
        have hle : c ≤ d := by omega
        simp [hle]
      rw [hhead, add_comm]

private lemma muSumAux_append (d c : ℕ) (l1 l2 : List ℤ) :
    muSumAux d c (l1 ++ l2) = muSumAux d c l1 + muSumAux d (c + l1.length) l2 := by
  induction l1 generalizing c with
  | nil => simp [muSumAux]
  | cons v vs ih =>
    simp only [List.cons_append, muSumAux, List.length_cons]
    by_cases hlt : d < c
    · have hb : Nat.blt d c = true := Nat.blt_eq.mpr hlt
      have h0 : muSumAux d (c + (vs.length + 1)) l2 = 0 := by
        cases l2 with
        | nil => rfl
        | cons w ws => simp [muSumAux, Nat.blt_eq.mpr (by omega : d < c + (vs.length + 1))]
      simp [hb, h0]
    · have hb : Nat.blt d c = false := by rw [Bool.eq_false_iff]; intro h; exact hlt (Nat.blt_eq.mp h)
      simp only [hb, Bool.false_eq_true, ite_false, ih (c + 1)]
      rw [show c + 1 + vs.length = c + (vs.length + 1) by omega]
      ring
private lemma mu0_len : mu0.length = 43 := rfl
private lemma mu1_len : mu1.length = 43 := rfl
private lemma mu2_len : mu2.length = 43 := rfl
private lemma mu3_len : mu3.length = 43 := rfl
private lemma mu4_len : mu4.length = 43 := rfl
private lemma mu5_len : mu5.length = 43 := rfl
private lemma mu6_len : mu6.length = 43 := rfl
private lemma mu7_len : mu7.length = 43 := rfl
private lemma mu8_len : mu8.length = 43 := rfl

private lemma muFullLo_len : muFullLo.length = 215 := by
  simp only [muFullLo, List.length_append, mu0_len, mu1_len, mu2_len, mu3_len, mu4_len]

private lemma muFullHi_len : muFullHi.length = 172 := by
  simp only [muFullHi, List.length_append, mu5_len, mu6_len, mu7_len, mu8_len]

private lemma muFull_len : muFull.length = B := by
  simp only [muFull, List.length_append, muFullLo_len, muFullHi_len, B]

private def muSumQ (d : ℕ) : Bool :=
  muSumAux d 1 mu0 + muSumAux d 44 mu1 + muSumAux d 87 mu2 + muSumAux d 130 mu3 +
  muSumAux d 173 mu4 + muSumAux d 216 mu5 + muSumAux d 259 mu6 + muSumAux d 302 mu7 +
  muSumAux d 345 mu8 == (if d == 1 then 1 else 0)

private lemma muSumQ_eq (d : ℕ) :
    (muSumQ d = true) ↔ (muSumAux d 1 muFull = if d == 1 then 1 else 0) := by
  unfold muSumQ
  rw [show muFull = muFullLo ++ muFullHi from rfl, muSumAux_append, muFullLo_len]
  rw [show muFullLo = mu0 ++ (mu1 ++ (mu2 ++ (mu3 ++ mu4))) from rfl]
  rw [show muFullHi = mu5 ++ (mu6 ++ (mu7 ++ mu8)) from rfl]
  rw [muSumAux_append, mu0_len, muSumAux_append, mu1_len, muSumAux_append, mu2_len,
    muSumAux_append, mu3_len, muSumAux_append, mu5_len, muSumAux_append, mu6_len,
    muSumAux_append, mu7_len]
  simp [add_assoc]
private lemma muSumQ_1_30 : (List.range' 1 30).all muSumQ = true := by decide
private lemma muSumQ_31_60 : (List.range' 31 30).all muSumQ = true := by decide
private lemma muSumQ_61_90 : (List.range' 61 30).all muSumQ = true := by decide
private lemma muSumQ_91_120 : (List.range' 91 30).all muSumQ = true := by decide
private lemma muSumQ_121_150 : (List.range' 121 30).all muSumQ = true := by decide
private lemma muSumQ_151_180 : (List.range' 151 30).all muSumQ = true := by decide
private lemma muSumQ_181_210 : (List.range' 181 30).all muSumQ = true := by decide
private lemma muSumQ_211_235 : (List.range' 211 25).all muSumQ = true := by decide
private lemma muSumQ_236_260 : (List.range' 236 25).all muSumQ = true := by decide
private lemma muSumQ_261_285 : (List.range' 261 25).all muSumQ = true := by decide
private lemma muSumQ_286_310 : (List.range' 286 25).all muSumQ = true := by decide
private lemma muSumQ_311_335 : (List.range' 311 25).all muSumQ = true := by decide
private lemma muSumQ_336_360 : (List.range' 336 25).all muSumQ = true := by decide
private lemma muSumQ_361_387 : (List.range' 361 27).all muSumQ = true := by decide

private lemma muSum_eq {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ B) :
    ∑ c ∈ d.divisors, muVal c = if d = 1 then 1 else 0 := by
  have hdB : d ≤ 387 := hd2
  have hq : muSumQ d = true := by
    by_cases h0 : d ≤ 30
    · exact List.all_eq_true.mp muSumQ_1_30 d (by rw [List.mem_range']; exact ⟨d - 1, by omega, by omega⟩)
    by_cases h1 : d ≤ 60
    · exact List.all_eq_true.mp muSumQ_31_60 d (by rw [List.mem_range']; exact ⟨d - 31, by omega, by omega⟩)
    by_cases h2 : d ≤ 90
    · exact List.all_eq_true.mp muSumQ_61_90 d (by rw [List.mem_range']; exact ⟨d - 61, by omega, by omega⟩)
    by_cases h3 : d ≤ 120
    · exact List.all_eq_true.mp muSumQ_91_120 d (by rw [List.mem_range']; exact ⟨d - 91, by omega, by omega⟩)
    by_cases h4 : d ≤ 150
    · exact List.all_eq_true.mp muSumQ_121_150 d (by rw [List.mem_range']; exact ⟨d - 121, by omega, by omega⟩)
    by_cases h5 : d ≤ 180
    · exact List.all_eq_true.mp muSumQ_151_180 d (by rw [List.mem_range']; exact ⟨d - 151, by omega, by omega⟩)
    by_cases h6 : d ≤ 210
    · exact List.all_eq_true.mp muSumQ_181_210 d (by rw [List.mem_range']; exact ⟨d - 181, by omega, by omega⟩)
    by_cases h7 : d ≤ 235
    · exact List.all_eq_true.mp muSumQ_211_235 d (by rw [List.mem_range']; exact ⟨d - 211, by omega, by omega⟩)
    by_cases h8 : d ≤ 260
    · exact List.all_eq_true.mp muSumQ_236_260 d (by rw [List.mem_range']; exact ⟨d - 236, by omega, by omega⟩)
    by_cases h9 : d ≤ 285
    · exact List.all_eq_true.mp muSumQ_261_285 d (by rw [List.mem_range']; exact ⟨d - 261, by omega, by omega⟩)
    by_cases h10 : d ≤ 310
    · exact List.all_eq_true.mp muSumQ_286_310 d (by rw [List.mem_range']; exact ⟨d - 286, by omega, by omega⟩)
    by_cases h11 : d ≤ 335
    · exact List.all_eq_true.mp muSumQ_311_335 d (by rw [List.mem_range']; exact ⟨d - 311, by omega, by omega⟩)
    by_cases h12 : d ≤ 360
    · exact List.all_eq_true.mp muSumQ_336_360 d (by rw [List.mem_range']; exact ⟨d - 336, by omega, by omega⟩)
    · exact List.all_eq_true.mp muSumQ_361_387 d (by rw [List.mem_range']; exact ⟨d - 361, by omega, by omega⟩)
  have hc : muSumAux d 1 muFull = if d == 1 then 1 else 0 := (muSumQ_eq d).mp hq
  rw [muSumAux_eq, muFull_len] at hc
  have hlhs : ∑ c ∈ d.divisors, muVal c = ∑ i ∈ Finset.range B,
      if 1 + i ≤ d ∧ d % (1 + i) = 0 then muFull.getD i 0 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun c _ => c - 1) ?_ ?_ ?_ ?_
    · intro c hc
      rcases Nat.mem_divisors.mp hc with ⟨hdvd, _⟩
      have hc1 : 1 ≤ c := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hcd : c ≤ d := Nat.le_of_dvd (by omega) hdvd
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, by rw [show 1 + (c - 1) = c by omega]; exact Nat.dvd_iff_mod_eq_zero.mp hdvd⟩
    · intro c1 h1 c2 h2 heq
      rcases Nat.mem_divisors.mp h1 with ⟨d1, _⟩
      rcases Nat.mem_divisors.mp h2 with ⟨d2, _⟩
      have := Nat.pos_of_dvd_of_pos d1 (by omega)
      have := Nat.pos_of_dvd_of_pos d2 (by omega)
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨1 + i, Nat.mem_divisors.mpr ⟨Nat.dvd_iff_mod_eq_zero.mpr hi.2.2, by omega⟩, by omega⟩
    · intro c _; rfl
  rw [hlhs, hc]
  simp

private lemma sum_divisors_moebius (n : ℕ) :
    ∑ c ∈ n.divisors, (moebius c : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrFun (congrArg DFunLike.coe moebius_mul_coe_zeta) n
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => (moebius a : ℤ) * ((zeta : ArithmeticFunction ℤ) b))] at h
  have hlhs : ∑ i ∈ n.divisors, (moebius i : ℤ) * ((zeta : ArithmeticFunction ℤ) (n / i)) = ∑ i ∈ n.divisors, (moebius i : ℤ) := by
    apply Finset.sum_congr rfl; intro i hi
    have hpos : 0 < n / i := by
      rcases Nat.mem_divisors.mp hi with ⟨hdvd, hne⟩
      exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd) (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hne))
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt hpos)]
  rw [hlhs] at h
  by_cases h1 : n = 1
  · subst h1; simp at h ⊢
  · simpa [h1, ArithmeticFunction.one_apply_ne h1] using h

private lemma muVal_eq_moebius : ∀ d : ℕ, 1 ≤ d → d ≤ B → muVal d = moebius d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd1 hd2
    have h1 := muSum_eq hd1 hd2
    have h2 := sum_divisors_moebius d
    have heq : ∑ c ∈ d.divisors, muVal c = ∑ c ∈ d.divisors, moebius c := by rw [h1, h2]
    have hmem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    rw [(Finset.add_sum_erase _ _ hmem).symm, (Finset.add_sum_erase _ _ hmem).symm] at heq
    have hrest : ∑ c ∈ d.divisors.erase d, muVal c = ∑ c ∈ d.divisors.erase d, moebius c := by
      apply Finset.sum_congr rfl; intro c hc
      rcases Finset.mem_erase.mp hc with ⟨hne, hdiv⟩
      rcases Nat.mem_divisors.mp hdiv with ⟨hdvd, _⟩
      have hcpos : 1 ≤ c := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hcle : c ≤ d := Nat.le_of_dvd (by omega) hdvd
      exact ih c (lt_of_le_of_ne hcle hne) hcpos (by omega)
    omega

private def sqPart (m : ℕ) : ℕ := m.factorization.prod fun p e => p ^ (e / 2)

private lemma sqPart_pos {m : ℕ} (_hm : m ≠ 0) : 0 < sqPart m := by
  unfold sqPart; rw [Finsupp.prod]
  apply Finset.prod_pos; intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)).pos _

private lemma dvd_sqPart_iff {m d : ℕ} (hm : m ≠ 0) (hd : d ≠ 0) :
    d ∣ sqPart m ↔ d * d ∣ m := by
  have hsne : sqPart m ≠ 0 := Nat.ne_of_gt (sqPart_pos hm)
  rw [← Nat.factorization_le_iff_dvd hd hsne, ← Nat.factorization_le_iff_dvd (mul_ne_zero hd hd) hm]
  have hfact_sq : (sqPart m).factorization = m.factorization.mapRange (· / 2) (by omega) := by
    unfold sqPart
    rw [Finsupp.prod]
    rw [Nat.factorization_prod (S := m.factorization.support) (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)).ne_zero)]
    ext p
    rw [Finsupp.finsetSum_apply]
    by_cases hp : p ∈ m.factorization.support
    · rw [Finset.sum_eq_single p]
      · have hpr := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
        simp [hpr.factorization_pow]
      · intro q hq hqp
        have hqr := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
        rw [hqr.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hqp)]
      · intro h; exact absurd hp h
    · simp only [Finsupp.mem_support_iff, not_not] at hp
      simp only [Finsupp.mapRange_apply, hp, Nat.zero_div]
      apply Finset.sum_eq_zero; intro q hq
      have hqr := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
      have hne : p ≠ q := fun he => by subst he; exact (Finsupp.mem_support_iff.mp hq) hp
      rw [hqr.factorization_pow, Finsupp.single_eq_of_ne hne]
  rw [hfact_sq, Nat.factorization_mul hd hd]
  simp only [Finsupp.le_def, Finsupp.add_apply, Finsupp.mapRange_apply]
  constructor <;> intro h p <;> have := h p <;> omega

private lemma sqPart_eq_one_iff {m : ℕ} (hm : m ≠ 0) : sqPart m = 1 ↔ Squarefree m := by
  constructor
  · intro h1
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have : p ∣ sqPart m := (dvd_sqPart_iff hm hp.ne_zero).mpr hdvd
    rw [h1] at this
    exact hp.not_dvd_one this
  · intro hsf
    by_contra hne
    have hgt : 1 < sqPart m := by have := sqPart_pos hm; omega
    rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hgt) with ⟨p, hp, hdvd⟩
    have hsq : p * p ∣ m := (dvd_sqPart_iff hm hp.ne_zero).mp hdvd
    have hu : IsUnit p := hsf p hsq
    have h1 : p = 1 := Nat.isUnit_iff.mp hu
    exact hp.ne_one h1

private lemma card_multiples_sq (x d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 x).filter (fun m => d * d ∣ m)).card = x / (d * d) := by
  have hd2 : 0 < d * d := Nat.mul_pos hd hd
  have heq : (Finset.Icc 1 x).filter (fun m => d * d ∣ m) =
      (Finset.Icc 1 (x / (d * d))).image (fun k => d * d * k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmx⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra h; have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hm1
        exact absurd hm1 (by norm_num)
      · exact (Nat.le_div_iff_mul_le hd2).mpr (by linarith)
    · rintro ⟨k, ⟨hk1, hkx⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, ⟨k, rfl⟩⟩
      have := (Nat.le_div_iff_mul_le hd2).mp hkx
      linarith
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.ne_of_gt hd2))]
  simp

private lemma Q_eq_mobius_sum {x : ℕ} (hx : x < (B + 1) ^ 2) :
    (Q x : ℤ) = ∑ d ∈ Finset.Icc 1 B, muVal d * ((x / (d * d) : ℕ) : ℤ) := by
  have h1 : (Q x : ℤ) = ∑ m ∈ Finset.Icc 1 x, (if Squarefree m then (1 : ℤ) else 0) := by
    unfold Q; simp
  rw [h1]
  have h2 : ∑ m ∈ Finset.Icc 1 x, (if Squarefree m then (1 : ℤ) else 0) =
      ∑ m ∈ Finset.Icc 1 x, ∑ d ∈ Finset.Icc 1 B, (if d * d ∣ m then muVal d else 0) := by
    apply Finset.sum_congr rfl; intro m hm
    simp only [Finset.mem_Icc] at hm
    have hmne : m ≠ 0 := by omega
    have hset : (Finset.Icc 1 B).filter (fun d => d * d ∣ m) = (sqPart m).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd1, _⟩, hdvd⟩
        exact ⟨(dvd_sqPart_iff hmne (by omega)).mpr hdvd, Nat.ne_of_gt (sqPart_pos hmne)⟩
      · rintro ⟨hdvd, _⟩
        have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (sqPart_pos hmne)
        have hsq : d * d ∣ m := (dvd_sqPart_iff hmne (by omega)).mp hdvd
        have hle : d * d ≤ m := Nat.le_of_dvd (by omega) hsq
        exact ⟨⟨hdpos, by nlinarith⟩, hsq⟩
    rw [← Finset.sum_filter, hset]
    have hcongr : ∑ d ∈ (sqPart m).divisors, muVal d = ∑ d ∈ (sqPart m).divisors, (moebius d : ℤ) := by
      apply Finset.sum_congr rfl; intro d hd
      rcases Nat.mem_divisors.mp hd with ⟨hdvd, _⟩
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (sqPart_pos hmne)
      have hsq : d * d ∣ m := (dvd_sqPart_iff hmne (by omega)).mp hdvd
      have hle : d * d ≤ m := Nat.le_of_dvd (by omega) hsq
      exact muVal_eq_moebius d hdpos (by nlinarith)
    rw [hcongr, sum_divisors_moebius]
    simp [sqPart_eq_one_iff hmne]
  rw [h2, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d hd
  simp only [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter, Finset.sum_const, card_multiples_sq x d (by omega), nsmul_eq_mul, mul_comm]

private def mp0 : List ℕ := [1, 6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39]
private def mn0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 30, 31, 37, 41, 42, 43]
private def mp1 : List ℕ := [46, 51, 55, 57, 58, 62, 65, 69, 74, 77, 82, 85, 86]
private def mn1 : List ℕ := [47, 53, 59, 61, 66, 67, 70, 71, 73, 78, 79, 83]
private def mp2 : List ℕ := [87, 91, 93, 94, 95, 106, 111, 115, 118, 119, 122, 123, 129]
private def mn2 : List ℕ := [89, 97, 101, 102, 103, 105, 107, 109, 110, 113, 114, 127]
private def mp3 : List ℕ := [133, 134, 141, 142, 143, 145, 146, 155, 158, 159, 161, 166]
private def mn3 : List ℕ := [130, 131, 137, 138, 139, 149, 151, 154, 157, 163, 165, 167, 170]
private def mp4 : List ℕ := [177, 178, 183, 185, 187, 194, 201, 202, 203, 205, 206, 209, 210, 213, 214, 215]
private def mn4 : List ℕ := [173, 174, 179, 181, 182, 186, 190, 191, 193, 195, 197, 199, 211]
private def mp5 : List ℕ := [217, 218, 219, 221, 226, 235, 237, 247, 249, 253, 254]
private def mn5 : List ℕ := [222, 223, 227, 229, 230, 231, 233, 238, 239, 241, 246, 251, 255, 257, 258]
private def mp6 : List ℕ := [259, 262, 265, 267, 274, 278, 287, 291, 295, 298, 299, 301]
private def mn6 : List ℕ := [263, 266, 269, 271, 273, 277, 281, 282, 283, 285, 286, 290, 293]
private def mp7 : List ℕ := [302, 303, 305, 309, 314, 319, 321, 323, 326, 327, 329, 330, 334, 335, 339, 341]
private def mn7 : List ℕ := [307, 310, 311, 313, 317, 318, 322, 331, 337]
private def mp8 : List ℕ := [346, 355, 358, 362, 365, 371, 377, 381, 382, 386]
private def mn8 : List ℕ := [345, 347, 349, 353, 354, 357, 359, 366, 367, 370, 373, 374, 379, 383, 385]

private def muPosLo : List ℕ := mp0 ++ (mp1 ++ (mp2 ++ (mp3 ++ mp4)))
private def muNegLo : List ℕ := mn0 ++ (mn1 ++ (mn2 ++ (mn3 ++ mn4)))
private def muPosHi : List ℕ := mp5 ++ (mp6 ++ (mp7 ++ mp8))
private def muNegHi : List ℕ := mn5 ++ (mn6 ++ (mn7 ++ mn8))

private def sumSqDiv (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: rest => if Nat.blt x (d * d) then 0 else x / (d * d) + sumSqDiv x rest

private def checkSplit (c : ℕ) : List ℤ → List ℕ → List ℕ → Bool
  | [], [], [] => true
  | v :: vs, ps, ns =>
    if v == 1 then
      match ps with
      | p :: ps' => (c == p) && checkSplit (c + 1) vs ps' ns
      | [] => false
    else if v == -1 then
      match ns with
      | n :: ns' => (c == n) && checkSplit (c + 1) vs ps ns'
      | [] => false
    else
      (v == 0) && checkSplit (c + 1) vs ps ns
  | _, _, _ => false

private lemma checkSplit_append {c : ℕ} {l1 l2 : List ℤ} {ps1 ps2 ns1 ns2 : List ℕ}
    (h1 : checkSplit c l1 ps1 ns1 = true)
    (h2 : checkSplit (c + l1.length) l2 ps2 ns2 = true) :
    checkSplit c (l1 ++ l2) (ps1 ++ ps2) (ns1 ++ ns2) = true := by
  induction l1 generalizing c ps1 ns1 with
  | nil =>
    cases ps1 <;> cases ns1 <;> simp [checkSplit] at h1 ⊢
    exact h2
  | cons v vs ih =>
    simp only [List.length_cons] at h2
    have h2' : checkSplit (c + 1 + vs.length) l2 ps2 ns2 = true := by
      rwa [show c + 1 + vs.length = c + (vs.length + 1) by omega]
    rw [List.cons_append]
    unfold checkSplit at h1 ⊢
    by_cases hv1 : v = 1
    · subst hv1; simp only [beq_self_eq_true, ite_true] at h1 ⊢
      cases ps1 with
      | nil => simp at h1
      | cons p ps1' =>
        rw [List.cons_append]
        simp only [Bool.and_eq_true, beq_iff_eq] at h1 ⊢
        exact ⟨h1.1, ih h1.2 h2'⟩
    · have hb1 : (v == 1) = false := by simp [hv1]
      simp only [hb1, Bool.false_eq_true, ite_false] at h1 ⊢
      by_cases hvm1 : v = -1
      · subst hvm1; simp only [beq_self_eq_true, ite_true] at h1 ⊢
        cases ns1 with
        | nil => simp at h1
        | cons n ns1' =>
          rw [List.cons_append]
          simp only [Bool.and_eq_true, beq_iff_eq] at h1 ⊢
          exact ⟨h1.1, ih h1.2 h2'⟩
      · have hbm1 : (v == -1) = false := by simp [hvm1]
        simp only [hbm1, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h1 ⊢
        exact ⟨h1.1, ih h1.2 h2'⟩
private lemma cs0 : checkSplit 1 mu0 mp0 mn0 = true := by decide
private lemma cs1 : checkSplit 44 mu1 mp1 mn1 = true := by decide
private lemma cs2 : checkSplit 87 mu2 mp2 mn2 = true := by decide
private lemma cs3 : checkSplit 130 mu3 mp3 mn3 = true := by decide
private lemma cs4 : checkSplit 173 mu4 mp4 mn4 = true := by decide
private lemma cs5 : checkSplit 216 mu5 mp5 mn5 = true := by decide
private lemma cs6 : checkSplit 259 mu6 mp6 mn6 = true := by decide
private lemma cs7 : checkSplit 302 mu7 mp7 mn7 = true := by decide
private lemma cs8 : checkSplit 345 mu8 mp8 mn8 = true := by decide

private lemma checkSplit_ok_lo : checkSplit 1 muFullLo muPosLo muNegLo = true :=
  checkSplit_append cs0 (checkSplit_append cs1 (checkSplit_append cs2 (checkSplit_append cs3 cs4)))

private lemma checkSplit_ok_hi : checkSplit 216 muFullHi muPosHi muNegHi = true :=
  checkSplit_append cs5 (checkSplit_append cs6 (checkSplit_append cs7 cs8))

private lemma checkSplit_sumSqDiv_zero {c x : ℕ} {l : List ℤ} {ps ns : List ℕ}
    (h : checkSplit c l ps ns = true) (hx : x < c * c) :
    sumSqDiv x ps = 0 ∧ sumSqDiv x ns = 0 := by
  induction l generalizing c ps ns with
  | nil =>
    cases ps <;> cases ns <;> simp [checkSplit, sumSqDiv] at h ⊢
  | cons v vs ih =>
    have hx' : x < (c + 1) * (c + 1) := by nlinarith
    unfold checkSplit at h
    by_cases hv1 : v = 1
    · subst hv1
      simp only [beq_self_eq_true, ite_true] at h
      cases ps with
      | nil => simp at h
      | cons p ps' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨hp, hrest⟩
        rw [← hp]
        have hrec := ih hrest hx'
        exact ⟨by simp [sumSqDiv, Nat.blt_eq.mpr hx], hrec.2⟩
    · have hb1 : (v == 1) = false := by simp [hv1]
      simp only [hb1, Bool.false_eq_true, ite_false] at h
      by_cases hvm1 : v = -1
      · subst hvm1
        simp only [beq_self_eq_true, ite_true] at h
        cases ns with
        | nil => simp at h
        | cons n ns' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨hn, hrest⟩
          rw [← hn]
          have hrec := ih hrest hx'
          exact ⟨hrec.1, by simp [sumSqDiv, Nat.blt_eq.mpr hx]⟩
      · have hbm1 : (v == -1) = false := by simp [hvm1]
        simp only [hbm1, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h
        exact ih h.2 hx'

private lemma checkSplit_sum {c x : ℕ} {l : List ℤ} {ps ns : List ℕ}
    (h : checkSplit c l ps ns = true) :
    (∑ i ∈ Finset.range l.length, l.getD i 0 * ((x / ((c + i) * (c + i)) : ℕ) : ℤ)) =
      (sumSqDiv x ps : ℤ) - (sumSqDiv x ns : ℤ) := by
  induction l generalizing c ps ns with
  | nil =>
    cases ps <;> cases ns <;> simp [checkSplit, sumSqDiv] at h ⊢
  | cons v vs ih =>
    simp only [List.length_cons, Finset.sum_range_succ', add_zero, List.getD_cons_zero, List.getD_cons_succ]
    have hshift : ∑ i ∈ Finset.range vs.length,
        vs.getD i 0 * ((x / ((c + (i + 1)) * (c + (i + 1))) : ℕ) : ℤ) =
        ∑ i ∈ Finset.range vs.length,
        vs.getD i 0 * ((x / ((c + 1 + i) * (c + 1 + i)) : ℕ) : ℤ) := by
      apply Finset.sum_congr rfl; intro i _
      rw [show c + (i + 1) = c + 1 + i by omega]
    rw [hshift]
    unfold checkSplit at h
    by_cases hv1 : v = 1
    · subst hv1
      simp only [beq_self_eq_true, ite_true] at h
      cases ps with
      | nil => simp at h
      | cons p ps' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨hp, hrest⟩
        rw [← hp, ih hrest]
        by_cases hlt : x < c * c
        · have hz1 : x / (c * c) = 0 := Nat.div_eq_of_lt hlt
          have hz2 : sumSqDiv x (c :: ps') = 0 := by simp [sumSqDiv, Nat.blt_eq.mpr hlt]
          have hz3 := checkSplit_sumSqDiv_zero (x := x) hrest (by nlinarith)
          simp [hz1, hz2, hz3.1]
        · have hb : Nat.blt x (c * c) = false := by
            rw [Bool.eq_false_iff]; intro hm; exact hlt (Nat.blt_eq.mp hm)
          simp only [sumSqDiv, hb, Bool.false_eq_true, ite_false, Nat.cast_add]
          ring
    · have hb1 : (v == 1) = false := by simp [hv1]
      simp only [hb1, Bool.false_eq_true, ite_false] at h
      by_cases hvm1 : v = -1
      · subst hvm1
        simp only [beq_self_eq_true, ite_true] at h
        cases ns with
        | nil => simp at h
        | cons n ns' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨hn, hrest⟩
          rw [← hn, ih hrest]
          by_cases hlt : x < c * c
          · have hz1 : x / (c * c) = 0 := Nat.div_eq_of_lt hlt
            have hz2 : sumSqDiv x (c :: ns') = 0 := by simp [sumSqDiv, Nat.blt_eq.mpr hlt]
            have hz3 := checkSplit_sumSqDiv_zero (x := x) hrest (by nlinarith)
            simp [hz1, hz2, hz3.2]
          · have hb : Nat.blt x (c * c) = false := by
              rw [Bool.eq_false_iff]; intro hm; exact hlt (Nat.blt_eq.mp hm)
            simp only [sumSqDiv, hb, Bool.false_eq_true, ite_false, Nat.cast_add]
            ring
      · have hbm1 : (v == -1) = false := by simp [hvm1]
        simp only [hbm1, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, hrest⟩
        rw [ih hrest]
        simp

private lemma Q_eq_diff {x : ℕ} (hx : x < (B + 1) ^ 2) :
    (Q x : ℤ) = ((sumSqDiv x muPosLo + sumSqDiv x muPosHi : ℕ) : ℤ) -
      ((sumSqDiv x muNegLo + sumSqDiv x muNegHi : ℕ) : ℤ) := by
  rw [Q_eq_mobius_sum hx]
  have hsplit : Finset.Icc 1 B = Finset.Icc 1 215 ∪ Finset.Icc 216 B := by
    ext d; simp only [Finset.mem_union, Finset.mem_Icc, B]; omega
  have hdisj : Disjoint (Finset.Icc 1 215) (Finset.Icc 216 B) := by
    rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hlo : ∑ d ∈ Finset.Icc 1 215, muVal d * ((x / (d * d) : ℕ) : ℤ) =
      (sumSqDiv x muPosLo : ℤ) - (sumSqDiv x muNegLo : ℤ) := by
    rw [← checkSplit_sum checkSplit_ok_lo, muFullLo_len]
    refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_Icc] at hd; exact Finset.mem_range.mpr (by omega)
    · intro d1 h1 d2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      exact ⟨1 + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro d hd; simp only [Finset.mem_Icc] at hd
      rw [show 1 + (d - 1) = d by omega]
      have hidx : d - 1 < muFullLo.length := by rw [muFullLo_len]; omega
      simp only [muVal, muFull, List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]
  have hhi : ∑ d ∈ Finset.Icc 216 B, muVal d * ((x / (d * d) : ℕ) : ℤ) =
      (sumSqDiv x muPosHi : ℤ) - (sumSqDiv x muNegHi : ℤ) := by
    rw [← checkSplit_sum checkSplit_ok_hi, muFullHi_len]
    refine Finset.sum_bij (fun d _ => d - 216) ?_ ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_Icc, B] at hd; exact Finset.mem_range.mpr (by omega)
    · intro d1 h1 d2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      exact ⟨216 + i, Finset.mem_Icc.mpr ⟨by omega, by simp only [B]; omega⟩, by omega⟩
    · intro d hd; simp only [Finset.mem_Icc, B] at hd
      rw [show 216 + (d - 216) = d by omega]
      have hidx : muFullLo.length ≤ d - 1 := by rw [muFullLo_len]; omega
      simp only [muVal, muFull, List.getD_eq_getElem?_getD,
        List.getElem?_append_right hidx, muFullLo_len]
      rw [show d - 1 - 215 = d - 216 by omega]
  rw [hlo, hhi, Nat.cast_add, Nat.cast_add]
  ring

private def noDivOdd (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if Nat.blt n (d * d) then true
    else if n % d == 0 then false
    else noDivOdd n (d + 2) fuel

private lemma noDivOdd_sound (n d fuel : ℕ) (h : noDivOdd n d fuel = true) :
    ∀ k, d ≤ k → k < d + 2 * fuel → k % 2 = d % 2 → k * k ≤ n → n % k ≠ 0 := by
  induction fuel generalizing d with
  | zero => intro k hk1 hk2; omega
  | succ fuel ih =>
    unfold noDivOdd at h
    by_cases hlt : n < d * d
    · intro k hk1 _ _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · have hb : Nat.blt n (d * d) = false := by
        rw [Bool.eq_false_iff]; intro hm; exact hlt (Nat.blt_eq.mp hm)
      simp only [hb, Bool.false_eq_true, ite_false] at h
      by_cases hdiv : n % d = 0
      · simp [hdiv] at h
      · have hbeq : (n % d == 0) = false := by simp [hdiv]
        simp only [hbeq, Bool.false_eq_true, ite_false] at h
        intro k hk1 hk2 hpar hsq
        by_cases hkd : k = d
        · subst hkd; exact hdiv
        · exact ih (d + 2) h k (by omega) (by omega) (by omega) hsq

private def isPrimeB (n : ℕ) : Bool :=
  if n == 2 then true
  else Nat.ble 3 n && (n % 2 == 1) &&
    noDivOdd n 3 55 && noDivOdd n 113 55 && noDivOdd n 223 55

private lemma prime_of_isPrimeB {n : ℕ} (hn : n ≤ 97968) (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  by_cases h2 : n = 2
  · subst h2; exact Nat.prime_two
  · have hb2 : (n == 2) = false := by simp [h2]
    simp only [hb2, Bool.false_eq_true, ite_false, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hge, hodd⟩, hno1⟩, hno2⟩, hno3⟩
    by_contra hnp
    have hle : n.minFac * n.minFac ≤ n := by simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hdvd : n % n.minFac = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n)
    have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm2 : n.minFac ≠ 2 := by
      intro heq; rw [heq] at hdvd; omega
    have hmge : 3 ≤ n.minFac := by have := hmp.two_le; omega
    have hmodd : n.minFac % 2 = 1 := by
      rcases hmp.eq_two_or_odd with h2' | hodd'
      · exact absurd h2' hm2
      · exact hodd'
    by_cases hc1 : n.minFac < 113
    · exact noDivOdd_sound n 3 55 hno1 n.minFac hmge (by omega) (by omega) hle hdvd
    by_cases hc2 : n.minFac < 223
    · exact noDivOdd_sound n 113 55 hno2 n.minFac (by omega) (by omega) (by omega) hle hdvd
    · have hmlt : n.minFac < 333 := by nlinarith
      exact noDivOdd_sound n 223 55 hno3 n.minFac (by omega) (by omega) (by omega) hle hdvd

private def witOk (w : ℕ × ℕ × ℕ) : Bool :=
  let (n, p, q) := w
  let x := (p - 1) / 2 * n
  Nat.blt p (2 * n) && Nat.ble p 97968 && (p % 4 == 3) && isPrimeB p &&
  Nat.blt x ((B + 1) * (B + 1)) && Nat.ble q 97968 && isPrimeB q &&
  (sumSqDiv x muPosLo + sumSqDiv x muPosHi == q + (sumSqDiv x muNegLo + sumSqDiv x muNegHi))

private lemma witOk_sound {n p q : ℕ} (h : witOk (n, p, q) = true) :
    ∃ p' : ℕ, p' < 2 * n ∧ p' % 4 = 3 ∧ p'.Prime ∧ (Q ((p' - 1) / 2 * n)).Prime := by
  unfold witOk at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hlt, hple⟩, hmod⟩, hpB⟩, hxlt⟩, hqle⟩, hqB⟩, hqeq⟩
  refine ⟨p, hlt, hmod, prime_of_isPrimeB hple hpB, ?_⟩
  have hsq : (p - 1) / 2 * n < (B + 1) ^ 2 := by nlinarith
  have hQeq : Q ((p - 1) / 2 * n) = q := by
    have h1 := Q_eq_diff hsq
    omega
  rw [hQeq]
  exact prime_of_isPrimeB hqle hqB

private def w0 : List (ℕ × ℕ × ℕ) := [(341, 19, 1867), (343, 223, 23143), (345, 11, 1049), (347, 59, 6121), (349, 19, 1913)]
private lemma cw0 : w0.all witOk = true := by decide
private def w1 : List (ℕ × ℕ × ℕ) := [(351, 83, 8747), (353, 79, 8369), (355, 7, 647), (357, 23, 2389), (359, 11, 1093)]
private lemma cw1 : w1.all witOk = true := by decide
private def w2 : List (ℕ × ℕ × ℕ) := [(361, 47, 5051), (363, 107, 11699), (365, 11, 1109), (367, 3, 223), (369, 3, 223)]
private lemma cw2 : w2.all witOk = true := by decide
private def w3 : List (ℕ × ℕ × ℕ) := [(371, 47, 5189), (373, 139, 15647), (375, 3, 227), (377, 131, 14897), (379, 3, 229)]
private lemma cw3 : w3.all witOk = true := by decide
private def w4 : List (ℕ × ℕ × ℕ) := [(381, 19, 2089), (383, 67, 7681), (385, 3, 233), (387, 31, 3527), (389, 11, 1181)]
private lemma cw4 : w4.all witOk = true := by decide
private def w5 : List (ℕ × ℕ × ℕ) := [(391, 11, 1187), (393, 11, 1193), (395, 271, 32423), (397, 3, 241), (399, 11, 1213)]
private lemma cw5 : w5.all witOk = true := by decide
private def w6 : List (ℕ × ℕ × ℕ) := [(401, 7, 733), (403, 19, 2207), (405, 7, 739), (407, 7, 743), (409, 59, 7207)]
private lemma cw6 : w6.all witOk = true := by decide
private def w7 : List (ℕ × ℕ × ℕ) := [(411, 3, 251), (413, 139, 17327), (415, 43, 5303), (417, 7, 761), (419, 23, 2803)]
private lemma cw7 : w7.all witOk = true := by decide
private def w8 : List (ℕ × ℕ × ℕ) := [(421, 3, 257), (423, 7, 773), (425, 11, 1291), (427, 23, 2857), (429, 31, 3911)]
private lemma cw8 : w8.all witOk = true := by decide
private def w9 : List (ℕ × ℕ × ℕ) := [(431, 3, 263), (433, 43, 5531), (435, 19, 2381), (437, 107, 14081), (439, 3, 269)]
private lemma cw9 : w9.all witOk = true := by decide
private def w10 : List (ℕ × ℕ × ℕ) := [(441, 3, 269), (443, 3, 271), (445, 151, 20287), (447, 19, 2447), (449, 163, 22111)]
private lemma cw10 : w10.all witOk = true := by decide
private def w11 : List (ℕ × ℕ × ℕ) := [(451, 47, 6311), (453, 3, 277), (455, 43, 5813), (457, 103, 14173), (459, 3, 281)]
private lemma cw11 : w11.all witOk = true := by decide
private def w12 : List (ℕ × ℕ × ℕ) := [(461, 47, 6449), (463, 59, 8161), (465, 107, 14983), (467, 19, 2557), (469, 11, 1427)]
private lemma cw12 : w12.all witOk = true := by decide
private def w13 : List (ℕ × ℕ × ℕ) := [(471, 7, 863), (473, 11, 1439), (475, 439, 63241), (477, 523, 75689), (479, 7, 877)]
private lemma cw13 : w13.all witOk = true := by decide
private def w14 : List (ℕ × ℕ × ℕ) := [(481, 139, 20173), (483, 127, 18503), (485, 131, 19163), (487, 227, 33461), (489, 19, 2677)]
private lemma cw14 : w14.all witOk = true := by decide
private def w15 : List (ℕ × ℕ × ℕ) := [(491, 47, 6863), (493, 19, 2699), (495, 311, 46639), (497, 23, 3323), (499, 43, 6373)]
private lemma cw15 : w15.all witOk = true := by decide
private def w16 : List (ℕ × ℕ × ℕ) := [(501, 3, 307), (503, 19, 2753), (505, 227, 34693), (507, 3, 311), (509, 31, 4643)]
private lemma cw16 : w16.all witOk = true := by decide
private def w17 : List (ℕ × ℕ × ℕ) := [(511, 19, 2797), (513, 59, 9043), (515, 19, 2819), (517, 3, 317), (519, 23, 3469)]
private lemma cw17 : w17.all witOk = true := by decide
private def w18 : List (ℕ × ℕ × ℕ) := [(521, 47, 7283), (523, 167, 26393), (525, 11, 1597), (527, 59, 9293), (529, 71, 11261)]
private lemma cw18 : w18.all witOk = true := by decide
private def w19 : List (ℕ × ℕ × ℕ) := [(531, 67, 10657), (533, 7, 977), (535, 11, 1627), (537, 47, 7507), (539, 179, 29173)]
private lemma cw19 : w19.all witOk = true := by decide
private def w20 : List (ℕ × ℕ × ℕ) := [(541, 19, 2963), (543, 179, 29387), (545, 23, 3643), (547, 43, 6983), (549, 31, 5009)]
private lemma cw20 : w20.all witOk = true := by decide
private def w21 : List (ℕ × ℕ × ℕ) := [(551, 7, 1009), (553, 3, 337), (555, 47, 7757), (557, 7, 1021), (559, 23, 3739)]
private lemma cw21 : w21.all witOk = true := by decide
private def w22 : List (ℕ × ℕ × ℕ) := [(561, 43, 7159), (563, 43, 7187), (565, 19, 3089), (567, 23, 3793), (569, 3, 347)]
private lemma cw22 : w22.all witOk = true := by decide
private def w23 : List (ℕ × ℕ × ℕ) := [(571, 3, 349), (573, 59, 10103), (575, 7, 1049), (577, 11, 1753), (579, 3, 353)]
private lemma cw23 : w23.all witOk = true := by decide
private def w24 : List (ℕ × ℕ × ℕ) := [(581, 7, 1061), (583, 67, 11699), (585, 11, 1777), (587, 67, 11777), (589, 3, 359)]
private lemma cw24 : w24.all witOk = true := by decide
private def w25 : List (ℕ × ℕ × ℕ) := [(591, 151, 26951), (593, 59, 10457), (595, 31, 5431), (597, 31, 5449), (599, 131, 23663)]
private lemma cw25 : w25.all witOk = true := by decide
private def w26 : List (ℕ × ℕ × ℕ) := [(601, 3, 367), (603, 499, 91283), (605, 419, 76873), (607, 11, 1847), (609, 19, 3331)]
private lemma cw26 : w26.all witOk = true := by decide
private def w27 : List (ℕ × ℕ × ℕ) := [(611, 3, 373), (613, 79, 14537), (615, 11, 1871), (617, 11, 1877), (619, 3, 379)]
private lemma cw27 : w27.all witOk = true := by decide
private def w28 : List (ℕ × ℕ × ℕ) := [(621, 3, 379), (623, 59, 10987), (625, 47, 8737), (627, 3, 383), (629, 31, 5741)]
private lemma cw28 : w28.all witOk = true := by decide
private def w29 : List (ℕ × ℕ × ℕ) := [(631, 251, 47947), (633, 7, 1153), (635, 307, 59063), (637, 23, 4259), (639, 3, 389)]
private lemma cw29 : w29.all witOk = true := by decide
private def w30 : List (ℕ × ℕ × ℕ) := [(641, 11, 1951), (643, 467, 91081), (645, 19, 3527), (647, 59, 11411), (649, 23, 4339)]
private lemma cw30 : w30.all witOk = true := by decide
private def w31 : List (ℕ × ℕ × ℕ) := [(651, 3, 397), (653, 11, 1987), (655, 7, 1193), (657, 59, 11587), (659, 59, 11621)]
private lemma cw31 : w31.all witOk = true := by decide
private def w32 : List (ℕ × ℕ × ℕ) := [(661, 11, 2011), (663, 43, 8461), (665, 7, 1213), (667, 211, 42577), (669, 127, 25621)]
private lemma cw32 : w32.all witOk = true := by decide
private def w33 : List (ℕ × ℕ × ℕ) := [(671, 7, 1223), (673, 167, 33961), (675, 167, 34061), (677, 227, 46507), (679, 71, 14449)]
private lemma cw33 : w33.all witOk = true := by decide

private def oddsOk (c : List (ℕ × ℕ × ℕ)) (lo hi : ℕ) : Bool :=
  (List.range' lo ((hi - lo) / 2 + 1) 2).all fun n => c.any fun w => w.1 == n

private lemma cov0 : oddsOk w0 341 349 = true := by decide
private lemma cov1 : oddsOk w1 351 359 = true := by decide
private lemma cov2 : oddsOk w2 361 369 = true := by decide
private lemma cov3 : oddsOk w3 371 379 = true := by decide
private lemma cov4 : oddsOk w4 381 389 = true := by decide
private lemma cov5 : oddsOk w5 391 399 = true := by decide
private lemma cov6 : oddsOk w6 401 409 = true := by decide
private lemma cov7 : oddsOk w7 411 419 = true := by decide
private lemma cov8 : oddsOk w8 421 429 = true := by decide
private lemma cov9 : oddsOk w9 431 439 = true := by decide
private lemma cov10 : oddsOk w10 441 449 = true := by decide
private lemma cov11 : oddsOk w11 451 459 = true := by decide
private lemma cov12 : oddsOk w12 461 469 = true := by decide
private lemma cov13 : oddsOk w13 471 479 = true := by decide
private lemma cov14 : oddsOk w14 481 489 = true := by decide
private lemma cov15 : oddsOk w15 491 499 = true := by decide
private lemma cov16 : oddsOk w16 501 509 = true := by decide
private lemma cov17 : oddsOk w17 511 519 = true := by decide
private lemma cov18 : oddsOk w18 521 529 = true := by decide
private lemma cov19 : oddsOk w19 531 539 = true := by decide
private lemma cov20 : oddsOk w20 541 549 = true := by decide
private lemma cov21 : oddsOk w21 551 559 = true := by decide
private lemma cov22 : oddsOk w22 561 569 = true := by decide
private lemma cov23 : oddsOk w23 571 579 = true := by decide
private lemma cov24 : oddsOk w24 581 589 = true := by decide
private lemma cov25 : oddsOk w25 591 599 = true := by decide
private lemma cov26 : oddsOk w26 601 609 = true := by decide
private lemma cov27 : oddsOk w27 611 619 = true := by decide
private lemma cov28 : oddsOk w28 621 629 = true := by decide
private lemma cov29 : oddsOk w29 631 639 = true := by decide
private lemma cov30 : oddsOk w30 641 649 = true := by decide
private lemma cov31 : oddsOk w31 651 659 = true := by decide
private lemma cov32 : oddsOk w32 661 669 = true := by decide
private lemma cov33 : oddsOk w33 671 679 = true := by decide

private lemma solve_chunk {n : ℕ} (hodd : Odd n) (c : List (ℕ × ℕ × ℕ)) (lo hi : ℕ)
    (hpar : lo % 2 = 1) (hcov : oddsOk c lo hi = true) (hwit : c.all witOk = true)
    (h1 : lo ≤ n) (h2 : n ≤ hi) :
    ∃ p : ℕ, p < 2 * n ∧ p % 4 = 3 ∧ p.Prime ∧ (Q ((p - 1) / 2 * n)).Prime := by
  have hmem : n ∈ List.range' lo ((hi - lo) / 2 + 1) 2 := by
    rcases hodd with ⟨k, rfl⟩
    rw [List.mem_range']
    exact ⟨(2 * k + 1 - lo) / 2, by omega, by omega⟩
  have hany := List.all_eq_true.mp hcov n hmem
  rcases List.any_eq_true.mp hany with ⟨⟨n', p, q⟩, hwin, hbeq⟩
  simp only [beq_iff_eq] at hbeq
  subst hbeq
  exact witOk_sound (List.all_eq_true.mp hwit (n', p, q) hwin)

end OMA_a238645_R1_H2_R1_H1_R1_H2_R1_H1

open OMA_a238645_R1_H2_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a238645_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hle hodd
  rcases hodd with ⟨k, hk⟩
  have hodd' : Odd n := ⟨k, hk⟩
  by_cases h0 : n ≤ 349
  · exact solve_chunk hodd' w0 341 349 (by decide) cov0 cw0 (by omega) h0
  by_cases h1 : n ≤ 359
  · exact solve_chunk hodd' w1 351 359 (by decide) cov1 cw1 (by omega) h1
  by_cases h2 : n ≤ 369
  · exact solve_chunk hodd' w2 361 369 (by decide) cov2 cw2 (by omega) h2
  by_cases h3 : n ≤ 379
  · exact solve_chunk hodd' w3 371 379 (by decide) cov3 cw3 (by omega) h3
  by_cases h4 : n ≤ 389
  · exact solve_chunk hodd' w4 381 389 (by decide) cov4 cw4 (by omega) h4
  by_cases h5 : n ≤ 399
  · exact solve_chunk hodd' w5 391 399 (by decide) cov5 cw5 (by omega) h5
  by_cases h6 : n ≤ 409
  · exact solve_chunk hodd' w6 401 409 (by decide) cov6 cw6 (by omega) h6
  by_cases h7 : n ≤ 419
  · exact solve_chunk hodd' w7 411 419 (by decide) cov7 cw7 (by omega) h7
  by_cases h8 : n ≤ 429
  · exact solve_chunk hodd' w8 421 429 (by decide) cov8 cw8 (by omega) h8
  by_cases h9 : n ≤ 439
  · exact solve_chunk hodd' w9 431 439 (by decide) cov9 cw9 (by omega) h9
  by_cases h10 : n ≤ 449
  · exact solve_chunk hodd' w10 441 449 (by decide) cov10 cw10 (by omega) h10
  by_cases h11 : n ≤ 459
  · exact solve_chunk hodd' w11 451 459 (by decide) cov11 cw11 (by omega) h11
  by_cases h12 : n ≤ 469
  · exact solve_chunk hodd' w12 461 469 (by decide) cov12 cw12 (by omega) h12
  by_cases h13 : n ≤ 479
  · exact solve_chunk hodd' w13 471 479 (by decide) cov13 cw13 (by omega) h13
  by_cases h14 : n ≤ 489
  · exact solve_chunk hodd' w14 481 489 (by decide) cov14 cw14 (by omega) h14
  by_cases h15 : n ≤ 499
  · exact solve_chunk hodd' w15 491 499 (by decide) cov15 cw15 (by omega) h15
  by_cases h16 : n ≤ 509
  · exact solve_chunk hodd' w16 501 509 (by decide) cov16 cw16 (by omega) h16
  by_cases h17 : n ≤ 519
  · exact solve_chunk hodd' w17 511 519 (by decide) cov17 cw17 (by omega) h17
  by_cases h18 : n ≤ 529
  · exact solve_chunk hodd' w18 521 529 (by decide) cov18 cw18 (by omega) h18
  by_cases h19 : n ≤ 539
  · exact solve_chunk hodd' w19 531 539 (by decide) cov19 cw19 (by omega) h19
  by_cases h20 : n ≤ 549
  · exact solve_chunk hodd' w20 541 549 (by decide) cov20 cw20 (by omega) h20
  by_cases h21 : n ≤ 559
  · exact solve_chunk hodd' w21 551 559 (by decide) cov21 cw21 (by omega) h21
  by_cases h22 : n ≤ 569
  · exact solve_chunk hodd' w22 561 569 (by decide) cov22 cw22 (by omega) h22
  by_cases h23 : n ≤ 579
  · exact solve_chunk hodd' w23 571 579 (by decide) cov23 cw23 (by omega) h23
  by_cases h24 : n ≤ 589
  · exact solve_chunk hodd' w24 581 589 (by decide) cov24 cw24 (by omega) h24
  by_cases h25 : n ≤ 599
  · exact solve_chunk hodd' w25 591 599 (by decide) cov25 cw25 (by omega) h25
  by_cases h26 : n ≤ 609
  · exact solve_chunk hodd' w26 601 609 (by decide) cov26 cw26 (by omega) h26
  by_cases h27 : n ≤ 619
  · exact solve_chunk hodd' w27 611 619 (by decide) cov27 cw27 (by omega) h27
  by_cases h28 : n ≤ 629
  · exact solve_chunk hodd' w28 621 629 (by decide) cov28 cw28 (by omega) h28
  by_cases h29 : n ≤ 639
  · exact solve_chunk hodd' w29 631 639 (by decide) cov29 cw29 (by omega) h29
  by_cases h30 : n ≤ 649
  · exact solve_chunk hodd' w30 641 649 (by decide) cov30 cw30 (by omega) h30
  by_cases h31 : n ≤ 659
  · exact solve_chunk hodd' w31 651 659 (by decide) cov31 cw31 (by omega) h31
  by_cases h32 : n ≤ 669
  · exact solve_chunk hodd' w32 661 669 (by decide) cov32 cw32 (by omega) h32
  · exact solve_chunk hodd' w33 671 679 (by decide) cov33 cw33 (by omega) (by omega)
