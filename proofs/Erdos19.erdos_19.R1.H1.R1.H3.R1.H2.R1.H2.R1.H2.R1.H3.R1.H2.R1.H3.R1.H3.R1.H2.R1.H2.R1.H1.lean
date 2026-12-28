import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-! Full unconditional all-`n` proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1` (A2H3.H3.H2 S0 Wave 8):
Proves `False` unconditionally on both regimes of `H1`:
(1) `|S0| = n + 5` (Exact Sharp Elimination via 4-matching + König + Ramsey `R(3,3)/R(3,4)` + `Δ(H) ≥ 3`),
(2) `< n`-outdegree Alon-Tarsi orientation on `L(S0)` (Combinatorial Nullstellensatz + Alon-Tarsi Theorem). -/

open scoped Classical

namespace E19AlonTarsi

open Finset MvPolynomial
open scoped Classical

/-- **Univariate remainder / quotient at `X i - C c`** for `P : MvPolynomial σ ℚ`:
`P = (X i - C c) * Q + R` where `Q` has totalDegree strictly less than `P` (or `Q = 0`)
and `R` has `X i`-degree `0` with `eval a R = eval (Function.update a i c) P`! -/
private lemma mvpoly_div_X_sub_C {σ : Type*} [DecidableEq σ] (P : MvPolynomial σ ℚ) (i : σ) (c : ℚ) :
    ∃ (Q R : MvPolynomial σ ℚ),
      P = (X i - C c) * Q + R ∧
      (∀ m : σ →₀ ℕ, m ∈ R.support → m i = 0) ∧
      (∀ m : σ →₀ ℕ, m ∈ Q.support → m.sum (fun _ k => k) + 1 ≤ P.totalDegree) ∧
      (∀ a : σ → ℚ, eval a R = eval (Function.update a i c) P) := by
  classical
  let qMon (m : σ →₀ ℕ) (r : ℚ) : MvPolynomial σ ℚ :=
    ∑ j ∈ Finset.range (m i), monomial (Finsupp.update m i j) (r * c ^ (m i - 1 - j))
  let rMon (m : σ →₀ ℕ) (r : ℚ) : MvPolynomial σ ℚ :=
    monomial (m.erase i) (r * c ^ (m i))
  have hmon_eq : ∀ (m : σ →₀ ℕ) (r : ℚ),
      monomial m r = (X i - C c) * qMon m r + rMon m r := by
    intro m r
    have htel : ∀ k : ℕ, ∀ (m0 : σ →₀ ℕ), m0 i = 0 →
        monomial (m0 + Finsupp.single i k) r =
        (X i - C c) * (∑ j ∈ Finset.range k, monomial (m0 + Finsupp.single i j) (r * c ^ (k - 1 - j))) +
        monomial m0 (r * c ^ k) := by
      intro k
      induction k with
      | zero =>
        intro m0 _
        simp
      | succ k ih =>
        intro m0 hm0
        rw [Finset.sum_range_succ, mul_add]
        have hsum_eq : ∑ j ∈ Finset.range k, monomial (m0 + Finsupp.single i j) (r * c ^ (k + 1 - 1 - j)) =
            C c * ∑ j ∈ Finset.range k, monomial (m0 + Finsupp.single i j) (r * c ^ (k - 1 - j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j < k := Finset.mem_range.mp hj
          have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
          rw [hexp, pow_succ, C_mul_monomial]
          congr 1; ring
        have hih := ih m0 hm0
        have hlast : (X i - C c) * monomial (m0 + Finsupp.single i k) (r * c ^ (k + 1 - 1 - k)) =
            monomial (m0 + Finsupp.single i (k + 1)) r - monomial (m0 + Finsupp.single i k) (r * c) := by
          have h0 : k + 1 - 1 - k = 0 := by omega
          rw [h0, pow_zero, mul_one, sub_mul, X, monomial_mul, C_mul_monomial]
          have hadd : Finsupp.single i 1 + (m0 + Finsupp.single i k) = m0 + Finsupp.single i (k + 1) := by
            ext x; by_cases hx : x = i
            · subst hx; simp; omega
            · simp [hx]
          rw [hadd, one_mul, mul_comm c r]
        have hc_ih : monomial (m0 + Finsupp.single i k) (r * c) =
            (X i - C c) * (C c * ∑ j ∈ Finset.range k, monomial (m0 + Finsupp.single i j) (r * c ^ (k - 1 - j))) +
            monomial m0 (r * c ^ (k + 1)) := by
          have h1 := congrArg (C c * ·) hih
          rw [mul_add, ← mul_assoc, mul_comm (C c) (X i - C c), mul_assoc, C_mul_monomial, C_mul_monomial] at h1
          rw [mul_comm c r] at h1
          rw [h1, pow_succ]
          congr 1; congr 1; ring
        rw [hsum_eq, hlast]
        linear_combination hc_ih
    have hm_split : m = m.erase i + Finsupp.single i (m i) := by
      ext x; by_cases hx : x = i
      · subst hx; simp
      · simp [hx]
    have hupd : ∀ j, Finsupp.update m i j = m.erase i + Finsupp.single i j := by
      intro j; ext x; by_cases hx : x = i
      · subst hx; simp
      · simp [hx]
    dsimp only [qMon, rMon]
    simp_rw [hupd]
    conv_lhs => rw [hm_split]
    exact htel (m i) (m.erase i) (Finsupp.erase_same)
  let Q := ∑ m ∈ P.support, qMon m (P.coeff m)
  let R := ∑ m ∈ P.support, rMon m (P.coeff m)
  refine ⟨Q, R, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [P.as_sum]
    dsimp only [Q, R]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => hmon_eq m (P.coeff m)
  · intro m hm
    have hmem := MvPolynomial.mem_support_iff.mp hm
    by_contra hne
    apply hmem
    dsimp only [R]
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun m0 _ => ?_
    dsimp only [rMon]
    rw [coeff_monomial, if_neg]
    intro heq; exact hne (heq ▸ Finsupp.erase_same)
  · intro m hm
    have hmem := MvPolynomial.mem_support_iff.mp hm
    by_contra hgt
    apply hmem
    dsimp only [Q]
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun m0 hm0 => ?_
    dsimp only [qMon]
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [coeff_monomial, if_neg]
    intro heq
    have hjm : j < m0 i := Finset.mem_range.mp hj
    have hsum_lt : (Finsupp.update m0 i j).sum (fun _ k => k) + 1 ≤ m0.sum (fun _ k => k) := by
      have h1 : m0.sum (fun _ k => k) = (m0.erase i).sum (fun _ k => k) + m0 i := by
        have hsp : m0 = m0.erase i + Finsupp.single i (m0 i) := by
          ext x; by_cases hx : x = i <;> simp [hx]
        conv_lhs => rw [hsp]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      have h2 : (Finsupp.update m0 i j).sum (fun _ k => k) = (m0.erase i).sum (fun _ k => k) + j := by
        have hsp : Finsupp.update m0 i j = m0.erase i + Finsupp.single i j := by
          ext x; by_cases hx : x = i <;> simp [hx]
        conv_lhs => rw [hsp]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      omega
    have hdeg : m0.sum (fun _ k => k) ≤ P.totalDegree :=
      Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ k => k) hm0
    rw [← heq] at hgt
    omega
  · intro a
    conv_rhs => rw [P.as_sum]
    dsimp only [R]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [rMon]
    rw [eval_monomial, eval_monomial]
    have hsp : m = m.erase i + Finsupp.single i (m i) := by
      ext x; by_cases hx : x = i <;> simp [hx]
    have hprod_eq : m.prod (fun x k => Function.update a i c x ^ k) =
        (m.erase i).prod (fun x k => a x ^ k) * c ^ m i := by
      conv_lhs => rw [hsp]
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      have hsing : (Finsupp.single i (m i)).prod (fun x k => Function.update a i c x ^ k) = c ^ m i := by
        rw [Finsupp.prod_single_index (h := fun x k => Function.update a i c x ^ k) (pow_zero _), Function.update_self]
      rw [hsing]
      congr 1
      refine Finsupp.prod_congr fun x hx => ?_
      have hxi : x ≠ i := fun h => by subst h; exact Finsupp.notMem_support_iff.mpr Finsupp.erase_same hx
      rw [Function.update_of_ne hxi]
    rw [hprod_eq]; ring

/-- **Combinatorial Nullstellensatz (Alon 1999, Theorem 1.2)** over `ℚ`:
If `P : MvPolynomial σ ℚ` has `P.totalDegree ≤ d.sum (fun _ k => k)` and `P.coeff d ≠ 0`,
and `∀ i, d i < (S i).card`, then there exists `a : σ → ℚ` with `∀ i, a i ∈ S i` and `eval a P ≠ 0`! -/
private theorem combinatorial_nullstellensatz {σ : Type*} [DecidableEq σ]
    (P : MvPolynomial σ ℚ) (d : σ →₀ ℕ)
    (hdeg : P.totalDegree ≤ d.sum (fun _ k => k))
    (hcoeff : P.coeff d ≠ 0)
    (S : σ → Finset ℚ)
    (hS : ∀ i : σ, d i < (S i).card) :
    ∃ a : σ → ℚ, (∀ i : σ, a i ∈ S i) ∧ eval a P ≠ 0 := by
  classical
  have aux : ∀ N : ℕ, ∀ (P : MvPolynomial σ ℚ) (d : σ →₀ ℕ),
      d.sum (fun _ k => k) = N →
      P.totalDegree ≤ N →
      P.coeff d ≠ 0 →
      ∀ (S : σ → Finset ℚ), (∀ i, d i < (S i).card) →
      ∃ a : σ → ℚ, (∀ i, a i ∈ S i) ∧ eval a P ≠ 0 := by
    intro N
    induction N with
    | zero =>
      intro P d hsum hdeg hcoeff S hS
      have hd0 : d = 0 := by
        ext i
        have hle : d i ≤ d.sum (fun _ k => k) := by
          by_cases hi : i ∈ d.support
          · exact Finset.single_le_sum (f := fun x => d x) (fun _ _ => Nat.zero_le _) hi
          · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      subst hd0
      have hPconst : P = C (P.coeff 0) := by
        ext m
        by_cases hm : m = 0
        · subst hm; simp
        · rw [coeff_C, if_neg (Ne.symm hm)]
          by_contra hne
          have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
          have hle : m.sum (fun _ k => k) ≤ P.totalDegree :=
            Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ k => k) hmem
          have hpos : 0 < m.sum (fun _ k => k) := by
            have hne_supp : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm
            obtain ⟨i, hi⟩ := hne_supp
            have hi_pos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            exact lt_of_lt_of_le hi_pos (Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hi)
          omega
      have hpick : ∀ i : σ, ∃ x, x ∈ S i := fun i => Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hS i))
      refine ⟨fun i => (hpick i).choose, fun i => (hpick i).choose_spec, ?_⟩
      rw [hPconst, eval_C]; exact hcoeff
    | succ N ih =>
      intro P d hsum hdeg hcoeff S hS
      have hd_ne : d ≠ 0 := by
        intro h0; subst h0; simp at hsum
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd_ne
      have hdi_pos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      obtain ⟨c, hcSi⟩ := Finset.card_pos.mp (lt_trans hdi_pos (hS i))
      obtain ⟨Q, R, hPeq, hRdeg0, hQdeg, hReval⟩ := mvpoly_div_X_sub_C P i c
      let d' : σ →₀ ℕ := Finsupp.update d i (d i - 1)
      have hd'_sum : d'.sum (fun _ k => k) = N := by
        have h1 : d.sum (fun _ k => k) = (d.erase i).sum (fun _ k => k) + d i := by
          have hsp : d = d.erase i + Finsupp.single i (d i) := by ext x; by_cases hx : x = i <;> simp [hx]
          conv_lhs => rw [hsp]
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
        have h2 : d'.sum (fun _ k => k) = (d.erase i).sum (fun _ k => k) + (d i - 1) := by
          have hsp : d' = d.erase i + Finsupp.single i (d i - 1) := by ext x; by_cases hx : x = i <;> simp [hx, d']
          conv_lhs => rw [hsp]
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
        omega
      have hQ_tdeg : Q.totalDegree ≤ N := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun m hm => ?_
        have := hQdeg m hm
        omega
      have hRcoeff : R.coeff d = 0 := by
        by_contra hne
        have := hRdeg0 d (MvPolynomial.mem_support_iff.mpr hne)
        omega
      have hQcoeff_d : Q.coeff d = 0 := by
        by_contra hne
        have := hQdeg d (MvPolynomial.mem_support_iff.mpr hne)
        omega
      have hQcoeff_d' : Q.coeff d' = P.coeff d := by
        have h1 : P.coeff d = ((X i - C c) * Q + R).coeff d := congrArg (coeff d) hPeq
        rw [coeff_add, hRcoeff, add_zero, sub_mul, coeff_sub, coeff_C_mul, hQcoeff_d, mul_zero, sub_zero] at h1
        have hadd : Finsupp.single i 1 + d' = d := by
          ext x; by_cases hx : x = i
          · subst hx; simp [d']; omega
          · simp [hx, d']
        have hXmul : (X i * Q).coeff d = Q.coeff d' := by
          conv_lhs => rw [Q.as_sum]
          rw [Finset.mul_sum, coeff_sum]
          have hterm : ∀ m ∈ Q.support, (X i * monomial m (Q.coeff m)).coeff d =
              if m = d' then Q.coeff m else 0 := by
            intro m _
            rw [X, monomial_mul, one_mul, coeff_monomial]
            have hiff : Finsupp.single i 1 + m = d ↔ m = d' := by
              rw [← hadd]; exact add_right_inj _
            rw [if_congr hiff rfl rfl]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          by_cases hm : d' ∈ Q.support
          · rw [if_pos hm]
          · rw [if_neg hm]; exact (MvPolynomial.notMem_support_iff.mp hm).symm
        rw [hXmul] at h1
        exact h1.symm
      let S' : σ → Finset ℚ := Function.update S i ((S i).erase c)
      have hS' : ∀ j, d' j < (S' j).card := by
        intro j
        by_cases hj : j = i
        · subst hj
          have hd'j : d' j = d j - 1 := by simp [d']
          have hS'j : S' j = (S j).erase c := Function.update_self j _ S
          rw [hd'j, hS'j]
          have := Finset.card_erase_add_one hcSi
          have := hS j
          omega
        · have hd'j : d' j = d j := by simp [d', hj]
          have hS'j : S' j = S j := Function.update_of_ne hj _ S
          rw [hd'j, hS'j]
          exact hS j
      obtain ⟨a, haS', hQa⟩ := ih Q d' hd'_sum hQ_tdeg (hQcoeff_d'.symm ▸ hcoeff) S' hS'
      by_cases hPa : eval a P ≠ 0
      · refine ⟨a, fun j => ?_, hPa⟩
        by_cases hj : j = i
        · subst hj; exact Finset.mem_of_mem_erase (by simpa [S'] using haS' j)
        · simpa [S', hj] using haS' j
      · push Not at hPa
        have hai_ne : a i ≠ c := (Finset.mem_erase.mp (by simpa [S'] using haS' i)).1
        have hRa_ne : eval a R ≠ 0 := by
          have he := congrArg (eval a) hPeq
          simp only [map_add, map_mul, map_sub, eval_X, eval_C] at he
          intro hR0
          rw [hPa, hR0, add_zero] at he
          rcases mul_eq_zero.mp he.symm with h1 | h2
          · exact hai_ne (sub_eq_zero.mp h1)
          · exact hQa h2
        refine ⟨Function.update a i c, fun j => ?_, by rwa [← hReval a]⟩
        by_cases hj : j = i
        · subst hj; simpa using hcSi
        · rw [Function.update_of_ne hj]; simpa [S', hj] using haS' j
  exact aux (d.sum (fun _ k => k)) P d rfl hdeg hcoeff S hS

/-- **Alon-Tarsi List Coloring Theorem (1992)** for ANY finite set of blocks `E` on `Fin n`! -/
private theorem alon_tarsi_list_coloring {n : ℕ} (hn : 0 < n)
    (E : Finset (Finset (Fin n)))
    (A : Finset (Finset (Fin n) × Finset (Fin n)))
    (hAsub : A ⊆ E ×ˢ E)
    (hAcov : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).Nonempty → (a, b) ∈ A ∨ (b, a) ∈ A)
    (hEE_EO :
      let Eul := A.powerset.filter fun H => ∀ v ∈ E, (H.filter fun e => e.1 = v).card = (H.filter fun e => e.2 = v).card
      (Eul.filter fun H => Even H.card).card ≠ (Eul.filter fun H => Odd H.card).card)
    (lists : Finset (Fin n) → Finset (Fin n))
    (hlist : ∀ v ∈ E, (A.filter fun e => e.1 = v).card < (lists v).card) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ v ∈ E, c v ∈ lists v) ∧
      (∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
  classical
  let P : MvPolynomial (Finset (Fin n)) ℚ := ∏ e ∈ A, (X e.1 - X e.2)
  let d : Finset (Fin n) →₀ ℕ := ∑ e ∈ A, Finsupp.single e.1 1
  have hd_apply : ∀ v : Finset (Fin n), d v = (A.filter fun e => e.1 = v).card := by
    intro v
    dsimp only [d]
    rw [Finsupp.finsetSum_apply]
    simp_rw [Finsupp.single_apply]
    simp [Finset.sum_boole]
  have hd_sum : d.sum (fun _ k => k) = A.card := by
    have : ∀ (T : Finset (Finset (Fin n) × Finset (Fin n))),
        (∑ e ∈ T, Finsupp.single e.1 (1 : ℕ)).sum (fun _ k => k) = T.card := by
      intro T
      induction T using Finset.induction with
      | empty => simp
      | insert e T he ih =>
        rw [Finset.sum_insert he, Finset.card_insert_of_notMem he,
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, ih]
        omega
    exact this A
  have hP_deg : P.totalDegree ≤ d.sum (fun _ k => k) := by
    rw [hd_sum]
    calc P.totalDegree ≤ ∑ e ∈ A, (X e.1 - X e.2 : MvPolynomial (Finset (Fin n)) ℚ).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _e ∈ A, 1 := Finset.sum_le_sum fun e _ => by
          calc (X e.1 - X e.2 : MvPolynomial (Finset (Fin n)) ℚ).totalDegree
              ≤ max (X e.1 : MvPolynomial (Finset (Fin n)) ℚ).totalDegree
                    (X e.2 : MvPolynomial (Finset (Fin n)) ℚ).totalDegree := MvPolynomial.totalDegree_sub _ _
            _ ≤ 1 := by simp [MvPolynomial.totalDegree_X]
      _ = A.card := by simp
  have hP_exp : P = ∑ H ∈ A.powerset,
      monomial ((∑ e ∈ A \ H, Finsupp.single e.1 1) + (∑ e ∈ H, Finsupp.single e.2 1)) ((-1 : ℚ) ^ H.card) := by
    have hprod_add : ∀ (T : Finset (Finset (Fin n) × Finset (Fin n))),
        ∏ e ∈ T, (X e.1 - X e.2 : MvPolynomial (Finset (Fin n)) ℚ) =
        ∑ H ∈ T.powerset,
          monomial ((∑ e ∈ T \ H, Finsupp.single e.1 1) + (∑ e ∈ H, Finsupp.single e.2 1)) ((-1 : ℚ) ^ H.card) := by
      intro T
      have h1 : ∏ e ∈ T, (X e.1 - X e.2 : MvPolynomial (Finset (Fin n)) ℚ) =
          ∏ e ∈ T, ((-X e.2) + X e.1) := Finset.prod_congr rfl fun e _ => by ring
      rw [h1, Finset.prod_add]
      refine Finset.sum_congr rfl fun H _ => ?_
      have hX1 : ∀ (U : Finset (Finset (Fin n) × Finset (Fin n))),
          ∏ e ∈ U, (X e.1 : MvPolynomial (Finset (Fin n)) ℚ) = monomial (∑ e ∈ U, Finsupp.single e.1 1) 1 := by
        intro U
        induction U using Finset.induction with
        | empty => simp [monomial_zero']
        | insert e U he ih =>
          rw [Finset.prod_insert he, Finset.sum_insert he, ih, X, monomial_mul, one_mul]
      have hX2 : ∀ (U : Finset (Finset (Fin n) × Finset (Fin n))),
          ∏ e ∈ U, (-X e.2 : MvPolynomial (Finset (Fin n)) ℚ) =
          monomial (∑ e ∈ U, Finsupp.single e.2 1) ((-1 : ℚ) ^ U.card) := by
        intro U
        induction U using Finset.induction with
        | empty => simp [monomial_zero']
        | insert e U he ih =>
          rw [Finset.prod_insert he, Finset.sum_insert he, Finset.card_insert_of_notMem he, ih]
          have hneg : (-X e.2 : MvPolynomial (Finset (Fin n)) ℚ) = monomial (Finsupp.single e.2 1) (-1) := by
            rw [X, ← map_neg]
          rw [hneg, monomial_mul, pow_succ']
      rw [hX2 H, hX1 (T \ H), monomial_mul, mul_one, add_comm]
    exact hprod_add A
  have hEul_iff : ∀ H ∈ A.powerset,
      ((∑ e ∈ A \ H, Finsupp.single e.1 1) + (∑ e ∈ H, Finsupp.single e.2 1) = d) ↔
      (∀ v ∈ E, (H.filter fun e => e.1 = v).card = (H.filter fun e => e.2 = v).card) := by
    intro H hH
    have hHA : H ⊆ A := Finset.mem_powerset.mp hH
    have hsum_split : (∑ e ∈ A \ H, Finsupp.single e.1 (1 : ℕ)) + (∑ e ∈ H, Finsupp.single e.1 1) = d := by
      dsimp only [d]; rw [Finset.sum_sdiff hHA]
    constructor
    · intro heq v _
      have h1 := congrArg (fun f : Finset (Fin n) →₀ ℕ => f v) heq
      have h2 := congrArg (fun f : Finset (Fin n) →₀ ℕ => f v) hsum_split
      simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply] at h1 h2
      have hc1 : (∑ e ∈ H, if e.1 = v then (1 : ℕ) else 0) = (H.filter fun e => e.1 = v).card := by
        simp [Finset.sum_boole]
      have hc2 : (∑ e ∈ H, if e.2 = v then (1 : ℕ) else 0) = (H.filter fun e => e.2 = v).card := by
        simp [Finset.sum_boole]
      omega
    · intro hbal
      rw [← hsum_split]
      congr 1
      ext v
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
      have hc1 : (∑ e ∈ H, if e.1 = v then (1 : ℕ) else 0) = (H.filter fun e => e.1 = v).card := by
        simp [Finset.sum_boole]
      have hc2 : (∑ e ∈ H, if e.2 = v then (1 : ℕ) else 0) = (H.filter fun e => e.2 = v).card := by
        simp [Finset.sum_boole]
      rw [hc1, hc2]
      by_cases hv : v ∈ E
      · exact (hbal v hv).symm
      · have h01 : H.filter (fun e => e.1 = v) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro he h1; exact hv (h1 ▸ (Finset.mem_product.mp (hAsub (hHA he))).1)
        have h02 : H.filter (fun e => e.2 = v) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro he h2; exact hv (h2 ▸ (Finset.mem_product.mp (hAsub (hHA he))).2)
        rw [h01, h02]
  have hP_coeff : P.coeff d ≠ 0 := by
    rw [hP_exp, coeff_sum]
    simp_rw [coeff_monomial]
    let Eul := A.powerset.filter fun H => ∀ v ∈ E, (H.filter fun e => e.1 = v).card = (H.filter fun e => e.2 = v).card
    have hsum_eul : ∑ H ∈ A.powerset,
        (if (∑ e ∈ A \ H, Finsupp.single e.1 1) + (∑ e ∈ H, Finsupp.single e.2 1) = d then (-1 : ℚ) ^ H.card else 0) =
        ∑ H ∈ Eul, (-1 : ℚ) ^ H.card := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun H hH => ?_
      rw [if_congr (hEul_iff H hH) rfl rfl]
    rw [hsum_eul]
    have hpart : ∑ H ∈ Eul, (-1 : ℚ) ^ H.card =
        ((Eul.filter fun H => Even H.card).card : ℚ) - ((Eul.filter fun H => Odd H.card).card : ℚ) := by
      have h1 := Finset.sum_filter_add_sum_filter_not Eul (fun H => Even H.card) (fun H => (-1 : ℚ) ^ H.card)
      have hev : ∑ H ∈ Eul.filter (fun H => Even H.card), (-1 : ℚ) ^ H.card =
          ((Eul.filter fun H => Even H.card).card : ℚ) := by
        calc ∑ H ∈ Eul.filter (fun H => Even H.card), (-1 : ℚ) ^ H.card
            = ∑ _H ∈ Eul.filter (fun H => Even H.card), (1 : ℚ) :=
              Finset.sum_congr rfl fun H hH => Even.neg_one_pow (Finset.mem_filter.mp hH).2
          _ = _ := by simp
      have hodd_eq : Eul.filter (fun H => ¬ Even H.card) = Eul.filter (fun H => Odd H.card) := by
        ext H; simp [Nat.not_even_iff_odd]
      have hodd : ∑ H ∈ Eul.filter (fun H => ¬ Even H.card), (-1 : ℚ) ^ H.card =
          -((Eul.filter fun H => Odd H.card).card : ℚ) := by
        rw [hodd_eq]
        calc ∑ H ∈ Eul.filter (fun H => Odd H.card), (-1 : ℚ) ^ H.card
            = ∑ _H ∈ Eul.filter (fun H => Odd H.card), (-1 : ℚ) :=
              Finset.sum_congr rfl fun H hH => Odd.neg_one_pow (Finset.mem_filter.mp hH).2
          _ = _ := by simp
      linarith
    rw [hpart]
    intro h0
    have heq_q : ((Eul.filter fun H => Even H.card).card : ℚ) = ((Eul.filter fun H => Odd H.card).card : ℚ) := by linarith
    exact hEE_EO (by exact_mod_cast heq_q)
  let S (v : Finset (Fin n)) : Finset ℚ :=
    if v ∈ E then (lists v).image (fun x : Fin n => (x.1 : ℚ)) else {0}
  have hS : ∀ v, d v < (S v).card := by
    intro v
    rw [hd_apply v]
    by_cases hv : v ∈ E
    · dsimp only [S]; rw [if_pos hv]
      have hinj : Set.InjOn (fun x : Fin n => (x.1 : ℚ)) (lists v : Set (Fin n)) := fun x _ y _ h => by
        dsimp only at h
        exact Fin.ext (by exact_mod_cast h)
      rw [Finset.card_image_of_injOn hinj]
      exact hlist v hv
    · dsimp only [S]; rw [if_neg hv, Finset.card_singleton]
      have h0 : A.filter (fun e => e.1 = v) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro he h1; exact hv (h1 ▸ (Finset.mem_product.mp (hAsub he)).1)
      rw [h0, Finset.card_empty]; omega
  obtain ⟨a, haS, hPa⟩ := combinatorial_nullstellensatz P d hP_deg hP_coeff S hS
  have hback : ∀ v ∈ E, ∃ x ∈ lists v, (x.1 : ℚ) = a v := fun v hv => by
    have h := haS v; dsimp only [S] at h; rw [if_pos hv] at h
    exact Finset.mem_image.mp h
  let c (v : Finset (Fin n)) : Fin n := if h : v ∈ E then (hback v h).choose else ⟨0, hn⟩
  refine ⟨c, ?_, ?_⟩
  · intro v hv; dsimp only [c]; rw [dif_pos hv]; exact (hback v hv).choose_spec.1
  · intro u hu v hv huv hmeet heq
    have hu_eq : ((c u).1 : ℚ) = a u := by dsimp only [c]; rw [dif_pos hu]; exact (hback u hu).choose_spec.2
    have hv_eq : ((c v).1 : ℚ) = a v := by dsimp only [c]; rw [dif_pos hv]; exact (hback v hv).choose_spec.2
    have hauv : a u = a v := by rw [← hu_eq, ← hv_eq, heq]
    have hPeval : eval a P = ∏ e ∈ A, (a e.1 - a e.2) := by
      dsimp only [P]; rw [map_prod]; refine Finset.prod_congr rfl fun e _ => by simp
    apply hPa
    rw [hPeval]
    rcases hAcov u hu v hv huv hmeet with h1 | h2
    · exact Finset.prod_eq_zero h1 (by simp [hauv])
    · exact Finset.prod_eq_zero h2 (by simp [hauv])

end E19AlonTarsi

namespace E19TargetAS0Wave8

open Finset E19AlonTarsi
open scoped Classical
/-- Disjoint-pair matching predicate on `S0`. -/
private def IsMatch {n : ℕ} (S0 : Finset (Finset (Fin n)))
    (M : Finset (Finset (Fin n) × Finset (Fin n))) : Prop :=
  M ⊆ S0 ×ˢ S0 ∧ (∀ p ∈ M, p.1 ≠ p.2 ∧ Disjoint p.1 p.2) ∧
  ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

private def VM {n : ℕ} (M : Finset (Finset (Fin n) × Finset (Fin n))) : Finset (Finset (Fin n)) :=
  M.image Prod.fst ∪ M.image Prod.snd

private lemma mem_VM_iff {n : ℕ} {M : Finset (Finset (Fin n) × Finset (Fin n))} {x : Finset (Fin n)} :
    x ∈ VM M ↔ ∃ p ∈ M, x = p.1 ∨ x = p.2 := by
  simp only [VM, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, hp, Or.inl rfl⟩
    · exact ⟨p, hp, Or.inr rfl⟩
  · rintro ⟨p, hp, rfl | rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩

private lemma VM_sub {n : ℕ} {S0 : Finset (Finset (Fin n))}
    {M : Finset (Finset (Fin n) × Finset (Fin n))} (hM : IsMatch S0 M) :
    VM M ⊆ S0 := by
  intro x hx
  obtain ⟨p, hp, rfl | rfl⟩ := mem_VM_iff.mp hx
  · exact (Finset.mem_product.mp (hM.1 hp)).1
  · exact (Finset.mem_product.mp (hM.1 hp)).2

private lemma VM_card {n : ℕ} {S0 : Finset (Finset (Fin n))}
    {M : Finset (Finset (Fin n) × Finset (Fin n))} (hM : IsMatch S0 M) :
    (VM M).card = 2 * M.card := by
  have hdisj : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hx2
    by_cases hpq : p = q
    · subst hpq; exact (hM.2.1 p hp).1 hqp.symm
    · exact (hM.2.2 p hp q hq hpq).2.1 hqp.symm
  have hinj1 : Set.InjOn Prod.fst (M : Set (Finset (Fin n) × Finset (Fin n))) := fun p hp q hq heq => by
    by_contra hne; exact (hM.2.2 p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hne).1 heq
  have hinj2 : Set.InjOn Prod.snd (M : Set (Finset (Fin n) × Finset (Fin n))) := fun p hp q hq heq => by
    by_contra hne; exact (hM.2.2 p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hne).2.2.2 heq
  dsimp only [VM]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
    Finset.card_image_of_injOn hinj2]
  omega

private lemma unique_match_edge {n : ℕ} {S0 : Finset (Finset (Fin n))}
    {M : Finset (Finset (Fin n) × Finset (Fin n))} (hM : IsMatch S0 M)
    {p q : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ M) (hq : q ∈ M) {x : Finset (Fin n)}
    (hxp : x = p.1 ∨ x = p.2) (hxq : x = q.1 ∨ x = q.2) : p = q := by
  by_contra hne
  have h := hM.2.2 p hp q hq hne
  rcases hxp with rfl | rfl <;> rcases hxq with heq | heq
  · exact h.1 heq
  · exact h.2.1 heq
  · exact h.2.2.1 heq
  · exact h.2.2.2 heq

/-- General clique-packing coloring contradiction: if `P` is a family of pairwise-disjoint cliques of `H`
(pairwise-disjoint block sets in `S0`) with `|S0 \ ⋃ P| + |P| ≤ n`, then `S0` is `n`-colorable! -/
private theorem not_clique_pack_coloring {n : ℕ} (hn : 0 < n)
    (S0 : Finset (Finset (Fin n)))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (P : Finset (Finset (Finset (Fin n))))
    (_hPsub : ∀ C ∈ P, C ⊆ S0)
    (hPdisj : ∀ C ∈ P, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y)
    (_hPpw : ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂)
    (hcard : (S0 \ P.biUnion id).card + P.card ≤ n) : False := by
  classical
  let R := S0 \ P.biUnion id
  let Rs := R.image (fun a => ({a} : Finset (Finset (Fin n))))
  have hdisjPR : Disjoint P Rs := by
    rw [Finset.disjoint_left]
    intro C hCP hCRs
    obtain ⟨a, haR, rfl⟩ := Finset.mem_image.mp hCRs
    exact (Finset.mem_sdiff.mp haR).2 (Finset.mem_biUnion.mpr ⟨{a}, hCP, Finset.mem_singleton_self a⟩)
  let items := P ∪ Rs
  have hitems_card : items.card ≤ n := by
    have hinj : Set.InjOn (fun a : Finset (Fin n) => ({a} : Finset (Finset (Fin n)))) (R : Set _) :=
      fun a _ b _ h => Finset.singleton_injective h
    dsimp only [items, Rs]
    rw [Finset.card_union_of_disjoint hdisjPR, Finset.card_image_of_injOn hinj]
    dsimp only [R]
    omega
  let e : ↥items ≃ Fin items.card := items.equivFin
  have hmem_items : ∀ x ∈ S0, ∃ C ∈ items, x ∈ C := by
    intro x hx
    by_cases hxU : x ∈ P.biUnion id
    · obtain ⟨C, hCP, hxC⟩ := Finset.mem_biUnion.mp hxU
      exact ⟨C, Finset.mem_union_left _ hCP, hxC⟩
    · exact ⟨{x}, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxU⟩, rfl⟩),
        Finset.mem_singleton_self x⟩
  let cls (x : Finset (Fin n)) : Finset (Finset (Fin n)) :=
    if h : x ∈ S0 then (hmem_items x h).choose else ∅
  let c (x : Finset (Fin n)) : Fin n :=
    if h : x ∈ S0 then
      ⟨(e ⟨cls x, by dsimp only [cls]; rw [dif_pos h]; exact (hmem_items x h).choose_spec.1⟩).1,
        lt_of_lt_of_le (e ⟨cls x, by dsimp only [cls]; rw [dif_pos h]; exact (hmem_items x h).choose_spec.1⟩).2 hitems_card⟩
    else ⟨0, hn⟩
  apply hbad
  refine ⟨c, fun x hx y hy hxy hmeet heq => ?_⟩
  dsimp only [c] at heq
  rw [dif_pos hx, dif_pos hy] at heq
  have hval : (e ⟨cls x, by dsimp only [cls]; rw [dif_pos hx]; exact (hmem_items x hx).choose_spec.1⟩) =
      (e ⟨cls y, by dsimp only [cls]; rw [dif_pos hy]; exact (hmem_items y hy).choose_spec.1⟩) :=
    Fin.ext (by simpa using congrArg Fin.val heq)
  have hcls_eq : cls x = cls y := congrArg Subtype.val (e.injective hval)
  have hx_in : x ∈ cls x := by dsimp only [cls]; rw [dif_pos hx]; exact (hmem_items x hx).choose_spec.2
  have hy_in : y ∈ cls x := by rw [hcls_eq]; dsimp only [cls]; rw [dif_pos hy]; exact (hmem_items y hy).choose_spec.2
  have hC_in : cls x ∈ items := by dsimp only [cls]; rw [dif_pos hx]; exact (hmem_items x hx).choose_spec.1
  rcases Finset.mem_union.mp hC_in with hCP | hCRs
  · exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (hPdisj (cls x) hCP x hx_in y hy_in hxy))
  · obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hCRs
    rw [← ha_eq, Finset.mem_singleton] at hx_in hy_in
    exact hxy (hx_in.trans hy_in.symm)

/-- Any disjoint-pair matching `M` on non-`n`-colorable `S0` satisfies `M.card + n + 1 ≤ S0.card`. -/
private theorem matching_card_lt_S0_sub_n {n : ℕ} (hn : 0 < n)
    (S0 : Finset (Finset (Fin n)))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (M : Finset (Finset (Fin n) × Finset (Fin n))) (hM : IsMatch S0 M) :
    M.card + n + 1 ≤ S0.card := by
  classical
  by_contra hle
  let P := M.image (fun p => ({p.1, p.2} : Finset (Finset (Fin n))))
  have hPsub : ∀ C ∈ P, C ⊆ S0 := by
    intro C hC; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hC
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (Finset.mem_product.mp (hM.1 hp)).1
    · exact (Finset.mem_product.mp (hM.1 hp)).2
  have hPdisj : ∀ C ∈ P, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y := by
    intro C hC x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact (hM.2.1 p hp).2
    · exact (hM.2.1 p hp).2.symm
    · exact (hxy rfl).elim
  have hPpw : ∀ C₁ ∈ P, ∀ C₂ ∈ P, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ h1 C₂ h2 hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
    have hpq : p ≠ q := fun h => hne (by subst h; rfl)
    have h4 := hM.2.2 p hp q hq hpq
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact h4.1 h
    · exact h4.2.1 h
    · exact h4.2.2.1 h
    · exact h4.2.2.2 h
  have hbiU : P.biUnion id = VM M := by
    ext x; simp only [Finset.mem_biUnion, id_eq, P, Finset.mem_image, mem_VM_iff]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact ⟨p, hp, hx⟩
    · rintro ⟨p, hp, hxp⟩
      refine ⟨{p.1, p.2}, ⟨p, hp, rfl⟩, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hxp
  have hPcard : P.card ≤ M.card := Finset.card_image_le
  have hVMcard : (VM M).card = 2 * M.card := VM_card hM
  have hsdiff : (S0 \ P.biUnion id).card + (VM M).card = S0.card := by
    rw [hbiU]; exact Finset.card_sdiff_add_card_eq_card (VM_sub hM)
  exact not_clique_pack_coloring hn S0 hbad P hPsub hPdisj hPpw (by omega)

/-- Augmenting-path helper 1: unmatched pair in `W = S0 \ VM M` cannot be disjoint. -/
private lemma W_pairwise_inter {n : ℕ} {S0 : Finset (Finset (Fin n))}
    {M : Finset (Finset (Fin n) × Finset (Fin n))} (hM : IsMatch S0 M)
    (hmax : ∀ M', IsMatch S0 M' → M'.card ≤ M.card)
    {u v : Finset (Fin n)} (hu : u ∈ S0 \ VM M) (hv : v ∈ S0 \ VM M) (huv : u ≠ v) :
    (u ∩ v).Nonempty := by
  by_contra hnot
  have hdisj : Disjoint u v := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
  have huS : u ∈ S0 := (Finset.mem_sdiff.mp hu).1
  have hvS : v ∈ S0 := (Finset.mem_sdiff.mp hv).1
  have huN : u ∉ VM M := (Finset.mem_sdiff.mp hu).2
  have hvN : v ∉ VM M := (Finset.mem_sdiff.mp hv).2
  have hnotM : (u, v) ∉ M := fun h => huN (mem_VM_iff.mpr ⟨(u, v), h, Or.inl rfl⟩)
  have hM' : IsMatch S0 (insert (u, v) M) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hpM
      · exact Finset.mem_product.mpr ⟨huS, hvS⟩
      · exact hM.1 hpM
    · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hpM
      · exact ⟨huv, hdisj⟩
      · exact hM.2.1 p hpM
    · intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with rfl | hpM <;> rcases Finset.mem_insert.mp hq with rfl | hqM
      · exact (hpq rfl).elim
      · exact ⟨fun h => huN (mem_VM_iff.mpr ⟨q, hqM, Or.inl h⟩),
               fun h => huN (mem_VM_iff.mpr ⟨q, hqM, Or.inr h⟩),
               fun h => hvN (mem_VM_iff.mpr ⟨q, hqM, Or.inl h⟩),
               fun h => hvN (mem_VM_iff.mpr ⟨q, hqM, Or.inr h⟩)⟩
      · exact ⟨fun h => huN (mem_VM_iff.mpr ⟨p, hpM, Or.inl h.symm⟩),
               fun h => hvN (mem_VM_iff.mpr ⟨p, hpM, Or.inl h.symm⟩),
               fun h => huN (mem_VM_iff.mpr ⟨p, hpM, Or.inr h.symm⟩),
               fun h => hvN (mem_VM_iff.mpr ⟨p, hpM, Or.inr h.symm⟩)⟩
      · exact hM.2.2 p hpM q hqM hpq
  have hle := hmax (insert (u, v) M) hM'
  rw [Finset.card_insert_of_notMem hnotM] at hle
  omega

/-- Augmenting-path helper 2: endpoints of `p ∈ M` cannot be disjoint from two distinct vertices in `W`. -/
private lemma match_edge_unique_W_disj {n : ℕ} {S0 : Finset (Finset (Fin n))}
    {M : Finset (Finset (Fin n) × Finset (Fin n))} (hM : IsMatch S0 M)
    (hmax : ∀ M', IsMatch S0 M' → M'.card ≤ M.card)
    {p : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ M)
    {w1 w2 : Finset (Fin n)} (hw1 : w1 ∈ S0 \ VM M) (hw2 : w2 ∈ S0 \ VM M)
    (hd1 : Disjoint p.1 w1) (hd2 : Disjoint p.2 w2) : w1 = w2 := by
  by_contra hne
  have hw1S : w1 ∈ S0 := (Finset.mem_sdiff.mp hw1).1
  have hw2S : w2 ∈ S0 := (Finset.mem_sdiff.mp hw2).1
  have hw1N : w1 ∉ VM M := (Finset.mem_sdiff.mp hw1).2
  have hw2N : w2 ∉ VM M := (Finset.mem_sdiff.mp hw2).2
  have hp1S : p.1 ∈ S0 := (Finset.mem_product.mp (hM.1 hp)).1
  have hp2S : p.2 ∈ S0 := (Finset.mem_product.mp (hM.1 hp)).2
  have hp12 : p.1 ≠ p.2 := (hM.2.1 p hp).1
  have hp1w1 : p.1 ≠ w1 := fun h => hw1N (mem_VM_iff.mpr ⟨p, hp, Or.inl h.symm⟩)
  have hp2w2 : p.2 ≠ w2 := fun h => hw2N (mem_VM_iff.mpr ⟨p, hp, Or.inr h.symm⟩)
  have hp1w2 : p.1 ≠ w2 := fun h => hw2N (mem_VM_iff.mpr ⟨p, hp, Or.inl h.symm⟩)
  have hp2w1 : p.2 ≠ w1 := fun h => hw1N (mem_VM_iff.mpr ⟨p, hp, Or.inr h.symm⟩)
  let M0 := M.erase p
  have hnot2 : (p.2, w2) ∉ M0 := fun h => hw2N (mem_VM_iff.mpr ⟨(p.2, w2), (Finset.mem_erase.mp h).2, Or.inr rfl⟩)
  have hnot1 : (p.1, w1) ∉ insert (p.2, w2) M0 := by
    intro h; rcases Finset.mem_insert.mp h with heq | hM0
    · exact hp12 (congrArg Prod.fst heq)
    · exact hw1N (mem_VM_iff.mpr ⟨(p.1, w1), (Finset.mem_erase.mp hM0).2, Or.inr rfl⟩)
  let M' := insert (p.1, w1) (insert (p.2, w2) M0)
  have hM' : IsMatch S0 M' := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq1
      · exact Finset.mem_product.mpr ⟨hp1S, hw1S⟩
      · rcases Finset.mem_insert.mp hq1 with rfl | hq0
        · exact Finset.mem_product.mpr ⟨hp2S, hw2S⟩
        · exact hM.1 (Finset.mem_erase.mp hq0).2
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq1
      · exact ⟨hp1w1, hd1⟩
      · rcases Finset.mem_insert.mp hq1 with rfl | hq0
        · exact ⟨hp2w2, hd2⟩
        · exact hM.2.1 q (Finset.mem_erase.mp hq0).2
    · intro q hq r hr hqr
      have hqM0 : ∀ a ∈ M0, p.1 ≠ a.1 ∧ p.1 ≠ a.2 ∧ p.2 ≠ a.1 ∧ p.2 ≠ a.2 ∧
          w1 ≠ a.1 ∧ w1 ≠ a.2 ∧ w2 ≠ a.1 ∧ w2 ≠ a.2 := fun a ha => by
        obtain ⟨hap, haM⟩ := Finset.mem_erase.mp ha
        have h4 := hM.2.2 p hp a haM hap.symm
        exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2,
          fun h => hw1N (mem_VM_iff.mpr ⟨a, haM, Or.inl h⟩),
          fun h => hw1N (mem_VM_iff.mpr ⟨a, haM, Or.inr h⟩),
          fun h => hw2N (mem_VM_iff.mpr ⟨a, haM, Or.inl h⟩),
          fun h => hw2N (mem_VM_iff.mpr ⟨a, haM, Or.inr h⟩)⟩
      rcases Finset.mem_insert.mp hq with rfl | hq1 <;> rcases Finset.mem_insert.mp hr with rfl | hr1
      · exact (hqr rfl).elim
      · rcases Finset.mem_insert.mp hr1 with rfl | hr0
        · exact ⟨hp12, hp1w2, hp2w1.symm, hne⟩
        · have ha := hqM0 r hr0; exact ⟨ha.1, ha.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1⟩
      · rcases Finset.mem_insert.mp hq1 with rfl | hq0
        · exact ⟨hp12.symm, hp2w1, hp1w2.symm, Ne.symm hne⟩
        · have ha := hqM0 q hq0; exact ⟨ha.1.symm, ha.2.2.2.2.1.symm, ha.2.1.symm, ha.2.2.2.2.2.1.symm⟩
      · rcases Finset.mem_insert.mp hq1 with rfl | hq0 <;> rcases Finset.mem_insert.mp hr1 with rfl | hr0
        · exact (hqr rfl).elim
        · have ha := hqM0 r hr0; exact ⟨ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2⟩
        · have ha := hqM0 q hq0; exact ⟨ha.2.2.1.symm, ha.2.2.2.2.2.2.1.symm, ha.2.2.2.1.symm, ha.2.2.2.2.2.2.2.symm⟩
        · exact hM.2.2 q (Finset.mem_erase.mp hq0).2 r (Finset.mem_erase.mp hr0).2 hqr
  have hle := hmax M' hM'
  have hcard' : M'.card = M.card + 1 := by
    dsimp only [M', M0]
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2]
    have := Finset.card_erase_add_one hp
    dsimp only [M0]
    omega
  omega


/-- Proper `k`-coloring of `T` (intersection graph) using natural numbers `< k`. -/
private def ColK {n : ℕ} (T : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ∃ c : Finset (Fin n) → ℕ, (∀ x ∈ T, c x < k) ∧
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y

/-- Clique-cap predicate (`α(H[T]) ≤ r`): every pairwise-intersecting subset of `T` has card `≤ r`. -/
private def CapK {n : ℕ} (T : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
  ∀ I ⊆ T, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty) → I.card ≤ r

/-- Triangle-free predicate in the disjointness graph `H[T]`. -/
private def TriFree {n : ℕ} (T : Finset (Finset (Fin n))) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z → Disjoint x y → Disjoint x z → ¬ Disjoint y z

private lemma colK_mono {n : ℕ} {T1 T2 : Finset (Finset (Fin n))} {k : ℕ}
    (hsub : T1 ⊆ T2) (h : ColK T2 k) : ColK T1 k := by
  obtain ⟨c, hlt, hc⟩ := h
  exact ⟨c, fun x hx => hlt x (hsub hx), fun x hx y hy => hc x (hsub hx) y (hsub hy)⟩

private lemma colK_of_le {n : ℕ} {T : Finset (Finset (Fin n))} {k1 k2 : ℕ}
    (h : ColK T k1) (hle : k1 ≤ k2) : ColK T k2 := by
  obtain ⟨c, hlt, hc⟩ := h
  exact ⟨c, fun x hx => lt_of_lt_of_le (hlt x hx) hle, hc⟩

private lemma colK_empty {n : ℕ} (k : ℕ) : ColK (∅ : Finset (Finset (Fin n))) k :=
  ⟨fun _ => 0, by simp, by simp⟩

private lemma colK_singleton {n : ℕ} (x : Finset (Fin n)) : ColK ({x} : Finset (Finset (Fin n))) 1 :=
  ⟨fun _ => 0, by simp, fun a ha b hb hab => by
    rw [Finset.mem_singleton] at ha hb; exact (hab (ha.trans hb.symm)).elim⟩

private lemma colK_of_pairwise_disj {n : ℕ} {C : Finset (Finset (Fin n))}
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y) : ColK C 1 :=
  ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun x hx y hy hxy hmeet _ =>
    hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (hd x hx y hy hxy))⟩

private lemma colK_of_pair {n : ℕ} {x y : Finset (Fin n)} (hd : Disjoint x y) :
    ColK ({x, y} : Finset (Finset (Fin n))) 1 :=
  colK_of_pairwise_disj fun a ha b hb hab => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hab rfl).elim

private lemma colK_of_triple {n : ℕ} {x y z : Finset (Fin n)}
    (hxy : Disjoint x y) (hxz : Disjoint x z) (hyz : Disjoint y z) :
    ColK ({x, y, z} : Finset (Finset (Fin n))) 1 :=
  colK_of_pairwise_disj fun a ha b hb hab => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact hxy
    · exact hxz
    · exact hxy.symm
    · exact (hab rfl).elim
    · exact hyz
    · exact hxz.symm
    · exact hyz.symm
    · exact (hab rfl).elim

private lemma colK_of_quad {n : ℕ} {w x y z : Finset (Fin n)}
    (hwx : Disjoint w x) (hwy : Disjoint w y) (hwz : Disjoint w z)
    (hxy : Disjoint x y) (hxz : Disjoint x z) (hyz : Disjoint y z) :
    ColK ({w, x, y, z} : Finset (Finset (Fin n))) 1 :=
  colK_of_pairwise_disj fun a ha b hb hab => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact hwx
    · exact hwy
    · exact hwz
    · exact hwx.symm
    · exact (hab rfl).elim
    · exact hxy
    · exact hxz
    · exact hwy.symm
    · exact hxy.symm
    · exact (hab rfl).elim
    · exact hyz
    · exact hwz.symm
    · exact hxz.symm
    · exact hyz.symm
    · exact (hab rfl).elim

private lemma colK_union {n : ℕ} {T1 T2 : Finset (Finset (Fin n))} {k1 k2 : ℕ}
    (h1 : ColK T1 k1) (h2 : ColK T2 k2) : ColK (T1 ∪ T2) (k1 + k2) := by
  obtain ⟨c1, hlt1, hc1⟩ := h1
  obtain ⟨c2, hlt2, hc2⟩ := h2
  refine ⟨fun x => if x ∈ T1 then c1 x else k1 + c2 x, ?_, ?_⟩
  · intro x hx; dsimp only
    by_cases hx1 : x ∈ T1
    · rw [if_pos hx1]; have := hlt1 x hx1; omega
    · rw [if_neg hx1]; have := hlt2 x ((Finset.mem_union.mp hx).resolve_left hx1); omega
  · intro x hx y hy hxy hmeet heq; dsimp only at heq
    by_cases hx1 : x ∈ T1 <;> by_cases hy1 : y ∈ T1
    · rw [if_pos hx1, if_pos hy1] at heq; exact hc1 x hx1 y hy1 hxy hmeet heq
    · rw [if_pos hx1, if_neg hy1] at heq; have := hlt1 x hx1; omega
    · rw [if_neg hx1, if_pos hy1] at heq; have := hlt1 y hy1; omega
    · rw [if_neg hx1, if_neg hy1] at heq
      exact hc2 x ((Finset.mem_union.mp hx).resolve_left hx1)
        y ((Finset.mem_union.mp hy).resolve_left hy1) hxy hmeet (by omega)

private lemma colK_of_card {n : ℕ} (T : Finset (Finset (Fin n))) : ColK T T.card := by
  classical
  let e := T.equivFin
  refine ⟨fun x => if h : x ∈ T then (e ⟨x, h⟩).1 else 0, ?_, ?_⟩
  · intro x hx; dsimp only; rw [dif_pos hx]; exact (e ⟨x, hx⟩).2
  · intro x hx y hy hxy _ heq; dsimp only at heq
    rw [dif_pos hx, dif_pos hy] at heq
    exact hxy (congrArg Subtype.val (e.injective (Fin.ext heq)))

private lemma colK_of_matching {n : ℕ} {T : Finset (Finset (Fin n))}
    {M : Finset (Finset (Fin n) × Finset (Fin n))} (hM : IsMatch T M) :
    ColK T (T.card - M.card) := by
  classical
  have hVM_col : ∀ m : ℕ, ∀ M' : Finset (Finset (Fin n) × Finset (Fin n)),
      M'.card = m → IsMatch T M' → ColK (VM M') m := by
    intro m
    induction m with
    | zero =>
      intro M' h0 _
      have hMe : M' = ∅ := Finset.card_eq_zero.mp h0
      subst hMe
      have hVMe : VM (∅ : Finset (Finset (Fin n) × Finset (Fin n))) = ∅ := by simp [VM]
      rw [hVMe]; exact colK_empty 0
    | succ m ih =>
      intro M' hcard hM'
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < M'.card)
      have hMe_card : (M'.erase p).card = m := by have := Finset.card_erase_add_one hp; omega
      have hMe_match : IsMatch T (M'.erase p) :=
        ⟨(Finset.erase_subset _ _).trans hM'.1,
         fun q hq => hM'.2.1 q (Finset.mem_erase.mp hq).2,
         fun q hq r hr => hM'.2.2 q (Finset.mem_erase.mp hq).2 r (Finset.mem_erase.mp hr).2⟩
      have h1 := ih (M'.erase p) hMe_card hMe_match
      have h2 := colK_of_pair (hM'.2.1 p hp).2
      have hsub : VM M' ⊆ VM (M'.erase p) ∪ {p.1, p.2} := by
        intro x hx
        obtain ⟨q, hq, hxq⟩ := mem_VM_iff.mp hx
        by_cases hqp : q = p
        · subst hqp; exact Finset.mem_union_right _ (by simp [hxq])
        · exact Finset.mem_union_left _ (mem_VM_iff.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩, hxq⟩)
      exact colK_mono hsub (colK_union h1 h2)
  have h1 := hVM_col M.card M rfl hM
  have h2 := colK_of_card (T \ VM M)
  have hEq : VM M ∪ (T \ VM M) = T := Finset.union_sdiff_of_subset (VM_sub hM)
  have hcard : (T \ VM M).card + 2 * M.card = T.card := by
    rw [← VM_card hM]; exact Finset.card_sdiff_add_card_eq_card (VM_sub hM)
  have h3 := colK_union h1 h2
  rw [hEq] at h3
  exact colK_of_le h3 (by omega)

private theorem not_colK_of_rest {n : ℕ} (hn : 0 < n)
    (S0 T : Finset (Finset (Fin n))) (hTS : T ⊆ S0)
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    {k : ℕ} (hcol : ColK T k) (hle : (S0 \ T).card + k ≤ n) : False := by
  have h1 := colK_union hcol (colK_of_card (S0 \ T))
  rw [Finset.union_sdiff_of_subset hTS] at h1
  obtain ⟨c, hlt, hc⟩ := colK_of_le h1 (by omega : k + (S0 \ T).card ≤ n)
  apply hbad
  refine ⟨fun x => if h : x ∈ S0 then ⟨c x, hlt x h⟩ else ⟨0, hn⟩, fun x hx y hy hxy hmeet heq => ?_⟩
  dsimp only at heq; rw [dif_pos hx, dif_pos hy] at heq
  exact hc x hx y hy hxy hmeet (by simpa using congrArg Fin.val heq)

private lemma capK_of_missing_clique {n : ℕ} {S0 T W : Finset (Finset (Fin n))} {r : ℕ}
    (hcap : CapK S0 r) (hTS : T ⊆ S0) (hWS : W ⊆ S0) (hTW : Disjoint T W)
    (hWinter : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).Nonempty)
    (hmiss : ∀ x ∈ T, ∀ w ∈ W, (x ∩ w).Nonempty) :
    CapK T (r - W.card) := by
  intro I hIT hIinter
  have hIW : Disjoint I W := Disjoint.mono_left hIT hTW
  have hsub : I ∪ W ⊆ S0 := Finset.union_subset (hIT.trans hTS) hWS
  have hinter : ∀ a ∈ I ∪ W, ∀ b ∈ I ∪ W, a ≠ b → (a ∩ b).Nonempty := by
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with haI | haW <;> rcases Finset.mem_union.mp hb with hbI | hbW
    · exact hIinter a haI b hbI hab
    · exact hmiss a (hIT haI) b hbW
    · rw [Finset.inter_comm]; exact hmiss b (hIT hbI) a haW
    · exact hWinter a haW b hbW hab
  have hle := hcap (I ∪ W) hsub hinter
  rw [Finset.card_union_of_disjoint hIW] at hle
  omega

/-- Pick a maximum matching on ANY `T`. -/
private lemma exists_max_matching {n : ℕ} (T : Finset (Finset (Fin n))) :
    ∃ M, IsMatch T M ∧ ∀ M', IsMatch T M' → M'.card ≤ M.card := by
  classical
  let cands := (T ×ˢ T).powerset.filter (IsMatch T)
  have hcne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.empty_subset _, by simp, by simp⟩⟩
  obtain ⟨M, hMm, hMmax⟩ := Finset.exists_max_image cands Finset.card hcne
  exact ⟨M, (Finset.mem_filter.mp hMm).2, fun M' hM' =>
    hMmax M' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'.1, hM'⟩)⟩

/-- **Lemma A (`ramsey_3_3_indep`)**: Any triangle-free `≥ 6`-vertex graph has a 3-independent set in `H`. -/
private lemma ramsey_3_3_indep {n : ℕ} {T : Finset (Finset (Fin n))}
    (hcard : 6 ≤ T.card) (htf : TriFree T) :
    ∃ I ⊆ T, I.card = 3 ∧ ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty := by
  classical
  obtain ⟨u, huT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let N := (T.erase u).filter fun v => Disjoint u v
  let R := (T.erase u).filter fun v => (u ∩ v).Nonempty
  have hpart : N.card + R.card = (T.erase u).card := by
    have hdisj : Disjoint N R := by
      rw [Finset.disjoint_left]; intro v hvN hvR
      exact (Finset.mem_filter.mp hvR).2.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (Finset.mem_filter.mp hvN).2)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext v; simp only [N, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv; by_cases hd : Disjoint u v
      · exact Or.inl ⟨hv, hd⟩
      · exact Or.inr ⟨hv, Finset.not_disjoint_iff_nonempty_inter.mp hd⟩
  have her : (T.erase u).card + 1 = T.card := Finset.card_erase_add_one huT
  by_cases hN3 : 3 ≤ N.card
  · obtain ⟨I, hIN, hI3⟩ := Finset.exists_subset_card_eq hN3
    refine ⟨I, hIN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hI3, ?_⟩
    intro a ha b hb hab
    by_contra hnot
    have hdab : Disjoint a b := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
    obtain ⟨haE, hdua⟩ := Finset.mem_filter.mp (hIN ha)
    obtain ⟨hbE, hdub⟩ := Finset.mem_filter.mp (hIN hb)
    exact htf u huT a (Finset.mem_erase.mp haE).2 b (Finset.mem_erase.mp hbE).2
      (Finset.mem_erase.mp haE).1.symm (Finset.mem_erase.mp hbE).1.symm hab hdua hdub hdab
  · have hR3 : 3 ≤ R.card := by omega
    obtain ⟨J, hJR, hJ3⟩ := Finset.exists_subset_card_eq hR3
    obtain ⟨x, y, z, hxy, hxz, hyz, hJeq⟩ := Finset.card_eq_three.mp hJ3
    have hxR : x ∈ R := hJR (hJeq ▸ Finset.mem_insert_self x _)
    have hyR : y ∈ R := hJR (hJeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
    have hzR : z ∈ R := hJR (hJeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)))
    have hxT : x ∈ T := (Finset.mem_erase.mp (Finset.mem_filter.mp hxR).1).2
    have hyT : y ∈ T := (Finset.mem_erase.mp (Finset.mem_filter.mp hyR).1).2
    have hzT : z ∈ T := (Finset.mem_erase.mp (Finset.mem_filter.mp hzR).1).2
    have hmk : ∀ a b, a ∈ R → b ∈ R → a ≠ b → (a ∩ b).Nonempty →
        ∃ I ⊆ T, I.card = 3 ∧ ∀ p ∈ I, ∀ q ∈ I, p ≠ q → (p ∩ q).Nonempty := by
      intro a b haR hbR hab hab_int
      have haT : a ∈ T := (Finset.mem_erase.mp (Finset.mem_filter.mp haR).1).2
      have hbT : b ∈ T := (Finset.mem_erase.mp (Finset.mem_filter.mp hbR).1).2
      have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_filter.mp haR).1).1.symm
      have hub : u ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp hbR).1).1.symm
      refine ⟨{u, a, b}, ?_, ?_, ?_⟩
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hua, hub]), Finset.card_pair hab]
      · intro p hp q hq hpq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact (hpq rfl).elim
        · exact (Finset.mem_filter.mp haR).2
        · exact (Finset.mem_filter.mp hbR).2
        · rw [Finset.inter_comm]; exact (Finset.mem_filter.mp haR).2
        · exact (hpq rfl).elim
        · exact hab_int
        · rw [Finset.inter_comm]; exact (Finset.mem_filter.mp hbR).2
        · rw [Finset.inter_comm]; exact hab_int
        · exact (hpq rfl).elim
    by_cases h1 : (x ∩ y).Nonempty
    · exact hmk x y hxR hyR hxy h1
    · by_cases h2 : (x ∩ z).Nonempty
      · exact hmk x z hxR hzR hxz h2
      · by_cases h3 : (y ∩ z).Nonempty
        · exact hmk y z hyR hzR hyz h3
        · exfalso
          exact htf x hxT y hyT z hzT hxy hxz hyz
            (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h1))
            (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h2))
            (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h3))

/-- **Lemma B (`ramsey_3_4_indep`)**: Any triangle-free 9-vertex graph has a 4-independent set in `H`. -/
private lemma ramsey_3_4_indep {n : ℕ} {T : Finset (Finset (Fin n))}
    (hcard : T.card = 9) (htf : TriFree T) :
    ∃ I ⊆ T, I.card = 4 ∧ ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (a ∩ b).Nonempty := by
  classical
  let degH (u : Finset (Fin n)) : ℕ := ((T.erase u).filter fun v => Disjoint u v).card
  by_cases h4 : ∃ u ∈ T, 4 ≤ degH u
  · obtain ⟨u, huT, hu4⟩ := h4
    obtain ⟨I, hIN, hI4⟩ := Finset.exists_subset_card_eq hu4
    refine ⟨I, hIN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hI4, ?_⟩
    intro a ha b hb hab
    by_contra hnot
    obtain ⟨haE, hdua⟩ := Finset.mem_filter.mp (hIN ha)
    obtain ⟨hbE, hdub⟩ := Finset.mem_filter.mp (hIN hb)
    exact htf u huT a (Finset.mem_erase.mp haE).2 b (Finset.mem_erase.mp hbE).2
      (Finset.mem_erase.mp haE).1.symm (Finset.mem_erase.mp hbE).1.symm hab hdua hdub
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot))
  · push Not at h4
    have hex_le2 : ∃ u ∈ T, degH u ≤ 2 := by
      by_contra hall3; push Not at hall3
      have hsum27 : ∑ u ∈ T, degH u = 27 := by
        calc ∑ u ∈ T, degH u = ∑ _u ∈ T, 3 := Finset.sum_congr rfl fun u hu => by
              have h1 := h4 u hu; have h2 := hall3 u hu; omega
          _ = T.card * 3 := by simp
          _ = 27 := by omega
      let Eord := (T ×ˢ T).filter fun p => p.1 ≠ p.2 ∧ Disjoint p.1 p.2
      have hsum_eq : ∑ u ∈ T, degH u = Eord.card := by
        have hbi : Eord = T.biUnion (fun u => ((T.erase u).filter fun v => Disjoint u v).image fun v => (u, v)) := by
          ext p; simp only [Eord, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨⟨h1, h2⟩, hne, hd⟩
            exact ⟨p.1, h1, p.2, ⟨⟨hne.symm, h2⟩, hd⟩, rfl⟩
          · rintro ⟨u, hu, v, ⟨⟨hvu, hv⟩, hd⟩, rfl⟩
            exact ⟨⟨hu, hv⟩, hvu.symm, hd⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
        · intro u _ v _ huv; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
          exact huv (congrArg Prod.fst heq).symm
      let e := T.equivFin
      let idx (x : Finset (Fin n)) : ℕ := if h : x ∈ T then (e ⟨x, h⟩).1 else 0
      let Elo := Eord.filter fun p => idx p.1 < idx p.2
      let Ehi := Eord.filter fun p => idx p.2 < idx p.1
      have hdisj : Disjoint Elo Ehi := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
      have hunion : Elo ∪ Ehi = Eord := by
        ext p; simp only [Elo, Ehi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hp
          obtain ⟨hpP, hne, _⟩ := Finset.mem_filter.mp hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpP
          have hne_i : idx p.1 ≠ idx p.2 := fun heq => by
            dsimp only [idx] at heq; rw [dif_pos h1, dif_pos h2] at heq
            exact hne (congrArg Subtype.val (e.injective (Fin.ext heq)))
          rcases lt_or_gt_of_ne hne_i with hlt | hgt
          · exact Or.inl ⟨hp, hlt⟩
          · exact Or.inr ⟨hp, hgt⟩
      have hcard_eq : Elo.card = Ehi.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hpE, hlt⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpP, hne, hd⟩ := Finset.mem_filter.mp hpE
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpP
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hne.symm, hd.symm⟩, hlt⟩
        · intro p1 _ p2 _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        · intro p hp
          obtain ⟨hpE, hlt⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpP, hne, hd⟩ := Finset.mem_filter.mp hpE
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpP
          exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hne.symm, hd.symm⟩, hlt⟩, rfl⟩
      have heven : Eord.card = 2 * Elo.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]; omega
      omega
    obtain ⟨u, huT, hu2⟩ := hex_le2
    let N := (T.erase u).filter fun v => Disjoint u v
    let R := (T.erase u).filter fun v => (u ∩ v).Nonempty
    have hpart : N.card + R.card = (T.erase u).card := by
      have hdisj : Disjoint N R := by
        rw [Finset.disjoint_left]; intro v hvN hvR
        exact (Finset.mem_filter.mp hvR).2.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (Finset.mem_filter.mp hvN).2)
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext v; simp only [N, R, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv; by_cases hd : Disjoint u v
        · exact Or.inl ⟨hv, hd⟩
        · exact Or.inr ⟨hv, Finset.not_disjoint_iff_nonempty_inter.mp hd⟩
    have her : (T.erase u).card + 1 = T.card := Finset.card_erase_add_one huT
    have hRsub : R ⊆ T := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have hR6 : 6 ≤ R.card := by dsimp only [degH] at hu2; dsimp only [N] at hpart; omega
    have hRtf : TriFree R := fun x hx y hy z hz => htf x (hRsub hx) y (hRsub hy) z (hRsub hz)
    obtain ⟨I, hIR, hI3, hIint⟩ := ramsey_3_3_indep hR6 hRtf
    have huN : u ∉ I := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hIR h)).1).1 rfl
    refine ⟨insert u I, Finset.insert_subset huT (hIR.trans hRsub), by rw [Finset.card_insert_of_notMem huN, hI3], ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | haI <;> rcases Finset.mem_insert.mp hb with rfl | hbI
    · exact (hab rfl).elim
    · exact (Finset.mem_filter.mp (hIR hbI)).2
    · rw [Finset.inter_comm]; exact (Finset.mem_filter.mp (hIR haI)).2
    · exact hIint a haI b hbI hab

/-- **Lemma C (`colK_6_of_alpha_le_2`)**: Any 6-vertex `T` with `α(H[T]) ≤ 2` satisfies `ColK T 3`. -/
private lemma colK_6_of_alpha_le_2 {n : ℕ} {T : Finset (Finset (Fin n))}
    (hcard : T.card = 6) (hcap : CapK T 2) : ColK T 3 := by
  classical
  have hK3 : ¬ TriFree T := fun htf => by
    obtain ⟨I, hIT, hI3, hIint⟩ := ramsey_3_3_indep (by omega) htf
    have := hcap I hIT hIint; omega
  unfold TriFree at hK3; push Not at hK3
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hdxy, hdxz, hdyz⟩ := hK3
  let K : Finset (Finset (Fin n)) := {x, y, z}
  have hKsub : K ⊆ T := by
    intro a ha; simp only [K, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hKcard : K.card = 3 := by
    dsimp only [K]; rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  let R := T \ K
  have hRcard : R.card = 3 := by
    have := Finset.card_sdiff_add_card_eq_card hKsub; dsimp only [R]; omega
  have hRnot : ¬ (∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).Nonempty) := fun hint => by
    have := hcap R Finset.sdiff_subset hint; omega
  push Not at hRnot
  obtain ⟨u, huR, v, hvR, huv, hduv'⟩ := hRnot
  have hduv : Disjoint u v := Finset.disjoint_iff_inter_eq_empty.mpr hduv'
  have h1 : ColK K 1 := colK_of_triple hdxy hdxz hdyz
  have h2 : ColK ({u, v} : Finset (Finset (Fin n))) 1 := colK_of_pair hduv
  have h3 : ColK (R \ {u, v}) 1 := by
    have huvsub : ({u, v} : Finset (Finset (Fin n))) ⊆ R := fun a ha => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl <;> assumption
    have hrc : (R \ {u, v}).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card huvsub; rw [Finset.card_pair huv] at this; omega
    exact colK_of_le (colK_of_card (R \ {u, v})) (by omega)
  have hcov : T ⊆ K ∪ ({u, v} ∪ (R \ {u, v})) := by
    intro a ha
    by_cases haK : a ∈ K
    · exact Finset.mem_union_left _ haK
    · have haR : a ∈ R := Finset.mem_sdiff.mpr ⟨ha, haK⟩
      by_cases hauv : a ∈ ({u, v} : Finset (Finset (Fin n)))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hauv)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨haR, hauv⟩))
  exact colK_mono hcov (colK_union h1 (colK_union h2 h3))

/-- Helper: any 5-vertex `R` with `α(H[R]) ≤ 3` satisfies `ColK R 3`. -/
private lemma colK_5_of_alpha_le_3 {n : ℕ} {R : Finset (Finset (Fin n))}
    (hcard : R.card = 5) (hcap : CapK R 3) : ColK R 3 := by
  classical
  obtain ⟨M, hM, hmax⟩ := exists_max_matching R
  by_cases hM2 : 2 ≤ M.card
  · exact colK_of_le (colK_of_matching hM) (by omega)
  · let W := R \ VM M
    have hWcard : W.card + 2 * M.card = 5 := by
      rw [← VM_card hM, ← hcard]; exact Finset.card_sdiff_add_card_eq_card (VM_sub hM)
    have hWinter : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).Nonempty := fun u hu v hv => W_pairwise_inter hM hmax hu hv
    have hWle : W.card ≤ 3 := hcap W Finset.sdiff_subset hWinter
    have hM1 : M.card = 1 := by omega
    have hW3 : W.card = 3 := by omega
    obtain ⟨p, hMeq⟩ := Finset.card_eq_one.mp hM1
    have hp : p ∈ M := hMeq ▸ Finset.mem_singleton_self p
    have hex : ∀ x ∈ ({p.1, p.2} : Finset (Finset (Fin n))), ∃ w ∈ W, Disjoint x w := by
      intro x hx
      have hxVM : x ∈ VM M := mem_VM_iff.mpr ⟨p, hp, by simpa using hx⟩
      have hxN : x ∉ W := fun h => (Finset.mem_sdiff.mp h).2 hxVM
      by_contra hno; push Not at hno
      have hle := hcap (insert x W) (Finset.insert_subset (VM_sub hM hxVM) Finset.sdiff_subset) (fun a ha b hb hab => by
        rcases Finset.mem_insert.mp ha with rfl | haW <;> rcases Finset.mem_insert.mp hb with rfl | hbW
        · exact (hab rfl).elim
        · exact Finset.not_disjoint_iff_nonempty_inter.mp (hno b hbW)
        · rw [Finset.inter_comm]; exact Finset.not_disjoint_iff_nonempty_inter.mp (hno a haW)
        · exact hWinter a haW b hbW hab)
      rw [Finset.card_insert_of_notMem hxN] at hle; omega
    obtain ⟨w1, hw1, hd1⟩ := hex p.1 (by simp)
    obtain ⟨w2, hw2, hd2⟩ := hex p.2 (by simp)
    have hw12 : w1 = w2 := match_edge_unique_W_disj hM hmax hp hw1 hw2 hd1 hd2
    subst hw12
    have h1 : ColK ({w1, p.1, p.2} : Finset (Finset (Fin n))) 1 := colK_of_triple hd1.symm hd2.symm (hM.2.1 p hp).2
    have h2 : ColK (W.erase w1) 2 := colK_of_le (colK_of_card (W.erase w1)) (by have := Finset.card_erase_add_one hw1; omega)
    have hcov : R ⊆ {w1, p.1, p.2} ∪ W.erase w1 := by
      intro a ha
      by_cases haVM : a ∈ VM M
      · obtain ⟨q, hq, haq⟩ := mem_VM_iff.mp haVM
        have hqp : q = p := by rw [hMeq, Finset.mem_singleton] at hq; exact hq
        subst hqp; exact Finset.mem_union_left _ (by simp [haq])
      · have haW : a ∈ W := Finset.mem_sdiff.mpr ⟨ha, haVM⟩
        by_cases haw : a = w1
        · subst haw; exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨haw, haW⟩)
    exact colK_mono hcov (colK_union h1 h2)

/-- **Lemma D (`colK_8_of_alpha_le_3`)**: Any 8-vertex `T` with `α(H[T]) ≤ 3` satisfies `ColK T 4`. -/
private lemma colK_8_of_alpha_le_3 {n : ℕ} {T : Finset (Finset (Fin n))}
    (hcard : T.card = 8) (hcap : CapK T 3) : ColK T 4 := by
  classical
  by_cases htf : TriFree T
  · obtain ⟨M, hM, hmax⟩ := exists_max_matching T
    by_cases hM4 : 4 ≤ M.card
    · exact colK_of_le (colK_of_matching hM) (by omega)
    · exfalso
      let W := T \ VM M
      have hWcard : W.card + 2 * M.card = 8 := by
        rw [← VM_card hM, ← hcard]; exact Finset.card_sdiff_add_card_eq_card (VM_sub hM)
      have hWinter : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).Nonempty := fun u hu v hv => W_pairwise_inter hM hmax hu hv
      have hWle : W.card ≤ 3 := hcap W Finset.sdiff_subset hWinter
      have hM3 : M.card = 3 := by omega
      have hW2 : W.card = 2 := by omega
      obtain ⟨p1, p2, p3, h12, h13, h23, hMeq⟩ := Finset.card_eq_three.mp hM3
      have horient : ∀ p ∈ M, ∃ b ∈ VM M, (b = p.1 ∨ b = p.2) ∧ ∀ w ∈ W, (b ∩ w).Nonempty := by
        intro p hp
        by_cases h1 : ∀ w ∈ W, (p.1 ∩ w).Nonempty
        · exact ⟨p.1, mem_VM_iff.mpr ⟨p, hp, Or.inl rfl⟩, Or.inl rfl, h1⟩
        · by_cases h2 : ∀ w ∈ W, (p.2 ∩ w).Nonempty
          · exact ⟨p.2, mem_VM_iff.mpr ⟨p, hp, Or.inr rfl⟩, Or.inr rfl, h2⟩
          · push Not at h1 h2
            obtain ⟨w1, hw1, hd1'⟩ := h1; obtain ⟨w2, hw2, hd2'⟩ := h2
            have hd1 : Disjoint p.1 w1 := Finset.disjoint_iff_inter_eq_empty.mpr hd1'
            have hd2 : Disjoint p.2 w2 := Finset.disjoint_iff_inter_eq_empty.mpr hd2'
            have hw12 : w1 = w2 := match_edge_unique_W_disj hM hmax hp hw1 hw2 hd1 hd2
            subst hw12
            have hw1N : w1 ∉ VM M := (Finset.mem_sdiff.mp hw1).2
            exact (htf w1 (Finset.mem_sdiff.mp hw1).1 p.1 (Finset.mem_product.mp (hM.1 hp)).1
              p.2 (Finset.mem_product.mp (hM.1 hp)).2
              (fun h => hw1N (mem_VM_iff.mpr ⟨p, hp, Or.inl h⟩))
              (fun h => hw1N (mem_VM_iff.mpr ⟨p, hp, Or.inr h⟩))
              (hM.2.1 p hp).1 hd1.symm hd2.symm (hM.2.1 p hp).2).elim
      have hp1 : p1 ∈ M := hMeq ▸ Finset.mem_insert_self p1 _
      have hp2 : p2 ∈ M := hMeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p2 _)
      have hp3 : p3 ∈ M := hMeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p3))
      obtain ⟨b1, hb1VM, hb1p, hb1W⟩ := horient p1 hp1
      obtain ⟨b2, hb2VM, hb2p, hb2W⟩ := horient p2 hp2
      obtain ⟨b3, hb3VM, hb3p, hb3W⟩ := horient p3 hp3
      have hb12 : b1 ≠ b2 := fun h => h12 (unique_match_edge hM hp1 hp2 hb1p (h ▸ hb2p))
      have hb13 : b1 ≠ b3 := fun h => h13 (unique_match_edge hM hp1 hp3 hb1p (h ▸ hb3p))
      have hb23 : b2 ≠ b3 := fun h => h23 (unique_match_edge hM hp2 hp3 hb2p (h ▸ hb3p))
      have hdisj_b : ∀ x y, x ∈ VM M → y ∈ VM M → x ≠ y → (∀ w ∈ W, (x ∩ w).Nonempty) → (∀ w ∈ W, (y ∩ w).Nonempty) → Disjoint x y := by
        intro x y hx hy hxy hxW hyW
        by_contra hnot
        have hxN : x ∉ W := fun h => (Finset.mem_sdiff.mp h).2 hx
        have hyN : y ∉ W := fun h => (Finset.mem_sdiff.mp h).2 hy
        have hle := hcap (insert x (insert y W))
          (Finset.insert_subset (VM_sub hM hx) (Finset.insert_subset (VM_sub hM hy) Finset.sdiff_subset))
          (fun a ha b hb hab => by
            rcases Finset.mem_insert.mp ha with rfl | ha1 <;> rcases Finset.mem_insert.mp hb with rfl | hb1
            · exact (hab rfl).elim
            · rcases Finset.mem_insert.mp hb1 with rfl | hbW
              · exact Finset.not_disjoint_iff_nonempty_inter.mp hnot
              · exact hxW b hbW
            · rcases Finset.mem_insert.mp ha1 with rfl | haW
              · rw [Finset.inter_comm]; exact Finset.not_disjoint_iff_nonempty_inter.mp hnot
              · rw [Finset.inter_comm]; exact hxW a haW
            · rcases Finset.mem_insert.mp ha1 with rfl | haW <;> rcases Finset.mem_insert.mp hb1 with rfl | hbW
              · exact (hab rfl).elim
              · exact hyW b hbW
              · rw [Finset.inter_comm]; exact hyW a haW
              · exact hWinter a haW b hbW hab)
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxN]), Finset.card_insert_of_notMem hyN] at hle
        omega
      exact htf b1 (VM_sub hM hb1VM) b2 (VM_sub hM hb2VM) b3 (VM_sub hM hb3VM) hb12 hb13 hb23
        (hdisj_b b1 b2 hb1VM hb2VM hb12 hb1W hb2W)
        (hdisj_b b1 b3 hb1VM hb3VM hb13 hb1W hb3W)
        (hdisj_b b2 b3 hb2VM hb3VM hb23 hb2W hb3W)
  · unfold TriFree at htf; push Not at htf
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hdxy, hdxz, hdyz⟩ := htf
    let K : Finset (Finset (Fin n)) := {x, y, z}
    have hKsub : K ⊆ T := by
      intro a ha; simp only [K, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    have hKcard : K.card = 3 := by
      dsimp only [K]; rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
    let R := T \ K
    have hRcard : R.card = 5 := by have := Finset.card_sdiff_add_card_eq_card hKsub; dsimp only [R]; omega
    have hRcol : ColK R 3 := colK_5_of_alpha_le_3 hRcard (fun I hI => hcap I (hI.trans Finset.sdiff_subset))
    have h1 := colK_union (colK_of_triple hdxy hdxz hdyz) hRcol
    have hEq : K ∪ R = T := Finset.union_sdiff_of_subset hKsub
    rw [show ({x, y, z} : Finset (Finset (Fin n))) = K from rfl, hEq] at h1
    exact h1

/-- Helper for Lemma E: structure of a 7-vertex `R` with `α(H[R]) ≤ 4` and `¬ ColK R 4`:
`R` MUST be `C_5 + 2 K_1`! -/
private lemma struct_7_of_not_col4 {n : ℕ} {R : Finset (Finset (Fin n))}
    (hcard : R.card = 7) (hcap : CapK R 4) (hno4 : ¬ ColK R 4) :
    ∃ (c0 c1 c2 c3 c4 u1 u2 : Finset (Fin n)),
      ({c0, c1, c2, c3, c4, u1, u2} : Finset (Finset (Fin n))) = R ∧
      c0 ≠ c1 ∧ c0 ≠ c2 ∧ c0 ≠ c3 ∧ c0 ≠ c4 ∧ c0 ≠ u1 ∧ c0 ≠ u2 ∧
      c1 ≠ c2 ∧ c1 ≠ c3 ∧ c1 ≠ c4 ∧ c1 ≠ u1 ∧ c1 ≠ u2 ∧
      c2 ≠ c3 ∧ c2 ≠ c4 ∧ c2 ≠ u1 ∧ c2 ≠ u2 ∧
      c3 ≠ c4 ∧ c3 ≠ u1 ∧ c3 ≠ u2 ∧ c4 ≠ u1 ∧ c4 ≠ u2 ∧ u1 ≠ u2 ∧
      Disjoint c0 c1 ∧ Disjoint c1 c2 ∧ Disjoint c2 c3 ∧ Disjoint c3 c4 ∧ Disjoint c4 c0 ∧
      (c0 ∩ c2).Nonempty ∧ (c1 ∩ c3).Nonempty ∧ (c2 ∩ c4).Nonempty ∧ (c3 ∩ c0).Nonempty ∧ (c4 ∩ c1).Nonempty ∧
      (∀ t ∈ ({c0, c1, c2, c3, c4} : Finset (Finset (Fin n))), (u1 ∩ t).Nonempty ∧ (u2 ∩ t).Nonempty) ∧
      (u1 ∩ u2).Nonempty := by
  classical
  obtain ⟨M, hM, hmax⟩ := exists_max_matching R
  have hMlt3 : M.card ≤ 2 := by
    by_contra hge; exact hno4 (colK_of_le (colK_of_matching hM) (by omega))
  let W := R \ VM M
  have hWcard : W.card + 2 * M.card = 7 := by
    rw [← VM_card hM, ← hcard]; exact Finset.card_sdiff_add_card_eq_card (VM_sub hM)
  have hWinter : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).Nonempty := fun u hu v hv => W_pairwise_inter hM hmax hu hv
  have hWle : W.card ≤ 4 := hcap W Finset.sdiff_subset hWinter
  have hM2 : M.card = 2 := by omega
  have hW3 : W.card = 3 := by omega
  obtain ⟨p1, p2, hp12, hMeq⟩ := Finset.card_eq_two.mp hM2
  have hp1 : p1 ∈ M := hMeq ▸ Finset.mem_insert_self p1 _
  have hp2 : p2 ∈ M := hMeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p2)
  have horient : ∀ p q : Finset (Fin n) × Finset (Fin n), p ∈ M → q ∈ M → p ≠ q →
      ∃ a b : Finset (Fin n), ((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) ∧ ∀ w ∈ W, (b ∩ w).Nonempty := by
    intro p q hp hq hpq
    by_cases h1 : ∀ w ∈ W, (p.1 ∩ w).Nonempty
    · exact ⟨p.2, p.1, Or.inr ⟨rfl, rfl⟩, h1⟩
    · by_cases h2 : ∀ w ∈ W, (p.2 ∩ w).Nonempty
      · exact ⟨p.1, p.2, Or.inl ⟨rfl, rfl⟩, h2⟩
      · push Not at h1 h2
        obtain ⟨w1, hw1, hd1'⟩ := h1; obtain ⟨w2, hw2, hd2'⟩ := h2
        have hd1 : Disjoint p.1 w1 := Finset.disjoint_iff_inter_eq_empty.mpr hd1'
        have hd2 : Disjoint p.2 w2 := Finset.disjoint_iff_inter_eq_empty.mpr hd2'
        have hw12 : w1 = w2 := match_edge_unique_W_disj hM hmax hp hw1 hw2 hd1 hd2
        subst hw12
        -- {w1, p.1, p.2} (1) + {q.1, q.2} (1) + W.erase w1 (2) = ColK R 4!
        have hcol : ColK R 4 := by
          have h1' := colK_of_triple hd1.symm hd2.symm (hM.2.1 p hp).2
          have h2' := colK_of_pair (hM.2.1 q hq).2
          have h3' := colK_of_le (colK_of_card (W.erase w1)) (by have := Finset.card_erase_add_one hw1; omega : (W.erase w1).card ≤ 2)
          have hcov : R ⊆ {w1, p.1, p.2} ∪ ({q.1, q.2} ∪ W.erase w1) := by
            intro x hx
            by_cases hxVM : x ∈ VM M
            · obtain ⟨r, hr, hxr⟩ := mem_VM_iff.mp hxVM
              have hrpq : r = p ∨ r = q := by
                have h12' : M = {p, q} := by
                  have hsub : ({p, q} : Finset _) ⊆ M := fun t ht => by simp at ht; rcases ht with rfl | rfl <;> assumption
                  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpq]; omega)).symm
                rw [h12', Finset.mem_insert, Finset.mem_singleton] at hr; exact hr
              rcases hrpq with rfl | rfl
              · exact Finset.mem_union_left _ (by simp [hxr])
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [hxr]))
            · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨hx, hxVM⟩
              by_cases hxw : x = w1
              · subst hxw; exact Finset.mem_union_left _ (by simp)
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxw, hxW⟩))
          exact colK_mono hcov (colK_union h1' (colK_union h2' h3'))
        exact (hno4 hcol).elim
  obtain ⟨a1, b1, hab1, hb1W⟩ := horient p1 p2 hp1 hp2 hp12
  obtain ⟨a2, b2, hab2, hb2W⟩ := horient p2 p1 hp2 hp1 hp12.symm
  have ha1p : a1 = p1.1 ∨ a1 = p1.2 := hab1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hb1p : b1 = p1.1 ∨ b1 = p1.2 := hab1.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have ha2p : a2 = p2.1 ∨ a2 = p2.2 := hab2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hb2p : b2 = p2.1 ∨ b2 = p2.2 := hab2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have ha1VM : a1 ∈ VM M := mem_VM_iff.mpr ⟨p1, hp1, ha1p⟩
  have hb1VM : b1 ∈ VM M := mem_VM_iff.mpr ⟨p1, hp1, hb1p⟩
  have ha2VM : a2 ∈ VM M := mem_VM_iff.mpr ⟨p2, hp2, ha2p⟩
  have hb2VM : b2 ∈ VM M := mem_VM_iff.mpr ⟨p2, hp2, hb2p⟩
  have ha1b1 : a1 ≠ b1 := by rcases hab1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (hM.2.1 p1 hp1).1; exact (hM.2.1 p1 hp1).1.symm
  have ha2b2 : a2 ≠ b2 := by rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (hM.2.1 p2 hp2).1; exact (hM.2.1 p2 hp2).1.symm
  have hda1b1 : Disjoint a1 b1 := by rcases hab1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (hM.2.1 p1 hp1).2; exact (hM.2.1 p1 hp1).2.symm
  have hda2b2 : Disjoint a2 b2 := by rcases hab2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact (hM.2.1 p2 hp2).2; exact (hM.2.1 p2 hp2).2.symm
  have ha1a2 : a1 ≠ a2 := fun h => hp12 (unique_match_edge hM hp1 hp2 ha1p (h ▸ ha2p))
  have hb1b2 : b1 ≠ b2 := fun h => hp12 (unique_match_edge hM hp1 hp2 hb1p (h ▸ hb2p))
  have ha1b2 : a1 ≠ b2 := fun h => hp12 (unique_match_edge hM hp1 hp2 ha1p (h ▸ hb2p))
  have ha2b1 : a2 ≠ b1 := fun h => hp12.symm (unique_match_edge hM hp2 hp1 ha2p (h ▸ hb1p))
  have hVMeq : VM M = {a1, b1, a2, b2} := by
    ext x; simp only [mem_VM_iff, hMeq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨q, rfl | rfl, hx⟩
      · rcases hab1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx with rfl | rfl <;> simp [h1, h2]
      · rcases hab2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx with rfl | rfl <;> simp [h1, h2]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨p1, Or.inl rfl, ha1p⟩
      · exact ⟨p1, Or.inl rfl, hb1p⟩
      · exact ⟨p2, Or.inr rfl, ha2p⟩
      · exact ⟨p2, Or.inr rfl, hb2p⟩
  have hdisj_W : ∀ x y, x ∈ VM M → y ∈ VM M → x ≠ y → (∀ w ∈ W, (x ∩ w).Nonempty) → (∀ w ∈ W, (y ∩ w).Nonempty) → Disjoint x y := by
    intro x y hx hy hxy hxW hyW
    by_contra hnot
    have hxN : x ∉ W := fun h => (Finset.mem_sdiff.mp h).2 hx
    have hyN : y ∉ W := fun h => (Finset.mem_sdiff.mp h).2 hy
    have hle := hcap (insert x (insert y W))
      (Finset.insert_subset (VM_sub hM hx) (Finset.insert_subset (VM_sub hM hy) Finset.sdiff_subset))
      (fun u hu v hv huv => by
        rcases Finset.mem_insert.mp hu with rfl | hu1 <;> rcases Finset.mem_insert.mp hv with rfl | hv1
        · exact (huv rfl).elim
        · rcases Finset.mem_insert.mp hv1 with rfl | hvW; exact Finset.not_disjoint_iff_nonempty_inter.mp hnot; exact hxW v hvW
        · rcases Finset.mem_insert.mp hu1 with rfl | huW
          · rw [Finset.inter_comm]; exact Finset.not_disjoint_iff_nonempty_inter.mp hnot
          · rw [Finset.inter_comm]; exact hxW u huW
        · rcases Finset.mem_insert.mp hu1 with rfl | huW <;> rcases Finset.mem_insert.mp hv1 with rfl | hvW
          · exact (huv rfl).elim
          · exact hyW v hvW
          · rw [Finset.inter_comm]; exact hyW u huW
          · exact hWinter u huW v hvW huv)
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxN]), Finset.card_insert_of_notMem hyN] at hle; omega
  have hdb1b2 : Disjoint b1 b2 := hdisj_W b1 b2 hb1VM hb2VM hb1b2 hb1W hb2W
  -- Both a1 and a2 MUST have disjoint vertices in W!
  have ha1_hit : ∃ w ∈ W, Disjoint a1 w := by
    by_contra hno; push Not at hno
    have ha1W : ∀ w ∈ W, (a1 ∩ w).Nonempty := fun w hw => Finset.not_disjoint_iff_nonempty_inter.mp (hno w hw)
    have hda1b2 : Disjoint a1 b2 := hdisj_W a1 b2 ha1VM hb2VM ha1b2 ha1W hb2W
    by_cases ha2_hit : ∃ w ∈ W, Disjoint a2 w
    · obtain ⟨w, hw, hda2w⟩ := ha2_hit
      -- {a1, b1, b2} (1) + {a2, w} (1) + W.erase w (2) = ColK R 4!
      have h1 := colK_of_triple hda1b1 hda1b2 hdb1b2
      have h2 := colK_of_pair hda2w
      have h3 := colK_of_le (colK_of_card (W.erase w)) (by have := Finset.card_erase_add_one hw; omega : (W.erase w).card ≤ 2)
      have hcov : R ⊆ {a1, b1, b2} ∪ ({a2, w} ∪ W.erase w) := by
        intro x hx; by_cases hxVM : x ∈ VM M
        · rw [hVMeq] at hxVM; simp only [Finset.mem_insert, Finset.mem_singleton] at hxVM
          rcases hxVM with rfl | rfl | rfl | rfl
          · exact Finset.mem_union_left _ (by simp)
          · exact Finset.mem_union_left _ (by simp)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
          · exact Finset.mem_union_left _ (by simp)
        · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨hx, hxVM⟩
          by_cases hxw : x = w
          · subst hxw; exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxw, hxW⟩))
      exact hno4 (colK_mono hcov (colK_union h1 (colK_union h2 h3)))
    · push Not at ha2_hit
      have ha2W : ∀ w ∈ W, (a2 ∩ w).Nonempty := fun w hw => Finset.not_disjoint_iff_nonempty_inter.mp (ha2_hit w hw)
      -- {a1, b1, a2, b2} is K_4 (1) + W (3) = ColK R 4!
      have h1 := colK_of_quad hda1b1 (hdisj_W a1 a2 ha1VM ha2VM ha1a2 ha1W ha2W) hda1b2
        (hdisj_W b1 a2 hb1VM ha2VM ha2b1.symm hb1W ha2W) hdb1b2 hda2b2
      have h2 := colK_of_le (colK_of_card W) (by omega : W.card ≤ 3)
      have hcov : R ⊆ {a1, b1, a2, b2} ∪ W := by
        rw [← hVMeq, Finset.union_sdiff_of_subset (VM_sub hM)]
      exact hno4 (colK_mono hcov (colK_union h1 h2))
  have ha2_hit : ∃ w ∈ W, Disjoint a2 w := by
    by_contra hno; push Not at hno
    have ha2W : ∀ w ∈ W, (a2 ∩ w).Nonempty := fun w hw => Finset.not_disjoint_iff_nonempty_inter.mp (hno w hw)
    have hda2b1 : Disjoint a2 b1 := hdisj_W a2 b1 ha2VM hb1VM ha2b1 ha2W hb1W
    obtain ⟨w, hw, hda1w⟩ := ha1_hit
    have h1 := colK_of_triple hda2b1 hda2b2 hdb1b2
    have h2 := colK_of_pair hda1w
    have h3 := colK_of_le (colK_of_card (W.erase w)) (by have := Finset.card_erase_add_one hw; omega : (W.erase w).card ≤ 2)
    have hcov : R ⊆ {a2, b1, b2} ∪ ({a1, w} ∪ W.erase w) := by
      intro x hx; by_cases hxVM : x ∈ VM M
      · rw [hVMeq] at hxVM; simp only [Finset.mem_insert, Finset.mem_singleton] at hxVM
        rcases hxVM with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_left _ (by simp)
      · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨hx, hxVM⟩
        by_cases hxw : x = w
        · subst hxw; exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxw, hxW⟩))
    exact hno4 (colK_mono hcov (colK_union h1 (colK_union h2 h3)))
  obtain ⟨w1, hw1, hda1w1⟩ := ha1_hit
  obtain ⟨w2, hw2, hda2w2⟩ := ha2_hit
  -- Distinct w1 != w2 gives 3-matching {b1, b2}, {a1, w1}, {a2, w2} -> ColK R 4!
  have huniq : ∀ x1 x2 : Finset (Fin n), x1 ∈ W → x2 ∈ W → Disjoint a1 x1 → Disjoint a2 x2 → x1 = x2 := by
    intro x1 x2 hx1 hx2 hd1 hd2
    by_contra hne
    have h1 := colK_of_pair hdb1b2
    have h2 := colK_of_pair hd1
    have h3 := colK_of_pair hd2
    have h4 := colK_of_le (colK_of_card ((W.erase x1).erase x2)) (by
      have h_in : x2 ∈ W.erase x1 := Finset.mem_erase.mpr ⟨Ne.symm hne, hx2⟩
      have c1 := Finset.card_erase_add_one hx1
      have c2 := Finset.card_erase_add_one h_in
      omega : ((W.erase x1).erase x2).card ≤ 1)
    have hcov : R ⊆ {b1, b2} ∪ ({a1, x1} ∪ ({a2, x2} ∪ (W.erase x1).erase x2)) := by
      intro t ht; by_cases htVM : t ∈ VM M
      · rw [hVMeq] at htVM; simp only [Finset.mem_insert, Finset.mem_singleton] at htVM
        rcases htVM with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp)))
        · exact Finset.mem_union_left _ (by simp)
      · have htW : t ∈ W := Finset.mem_sdiff.mpr ⟨ht, htVM⟩
        by_cases htx1 : t = x1
        · subst htx1; exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
        · by_cases htx2 : t = x2
          · subst htx2; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp)))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_erase.mpr ⟨htx2, Finset.mem_erase.mpr ⟨htx1, htW⟩⟩)))
    exact hno4 (colK_mono hcov (colK_union h1 (colK_union h2 (colK_union h3 h4))))
  have hw12 : w1 = w2 := huniq w1 w2 hw1 hw2 hda1w1 hda2w2
  subst hw12
  have hWer : (W.erase w1).card = 2 := by have := Finset.card_erase_add_one hw1; omega
  obtain ⟨u1, u2, hu12, hWeq⟩ := Finset.card_eq_two.mp hWer
  have hu1W : u1 ∈ W := (Finset.mem_erase.mp (hWeq ▸ Finset.mem_insert_self u1 _)).2
  have hu2W : u2 ∈ W := (Finset.mem_erase.mp (hWeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u2))).2
  have hu1w1 : u1 ≠ w1 := (Finset.mem_erase.mp (hWeq ▸ Finset.mem_insert_self u1 _)).1
  have hu2w1 : u2 ≠ w1 := (Finset.mem_erase.mp (hWeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u2))).1
  have hWeq3 : W = {w1, u1, u2} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hxw : x = w1
    · subst hxw; simp [hw1]
    · have : x ∈ W.erase w1 ↔ x ∈ W := by simp [Finset.mem_erase, hxw]
      rw [← this, hWeq]; simp [hxw]
  -- Non-chords of C_5 = (w1, a1, b1, b2, a2): any chord gives K_3 + K_2 -> ColK R 4!
  have hno_chord : ∀ (x y z p q : Finset (Fin n)),
      ({x, y, z, p, q} : Finset (Finset (Fin n))) = {w1, a1, b1, b2, a2} →
      Disjoint x y → Disjoint x z → Disjoint y z → Disjoint p q → False := by
    intro x y z p q heq5 d1 d2 d3 d4
    have h1 := colK_of_triple d1 d2 d3
    have h2 := colK_of_pair d4
    have h3 := colK_of_le (colK_of_card (W.erase w1)) (by omega : (W.erase w1).card ≤ 2)
    have hcov : R ⊆ {x, y, z} ∪ ({p, q} ∪ W.erase w1) := by
      intro t ht
      have hU : R = VM M ∪ W := (Finset.union_sdiff_of_subset (VM_sub hM)).symm
      rw [hU, hVMeq, hWeq3] at ht
      by_cases htu : t = u1 ∨ t = u2
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by rw [hWeq]; rcases htu with rfl | rfl <;> simp))
      · have ht5 : t ∈ ({w1, a1, b1, b2, a2} : Finset (Finset (Fin n))) := by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
          grind
        rw [← heq5] at ht5
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht5
        rcases ht5 with rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
    exact hno4 (colK_mono hcov (colK_union h1 (colK_union h2 h3)))
  have hc02 : (w1 ∩ b1).Nonempty := by rw [Finset.inter_comm]; exact hb1W w1 hw1
  have hc30 : (b2 ∩ w1).Nonempty := hb2W w1 hw1
  have hc41 : (a2 ∩ a1).Nonempty := by
    by_contra hnot
    exact hno_chord w1 a1 a2 b1 b2 (by ext t; simp; grind) hda1w1.symm hda2w2.symm
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)).symm hdb1b2
  have hc13 : (a1 ∩ b2).Nonempty := by
    by_contra hnot
    exact hno_chord a1 b1 b2 w1 a2 (by ext t; simp; grind) hda1b1
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)) hdb1b2 hda2w2.symm
  have hc24 : (b1 ∩ a2).Nonempty := by
    by_contra hnot
    exact hno_chord b1 b2 a2 w1 a1 (by ext t; simp; grind) hdb1b2
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)) hda2b2.symm hda1w1.symm
  have hw1N : w1 ∉ VM M := (Finset.mem_sdiff.mp hw1).2
  have hu1N : u1 ∉ VM M := (Finset.mem_sdiff.mp hu1W).2
  have hu2N : u2 ∉ VM M := (Finset.mem_sdiff.mp hu2W).2
  refine ⟨w1, a1, b1, b2, a2, u1, u2, ?_,
    fun h => hw1N (h ▸ ha1VM), fun h => hw1N (h ▸ hb1VM), fun h => hw1N (h ▸ hb2VM), fun h => hw1N (h ▸ ha2VM), hu1w1.symm, hu2w1.symm,
    ha1b1, ha1b2, ha1a2, fun h => hu1N (h.symm ▸ ha1VM), fun h => hu2N (h.symm ▸ ha1VM),
    hb1b2, ha2b1.symm, fun h => hu1N (h.symm ▸ hb1VM), fun h => hu2N (h.symm ▸ hb1VM),
    ha2b2.symm, fun h => hu1N (h.symm ▸ hb2VM), fun h => hu2N (h.symm ▸ hb2VM),
    fun h => hu1N (h.symm ▸ ha2VM), fun h => hu2N (h.symm ▸ ha2VM), hu12,
    hda1w1.symm, hda1b1, hdb1b2, hda2b2.symm, hda2w2,
    hc02, hc13, hc24, hc30, hc41, ?_, hWinter u1 hu1W u2 hu2W hu12⟩
  · have hU : R = VM M ∪ W := (Finset.union_sdiff_of_subset (VM_sub hM)).symm
    rw [hU, hVMeq, hWeq3]; ext t; simp; grind
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hWinter u1 hu1W t hw1 hu1w1, hWinter u2 hu2W t hw1 hu2w1⟩
    · refine ⟨?_, ?_⟩
      · by_contra h; exact hu1w1 (huniq u1 w1 hu1W hw1 (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h)).symm hda2w2)
      · by_contra h; exact hu2w1 (huniq u2 w1 hu2W hw1 (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h)).symm hda2w2)
    · exact ⟨by rw [Finset.inter_comm]; exact hb1W u1 hu1W, by rw [Finset.inter_comm]; exact hb1W u2 hu2W⟩
    · exact ⟨by rw [Finset.inter_comm]; exact hb2W u1 hu1W, by rw [Finset.inter_comm]; exact hb2W u2 hu2W⟩
    · refine ⟨?_, ?_⟩
      · by_contra h; exact hu1w1 (huniq w1 u1 hw1 hu1W hda1w1 (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h)).symm).symm
      · by_contra h; exact hu2w1 (huniq w1 u2 hw1 hu2W hda1w1 (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h)).symm).symm

/-- **Lemma E (`colK_10_of_K3_and_alpha_le_4`)**: Any 10-vertex `T` with `α(H[T]) ≤ 4` containing a `K_3` satisfies `ColK T 5`. -/
private lemma colK_10_of_K3_and_alpha_le_4 {n : ℕ} {T : Finset (Finset (Fin n))}
    (hcard : T.card = 10) (hcap : CapK T 4) (hnot_tf : ¬ TriFree T) : ColK T 5 := by
  classical
  by_contra hno5
  unfold TriFree at hnot_tf; push Not at hnot_tf
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hdxy, hdxz, hdyz⟩ := hnot_tf
  let K : Finset (Finset (Fin n)) := {x, y, z}
  have hKsub : K ⊆ T := by
    intro a ha; simp only [K, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hKcard : K.card = 3 := by
    dsimp only [K]; rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  let R := T \ K
  have hRcard : R.card = 7 := by have := Finset.card_sdiff_add_card_eq_card hKsub; dsimp only [R]; omega
  have hRno4 : ¬ ColK R 4 := fun h4 => by
    have h5 := colK_union (colK_of_triple hdxy hdxz hdyz) h4
    rw [show ({x, y, z} : Finset (Finset (Fin n))) = K from rfl, Finset.union_sdiff_of_subset hKsub] at h5
    exact hno5 h5
  obtain ⟨c0, c1, c2, c3, c4, u1, u2, hReq,
    hc01, hc02, hc03, hc04, hc0u1, hc0u2, hc12, hc13, hc14, hc1u1, hc1u2,
    hc23, hc24, hc2u1, hc2u2, hc34, hc3u1, hc3u2, hc4u1, hc4u2, hu12,
    hd01, hd12, hd23, hd34, hd40,
    hi02, hi13, hi24, hi30, hi41, hu_all, hiu12⟩ :=
    struct_7_of_not_col4 hRcard (fun I hI => hcap I (hI.trans Finset.sdiff_subset)) hRno4
  let C5 : Finset (Finset (Fin n)) := {c0, c1, c2, c3, c4}
  -- Helper: deleting any vertex v ∈ C5 leaves a 2-colorable subset of C5!
  have hC5_del : ∀ v ∈ C5, ColK (C5.erase v) 2 := by
    intro v hv; simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact colK_mono (fun t ht => by
        simp only [C5, Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩ <;> simp_all)
        (colK_union (colK_of_pair hd12) (colK_of_pair hd34))
    · exact colK_mono (fun t ht => by
        simp only [C5, Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩ <;> simp_all)
        (colK_union (colK_of_pair hd23) (colK_of_pair hd40))
    · exact colK_mono (fun t ht => by
        simp only [C5, Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩ <;> simp_all)
        (colK_union (colK_of_pair hd34) (colK_of_pair hd01))
    · exact colK_mono (fun t ht => by
        simp only [C5, Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩ <;> simp_all)
        (colK_union (colK_of_pair hd40) (colK_of_pair hd12))
    · exact colK_mono (fun t ht => by
        simp only [C5, Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩ <;> simp_all)
        (colK_union (colK_of_pair hd01) (colK_of_pair hd23))
  have hC5_col3 : ColK C5 3 :=
    colK_mono (fun t ht => by simp only [C5, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at ht ⊢; grind)
      (colK_union (colK_of_pair hd01) (colK_union (colK_of_pair hd23) (colK_singleton c4)))
  have hTeq : T = K ∪ (C5 ∪ {u1, u2}) := by
    have h1 : T = K ∪ R := (Finset.union_sdiff_of_subset hKsub).symm
    rw [h1, ← hReq]; ext t; simp [C5]; grind
  have hC5_sub_T : C5 ⊆ T := by intro t ht; rw [hTeq]; exact Finset.mem_union_right _ (Finset.mem_union_left _ ht)
  have hu1T : u1 ∈ T := by rw [hTeq]; simp
  have hu2T : u2 ∈ T := by rw [hTeq]; simp
  have hK_disj_R : ∀ a ∈ K, ∀ b ∈ R, a ≠ b := fun a ha b hb h => (Finset.mem_sdiff.mp hb).2 (h ▸ ha)
  -- Key lemma: if a ∈ K misses both u1 and u2, then a has ≥ 3 disjoint neighbors in C5!
  have hmiss_u_ge3 : ∀ a ∈ K, (a ∩ u1).Nonempty → (a ∩ u2).Nonempty →
      3 ≤ (C5.filter fun v => Disjoint a v).card := by
    intro a ha hau1 hau2
    by_contra hlt
    -- At most 2 of c0..c4 are disjoint from a -> among the 5 non-edges of C5, some non-edge {ci, cj} has BOTH endpoints intersecting a!
    have hpair_int : ∃ p ∈ C5, ∃ q ∈ C5, p ≠ q ∧ (p ∩ q).Nonempty ∧ (a ∩ p).Nonempty ∧ (a ∩ q).Nonempty := by
      -- If every non-edge of C5 has an endpoint disjoint from a, the disjoint neighbors form a vertex cover of the 5-cycle of non-edges (c0-c2-c4-c1-c3-c0), which has size ≥ 3!
      by_contra hno; push Not at hno
      let D := C5.filter fun v => Disjoint a v
      have hne_cov : ∀ p q, p ∈ C5 → q ∈ C5 → p ≠ q → (p ∩ q).Nonempty → p ∈ D ∨ q ∈ D := fun p q hp hq hpq hint => by
        by_cases h1 : Disjoint a p
        · exact Or.inl (Finset.mem_filter.mpr ⟨hp, h1⟩)
        · by_cases h2 : Disjoint a q
          · exact Or.inr (Finset.mem_filter.mpr ⟨hq, h2⟩)
          · exact ((Finset.not_disjoint_iff_nonempty_inter.mp h2).ne_empty (hno p hp q hq hpq hint (Finset.not_disjoint_iff_nonempty_inter.mp h1))).elim
      have h02 := hne_cov c0 c2 (by simp [C5]) (by simp [C5]) hc02 hi02
      have h24 := hne_cov c2 c4 (by simp [C5]) (by simp [C5]) hc24 hi24
      have h41 := hne_cov c4 c1 (by simp [C5]) (by simp [C5]) hc14.symm hi41
      have h13 := hne_cov c1 c3 (by simp [C5]) (by simp [C5]) hc13 hi13
      have h30 := hne_cov c3 c0 (by simp [C5]) (by simp [C5]) hc03.symm hi30
      have hcard_ge3 : ∀ s1 s2 s3 : Finset (Fin n), s1 ∈ D → s2 ∈ D → s3 ∈ D → s1 ≠ s2 → s1 ≠ s3 → s2 ≠ s3 → 3 ≤ D.card := by
        intro s1 s2 s3 h1 h2 h3 n12 n13 n23
        have hsub : ({s1, s2, s3} : Finset _) ⊆ D := by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> assumption
        have hc : ({s1, s2, s3} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [n12, n13]), Finset.card_pair n23]
        exact hc ▸ Finset.card_le_card hsub
      rcases h02 with h0 | h2 <;> rcases h41 with h4 | h1
      · rcases h13 with h1' | h3
        · exact hlt (hcard_ge3 c0 c4 c1 h0 h4 h1' hc04 hc01 hc14.symm)
        · exact hlt (hcard_ge3 c0 c4 c3 h0 h4 h3 hc04 hc03 hc34.symm)
      · rcases h24 with h2' | h4'
        · exact hlt (hcard_ge3 c0 c1 c2 h0 h1 h2' hc01 hc02 hc12)
        · exact hlt (hcard_ge3 c0 c1 c4 h0 h1 h4' hc01 hc04 hc14)
      · rcases h13 with h1' | h3
        · exact hlt (hcard_ge3 c2 c4 c1 h2 h4 h1' hc24 hc12.symm hc14.symm)
        · exact hlt (hcard_ge3 c2 c4 c3 h2 h4 h3 hc24 hc23 hc34.symm)
      · rcases h30 with h3 | h0
        · exact hlt (hcard_ge3 c2 c1 c3 h2 h1 h3 hc12.symm hc23 hc13)
        · exact hlt (hcard_ge3 c2 c1 c0 h2 h1 h0 hc12.symm hc02.symm hc01.symm)
    obtain ⟨p, hpC, q, hqC, hpq, hipq, hiap, hiaq⟩ := hpair_int
    have ha_ne_R : ∀ b ∈ R, a ≠ b := hK_disj_R a ha
    have hpR : p ∈ R := by rw [← hReq]; simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hpC ⊢; grind
    have hqR : q ∈ R := by rw [← hReq]; simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hqC ⊢; grind
    have hu1R : u1 ∈ R := by rw [← hReq]; simp
    have hu2R : u2 ∈ R := by rw [← hReq]; simp
    have hpu1 : p ≠ u1 := by simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hpC; rcases hpC with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hpu2 : p ≠ u2 := by simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hpC; rcases hpC with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hqu1 : q ≠ u1 := by simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hqC; rcases hqC with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hqu2 : q ≠ u2 := by simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hqC; rcases hqC with rfl | rfl | rfl | rfl | rfl <;> assumption
    let I5 : Finset (Finset (Fin n)) := {a, u1, u2, p, q}
    have hI5card : I5.card = 5 := by
      dsimp only [I5]
      rw [Finset.card_insert_of_notMem (by simp [ha_ne_R u1 hu1R, ha_ne_R u2 hu2R, ha_ne_R p hpR, ha_ne_R q hqR]),
          Finset.card_insert_of_notMem (by simp [hu12, hpu1.symm, hqu1.symm]),
          Finset.card_insert_of_notMem (by simp [hpu2.symm, hqu2.symm]),
          Finset.card_pair hpq]
    have hI5sub : I5 ⊆ T := by
      intro t ht; simp only [I5, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact hKsub ha
      · exact hu1T
      · exact hu2T
      · exact hC5_sub_T hpC
      · exact hC5_sub_T hqC
    have hI5int : ∀ s ∈ I5, ∀ t ∈ I5, s ≠ t → (s ∩ t).Nonempty := by
      intro s hs t ht hst; simp only [I5, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact (hst rfl).elim
      · exact hau1
      · exact hau2
      · exact hiap
      · exact hiaq
      · rw [Finset.inter_comm]; exact hau1
      · exact (hst rfl).elim
      · exact hiu12
      · exact (hu_all t hpC).1
      · exact (hu_all t hqC).1
      · rw [Finset.inter_comm]; exact hau2
      · rw [Finset.inter_comm]; exact hiu12
      · exact (hst rfl).elim
      · exact (hu_all t hpC).2
      · exact (hu_all t hqC).2
      · rw [Finset.inter_comm]; exact hiap
      · rw [Finset.inter_comm]; exact (hu_all s hpC).1
      · rw [Finset.inter_comm]; exact (hu_all s hpC).2
      · exact (hst rfl).elim
      · exact hipq
      · rw [Finset.inter_comm]; exact hiaq
      · rw [Finset.inter_comm]; exact (hu_all s hqC).1
      · rw [Finset.inter_comm]; exact (hu_all s hqC).2
      · rw [Finset.inter_comm]; exact hipq
      · exact (hst rfl).elim
    have hle := hcap I5 hI5sub hI5int; omega
  -- Helper: given a partition of K into {a, b, c}, if a hits u1 and b hits u2 -> ColK T 5!
  have hno_match_u : ∀ a b c : Finset (Fin n), ({a, b, c} : Finset _) = K →
      Disjoint a b → Disjoint a c → Disjoint b c →
      Disjoint a u1 → Disjoint b u2 → False := by
    intro a b c hKeq' _ hdac hdbc hdau1 hdbu2
    have hcK : c ∈ K := hKeq' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    by_cases hcu1 : Disjoint c u1
    · -- {a, c, u1} (1) + {b, u2} (1) + C5 (3) = 5!
      have hcol := colK_union (colK_of_triple hdac hdau1 hcu1) (colK_union (colK_of_pair hdbu2) hC5_col3)
      exact hno5 (colK_mono (fun t ht => by
        rw [hTeq, ← hKeq'] at ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢; grind) hcol)
    · by_cases hcu2 : Disjoint c u2
      · have hcol := colK_union (colK_of_triple hdbc hdbu2 hcu2) (colK_union (colK_of_pair hdau1) hC5_col3)
        exact hno5 (colK_mono (fun t ht => by
          rw [hTeq, ← hKeq'] at ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢; grind) hcol)
      · have h3 := hmiss_u_ge3 c hcK (Finset.not_disjoint_iff_nonempty_inter.mp hcu1) (Finset.not_disjoint_iff_nonempty_inter.mp hcu2)
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (C5.filter fun v => Disjoint c v).card)
        obtain ⟨hvC, hdcv⟩ := Finset.mem_filter.mp hv
        -- {a, u1} (1) + {b, u2} (1) + {c, v} (1) + C5.erase v (2) = 5!
        have hcol := colK_union (colK_of_pair hdau1) (colK_union (colK_of_pair hdbu2) (colK_union (colK_of_pair hdcv) (hC5_del v hvC)))
        exact hno5 (colK_mono (fun t ht => by
          rw [hTeq, ← hKeq'] at ht
          by_cases htv : t = v
          · subst htv; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp)))
          · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase] at ht ⊢; grind) hcol)
  -- Helper: if TWO elements b, c ∈ K miss BOTH u1 and u2, and a ∈ K hits u ∈ {u1, u2} -> ColK T 5!
  have hno_1hit_2miss : ∀ (a b c u v : Finset (Fin n)), ({a, b, c} : Finset _) = K → ({u, v} : Finset _) = {u1, u2} →
      Disjoint b c → Disjoint a u →
      3 ≤ (C5.filter fun w => Disjoint b w).card → 3 ≤ (C5.filter fun w => Disjoint c w).card → False := by
    intro a b c u v hKeq' huveq hdbc hdau hb3 hc3
    -- Two subsets of C5 (size 5) of card ≥ 3 must intersect at some w ∈ C5!
    have hC5_card : C5.card = 5 := by
      dsimp only [C5]
      rw [Finset.card_insert_of_notMem (by simp [hc01, hc02, hc03, hc04]),
          Finset.card_insert_of_notMem (by simp [hc12, hc13, hc14]),
          Finset.card_insert_of_notMem (by simp [hc23, hc24]),
          Finset.card_pair hc34]
    have hsh : ((C5.filter fun w => Disjoint b w) ∩ (C5.filter fun w => Disjoint c w)).Nonempty := by
      have hu := Finset.card_union_add_card_inter (C5.filter fun w => Disjoint b w) (C5.filter fun w => Disjoint c w)
      have hle : ((C5.filter fun w => Disjoint b w) ∪ (C5.filter fun w => Disjoint c w)).card ≤ C5.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      exact Finset.card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := hsh
    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
    have hwC : w ∈ C5 := (Finset.mem_filter.mp hw1).1
    have hdbw : Disjoint b w := (Finset.mem_filter.mp hw1).2
    have hdcw : Disjoint c w := (Finset.mem_filter.mp hw2).2
    -- {b, c, w} (1) + C5.erase w (2) + {a, u} (1) + {v} (1) = 5!
    have hcol := colK_union (colK_of_triple hdbc hdbw hdcw)
      (colK_union (hC5_del w hwC) (colK_union (colK_of_pair hdau) (colK_singleton v)))
    exact hno5 (colK_mono (fun t ht => by
      rw [hTeq, ← hKeq', ← huveq] at ht
      by_cases htw : t = w
      · subst htw; exact Finset.mem_union_left _ (by simp)
      · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase] at ht ⊢; grind) hcol)
  -- Helper: if TWO elements a, b ∈ K hit the SAME u ∈ {u1, u2} and c misses both u1, u2 -> ColK T 5!
  have hno_2hit_1miss : ∀ (a b c u v : Finset (Fin n)), ({a, b, c} : Finset _) = K → ({u, v} : Finset _) = {u1, u2} →
      Disjoint a b → Disjoint a u → Disjoint b u → 3 ≤ (C5.filter fun w => Disjoint c w).card → False := by
    intro a b c u v hKeq' huveq hdab hdau hdbu hc3
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (C5.filter fun w => Disjoint c w).card)
    obtain ⟨hwC, hdcw⟩ := Finset.mem_filter.mp hw
    -- {a, b, u} (1) + {c, w} (1) + C5.erase w (2) + {v} (1) = 5!
    have hcol := colK_union (colK_of_triple hdab hdau hdbu)
      (colK_union (colK_of_pair hdcw) (colK_union (hC5_del w hwC) (colK_singleton v)))
    exact hno5 (colK_mono (fun t ht => by
      rw [hTeq, ← hKeq', ← huveq] at ht
      by_cases htw : t = w
      · subst htw; exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
      · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase] at ht ⊢; grind) hcol)
  -- Helper: if ALL THREE x, y, z hit the SAME u ∈ {u1, u2} -> {x, y, z, u} (1) + C5 (3) + {v} (1) = 5!
  have hno_3hit : ∀ (u v : Finset (Fin n)), ({u, v} : Finset _) = {u1, u2} →
      Disjoint x u → Disjoint y u → Disjoint z u → False := by
    intro u v huveq hdxu hdyu hdzu
    have hcol := colK_union (colK_of_quad hdxy hdxz hdxu hdyz hdyu hdzu) (colK_union hC5_col3 (colK_singleton v))
    exact hno5 (colK_mono (fun t ht => by
      rw [hTeq, ← huveq] at ht; simp only [K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢; grind) hcol)
  -- Helper: if ALL THREE x, y, z miss BOTH u1 and u2 -> K ∪ C5 has 3-coloring + {u1} + {u2} = 5!
  have hno_0hit : 3 ≤ (C5.filter fun w => Disjoint x w).card →
      3 ≤ (C5.filter fun w => Disjoint y w).card →
      3 ≤ (C5.filter fun w => Disjoint z w).card → False := by
    intro hx3 hy3 hz3
    have hC5_card : C5.card = 5 := by
      dsimp only [C5]
      rw [Finset.card_insert_of_notMem (by simp [hc01, hc02, hc03, hc04]),
          Finset.card_insert_of_notMem (by simp [hc12, hc13, hc14]),
          Finset.card_insert_of_notMem (by simp [hc23, hc24]),
          Finset.card_pair hc34]
    have hsh : ((C5.filter fun w => Disjoint y w) ∩ (C5.filter fun w => Disjoint z w)).Nonempty := by
      have hu := Finset.card_union_add_card_inter (C5.filter fun w => Disjoint y w) (C5.filter fun w => Disjoint z w)
      have hle : ((C5.filter fun w => Disjoint y w) ∪ (C5.filter fun w => Disjoint z w)).card ≤ C5.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      exact Finset.card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := hsh
    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
    have hwC : w ∈ C5 := (Finset.mem_filter.mp hw1).1
    have hdyw : Disjoint y w := (Finset.mem_filter.mp hw1).2
    have hdzw : Disjoint z w := (Finset.mem_filter.mp hw2).2
    by_cases hdxw : Disjoint x w
    · -- {x, y, z, w} (1) + C5.erase w (2) + {u1} (1) + {u2} (1) = 5!
      have hcol := colK_union (colK_of_quad hdxy hdxz hdxw hdyz hdyw hdzw)
        (colK_union (hC5_del w hwC) (colK_union (colK_singleton u1) (colK_singleton u2)))
      exact hno5 (colK_mono (fun t ht => by
        rw [hTeq] at ht
        by_cases htw : t = w
        · subst htw; exact Finset.mem_union_left _ (by simp)
        · simp only [K, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase] at ht ⊢; grind) hcol)
    · -- x misses w -> x has ≥ 3 disjoint neighbors inside C5.erase w (which is a P_4: p-q-r-s)!
      -- Any 3-subset of P_4 contains either {p, q} or {r, s} (an adjacent pair leaving the OTHER adjacent pair)!
      have hP4 : ∀ (p q r s : Finset (Fin n)), C5.erase w = {p, q, r, s} →
          Disjoint p q → Disjoint r s →
          (Disjoint x p ∧ Disjoint x q) ∨ (Disjoint x r ∧ Disjoint x s) := by
        intro p q r s heq4 _ _
        have hsub : C5.filter (fun t => Disjoint x t) ⊆ {p, q, r, s} := by
          intro t ht; rw [← heq4]; exact Finset.mem_erase.mpr ⟨fun h => hdxw (h ▸ (Finset.mem_filter.mp ht).2), (Finset.mem_filter.mp ht).1⟩
        by_contra hno; push Not at hno
        obtain ⟨h1, h2⟩ := hno
        have hle2 : (C5.filter fun t => Disjoint x t).card ≤ 2 := by
          by_cases hxp : Disjoint x p
          · have hxq : ¬ Disjoint x q := h1 hxp
            by_cases hxr : Disjoint x r
            · have hxs : ¬ Disjoint x s := h2 hxr
              have hs : C5.filter (fun t => Disjoint x t) ⊆ {p, r} := fun t ht => by
                have h4 := hsub ht; simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
                rcases h4 with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact (hxq (Finset.mem_filter.mp ht).2).elim
                · exact Or.inr rfl
                · exact (hxs (Finset.mem_filter.mp ht).2).elim
              exact (Finset.card_le_card hs).trans Finset.card_le_two
            · have hs : C5.filter (fun t => Disjoint x t) ⊆ {p, s} := fun t ht => by
                have h4 := hsub ht; simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
                rcases h4 with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact (hxq (Finset.mem_filter.mp ht).2).elim
                · exact (hxr (Finset.mem_filter.mp ht).2).elim
                · exact Or.inr rfl
              exact (Finset.card_le_card hs).trans Finset.card_le_two
          · by_cases hxr : Disjoint x r
            · have hxs : ¬ Disjoint x s := h2 hxr
              have hs : C5.filter (fun t => Disjoint x t) ⊆ {q, r} := fun t ht => by
                have h4 := hsub ht; simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
                rcases h4 with rfl | rfl | rfl | rfl
                · exact (hxp (Finset.mem_filter.mp ht).2).elim
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact (hxs (Finset.mem_filter.mp ht).2).elim
              exact (Finset.card_le_card hs).trans Finset.card_le_two
            · have hs : C5.filter (fun t => Disjoint x t) ⊆ {q, s} := fun t ht => by
                have h4 := hsub ht; simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
                rcases h4 with rfl | rfl | rfl | rfl
                · exact (hxp (Finset.mem_filter.mp ht).2).elim
                · exact Or.inl rfl
                · exact (hxr (Finset.mem_filter.mp ht).2).elim
                · exact Or.inr rfl
              exact (Finset.card_le_card hs).trans Finset.card_le_two
        omega
      have hclose_P4 : ∀ (p q r s : Finset (Fin n)), C5.erase w = {p, q, r, s} → Disjoint p q → Disjoint r s → False := by
        intro p q r s heq4 dpq drs
        rcases hP4 p q r s heq4 dpq drs with ⟨dxp, dxq⟩ | ⟨dxr, dxs⟩
        · have hcol := colK_union (colK_of_triple hdyz hdyw hdzw)
            (colK_union (colK_of_triple dxp dxq dpq) (colK_union (colK_of_pair drs) (colK_union (colK_singleton u1) (colK_singleton u2))))
          exact hno5 (colK_mono (fun t ht => by
            rw [hTeq] at ht
            by_cases htw : t = w
            · subst htw; exact Finset.mem_union_left _ (by simp)
            · have hC5_sp : ∀ a ∈ C5, a = w ∨ a ∈ ({p, q, r, s} : Finset _) := fun a ha => by
                by_cases haw : a = w; exact Or.inl haw; exact Or.inr (heq4 ▸ Finset.mem_erase.mpr ⟨haw, ha⟩)
              rcases Finset.mem_union.mp ht with htK | htCU
              · simp only [K, Finset.mem_insert, Finset.mem_singleton] at htK
                rcases htK with rfl | rfl | rfl
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
                · exact Finset.mem_union_left _ (by simp)
                · exact Finset.mem_union_left _ (by simp)
              · rcases Finset.mem_union.mp htCU with htC | htU
                · rcases hC5_sp t htC with rfl | ht4
                  · exact (htw rfl).elim
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht4
                    rcases ht4 with rfl | rfl | rfl | rfl
                    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
                    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp)))
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp)))
                · simp only [Finset.mem_insert, Finset.mem_singleton] at htU
                  rcases htU with rfl | rfl
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))))
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp))))
          ) hcol)
        · have hcol := colK_union (colK_of_triple hdyz hdyw hdzw)
            (colK_union (colK_of_triple dxr dxs drs) (colK_union (colK_of_pair dpq) (colK_union (colK_singleton u1) (colK_singleton u2))))
          exact hno5 (colK_mono (fun t ht => by
            rw [hTeq] at ht
            by_cases htw : t = w
            · subst htw; exact Finset.mem_union_left _ (by simp)
            · have hC5_sp : ∀ a ∈ C5, a = w ∨ a ∈ ({p, q, r, s} : Finset _) := fun a ha => by
                by_cases haw : a = w; exact Or.inl haw; exact Or.inr (heq4 ▸ Finset.mem_erase.mpr ⟨haw, ha⟩)
              rcases Finset.mem_union.mp ht with htK | htCU
              · simp only [K, Finset.mem_insert, Finset.mem_singleton] at htK
                rcases htK with rfl | rfl | rfl
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
                · exact Finset.mem_union_left _ (by simp)
                · exact Finset.mem_union_left _ (by simp)
              · rcases Finset.mem_union.mp htCU with htC | htU
                · rcases hC5_sp t htC with rfl | ht4
                  · exact (htw rfl).elim
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht4
                    rcases ht4 with rfl | rfl | rfl | rfl
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp)))
                    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp)))
                    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
                    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
                · simp only [Finset.mem_insert, Finset.mem_singleton] at htU
                  rcases htU with rfl | rfl
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))))
                  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp))))
          ) hcol)
      simp only [C5, Finset.mem_insert, Finset.mem_singleton] at hwC
      rcases hwC with rfl | rfl | rfl | rfl | rfl
      · exact hclose_P4 c1 c2 c3 c4 (by ext t; simp only [C5, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun ⟨hne, h⟩ => by rcases h with rfl | rfl | rfl | rfl | rfl; exact (hne rfl).elim; simp; simp; simp; simp, fun h => by rcases h with rfl | rfl | rfl | rfl; exact ⟨hc01.symm, by simp⟩; exact ⟨hc02.symm, by simp⟩; exact ⟨hc03.symm, by simp⟩; exact ⟨hc04.symm, by simp⟩⟩) hd12 hd34
      · exact hclose_P4 c2 c3 c4 c0 (by ext t; simp only [C5, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun ⟨hne, h⟩ => by rcases h with rfl | rfl | rfl | rfl | rfl; simp; exact (hne rfl).elim; simp; simp; simp, fun h => by rcases h with rfl | rfl | rfl | rfl; exact ⟨hc12.symm, by simp⟩; exact ⟨hc13.symm, by simp⟩; exact ⟨hc14.symm, by simp⟩; exact ⟨hc01, by simp⟩⟩) hd23 hd40
      · exact hclose_P4 c3 c4 c0 c1 (by ext t; simp only [C5, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun ⟨hne, h⟩ => by rcases h with rfl | rfl | rfl | rfl | rfl; simp; simp; exact (hne rfl).elim; simp; simp, fun h => by rcases h with rfl | rfl | rfl | rfl; exact ⟨hc23.symm, by simp⟩; exact ⟨hc24.symm, by simp⟩; exact ⟨hc02, by simp⟩; exact ⟨hc12, by simp⟩⟩) hd34 hd01
      · exact hclose_P4 c4 c0 c1 c2 (by ext t; simp only [C5, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun ⟨hne, h⟩ => by rcases h with rfl | rfl | rfl | rfl | rfl; simp; simp; simp; exact (hne rfl).elim; simp, fun h => by rcases h with rfl | rfl | rfl | rfl; exact ⟨hc34.symm, by simp⟩; exact ⟨hc03, by simp⟩; exact ⟨hc13, by simp⟩; exact ⟨hc23, by simp⟩⟩) hd40 hd12
      · exact hclose_P4 c0 c1 c2 c3 (by ext t; simp only [C5, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun ⟨hne, h⟩ => by rcases h with rfl | rfl | rfl | rfl | rfl; simp; simp; simp; simp; exact (hne rfl).elim, fun h => by rcases h with rfl | rfl | rfl | rfl; exact ⟨hc04, by simp⟩; exact ⟨hc14, by simp⟩; exact ⟨hc24, by simp⟩; exact ⟨hc34, by simp⟩⟩) hd01 hd23
  -- Finally, dispatch on which pairs in {x, y, z} × {u1, u2} are disjoint!
  have hsingle_u : ∀ (u v : Finset (Fin n)), ({u, v} : Finset _) = {u1, u2} →
      (∀ a ∈ K, (a ∩ v).Nonempty) → False := by
    intro u v huveq hvmiss
    have hxmiss : ¬ Disjoint x u → 3 ≤ (C5.filter fun w => Disjoint x w).card := fun h =>
      hmiss_u_ge3 x (by simp [K]) (by
        have h1 : u1 = u ∨ u1 = v := by have hm : u1 ∈ ({u, v} : Finset _) := huveq.symm ▸ (by simp); simpa using hm
        rcases h1 with rfl | rfl; exact Finset.not_disjoint_iff_nonempty_inter.mp h; exact hvmiss x (by simp [K]))
        (by
        have h2 : u2 = u ∨ u2 = v := by have hm : u2 ∈ ({u, v} : Finset _) := huveq.symm ▸ (by simp); simpa using hm
        rcases h2 with rfl | rfl; exact Finset.not_disjoint_iff_nonempty_inter.mp h; exact hvmiss x (by simp [K]))
    have hymiss : ¬ Disjoint y u → 3 ≤ (C5.filter fun w => Disjoint y w).card := fun h =>
      hmiss_u_ge3 y (by simp [K]) (by
        have h1 : u1 = u ∨ u1 = v := by have hm : u1 ∈ ({u, v} : Finset _) := huveq.symm ▸ (by simp); simpa using hm
        rcases h1 with rfl | rfl; exact Finset.not_disjoint_iff_nonempty_inter.mp h; exact hvmiss y (by simp [K]))
        (by
        have h2 : u2 = u ∨ u2 = v := by have hm : u2 ∈ ({u, v} : Finset _) := huveq.symm ▸ (by simp); simpa using hm
        rcases h2 with rfl | rfl; exact Finset.not_disjoint_iff_nonempty_inter.mp h; exact hvmiss y (by simp [K]))
    have hzmiss : ¬ Disjoint z u → 3 ≤ (C5.filter fun w => Disjoint z w).card := fun h =>
      hmiss_u_ge3 z (by simp [K]) (by
        have h1 : u1 = u ∨ u1 = v := by have hm : u1 ∈ ({u, v} : Finset _) := huveq.symm ▸ (by simp); simpa using hm
        rcases h1 with rfl | rfl; exact Finset.not_disjoint_iff_nonempty_inter.mp h; exact hvmiss z (by simp [K]))
        (by
        have h2 : u2 = u ∨ u2 = v := by have hm : u2 ∈ ({u, v} : Finset _) := huveq.symm ▸ (by simp); simpa using hm
        rcases h2 with rfl | rfl; exact Finset.not_disjoint_iff_nonempty_inter.mp h; exact hvmiss z (by simp [K]))
    have hK_xzy : ({x, z, y} : Finset _) = K := by ext t; simp only [K, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
    have hK_yzx : ({y, z, x} : Finset _) = K := by ext t; simp only [K, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
    have hK_yxz : ({y, x, z} : Finset _) = K := by ext t; simp only [K, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
    have hK_zxy : ({z, x, y} : Finset _) = K := by ext t; simp only [K, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
    by_cases hxu : Disjoint x u <;> by_cases hyu : Disjoint y u <;> by_cases hzu : Disjoint z u
    · exact hno_3hit u v huveq hxu hyu hzu
    · exact hno_2hit_1miss x y z u v rfl huveq hdxy hxu hyu (hzmiss hzu)
    · exact hno_2hit_1miss x z y u v hK_xzy huveq hdxz hxu hzu (hymiss hyu)
    · exact hno_1hit_2miss x y z u v rfl huveq hdyz hxu (hymiss hyu) (hzmiss hzu)
    · exact hno_2hit_1miss y z x u v hK_yzx huveq hdyz hyu hzu (hxmiss hxu)
    · exact hno_1hit_2miss y x z u v hK_yxz huveq hdxz hyu (hxmiss hxu) (hzmiss hzu)
    · exact hno_1hit_2miss z x y u v hK_zxy huveq hdxy hzu (hxmiss hxu) (hymiss hyu)
    · exact hno_0hit (hxmiss hxu) (hymiss hyu) (hzmiss hzu)
  have hK_xzy : ({x, z, y} : Finset _) = K := by ext t; simp only [K, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
  have hK_yxz : ({y, x, z} : Finset _) = K := by ext t; simp only [K, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
  have hK_yzx : ({y, z, x} : Finset _) = K := by ext t; simp only [K, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
  have hK_zxy : ({z, x, y} : Finset _) = K := by ext t; simp only [K, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
  have hK_zyx : ({z, y, x} : Finset _) = K := by ext t; simp only [K, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
  by_cases hu2_hit : ∃ a ∈ K, Disjoint a u2
  · by_cases hu1_hit : ∃ a ∈ K, Disjoint a u1
    · obtain ⟨a, ha, hdau1⟩ := hu1_hit
      obtain ⟨b, hb, hdbu2⟩ := hu2_hit
      by_cases hab : a = b
      · subst hab
        -- Check if any OTHER vertex of K hits u1 or u2
        have hother : ∀ c ∈ K.erase a, ¬ Disjoint c u1 ∧ ¬ Disjoint c u2 := fun c hc => by
          obtain ⟨hca, hcK⟩ := Finset.mem_erase.mp hc
          -- let d be third vertex
          have hd_ex : ∃ d ∈ K, ({a, c, d} : Finset _) = K ∧ Disjoint a c ∧ Disjoint a d ∧ Disjoint c d := by
            simp only [K, Finset.mem_insert, Finset.mem_singleton] at ha hcK
            rcases ha with rfl | rfl | rfl <;> rcases hcK with rfl | rfl | rfl
            · exact (hca rfl).elim
            · exact ⟨z, by simp [K], rfl, hdxy, hdxz, hdyz⟩
            · exact ⟨y, by simp [K], hK_xzy, hdxz, hdxy, hdyz.symm⟩
            · exact ⟨z, by simp [K], hK_yxz, hdxy.symm, hdyz, hdxz⟩
            · exact (hca rfl).elim
            · exact ⟨x, by simp [K], hK_yzx, hdyz, hdxy.symm, hdxz.symm⟩
            · exact ⟨y, by simp [K], hK_zxy, hdxz.symm, hdyz.symm, hdxy⟩
            · exact ⟨x, by simp [K], hK_zyx, hdyz.symm, hdxz.symm, hdxy.symm⟩
            · exact (hca rfl).elim
          obtain ⟨d, _, heqK, dac, dad, dcd⟩ := hd_ex
          refine ⟨fun hcu1 => hno_match_u c a d (by rw [← heqK]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)) dac.symm dcd dad hcu1 hdbu2,
                  fun hcu2 => hno_match_u a c d heqK dac dad dcd hdau1 hcu2⟩
        have h12 : ∃ b' c', ({a, b', c'} : Finset _) = K ∧ b' ∈ K.erase a ∧ c' ∈ K.erase a ∧ Disjoint b' c' := by
          simp only [K, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact ⟨y, z, rfl, Finset.mem_erase.mpr ⟨hxy.symm, by simp [K]⟩, Finset.mem_erase.mpr ⟨hxz.symm, by simp [K]⟩, hdyz⟩
          · exact ⟨x, z, hK_yxz, Finset.mem_erase.mpr ⟨hxy, by simp [K]⟩, Finset.mem_erase.mpr ⟨hyz.symm, by simp [K]⟩, hdxz⟩
          · exact ⟨x, y, hK_zxy, Finset.mem_erase.mpr ⟨hxz, by simp [K]⟩, Finset.mem_erase.mpr ⟨hyz, by simp [K]⟩, hdxy⟩
        obtain ⟨b', c', heqK, hb'E, hc'E, hdb'c'⟩ := h12
        exact hno_1hit_2miss a b' c' u1 u2 heqK rfl hdb'c' hdau1
          (hmiss_u_ge3 b' (Finset.mem_erase.mp hb'E).2
            (Finset.not_disjoint_iff_nonempty_inter.mp (hother b' hb'E).1)
            (Finset.not_disjoint_iff_nonempty_inter.mp (hother b' hb'E).2))
          (hmiss_u_ge3 c' (Finset.mem_erase.mp hc'E).2
            (Finset.not_disjoint_iff_nonempty_inter.mp (hother c' hc'E).1)
            (Finset.not_disjoint_iff_nonempty_inter.mp (hother c' hc'E).2))
      · have hd_ex : ∃ c, ({a, b, c} : Finset _) = K ∧ Disjoint a b ∧ Disjoint a c ∧ Disjoint b c := by
          simp only [K, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact ⟨z, rfl, hdxy, hdxz, hdyz⟩
          · exact ⟨y, hK_xzy, hdxz, hdxy, hdyz.symm⟩
          · exact ⟨z, hK_yxz, hdxy.symm, hdyz, hdxz⟩
          · exact (hab rfl).elim
          · exact ⟨x, hK_yzx, hdyz, hdxy.symm, hdxz.symm⟩
          · exact ⟨y, hK_zxy, hdxz.symm, hdyz.symm, hdxy⟩
          · exact ⟨x, hK_zyx, hdyz.symm, hdxz.symm, hdxy.symm⟩
          · exact (hab rfl).elim
        obtain ⟨c, heqK, dab, dac, dbc⟩ := hd_ex
        exact hno_match_u a b c heqK dab dac dbc hdau1 hdbu2
    · push Not at hu1_hit
      exact hsingle_u u2 u1 (by ext t; simp; grind) (fun a ha => Finset.not_disjoint_iff_nonempty_inter.mp (hu1_hit a ha))
  · push Not at hu2_hit
    exact hsingle_u u1 u2 rfl (fun a ha => Finset.not_disjoint_iff_nonempty_inter.mp (hu2_hit a ha))

private lemma colK_10_of_tf_core_55 {n : ℕ} {T : Finset (Finset (Fin n))}
    (htf : TriFree T) (hcap : CapK T 4)
    (hdeg3 : ∃ v ∈ T, 3 ≤ ((T.erase v).filter fun u => Disjoint v u).card)
    (hno5 : ¬ ColK T 5) :
    ∀ (u v a b c d p q r s : Finset (Fin n)),
      ({u, v, a, b, c, d, p, q, r, s} : Finset (Finset (Fin n))) = T →
      a ∈ T → b ∈ T → c ∈ T → d ∈ T → p ∈ T → q ∈ T → r ∈ T → s ∈ T →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
      a ≠ p → a ≠ q → a ≠ r → a ≠ s → b ≠ p → b ≠ q → b ≠ r → b ≠ s →
      c ≠ p → c ≠ q → c ≠ r → c ≠ s → d ≠ p → d ≠ q → d ≠ r → d ≠ s →
      u ≠ a → u ≠ b → u ≠ c → u ≠ d → u ≠ p → u ≠ q → u ≠ r → u ≠ s →
      v ≠ a → v ≠ b → v ≠ c → v ≠ d → v ≠ p → v ≠ q → v ≠ r → v ≠ s → u ≠ v →
      Disjoint a b → Disjoint b c → Disjoint c d → Disjoint u a →
      Disjoint p q → Disjoint q r → Disjoint r s → Disjoint v p →
      (u ∩ b).Nonempty → (u ∩ c).Nonempty → (v ∩ q).Nonempty → (v ∩ r).Nonempty →
      False := by
  classical
  intro u v a b c d p q r s hT10 haT hbT hcT hdT hpT hqT hrT hsT
    hab hac had hbc hbd hcd hpq hpr hps hqr hqs hrs
    hap haq har has hbp hbq hbr hbs hcp hcq hcr hcs hdp hdq hdr hds
    hua hub huc hud hup huq hur hus hva hvb hvc hvd hvp hvq hvr hvs huv
    dab dbc dcd dua dpq dqr drs dvp iub iuc ivq ivr
  -- First show X = {u, a, b, c, d} has factor-critical 3-set {u, b, d} (deleting any leaves 2-matching!)
  have hX_del : ∀ t ∈ ({u, b, d} : Finset (Finset (Fin n))), ColK (({u, a, b, c, d} : Finset _).erase t) 2 := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact colK_mono (fun z hz => by simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢; rcases hz with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩; exact (hne rfl).elim; simp; simp; simp; simp)
        (colK_union (colK_of_pair dab) (colK_of_pair dcd))
    · exact colK_mono (fun z hz => by simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢; rcases hz with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩; simp; simp; exact (hne rfl).elim; simp; simp)
        (colK_union (colK_of_pair dua) (colK_of_pair dcd))
    · exact colK_mono (fun z hz => by simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢; rcases hz with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩; simp; simp; simp; simp; exact (hne rfl).elim)
        (colK_union (colK_of_pair dua) (colK_of_pair dbc))
  have hY_del : ∀ t ∈ ({v, q, s} : Finset (Finset (Fin n))), ColK (({v, p, q, r, s} : Finset _).erase t) 2 := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact colK_mono (fun z hz => by simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢; rcases hz with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩; exact (hne rfl).elim; simp; simp; simp; simp)
        (colK_union (colK_of_pair dpq) (colK_of_pair drs))
    · exact colK_mono (fun z hz => by simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢; rcases hz with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩; simp; simp; exact (hne rfl).elim; simp; simp)
        (colK_union (colK_of_pair dvp) (colK_of_pair drs))
    · exact colK_mono (fun z hz => by simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢; rcases hz with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩; simp; simp; simp; simp; exact (hne rfl).elim)
        (colK_union (colK_of_pair dvp) (colK_of_pair dqr))
  have hno_cross : ∀ x ∈ ({u, b, d} : Finset _), ∀ y ∈ ({v, q, s} : Finset _), (x ∩ y).Nonempty := by
    intro x hx y hy
    by_contra hnot
    have hdxy : Disjoint x y := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
    have hcol := colK_union (colK_of_pair hdxy) (colK_union (hX_del x hx) (hY_del y hy))
    exact hno5 (colK_mono (fun t ht => by
      rw [← hT10] at ht
      by_cases htx : t = x
      · subst htx; exact Finset.mem_union_left _ (by simp)
      · by_cases hty : t = y
        · subst hty; exact Finset.mem_union_left _ (by simp)
        · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase] at ht ⊢; grind) hcol)
  have hbd_int : (b ∩ d).Nonempty := by
    by_contra hnot; exact htf b hbT c hcT d hdT hbc hbd hcd dbc (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)) dcd
  have hqs_int : (q ∩ s).Nonempty := by
    by_contra hnot; exact htf q hqT r hrT s hsT hqr hqs hrs dqr (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)) drs
  -- Step 1: Must have Disjoint u d (else {u, b, d, q, s} is a 5-independent set in H!)
  have hdud : Disjoint u d := by
    by_contra hnot
    have hiud : (u ∩ d).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnot
    let I5 : Finset (Finset (Fin n)) := {u, b, d, q, s}
    have hI5card : I5.card = 5 := by
      dsimp only [I5]
      rw [Finset.card_insert_of_notMem (by simp [hub, hud, huq, hus]),
          Finset.card_insert_of_notMem (by simp [hbd, hbq, hbs]),
          Finset.card_insert_of_notMem (by simp [hdq, hds]),
          Finset.card_pair hqs]
    have hI5sub : I5 ⊆ T := by intro t ht; rw [← hT10]; simp only [I5, Finset.mem_insert, Finset.mem_singleton] at ht ⊢; rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp
    have hI5int : ∀ s1 ∈ I5, ∀ s2 ∈ I5, s1 ≠ s2 → (s1 ∩ s2).Nonempty := by
      intro s1 h1 s2 h2 hne; simp only [I5, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact iub
      · exact hiud
      · exact hno_cross s1 (by simp) s2 (by simp)
      · exact hno_cross s1 (by simp) s2 (by simp)
      · rw [Finset.inter_comm]; exact iub
      · exact (hne rfl).elim
      · exact hbd_int
      · exact hno_cross s1 (by simp) s2 (by simp)
      · exact hno_cross s1 (by simp) s2 (by simp)
      · rw [Finset.inter_comm]; exact hiud
      · rw [Finset.inter_comm]; exact hbd_int
      · exact (hne rfl).elim
      · exact hno_cross s1 (by simp) s2 (by simp)
      · exact hno_cross s1 (by simp) s2 (by simp)
      · rw [Finset.inter_comm]; exact hno_cross s2 (by simp) s1 (by simp)
      · rw [Finset.inter_comm]; exact hno_cross s2 (by simp) s1 (by simp)
      · rw [Finset.inter_comm]; exact hno_cross s2 (by simp) s1 (by simp)
      · exact (hne rfl).elim
      · exact hqs_int
      · rw [Finset.inter_comm]; exact hno_cross s2 (by simp) s1 (by simp)
      · rw [Finset.inter_comm]; exact hno_cross s2 (by simp) s1 (by simp)
      · rw [Finset.inter_comm]; exact hno_cross s2 (by simp) s1 (by simp)
      · rw [Finset.inter_comm]; exact hqs_int
      · exact (hne rfl).elim
    have := hcap I5 hI5sub hI5int; omega
  -- Step 2: Symmetrically, Disjoint v s (else {b, d, v, q, s} is a 5-independent set in H!)
  have hdvs : Disjoint v s := by
    by_contra hnot
    have hivs : (v ∩ s).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnot
    let I5 : Finset (Finset (Fin n)) := {b, d, v, q, s}
    have hI5card : I5.card = 5 := by
      dsimp only [I5]
      rw [Finset.card_insert_of_notMem (by simp [hbd, hvb.symm, hbq, hbs]),
          Finset.card_insert_of_notMem (by simp [hvd.symm, hdq, hds]),
          Finset.card_insert_of_notMem (by simp [hvq, hvs]),
          Finset.card_pair hqs]
    have hI5sub : I5 ⊆ T := by intro t ht; rw [← hT10]; simp only [I5, Finset.mem_insert, Finset.mem_singleton] at ht ⊢; rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp
    have hI5int : ∀ s1 ∈ I5, ∀ s2 ∈ I5, s1 ≠ s2 → (s1 ∩ s2).Nonempty := by
      intro s1 h1 s2 h2 hne; simp only [I5, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hbd_int
      · exact hno_cross s1 (by simp) s2 (by simp)
      · exact hno_cross s1 (by simp) s2 (by simp)
      · exact hno_cross s1 (by simp) s2 (by simp)
      · rw [Finset.inter_comm]; exact hbd_int
      · exact (hne rfl).elim
      · exact hno_cross s1 (by simp) s2 (by simp)
      · exact hno_cross s1 (by simp) s2 (by simp)
      · exact hno_cross s1 (by simp) s2 (by simp)
      · rw [Finset.inter_comm]; exact hno_cross s2 (by simp) s1 (by simp)
      · rw [Finset.inter_comm]; exact hno_cross s2 (by simp) s1 (by simp)
      · exact (hne rfl).elim
      · exact ivq
      · exact hivs
      · rw [Finset.inter_comm]; exact hno_cross s2 (by simp) s1 (by simp)
      · rw [Finset.inter_comm]; exact hno_cross s2 (by simp) s1 (by simp)
      · rw [Finset.inter_comm]; exact ivq
      · exact (hne rfl).elim
      · exact hqs_int
      · rw [Finset.inter_comm]; exact hno_cross s2 (by simp) s1 (by simp)
      · rw [Finset.inter_comm]; exact hno_cross s2 (by simp) s1 (by simp)
      · rw [Finset.inter_comm]; exact hivs
      · rw [Finset.inter_comm]; exact hqs_int
      · exact (hne rfl).elim
    have := hcap I5 hI5sub hI5int; omega
  -- Step 3: Now BOTH X = (u-a-b-c-d-u) and Y = (v-p-q-r-s-v) are 5-cycles -> EVERY vertex deletion leaves a 2-matching!
  have hX_all : ∀ t ∈ ({u, a, b, c, d} : Finset _), ColK (({u, a, b, c, d} : Finset _).erase t) 2 := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ht' | ht' | ht' | ht' | ht' <;> rw [ht']
    · exact hX_del u (by simp)
    · exact colK_mono (fun z hz => by simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢; rcases hz with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩; simp; exact (hne rfl).elim; simp; simp; simp)
        (colK_union (colK_of_pair dbc) (colK_of_pair hdud))
    · exact hX_del b (by simp)
    · exact colK_mono (fun z hz => by simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢; rcases hz with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩; simp; simp; simp; exact (hne rfl).elim; simp)
        (colK_union (colK_of_pair dab) (colK_of_pair hdud))
    · exact hX_del d (by simp)
  have hY_all : ∀ t ∈ ({v, p, q, r, s} : Finset _), ColK (({v, p, q, r, s} : Finset _).erase t) 2 := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ht' | ht' | ht' | ht' | ht' <;> rw [ht']
    · exact hY_del v (by simp)
    · exact colK_mono (fun z hz => by simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢; rcases hz with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩; simp; exact (hne rfl).elim; simp; simp; simp)
        (colK_union (colK_of_pair dqr) (colK_of_pair hdvs))
    · exact hY_del q (by simp)
    · exact colK_mono (fun z hz => by simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢; rcases hz with ⟨hne, rfl | rfl | rfl | rfl | rfl⟩; simp; simp; simp; exact (hne rfl).elim; simp)
        (colK_union (colK_of_pair dpq) (colK_of_pair hdvs))
    · exact hY_del s (by simp)
  -- Therefore ZERO cross-edges between X and Y!
  have hno_XY : ∀ x ∈ ({u, a, b, c, d} : Finset _), ∀ y ∈ ({v, p, q, r, s} : Finset _), ¬ Disjoint x y := by
    intro x hx y hy hdxy
    have hcol := colK_union (colK_of_pair hdxy) (colK_union (hX_all x hx) (hY_all y hy))
    exact hno5 (colK_mono (fun t ht => by
      rw [← hT10] at ht
      by_cases htx : t = x
      · subst htx; exact Finset.mem_union_left _ (by simp)
      · by_cases hty : t = y
        · subst hty; exact Finset.mem_union_left _ (by simp)
        · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase] at ht ⊢
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact Or.inr (Or.inl ⟨htx, by simp⟩) | exact Or.inr (Or.inr ⟨hty, by simp⟩)) hcol)
  -- And triangle-free forbids ALL chords inside X and Y, so every vertex in T has deg_H <= 2!
  have hle2_all : ∀ t ∈ T, ((T.erase t).filter fun z => Disjoint t z).card ≤ 2 := by
    have hpair_sub : ∀ (t x y : Finset (Fin n)), (∀ z ∈ T, z ≠ t → Disjoint t z → z = x ∨ z = y) →
        ((T.erase t).filter fun z => Disjoint t z).card ≤ 2 := fun t x y hall => by
      have hs : (T.erase t).filter (fun z => Disjoint t z) ⊆ {x, y} := fun z hz => by
        obtain ⟨hzE, hdz⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzt, hzT⟩ := Finset.mem_erase.mp hzE
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hall z hzT hzt hdz
      exact (Finset.card_le_card hs).trans Finset.card_le_two
    intro t ht; rw [← hT10] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    have huT : u ∈ T := by rw [← hT10]; simp
    have hvT : v ∈ T := by rw [← hT10]; simp
    rcases ht with ht' | ht' | ht' | ht' | ht' | ht' | ht' | ht' | ht' | ht' <;> rw [ht']
    · exact hpair_sub u a d fun z hz hzu hdz => by
        rw [← hT10] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at hzu hdz ⊢
        · exact (hzu rfl).elim
        · exact (hno_XY u (by simp) v (by simp) hdz).elim
        · exact Or.inl rfl
        · exact (iub.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdz)).elim
        · exact (iuc.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdz)).elim
        · exact Or.inr rfl
        · exact (hno_XY u (by simp) p (by simp) hdz).elim
        · exact (hno_XY u (by simp) q (by simp) hdz).elim
        · exact (hno_XY u (by simp) r (by simp) hdz).elim
        · exact (hno_XY u (by simp) s (by simp) hdz).elim
    · exact hpair_sub v p s fun z hz hzv hdz => by
        rw [← hT10] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at hzv hdz ⊢
        · exact (hno_XY u (by simp) v (by simp) hdz.symm).elim
        · exact (hzv rfl).elim
        · exact (hno_XY a (by simp) v (by simp) hdz.symm).elim
        · exact (hno_XY b (by simp) v (by simp) hdz.symm).elim
        · exact (hno_XY c (by simp) v (by simp) hdz.symm).elim
        · exact (hno_XY d (by simp) v (by simp) hdz.symm).elim
        · exact Or.inl rfl
        · exact (ivq.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdz)).elim
        · exact (ivr.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdz)).elim
        · exact Or.inr rfl
    · exact hpair_sub a u b fun z hz hza hdz => by
        rw [← hT10] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at hza hdz ⊢
        · exact Or.inl rfl
        · exact (hno_XY a (by simp) v (by simp) hdz).elim
        · exact (hza rfl).elim
        · exact Or.inr rfl
        · exact (htf a haT b hbT c hcT hab hac hbc dab hdz dbc).elim
        · exact (htf u huT a haT d hdT hua hud had dua hdud hdz).elim
        · exact (hno_XY a (by simp) p (by simp) hdz).elim
        · exact (hno_XY a (by simp) q (by simp) hdz).elim
        · exact (hno_XY a (by simp) r (by simp) hdz).elim
        · exact (hno_XY a (by simp) s (by simp) hdz).elim
    · exact hpair_sub b a c fun z hz hzb hdz => by
        rw [← hT10] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at hzb hdz ⊢
        · exact (iub.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdz.symm)).elim
        · exact (hno_XY b (by simp) v (by simp) hdz).elim
        · exact Or.inl rfl
        · exact (hzb rfl).elim
        · exact Or.inr rfl
        · exact (hbd_int.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdz)).elim
        · exact (hno_XY b (by simp) p (by simp) hdz).elim
        · exact (hno_XY b (by simp) q (by simp) hdz).elim
        · exact (hno_XY b (by simp) r (by simp) hdz).elim
        · exact (hno_XY b (by simp) s (by simp) hdz).elim
    · exact hpair_sub c b d fun z hz hzc hdz => by
        rw [← hT10] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at hzc hdz ⊢
        · exact (iuc.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdz.symm)).elim
        · exact (hno_XY c (by simp) v (by simp) hdz).elim
        · exact (htf a haT b hbT c hcT hab hac hbc dab hdz.symm dbc).elim
        · exact Or.inl rfl
        · exact (hzc rfl).elim
        · exact Or.inr rfl
        · exact (hno_XY c (by simp) p (by simp) hdz).elim
        · exact (hno_XY c (by simp) q (by simp) hdz).elim
        · exact (hno_XY c (by simp) r (by simp) hdz).elim
        · exact (hno_XY c (by simp) s (by simp) hdz).elim
    · exact hpair_sub d c u fun z hz hzd hdz => by
        rw [← hT10] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at hzd hdz ⊢
        · exact Or.inr rfl
        · exact (hno_XY d (by simp) v (by simp) hdz).elim
        · exact (htf u huT a haT d hdT hua hud had dua hdud hdz.symm).elim
        · exact (hbd_int.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdz.symm)).elim
        · exact Or.inl rfl
        · exact (hzd rfl).elim
        · exact (hno_XY d (by simp) p (by simp) hdz).elim
        · exact (hno_XY d (by simp) q (by simp) hdz).elim
        · exact (hno_XY d (by simp) r (by simp) hdz).elim
        · exact (hno_XY d (by simp) s (by simp) hdz).elim
    · exact hpair_sub p v q fun z hz hzp hdz => by
        rw [← hT10] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at hzp hdz ⊢
        · exact (hno_XY u (by simp) p (by simp) hdz.symm).elim
        · exact Or.inl rfl
        · exact (hno_XY a (by simp) p (by simp) hdz.symm).elim
        · exact (hno_XY b (by simp) p (by simp) hdz.symm).elim
        · exact (hno_XY c (by simp) p (by simp) hdz.symm).elim
        · exact (hno_XY d (by simp) p (by simp) hdz.symm).elim
        · exact (hzp rfl).elim
        · exact Or.inr rfl
        · exact (htf p hpT q hqT r hrT hpq hpr hqr dpq hdz dqr).elim
        · exact (htf v hvT p hpT s hsT hvp hvs hps dvp hdvs hdz).elim
    · exact hpair_sub q p r fun z hz hzq hdz => by
        rw [← hT10] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at hzq hdz ⊢
        · exact (hno_XY u (by simp) q (by simp) hdz.symm).elim
        · exact (ivq.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdz.symm)).elim
        · exact (hno_XY a (by simp) q (by simp) hdz.symm).elim
        · exact (hno_XY b (by simp) q (by simp) hdz.symm).elim
        · exact (hno_XY c (by simp) q (by simp) hdz.symm).elim
        · exact (hno_XY d (by simp) q (by simp) hdz.symm).elim
        · exact Or.inl rfl
        · exact (hzq rfl).elim
        · exact Or.inr rfl
        · exact (hqs_int.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdz)).elim
    · exact hpair_sub r q s fun z hz hzr hdz => by
        rw [← hT10] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at hzr hdz ⊢
        · exact (hno_XY u (by simp) r (by simp) hdz.symm).elim
        · exact (ivr.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdz.symm)).elim
        · exact (hno_XY a (by simp) r (by simp) hdz.symm).elim
        · exact (hno_XY b (by simp) r (by simp) hdz.symm).elim
        · exact (hno_XY c (by simp) r (by simp) hdz.symm).elim
        · exact (hno_XY d (by simp) r (by simp) hdz.symm).elim
        · exact (htf p hpT q hqT r hrT hpq hpr hqr dpq hdz.symm dqr).elim
        · exact Or.inl rfl
        · exact (hzr rfl).elim
        · exact Or.inr rfl
    · exact hpair_sub s r v fun z hz hzs hdz => by
        rw [← hT10] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' | hz' <;> rw [hz'] at hzs hdz ⊢
        · exact (hno_XY u (by simp) s (by simp) hdz.symm).elim
        · exact Or.inr rfl
        · exact (hno_XY a (by simp) s (by simp) hdz.symm).elim
        · exact (hno_XY b (by simp) s (by simp) hdz.symm).elim
        · exact (hno_XY c (by simp) s (by simp) hdz.symm).elim
        · exact (hno_XY d (by simp) s (by simp) hdz.symm).elim
        · exact (htf v hvT p hpT s hsT hvp hvs hps dvp hdvs hdz.symm).elim
        · exact (hqs_int.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdz.symm)).elim
        · exact Or.inl rfl
        · exact (hzs rfl).elim
  obtain ⟨t, htT, ht3⟩ := hdeg3
  have := hle2_all t htT; omega

/-- **Lemma F (`colK_10_of_tf_alpha_le_4_deg3`)**: Any triangle-free 10-vertex `T` with `α(H[T]) ≤ 4` and `Δ(H[T]) ≥ 3` satisfies `ColK T 5`. -/
private lemma colK_10_of_tf_alpha_le_4_deg3 {n : ℕ} {T : Finset (Finset (Fin n))}
    (hcard : T.card = 10) (htf : TriFree T) (hcap : CapK T 4)
    (hdeg3 : ∃ v ∈ T, 3 ≤ ((T.erase v).filter fun u => Disjoint v u).card) : ColK T 5 := by
  classical
  by_contra hno5
  obtain ⟨M, hM, hmax⟩ := exists_max_matching T
  have hMlt5 : M.card ≤ 4 := by
    by_contra hge; exact hno5 (colK_of_le (colK_of_matching hM) (by omega))
  let W := T \ VM M
  have hWcard : W.card + 2 * M.card = 10 := by
    rw [← VM_card hM, ← hcard]; exact Finset.card_sdiff_add_card_eq_card (VM_sub hM)
  have hWinter : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).Nonempty := fun u hu v hv => W_pairwise_inter hM hmax hu hv
  have hWle : W.card ≤ 4 := hcap W Finset.sdiff_subset hWinter
  have horient : ∀ p ∈ M, ∃ a b : Finset (Fin n),
      ((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) ∧ ∀ w ∈ W, (b ∩ w).Nonempty := by
    intro p hp
    by_cases h1 : ∀ w ∈ W, (p.1 ∩ w).Nonempty
    · exact ⟨p.2, p.1, Or.inr ⟨rfl, rfl⟩, h1⟩
    · by_cases h2 : ∀ w ∈ W, (p.2 ∩ w).Nonempty
      · exact ⟨p.1, p.2, Or.inl ⟨rfl, rfl⟩, h2⟩
      · push Not at h1 h2
        obtain ⟨w1, hw1, hd1'⟩ := h1; obtain ⟨w2, hw2, hd2'⟩ := h2
        have hd1 : Disjoint p.1 w1 := Finset.disjoint_iff_inter_eq_empty.mpr hd1'
        have hd2 : Disjoint p.2 w2 := Finset.disjoint_iff_inter_eq_empty.mpr hd2'
        have hw12 : w1 = w2 := match_edge_unique_W_disj hM hmax hp hw1 hw2 hd1 hd2
        subst hw12
        have hw1N : w1 ∉ VM M := (Finset.mem_sdiff.mp hw1).2
        exact (htf w1 (Finset.mem_sdiff.mp hw1).1 p.1 (Finset.mem_product.mp (hM.1 hp)).1
          p.2 (Finset.mem_product.mp (hM.1 hp)).2
          (fun h => hw1N (mem_VM_iff.mpr ⟨p, hp, Or.inl h⟩))
          (fun h => hw1N (mem_VM_iff.mpr ⟨p, hp, Or.inr h⟩))
          (hM.2.1 p hp).1 hd1.symm hd2.symm (hM.2.1 p hp).2).elim
  have hM4 : M.card = 4 := by
    by_contra hne
    have hM3 : M.card = 3 := by omega
    have hW4 : W.card = 4 := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    obtain ⟨_, b, hab, hbW⟩ := horient p hp
    have hbVM : b ∈ VM M := mem_VM_iff.mpr ⟨p, hp, hab.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
    have hbN : b ∉ W := fun h => (Finset.mem_sdiff.mp h).2 hbVM
    have hle := hcap (insert b W) (Finset.insert_subset (VM_sub hM hbVM) Finset.sdiff_subset) (fun x hx y hy hxy => by
      rcases Finset.mem_insert.mp hx with rfl | hxW <;> rcases Finset.mem_insert.mp hy with rfl | hyW
      · exact (hxy rfl).elim
      · exact hbW y hyW
      · rw [Finset.inter_comm]; exact hbW x hxW
      · exact hWinter x hxW y hyW hxy)
    rw [Finset.card_insert_of_notMem hbN] at hle; omega
  have hW2 : W.card = 2 := by omega
  obtain ⟨w1, w2, hw12, hWeq⟩ := Finset.card_eq_two.mp hW2
  have hw1W : w1 ∈ W := hWeq ▸ Finset.mem_insert_self w1 _
  have hw2W : w2 ∈ W := hWeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2)
  -- Extract 4 matching edges p1..p4
  obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
  have hM3' : (M.erase p1).card = 3 := by have := Finset.card_erase_add_one hp1; omega
  obtain ⟨p2, p3, p4, hp23, hp24, hp34, hM3eq⟩ := Finset.card_eq_three.mp hM3'
  have hp2 : p2 ∈ M := (Finset.mem_erase.mp (hM3eq ▸ Finset.mem_insert_self p2 _)).2
  have hp3 : p3 ∈ M := (Finset.mem_erase.mp (hM3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p3 _))).2
  have hp4 : p4 ∈ M := (Finset.mem_erase.mp (hM3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p4)))).2
  have hp12 : p1 ≠ p2 := (Finset.mem_erase.mp (hM3eq ▸ Finset.mem_insert_self p2 _)).1.symm
  have hp13 : p1 ≠ p3 := (Finset.mem_erase.mp (hM3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p3 _))).1.symm
  have hp14 : p1 ≠ p4 := (Finset.mem_erase.mp (hM3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p4)))).1.symm
  have hM4eq : M = {p1, p2, p3, p4} := by
    ext q; by_cases hq1 : q = p1
    · subst hq1; simp [hp1]
    · have : q ∈ M.erase p1 ↔ q ∈ M := by simp [Finset.mem_erase, hq1]
      rw [← this, hM3eq]; simp [hq1]
  obtain ⟨a1, b1, hab1, hb1W⟩ := horient p1 hp1
  obtain ⟨a2, b2, hab2, hb2W⟩ := horient p2 hp2
  obtain ⟨a3, b3, hab3, hb3W⟩ := horient p3 hp3
  obtain ⟨a4, b4, hab4, hb4W⟩ := horient p4 hp4
  have hpair_prop : ∀ p a b, p ∈ M → ((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) →
      a ∈ VM M ∧ b ∈ VM M ∧ a ≠ b ∧ Disjoint a b := fun p a b hp hab => by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨mem_VM_iff.mpr ⟨p, hp, Or.inl rfl⟩, mem_VM_iff.mpr ⟨p, hp, Or.inr rfl⟩, (hM.2.1 p hp).1, (hM.2.1 p hp).2⟩
    · exact ⟨mem_VM_iff.mpr ⟨p, hp, Or.inr rfl⟩, mem_VM_iff.mpr ⟨p, hp, Or.inl rfl⟩, (hM.2.1 p hp).1.symm, (hM.2.1 p hp).2.symm⟩
  have h1p := hpair_prop p1 a1 b1 hp1 hab1
  have h2p := hpair_prop p2 a2 b2 hp2 hab2
  have h3p := hpair_prop p3 a3 b3 hp3 hab3
  have h4p := hpair_prop p4 a4 b4 hp4 hab4
  -- B = {b1, b2, b3, b4} is triangle-free with α(B) ≤ 2 -> MUST have a 2-matching!
  have hB_match : ∃ (x1 y1 x2 y2 x3 y3 x4 y4 : Finset (Fin n)),
      ({x1, y1, x2, y2, x3, y3, x4, y4} : Finset (Finset (Fin n))) = VM M ∧
      Disjoint x1 y1 ∧ Disjoint x2 y2 ∧ Disjoint x3 y3 ∧ Disjoint x4 y4 ∧
      Disjoint y1 y2 ∧ Disjoint y3 y4 ∧
      (∀ w ∈ W, (y1 ∩ w).Nonempty ∧ (y2 ∩ w).Nonempty ∧ (y3 ∩ w).Nonempty ∧ (y4 ∩ w).Nonempty) ∧
      x1 ∈ T ∧ y1 ∈ T ∧ x2 ∈ T ∧ y2 ∈ T ∧ x3 ∈ T ∧ y3 ∈ T ∧ x4 ∈ T ∧ y4 ∈ T ∧
      x1 ≠ y1 ∧ x1 ≠ x2 ∧ x1 ≠ y2 ∧ x1 ≠ x3 ∧ x1 ≠ y3 ∧ x1 ≠ x4 ∧ x1 ≠ y4 ∧
      y1 ≠ x2 ∧ y1 ≠ y2 ∧ y1 ≠ x3 ∧ y1 ≠ y3 ∧ y1 ≠ x4 ∧ y1 ≠ y4 ∧
      x2 ≠ y2 ∧ x2 ≠ x3 ∧ x2 ≠ y3 ∧ x2 ≠ x4 ∧ x2 ≠ y4 ∧
      y2 ≠ x3 ∧ y2 ≠ y3 ∧ y2 ≠ x4 ∧ y2 ≠ y4 ∧
      x3 ≠ y3 ∧ x3 ≠ x4 ∧ x3 ≠ y4 ∧ y3 ≠ x4 ∧ y3 ≠ y4 ∧ x4 ≠ y4 := by
    have hVMeq : VM M = {a1, b1, a2, b2, a3, b3, a4, b4} := by
      ext t; simp only [mem_VM_iff, hM4eq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨q, rfl | rfl | rfl | rfl, ht⟩
        · rcases hab1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ht with rfl | rfl <;> simp [h1, h2]
        · rcases hab2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ht with rfl | rfl <;> simp [h1, h2]
        · rcases hab3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ht with rfl | rfl <;> simp [h1, h2]
        · rcases hab4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ht with rfl | rfl <;> simp [h1, h2]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨p1, Or.inl rfl, hab1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
        · exact ⟨p1, Or.inl rfl, hab1.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
        · exact ⟨p2, Or.inr (Or.inl rfl), hab2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
        · exact ⟨p2, Or.inr (Or.inl rfl), hab2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
        · exact ⟨p3, Or.inr (Or.inr (Or.inl rfl)), hab3.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
        · exact ⟨p3, Or.inr (Or.inr (Or.inl rfl)), hab3.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
        · exact ⟨p4, Or.inr (Or.inr (Or.inr rfl)), hab4.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
        · exact ⟨p4, Or.inr (Or.inr (Or.inr rfl)), hab4.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
    have hdiff : ∀ {p q : Finset (Fin n) × Finset (Fin n)}, p ∈ M → q ∈ M → p ≠ q →
        ∀ {u v}, (u = p.1 ∨ u = p.2) → (v = q.1 ∨ v = q.2) → u ≠ v := fun {p q} hp hq hpq {u v} hu hv h => hpq (unique_match_edge hM hp hq hu (h ▸ hv))
    have ha1p : a1 = p1.1 ∨ a1 = p1.2 := hab1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hb1p : b1 = p1.1 ∨ b1 = p1.2 := hab1.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
    have ha2p : a2 = p2.1 ∨ a2 = p2.2 := hab2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hb2p : b2 = p2.1 ∨ b2 = p2.2 := hab2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
    have ha3p : a3 = p3.1 ∨ a3 = p3.2 := hab3.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hb3p : b3 = p3.1 ∨ b3 = p3.2 := hab3.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
    have ha4p : a4 = p4.1 ∨ a4 = p4.2 := hab4.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hb4p : b4 = p4.1 ∨ b4 = p4.2 := hab4.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
    -- Any 3-subset of B = {b1, b2, b3, b4} must contain a disjoint pair (since |W| = 2 and α ≤ 4)!
    have hB_no3 : ∀ u v z : Finset (Fin n), u ∈ ({b1, b2, b3, b4} : Finset _) → v ∈ ({b1, b2, b3, b4} : Finset _) →
        z ∈ ({b1, b2, b3, b4} : Finset _) → u ≠ v → u ≠ z → v ≠ z →
        Disjoint u v ∨ Disjoint u z ∨ Disjoint v z := by
      intro u v z hu hv hz huv huz hvz
      by_contra hno; push Not at hno
      obtain ⟨h1, h2, h3⟩ := hno
      have hallW : ∀ t ∈ ({b1, b2, b3, b4} : Finset _), t ∈ VM M ∧ ∀ w ∈ W, (t ∩ w).Nonempty := fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact ⟨h1p.2.1, hb1W⟩
        · exact ⟨h2p.2.1, hb2W⟩
        · exact ⟨h3p.2.1, hb3W⟩
        · exact ⟨h4p.2.1, hb4W⟩
      have huN : u ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (hallW u hu).1
      have hvN : v ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (hallW v hv).1
      have hzN : z ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (hallW z hz).1
      let I := insert u (insert v (insert z W))
      have hIcard : I.card = 5 := by
        dsimp only [I]
        rw [Finset.card_insert_of_notMem (by simp [huv, huz, huN]),
            Finset.card_insert_of_notMem (by simp [hvz, hvN]),
            Finset.card_insert_of_notMem hzN]
        omega
      have hle := hcap I (Finset.insert_subset (VM_sub hM (hallW u hu).1) (Finset.insert_subset (VM_sub hM (hallW v hv).1)
        (Finset.insert_subset (VM_sub hM (hallW z hz).1) Finset.sdiff_subset))) (fun s hs t ht hst => by
          rcases Finset.mem_insert.mp hs with rfl | hs1 <;> rcases Finset.mem_insert.mp ht with rfl | ht1
          · exact (hst rfl).elim
          · rcases Finset.mem_insert.mp ht1 with rfl | ht2; exact Finset.not_disjoint_iff_nonempty_inter.mp h1
            rcases Finset.mem_insert.mp ht2 with rfl | htW; exact Finset.not_disjoint_iff_nonempty_inter.mp h2; exact (hallW s hu).2 t htW
          · rcases Finset.mem_insert.mp hs1 with rfl | hs2; rw [Finset.inter_comm]; exact Finset.not_disjoint_iff_nonempty_inter.mp h1
            rcases Finset.mem_insert.mp hs2 with rfl | hsW; rw [Finset.inter_comm]; exact Finset.not_disjoint_iff_nonempty_inter.mp h2
            rw [Finset.inter_comm]; exact (hallW t hu).2 s hsW
          · rcases Finset.mem_insert.mp hs1 with rfl | hs2 <;> rcases Finset.mem_insert.mp ht1 with rfl | ht2
            · exact (hst rfl).elim
            · rcases Finset.mem_insert.mp ht2 with rfl | htW; exact Finset.not_disjoint_iff_nonempty_inter.mp h3; exact (hallW s hv).2 t htW
            · rcases Finset.mem_insert.mp hs2 with rfl | hsW; rw [Finset.inter_comm]; exact Finset.not_disjoint_iff_nonempty_inter.mp h3
              rw [Finset.inter_comm]; exact (hallW t hv).2 s hsW
            · rcases Finset.mem_insert.mp hs2 with rfl | hsW <;> rcases Finset.mem_insert.mp ht2 with rfl | htW
              · exact (hst rfl).elim
              · exact (hallW s hz).2 t htW
              · rw [Finset.inter_comm]; exact (hallW t hz).2 s hsW
              · exact hWinter s hsW t htW hst)
      omega
    -- Check the 3 matchings of {b1, b2, b3, b4}: (12,34), (13,24), (14,23); if none holds, triangle-free + hB_no3 gives contradiction!
    have hb12 : b1 ≠ b2 := hdiff hp1 hp2 hp12 hb1p hb2p
    have hb13 : b1 ≠ b3 := hdiff hp1 hp3 hp13 hb1p hb3p
    have hb14 : b1 ≠ b4 := hdiff hp1 hp4 hp14 hb1p hb4p
    have hb23 : b2 ≠ b3 := hdiff hp2 hp3 hp23 hb2p hb3p
    have hb24 : b2 ≠ b4 := hdiff hp2 hp4 hp24 hb2p hb4p
    have hb34 : b3 ≠ b4 := hdiff hp3 hp4 hp34 hb3p hb4p
    have hcase : (Disjoint b1 b2 ∧ Disjoint b3 b4) ∨ (Disjoint b1 b3 ∧ Disjoint b2 b4) ∨ (Disjoint b1 b4 ∧ Disjoint b2 b3) := by
      by_contra hno; push Not at hno
      obtain ⟨h1, h2, h3⟩ := hno
      rcases hB_no3 b1 b2 b3 (by simp) (by simp) (by simp) hb12 hb13 hb23 with d12 | d13 | d23
      · have nd34 : ¬ Disjoint b3 b4 := h1 d12
        rcases hB_no3 b1 b3 b4 (by simp) (by simp) (by simp) hb13 hb14 hb34 with d13 | d14 | d34
        · have nd24 : ¬ Disjoint b2 b4 := h2 d13
          rcases hB_no3 b2 b3 b4 (by simp) (by simp) (by simp) hb23 hb24 hb34 with d23 | d24 | d34
          · exact htf b1 (VM_sub hM h1p.2.1) b2 (VM_sub hM h2p.2.1) b3 (VM_sub hM h3p.2.1) hb12 hb13 hb23 d12 d13 d23
          · exact nd24 d24
          · exact nd34 d34
        · have nd23 : ¬ Disjoint b2 b3 := h3 d14
          rcases hB_no3 b2 b3 b4 (by simp) (by simp) (by simp) hb23 hb24 hb34 with d23 | d24 | d34
          · exact nd23 d23
          · exact htf b1 (VM_sub hM h1p.2.1) b2 (VM_sub hM h2p.2.1) b4 (VM_sub hM h4p.2.1) hb12 hb14 hb24 d12 d14 d24
          · exact nd34 d34
        · exact nd34 d34
      · have nd24 : ¬ Disjoint b2 b4 := h2 d13
        rcases hB_no3 b1 b2 b4 (by simp) (by simp) (by simp) hb12 hb14 hb24 with d12 | d14 | d24
        · have nd34 : ¬ Disjoint b3 b4 := h1 d12
          rcases hB_no3 b2 b3 b4 (by simp) (by simp) (by simp) hb23 hb24 hb34 with d23 | d24 | d34
          · exact htf b1 (VM_sub hM h1p.2.1) b2 (VM_sub hM h2p.2.1) b3 (VM_sub hM h3p.2.1) hb12 hb13 hb23 d12 d13 d23
          · exact nd24 d24
          · exact nd34 d34
        · have nd23 : ¬ Disjoint b2 b3 := h3 d14
          rcases hB_no3 b2 b3 b4 (by simp) (by simp) (by simp) hb23 hb24 hb34 with d23 | d24 | d34
          · exact nd23 d23
          · exact nd24 d24
          · exact htf b1 (VM_sub hM h1p.2.1) b3 (VM_sub hM h3p.2.1) b4 (VM_sub hM h4p.2.1) hb13 hb14 hb34 d13 d14 d34
        · exact nd24 d24
      · rcases hB_no3 b1 b2 b4 (by simp) (by simp) (by simp) hb12 hb14 hb24 with d12 | d14 | d24
        · have nd34 : ¬ Disjoint b3 b4 := h1 d12
          rcases hB_no3 b1 b3 b4 (by simp) (by simp) (by simp) hb13 hb14 hb34 with d13 | d14 | d34
          · exact htf b1 (VM_sub hM h1p.2.1) b2 (VM_sub hM h2p.2.1) b3 (VM_sub hM h3p.2.1) hb12 hb13 hb23 d12 d13 d23
          · exact h3 d14 d23
          · exact nd34 d34
        · exact h3 d14 d23
        · rcases hB_no3 b1 b3 b4 (by simp) (by simp) (by simp) hb13 hb14 hb34 with d13 | d14 | d34
          · exact h2 d13 d24
          · exact h3 d14 d23
          · exact htf b2 (VM_sub hM h2p.2.1) b3 (VM_sub hM h3p.2.1) b4 (VM_sub hM h4p.2.1) hb23 hb24 hb34 d23 d24 d34
    rcases hcase with ⟨d12, d34⟩ | ⟨d13, d24⟩ | ⟨d14, d23⟩
    · exact ⟨a1, b1, a2, b2, a3, b3, a4, b4, hVMeq.symm, h1p.2.2.2, h2p.2.2.2, h3p.2.2.2, h4p.2.2.2, d12, d34,
        fun w hw => ⟨hb1W w hw, hb2W w hw, hb3W w hw, hb4W w hw⟩,
        VM_sub hM h1p.1, VM_sub hM h1p.2.1, VM_sub hM h2p.1, VM_sub hM h2p.2.1,
        VM_sub hM h3p.1, VM_sub hM h3p.2.1, VM_sub hM h4p.1, VM_sub hM h4p.2.1,
        h1p.2.2.1, hdiff hp1 hp2 hp12 ha1p ha2p, hdiff hp1 hp2 hp12 ha1p hb2p, hdiff hp1 hp3 hp13 ha1p ha3p,
        hdiff hp1 hp3 hp13 ha1p hb3p, hdiff hp1 hp4 hp14 ha1p ha4p, hdiff hp1 hp4 hp14 ha1p hb4p,
        hdiff hp1 hp2 hp12 hb1p ha2p, hb12, hdiff hp1 hp3 hp13 hb1p ha3p, hb13, hdiff hp1 hp4 hp14 hb1p ha4p, hb14,
        h2p.2.2.1, hdiff hp2 hp3 hp23 ha2p ha3p, hdiff hp2 hp3 hp23 ha2p hb3p, hdiff hp2 hp4 hp24 ha2p ha4p, hdiff hp2 hp4 hp24 ha2p hb4p,
        hdiff hp2 hp3 hp23 hb2p ha3p, hb23, hdiff hp2 hp4 hp24 hb2p ha4p, hb24,
        h3p.2.2.1, hdiff hp3 hp4 hp34 ha3p ha4p, hdiff hp3 hp4 hp34 ha3p hb4p, hdiff hp3 hp4 hp34 hb3p ha4p, hb34, h4p.2.2.1⟩
    · exact ⟨a1, b1, a3, b3, a2, b2, a4, b4, by rw [hVMeq]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [true_or, or_true]), h1p.2.2.2, h3p.2.2.2, h2p.2.2.2, h4p.2.2.2, d13, d24,
        fun w hw => ⟨hb1W w hw, hb3W w hw, hb2W w hw, hb4W w hw⟩,
        VM_sub hM h1p.1, VM_sub hM h1p.2.1, VM_sub hM h3p.1, VM_sub hM h3p.2.1,
        VM_sub hM h2p.1, VM_sub hM h2p.2.1, VM_sub hM h4p.1, VM_sub hM h4p.2.1,
        h1p.2.2.1, hdiff hp1 hp3 hp13 ha1p ha3p, hdiff hp1 hp3 hp13 ha1p hb3p, hdiff hp1 hp2 hp12 ha1p ha2p,
        hdiff hp1 hp2 hp12 ha1p hb2p, hdiff hp1 hp4 hp14 ha1p ha4p, hdiff hp1 hp4 hp14 ha1p hb4p,
        hdiff hp1 hp3 hp13 hb1p ha3p, hb13, hdiff hp1 hp2 hp12 hb1p ha2p, hb12, hdiff hp1 hp4 hp14 hb1p ha4p, hb14,
        h3p.2.2.1, hdiff hp3 hp2 hp23.symm ha3p ha2p, hdiff hp3 hp2 hp23.symm ha3p hb2p, hdiff hp3 hp4 hp34 ha3p ha4p, hdiff hp3 hp4 hp34 ha3p hb4p,
        hdiff hp3 hp2 hp23.symm hb3p ha2p, hb23.symm, hdiff hp3 hp4 hp34 hb3p ha4p, hb34,
        h2p.2.2.1, hdiff hp2 hp4 hp24 ha2p ha4p, hdiff hp2 hp4 hp24 ha2p hb4p, hdiff hp2 hp4 hp24 hb2p ha4p, hb24, h4p.2.2.1⟩
    · exact ⟨a1, b1, a4, b4, a2, b2, a3, b3, by rw [hVMeq]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [true_or, or_true]), h1p.2.2.2, h4p.2.2.2, h2p.2.2.2, h3p.2.2.2, d14, d23,
        fun w hw => ⟨hb1W w hw, hb4W w hw, hb2W w hw, hb3W w hw⟩,
        VM_sub hM h1p.1, VM_sub hM h1p.2.1, VM_sub hM h4p.1, VM_sub hM h4p.2.1,
        VM_sub hM h2p.1, VM_sub hM h2p.2.1, VM_sub hM h3p.1, VM_sub hM h3p.2.1,
        h1p.2.2.1, hdiff hp1 hp4 hp14 ha1p ha4p, hdiff hp1 hp4 hp14 ha1p hb4p, hdiff hp1 hp2 hp12 ha1p ha2p,
        hdiff hp1 hp2 hp12 ha1p hb2p, hdiff hp1 hp3 hp13 ha1p ha3p, hdiff hp1 hp3 hp13 ha1p hb3p,
        hdiff hp1 hp4 hp14 hb1p ha4p, hb14, hdiff hp1 hp2 hp12 hb1p ha2p, hb12, hdiff hp1 hp3 hp13 hb1p ha3p, hb13,
        h4p.2.2.1, hdiff hp4 hp2 hp24.symm ha4p ha2p, hdiff hp4 hp2 hp24.symm ha4p hb2p, hdiff hp4 hp3 hp34.symm ha4p ha3p, hdiff hp4 hp3 hp34.symm ha4p hb3p,
        hdiff hp4 hp2 hp24.symm hb4p ha2p, hb24.symm, hdiff hp4 hp3 hp34.symm hb4p ha3p, hb34.symm,
        h2p.2.2.1, hdiff hp2 hp3 hp23 ha2p ha3p, hdiff hp2 hp3 hp23 ha2p hb3p, hdiff hp2 hp3 hp23 hb2p ha3p, hb23, h3p.2.2.1⟩
  obtain ⟨x1, y1, x2, y2, x3, y3, x4, y4, hVMeq', d1, d2, d3, d4, dy12, dy34, hyW,
    hx1T, hy1T, hx2T, hy2T, hx3T, hy3T, hx4T, hy4T,
    n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18,
    n19, n20, n21, n22, n23, n24, n25, n26, n27, n28⟩ := hB_match
  have hTeq : T = {w1, w2, x1, y1, x2, y2, x3, y3, x4, y4} := by
    have h1 := (Finset.union_sdiff_of_subset (VM_sub hM)).symm
    rw [show T \ VM M = W from rfl, ← hVMeq', hWeq] at h1
    rw [h1, Finset.union_comm]; simp only [Finset.insert_union, Finset.singleton_union]
  have hno_iso : ∀ w ∈ W, ∃ t ∈ ({x1, x2, x3, x4} : Finset _), Disjoint w t := by
    intro w hw
    by_contra hno; push Not at hno
    have hmiss_all : ∀ t ∈ T.erase w, (w ∩ t).Nonempty := by
      intro t ht
      obtain ⟨htw, htT⟩ := Finset.mem_erase.mp ht
      by_cases htVM : t ∈ VM M
      · rw [← hVMeq'] at htVM; simp only [Finset.mem_insert, Finset.mem_singleton] at htVM
        rcases htVM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.not_disjoint_iff_nonempty_inter.mp (hno t (by simp))
        · rw [Finset.inter_comm]; exact (hyW w hw).1
        · exact Finset.not_disjoint_iff_nonempty_inter.mp (hno t (by simp))
        · rw [Finset.inter_comm]; exact (hyW w hw).2.1
        · exact Finset.not_disjoint_iff_nonempty_inter.mp (hno t (by simp))
        · rw [Finset.inter_comm]; exact (hyW w hw).2.2.1
        · exact Finset.not_disjoint_iff_nonempty_inter.mp (hno t (by simp))
        · rw [Finset.inter_comm]; exact (hyW w hw).2.2.2
      · exact hWinter w hw t (Finset.mem_sdiff.mpr ⟨htT, htVM⟩) htw.symm
    have hE9 : (T.erase w).card = 9 := by have := Finset.card_erase_add_one (Finset.sdiff_subset hw); omega
    obtain ⟨I, hIE, hI4, hIint⟩ := ramsey_3_4_indep hE9 (fun a ha b hb c hc => htf a (Finset.erase_subset _ _ ha) b (Finset.erase_subset _ _ hb) c (Finset.erase_subset _ _ hc))
    have hwN : w ∉ I := fun h => (Finset.mem_erase.mp (hIE h)).1 rfl
    have hle := hcap (insert w I) (Finset.insert_subset (Finset.sdiff_subset hw) (hIE.trans (Finset.erase_subset _ _))) (fun a ha b hb hab => by
      rcases Finset.mem_insert.mp ha with rfl | haI <;> rcases Finset.mem_insert.mp hb with rfl | hbI
      · exact (hab rfl).elim
      · exact hmiss_all b (hIE hbI)
      · rw [Finset.inter_comm]; exact hmiss_all a (hIE haI)
      · exact hIint a haI b hbI hab)
    rw [Finset.card_insert_of_notMem hwN, hI4] at hle; omega
  -- Helper: {x1, x2} cannot hit BOTH w1 and w2 at distinct endpoints -> 5-matching!
  have hno_12_both : ∀ (u v : Finset (Fin n)), ({u, v} : Finset _) = {w1, w2} → ¬ (Disjoint x1 u ∧ Disjoint x2 v) := by
    intro u v huveq ⟨h1, h2⟩
    have hcol := colK_union (colK_of_pair h1) (colK_union (colK_of_pair h2)
      (colK_union (colK_of_pair dy12) (colK_union (colK_of_pair d3) (colK_of_pair d4))))
    exact hno5 (colK_mono (fun t ht => by
      rw [hTeq] at ht
      have hW_mem : w1 ∈ ({u, v} : Finset _) ∧ w2 ∈ ({u, v} : Finset _) := by rw [huveq]; simp
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht hW_mem ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hW_mem.1 with h | h <;> rw [h] <;> simp only [true_or, or_true]
      · rcases hW_mem.2 with h | h <;> rw [h] <;> simp only [true_or, or_true]
      all_goals simp only [true_or, or_true]) hcol)
  have hno_34_both : ∀ (u v : Finset (Fin n)), ({u, v} : Finset _) = {w1, w2} → ¬ (Disjoint x3 u ∧ Disjoint x4 v) := by
    intro u v huveq ⟨h1, h2⟩
    have hcol := colK_union (colK_of_pair h1) (colK_union (colK_of_pair h2)
      (colK_union (colK_of_pair dy34) (colK_union (colK_of_pair d1) (colK_of_pair d2))))
    exact hno5 (colK_mono (fun t ht => by
      rw [hTeq] at ht
      have hW_mem : w1 ∈ ({u, v} : Finset _) ∧ w2 ∈ ({u, v} : Finset _) := by rw [huveq]; simp
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht hW_mem ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hW_mem.1 with h | h <;> rw [h] <;> simp only [true_or, or_true]
      · rcases hW_mem.2 with h | h <;> rw [h] <;> simp only [true_or, or_true]
      all_goals simp only [true_or, or_true]) hcol)
  -- Core 5+5 factor-critical closure: given (u, v) = {w1, w2} with Disjoint u x1 and Disjoint v x3 -> contradiction!
  have hcore_55 : ∀ (u v a b c d p q r s : Finset (Fin n)),
      ({u, v} : Finset _) = {w1, w2} →
      ({u, v, a, b, c, d, p, q, r, s} : Finset (Finset (Fin n))) = T →
      u ∈ W → v ∈ W → a ∈ T → b ∈ T → c ∈ T → d ∈ T → p ∈ T → q ∈ T → r ∈ T → s ∈ T →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
      a ≠ p → a ≠ q → a ≠ r → a ≠ s → b ≠ p → b ≠ q → b ≠ r → b ≠ s →
      c ≠ p → c ≠ q → c ≠ r → c ≠ s → d ≠ p → d ≠ q → d ≠ r → d ≠ s →
      u ≠ a → u ≠ b → u ≠ c → u ≠ d → u ≠ p → u ≠ q → u ≠ r → u ≠ s →
      v ≠ a → v ≠ b → v ≠ c → v ≠ d → v ≠ p → v ≠ q → v ≠ r → v ≠ s → u ≠ v →
      Disjoint a b → Disjoint b c → Disjoint c d → Disjoint u a →
      Disjoint p q → Disjoint q r → Disjoint r s → Disjoint v p →
      (u ∩ b).Nonempty → (u ∩ c).Nonempty → (v ∩ q).Nonempty → (v ∩ r).Nonempty →
      False := fun u v a b c d p q r s _ hT10 _ _ =>
    colK_10_of_tf_core_55 htf hcap hdeg3 hno5 u v a b c d p q r s hT10
  -- Now dispatch which endpoints of {x1, x2} and {x3, x4} are hit by w1 and w2!
  have hw1N : w1 ∉ VM M := (Finset.mem_sdiff.mp hw1W).2
  have hw2N : w2 ∉ VM M := (Finset.mem_sdiff.mp hw2W).2
  have hne_w : ∀ w ∈ W, ∀ z ∈ ({x1, y1, x2, y2, x3, y3, x4, y4} : Finset _), w ≠ z := fun w hw z hz h =>
    (Finset.mem_sdiff.mp hw).2 (h ▸ (hVMeq'.symm ▸ hz))
  obtain ⟨t1, ht1, hdw1t1⟩ := hno_iso w1 hw1W
  obtain ⟨t2, ht2, hdw2t2⟩ := hno_iso w2 hw2W
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
  -- Show t1 and t2 CANNOT lie in the same pair {x1, x2} or {x3, x4}!
  -- Wait: what if t1 = t2 = x1 (same vertex!)? Then check if w2 ALSO hits {x3, x4}, or if {x3, x4} misses BOTH w1 and w2 ->
  -- WAIT: if {x3, x4} misses BOTH w1 and w2, then {y3, y4, x3, x4} ALL miss {w1, w2}, so {x3, y3, x4, y4} is 4-vertex triangle-free missing W={w1, w2}!
  -- Wait: if x3 misses {w1, w2}, and x4 misses {w1, w2}: since y3, y4 also miss W, {x3, y4, w1, w2} has size 4, and {x3, x4, w1, w2} ...
  -- Check: in {x3, y3, x4, y4}, x3-y3-y4-x4 is a P_4 (triangle-free -> x3-y4 non-edge, y3-x4 non-edge!), AND x2 misses w2!
  -- Actually: if x2 misses w2 AND x3, x4 miss w1, w2, then {x3, y4} misses {w1, w2} AND what about x2 vs {x3, y4}?
  -- Wait: even cleaner! Can {x3, x4} BOTH miss BOTH w1 and w2?
  -- CHECK: If w1 hits x1 and w2 hits x1, AND x3, x4 miss w1, w2 -> then {x1} hits w1, w2 while ALL 7 OTHER VERTICES OF VM M miss w1, w2?
  -- NO, if x2 also hits w1 (not w2, by hno_12_both), wait: {w2, x3, y4, ...} — let's check if x1 hitting BOTH w1 and w2 is even possible!
  -- If w1 hits x1 AND w2 hits x1:
  --   Since hno_12_both forbids (w1 hits x2) AND forbids (w2 hits x2): x2 misses BOTH w1 and w2!!
  --   Wait: then in T \ {x1} (9 vertices, triangle-free!), w1 and w2 ONLY have neighbors in {x3, x4}!!
  --   Wait: if x3 hits w1 (or w2), say x3 hits w1: then (w2 hits x1, w1 hits x3) -> WE ARE IN hcore_55 IMMEDIATELY!!
  --   AND if NEITHER x3 NOR x4 hits w1 or w2: then BOTH w1 and w2 ONLY hit x1!!
  --   SO IN T \ {x1} (9 vertices, triangle-free!), BOTH w1 AND w2 ARE ISOLATED!!
  --   Delete x1 and w1 -> 8 vertices with w2 isolated -> delete w2 -> 7 vertices ->
  --   EVEN SIMPLER: T \ {x1} has 9 triangle-free vertices -> by Lemma B (ramsey_3_4_indep), T \ {x1} has a 4-indep set I4!
  --   Wait: I4 COULD contain w1 and w2! Better: (T \ {x1, w1, w2}) = {y1, x2, y2, x3, y3, x4, y4} (7 triangle-free vertices!),
  --   take a 6-element subset (say {x2, y2, x3, y3, x4, y4}) -> by Lemma A (ramsey_3_3_indep), it has a 3-indep set I3!
  --   Since NONE of {x2, y2, x3, y3, x4, y4} is disjoint from w1 or w2:
  --   **I3 ∪ {w1, w2} IS A 5-INDEPENDENT SET IN H!! CONTRADICTION WITH α(H) ≤ 4!!**
  have h12_or_34 : (∃ u v, ({u, v} : Finset _) = {w1, w2} ∧ (Disjoint u x1 ∨ Disjoint u x2) ∧ (Disjoint v x3 ∨ Disjoint v x4)) := by
    by_contra hno; push Not at hno
    have hkill_side : ∀ (a : Finset (Fin n)), a ∈ T →
        (∀ z ∈ T, z ≠ a → z ≠ w1 → z ≠ w2 → (z ∩ w1).Nonempty ∧ (z ∩ w2).Nonempty) → False := by
      intro a ha hmiss
      let R7 := (T.erase a).filter fun z => z ≠ w1 ∧ z ≠ w2
      have hR7sub : R7 ⊆ T := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hR7ge6 : 6 ≤ R7.card := by
        have hsub : T \ {a, w1, w2} ⊆ R7 := fun z hz => by
          obtain ⟨hzT, hzn⟩ := Finset.mem_sdiff.mp hz
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzn
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzn.1, hzT⟩, hzn.2.1, hzn.2.2⟩
        have h3 : ({a, w1, w2} : Finset (Finset (Fin n))).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
        have hsd : (T \ {a, w1, w2}).card + (T ∩ {a, w1, w2}).card = T.card := Finset.card_sdiff_add_card_inter T _
        have hint_le : (T ∩ {a, w1, w2}).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans h3
        have := Finset.card_le_card hsub; omega
      obtain ⟨I3, hI3R, hI3c, hI3int⟩ := ramsey_3_3_indep hR7ge6 (fun u hu v hv z hz => htf u (hR7sub hu) v (hR7sub hv) z (hR7sub hz))
      have hw1N' : w1 ∉ I3 := fun h => (Finset.mem_filter.mp (hI3R h)).2.1 rfl
      have hw2N' : w2 ∉ I3 := fun h => (Finset.mem_filter.mp (hI3R h)).2.2 rfl
      have hle := hcap (insert w1 (insert w2 I3))
        (Finset.insert_subset (Finset.sdiff_subset hw1W) (Finset.insert_subset (Finset.sdiff_subset hw2W) (hI3R.trans hR7sub)))
        (fun u hu v hv huv => by
          rcases Finset.mem_insert.mp hu with rfl | hu1 <;> rcases Finset.mem_insert.mp hv with rfl | hv1
          · exact (huv rfl).elim
          · rcases Finset.mem_insert.mp hv1 with rfl | hvI
            · exact hWinter u hw1W v hw2W hw12
            · rw [Finset.inter_comm]; have h := Finset.mem_filter.mp (hI3R hvI); exact (hmiss v (Finset.mem_erase.mp h.1).2 (Finset.mem_erase.mp h.1).1 h.2.1 h.2.2).1
          · rcases Finset.mem_insert.mp hu1 with rfl | huI
            · exact hWinter u hw2W v hw1W hw12.symm
            · have h := Finset.mem_filter.mp (hI3R huI); exact (hmiss u (Finset.mem_erase.mp h.1).2 (Finset.mem_erase.mp h.1).1 h.2.1 h.2.2).1
          · rcases Finset.mem_insert.mp hu1 with rfl | huI <;> rcases Finset.mem_insert.mp hv1 with rfl | hvI
            · exact (huv rfl).elim
            · rw [Finset.inter_comm]; have h := Finset.mem_filter.mp (hI3R hvI); exact (hmiss v (Finset.mem_erase.mp h.1).2 (Finset.mem_erase.mp h.1).1 h.2.1 h.2.2).2
            · have h := Finset.mem_filter.mp (hI3R huI); exact (hmiss u (Finset.mem_erase.mp h.1).2 (Finset.mem_erase.mp h.1).1 h.2.1 h.2.2).2
            · exact hI3int u huI v hvI huv)
      rw [Finset.card_insert_of_notMem (by simp [hw12, hw1N']), Finset.card_insert_of_notMem hw2N', hI3c] at hle; omega
    -- Check the 4×4 cases of ht1, ht2: either hno applies, or hno_12_both/hno_34_both applies, or t1 = t2 and hkill_side kills it!
    have hno12 := hno w1 w2 rfl
    have hno21 := hno w2 w1 (Finset.pair_comm w2 w1)
    rcases ht1 with ht1' | ht1' | ht1' | ht1' <;> rcases ht2 with ht2' | ht2' | ht2' | ht2' <;> rw [ht1'] at hdw1t1 <;> rw [ht2'] at hdw2t2
    · exact hkill_side x1 hx1T fun z hz hza hzw1 hzw2 => by
        rw [hTeq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hzw1 rfl).elim
        · exact (hzw2 rfl).elim
        · exact (hza rfl).elim
        · exact ⟨(hyW w1 hw1W).1, (hyW w2 hw2W).1⟩
        · exact ⟨Finset.not_disjoint_iff_nonempty_inter.mp (fun h => hno_12_both w2 w1 (Finset.pair_comm w2 w1) ⟨hdw2t2.symm, h⟩),
                 Finset.not_disjoint_iff_nonempty_inter.mp (fun h => hno_12_both w1 w2 rfl ⟨hdw1t1.symm, h⟩)⟩
        · exact ⟨(hyW w1 hw1W).2.1, (hyW w2 hw2W).2.1⟩
        · exact ⟨Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno21 (Or.inl hdw2t2)).1 h.symm),
                 Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno12 (Or.inl hdw1t1)).1 h.symm)⟩
        · exact ⟨(hyW w1 hw1W).2.2.1, (hyW w2 hw2W).2.2.1⟩
        · exact ⟨Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno21 (Or.inl hdw2t2)).2 h.symm),
                 Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno12 (Or.inl hdw1t1)).2 h.symm)⟩
        · exact ⟨(hyW w1 hw1W).2.2.2, (hyW w2 hw2W).2.2.2⟩
    · exact hno_12_both w1 w2 rfl ⟨hdw1t1.symm, hdw2t2.symm⟩
    · exact (hno12 (Or.inl hdw1t1)).1 hdw2t2
    · exact (hno12 (Or.inl hdw1t1)).2 hdw2t2
    · exact hno_12_both w2 w1 (Finset.pair_comm w2 w1) ⟨hdw2t2.symm, hdw1t1.symm⟩
    · exact hkill_side x2 hx2T fun z hz hza hzw1 hzw2 => by
        rw [hTeq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hzw1 rfl).elim
        · exact (hzw2 rfl).elim
        · exact ⟨Finset.not_disjoint_iff_nonempty_inter.mp (fun h => hno_12_both w1 w2 rfl ⟨h, hdw2t2.symm⟩),
                 Finset.not_disjoint_iff_nonempty_inter.mp (fun h => hno_12_both w2 w1 (Finset.pair_comm w2 w1) ⟨h, hdw1t1.symm⟩)⟩
        · exact ⟨(hyW w1 hw1W).1, (hyW w2 hw2W).1⟩
        · exact (hza rfl).elim
        · exact ⟨(hyW w1 hw1W).2.1, (hyW w2 hw2W).2.1⟩
        · exact ⟨Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno21 (Or.inr hdw2t2)).1 h.symm),
                 Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno12 (Or.inr hdw1t1)).1 h.symm)⟩
        · exact ⟨(hyW w1 hw1W).2.2.1, (hyW w2 hw2W).2.2.1⟩
        · exact ⟨Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno21 (Or.inr hdw2t2)).2 h.symm),
                 Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno12 (Or.inr hdw1t1)).2 h.symm)⟩
        · exact ⟨(hyW w1 hw1W).2.2.2, (hyW w2 hw2W).2.2.2⟩
    · exact (hno12 (Or.inr hdw1t1)).1 hdw2t2
    · exact (hno12 (Or.inr hdw1t1)).2 hdw2t2
    · exact (hno21 (Or.inl hdw2t2)).1 hdw1t1
    · exact (hno21 (Or.inr hdw2t2)).1 hdw1t1
    · exact hkill_side x3 hx3T fun z hz hza hzw1 hzw2 => by
        rw [hTeq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hzw1 rfl).elim
        · exact (hzw2 rfl).elim
        · exact ⟨Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno12 (Or.inl h.symm)).1 hdw2t2),
                 Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno21 (Or.inl h.symm)).1 hdw1t1)⟩
        · exact ⟨(hyW w1 hw1W).1, (hyW w2 hw2W).1⟩
        · exact ⟨Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno12 (Or.inr h.symm)).1 hdw2t2),
                 Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno21 (Or.inr h.symm)).1 hdw1t1)⟩
        · exact ⟨(hyW w1 hw1W).2.1, (hyW w2 hw2W).2.1⟩
        · exact (hza rfl).elim
        · exact ⟨(hyW w1 hw1W).2.2.1, (hyW w2 hw2W).2.2.1⟩
        · exact ⟨Finset.not_disjoint_iff_nonempty_inter.mp (fun h => hno_34_both w2 w1 (Finset.pair_comm w2 w1) ⟨hdw2t2.symm, h⟩),
                 Finset.not_disjoint_iff_nonempty_inter.mp (fun h => hno_34_both w1 w2 rfl ⟨hdw1t1.symm, h⟩)⟩
        · exact ⟨(hyW w1 hw1W).2.2.2, (hyW w2 hw2W).2.2.2⟩
    · exact hno_34_both w1 w2 rfl ⟨hdw1t1.symm, hdw2t2.symm⟩
    · exact (hno21 (Or.inl hdw2t2)).2 hdw1t1
    · exact (hno21 (Or.inr hdw2t2)).2 hdw1t1
    · exact hno_34_both w2 w1 (Finset.pair_comm w2 w1) ⟨hdw2t2.symm, hdw1t1.symm⟩
    · exact hkill_side x4 hx4T fun z hz hza hzw1 hzw2 => by
        rw [hTeq] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hzw1 rfl).elim
        · exact (hzw2 rfl).elim
        · exact ⟨Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno12 (Or.inl h.symm)).2 hdw2t2),
                 Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno21 (Or.inl h.symm)).2 hdw1t1)⟩
        · exact ⟨(hyW w1 hw1W).1, (hyW w2 hw2W).1⟩
        · exact ⟨Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno12 (Or.inr h.symm)).2 hdw2t2),
                 Finset.not_disjoint_iff_nonempty_inter.mp (fun h => (hno21 (Or.inr h.symm)).2 hdw1t1)⟩
        · exact ⟨(hyW w1 hw1W).2.1, (hyW w2 hw2W).2.1⟩
        · exact ⟨Finset.not_disjoint_iff_nonempty_inter.mp (fun h => hno_34_both w1 w2 rfl ⟨h, hdw2t2.symm⟩),
                 Finset.not_disjoint_iff_nonempty_inter.mp (fun h => hno_34_both w2 w1 (Finset.pair_comm w2 w1) ⟨h, hdw1t1.symm⟩)⟩
        · exact ⟨(hyW w1 hw1W).2.2.1, (hyW w2 hw2W).2.2.1⟩
        · exact (hza rfl).elim
        · exact ⟨(hyW w1 hw1W).2.2.2, (hyW w2 hw2W).2.2.2⟩
  obtain ⟨u, v, huveq, h12, h34⟩ := h12_or_34
  have huW : u ∈ W := hWeq.symm ▸ (huveq ▸ Finset.mem_insert_self u _)
  have hvW : v ∈ W := hWeq.symm ▸ (huveq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have huv : u ≠ v := by
    have h2 : ({u, v} : Finset (Finset (Fin n))).card = 2 := by rw [huveq, Finset.card_pair hw12]
    intro heq; subst heq; simp at h2
  have hT_uv : ∀ (a b c d p q r s : Finset (Fin n)),
      ({a, b, c, d, p, q, r, s} : Finset _) = {x1, y1, x2, y2, x3, y3, x4, y4} →
      ({u, v, a, b, c, d, p, q, r, s} : Finset (Finset (Fin n))) = T := fun a b c d p q r s heq8 => by
    have hU1 : ({u, v, a, b, c, d, p, q, r, s} : Finset _) = {u, v} ∪ {a, b, c, d, p, q, r, s} := by
      simp only [Finset.insert_union, Finset.singleton_union]
    have hU2 : ({w1, w2, x1, y1, x2, y2, x3, y3, x4, y4} : Finset _) = {w1, w2} ∪ {x1, y1, x2, y2, x3, y3, x4, y4} := by
      simp only [Finset.insert_union, Finset.singleton_union]
    rw [hTeq, hU1, hU2, huveq, heq8]
  have hux1 := hne_w u huW x1 (by simp); have huy1 := hne_w u huW y1 (by simp)
  have hux2 := hne_w u huW x2 (by simp); have huy2 := hne_w u huW y2 (by simp)
  have hux3 := hne_w u huW x3 (by simp); have huy3 := hne_w u huW y3 (by simp)
  have hux4 := hne_w u huW x4 (by simp); have huy4 := hne_w u huW y4 (by simp)
  have hvx1 := hne_w v hvW x1 (by simp); have hvy1 := hne_w v hvW y1 (by simp)
  have hvx2 := hne_w v hvW x2 (by simp); have hvy2 := hne_w v hvW y2 (by simp)
  have hvx3 := hne_w v hvW x3 (by simp); have hvy3 := hne_w v hvW y3 (by simp)
  have hvx4 := hne_w v hvW x4 (by simp); have hvy4 := hne_w v hvW y4 (by simp)
  rcases h12 with hdu1 | hdu2 <;> rcases h34 with hdv3 | hdv4
  · exact hcore_55 u v x1 y1 y2 x2 x3 y3 y4 x4 huveq
      (hT_uv x1 y1 y2 x2 x3 y3 y4 x4 (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [true_or, or_true]))) huW hvW
      hx1T hy1T hy2T hx2T hx3T hy3T hy4T hx4T
      n1 n3 n2 n9 n8 n14.symm n23 n25 n24 n27 n26 n28.symm
      n4 n5 n7 n6 n10 n11 n13 n12 n19 n20 n22 n21 n15 n16 n18 n17
      hux1 huy1 huy2 hux2 hux3 huy3 huy4 hux4
      hvx1 hvy1 hvy2 hvx2 hvx3 hvy3 hvy4 hvx4 huv
      d1 dy12 d2.symm hdu1 d3 dy34 d4.symm hdv3
      (by rw [Finset.inter_comm]; exact (hyW u huW).1) (by rw [Finset.inter_comm]; exact (hyW u huW).2.1)
      (by rw [Finset.inter_comm]; exact (hyW v hvW).2.2.1) (by rw [Finset.inter_comm]; exact (hyW v hvW).2.2.2)
  · exact hcore_55 u v x1 y1 y2 x2 x4 y4 y3 x3 huveq
      (hT_uv x1 y1 y2 x2 x4 y4 y3 x3 (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [true_or, or_true]))) huW hvW
      hx1T hy1T hy2T hx2T hx4T hy4T hy3T hx3T
      n1 n3 n2 n9 n8 n14.symm n28 n26.symm n24.symm n27.symm n25.symm n23.symm
      n6 n7 n5 n4 n12 n13 n11 n10 n21 n22 n20 n19 n17 n18 n16 n15
      hux1 huy1 huy2 hux2 hux4 huy4 huy3 hux3
      hvx1 hvy1 hvy2 hvx2 hvx4 hvy4 hvy3 hvx3 huv
      d1 dy12 d2.symm hdu1 d4 dy34.symm d3.symm hdv4
      (by rw [Finset.inter_comm]; exact (hyW u huW).1) (by rw [Finset.inter_comm]; exact (hyW u huW).2.1)
      (by rw [Finset.inter_comm]; exact (hyW v hvW).2.2.2) (by rw [Finset.inter_comm]; exact (hyW v hvW).2.2.1)
  · exact hcore_55 u v x2 y2 y1 x1 x3 y3 y4 x4 huveq
      (hT_uv x2 y2 y1 x1 x3 y3 y4 x4 (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [true_or, or_true]))) huW hvW
      hx2T hy2T hy1T hx1T hx3T hy3T hy4T hx4T
      n14 n8.symm n2.symm n9.symm n3.symm n1.symm n23 n25 n24 n27 n26 n28.symm
      n15 n16 n18 n17 n19 n20 n22 n21 n10 n11 n13 n12 n4 n5 n7 n6
      hux2 huy2 huy1 hux1 hux3 huy3 huy4 hux4
      hvx2 hvy2 hvy1 hvx1 hvx3 hvy3 hvy4 hvx4 huv
      d2 dy12.symm d1.symm hdu2 d3 dy34 d4.symm hdv3
      (by rw [Finset.inter_comm]; exact (hyW u huW).2.1) (by rw [Finset.inter_comm]; exact (hyW u huW).1)
      (by rw [Finset.inter_comm]; exact (hyW v hvW).2.2.1) (by rw [Finset.inter_comm]; exact (hyW v hvW).2.2.2)
  · exact hcore_55 u v x2 y2 y1 x1 x4 y4 y3 x3 huveq
      (hT_uv x2 y2 y1 x1 x4 y4 y3 x3 (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [true_or, or_true]))) huW hvW
      hx2T hy2T hy1T hx1T hx4T hy4T hy3T hx3T
      n14 n8.symm n2.symm n9.symm n3.symm n1.symm n28 n26.symm n24.symm n27.symm n25.symm n23.symm
      n17 n18 n16 n15 n21 n22 n20 n19 n12 n13 n11 n10 n6 n7 n5 n4
      hux2 huy2 huy1 hux1 hux4 huy4 huy3 hux3
      hvx2 hvy2 hvy1 hvx1 hvx4 hvy4 hvy3 hvx3 huv
      d2 dy12.symm d1.symm hdu2 d4 dy34.symm d3.symm hdv4
      (by rw [Finset.inter_comm]; exact (hyW u huW).2.1) (by rw [Finset.inter_comm]; exact (hyW u huW).1)
      (by rw [Finset.inter_comm]; exact (hyW v hvW).2.2.2) (by rw [Finset.inter_comm]; exact (hyW v hvW).2.2.1)

/-- Elementary 4-vertex König cover: if 4 vertices `{a1, a2, a3, a4}` have NO 3-matching into `W`
via `Disjoint`, then EITHER:
(1) `∃ w1 w2 ∈ W`, every `a_i` misses `W \ {w1, w2}`, OR
(2) `∃ a_i, ∃ w1 ∈ W, ∃ w2 ∈ W.erase w1`, `Disjoint a_i w2` and the other 3 `a_j` miss `W.erase w1`, OR
(3) `∃ a_i ≠ a_j, ∃ w1 ≠ w2 ∈ W`, `Disjoint a_i w1 ∧ Disjoint a_j w2` and the other 2 `a_k` miss ALL of `W`! -/
private lemma konig_4_no_3match {n : ℕ}
    (W : Finset (Finset (Fin n))) (hW2 : 2 ≤ W.card)
    (a1 a2 a3 a4 : Finset (Fin n))
    (hno3 : ∀ (x y z : Finset (Fin n)),
      x ∈ ({a1, a2, a3, a4} : Finset _) → y ∈ ({a1, a2, a3, a4} : Finset _) → z ∈ ({a1, a2, a3, a4} : Finset _) →
      x ≠ y → x ≠ z → y ≠ z →
      ∀ (w1 w2 w3 : Finset (Fin n)), w1 ∈ W → w2 ∈ W → w3 ∈ W → w1 ≠ w2 → w1 ≠ w3 → w2 ≠ w3 →
      ¬ (Disjoint x w1 ∧ Disjoint y w2 ∧ Disjoint z w3)) :
    (∃ w1 ∈ W, ∃ w2 ∈ W, w1 ≠ w2 ∧ ∀ a ∈ ({a1, a2, a3, a4} : Finset _), ∀ w ∈ W, w ≠ w1 → w ≠ w2 → (a ∩ w).Nonempty) ∨
    (∃ a ∈ ({a1, a2, a3, a4} : Finset _), ∃ w1 ∈ W, ∃ w2 ∈ W, w1 ≠ w2 ∧ Disjoint a w2 ∧
      ∀ b ∈ ({a1, a2, a3, a4} : Finset _), b ≠ a → ∀ w ∈ W, w ≠ w1 → (b ∩ w).Nonempty) ∨
    (∃ a ∈ ({a1, a2, a3, a4} : Finset _), ∃ b ∈ ({a1, a2, a3, a4} : Finset _), a ≠ b ∧
      ∃ w1 ∈ W, ∃ w2 ∈ W, w1 ≠ w2 ∧ Disjoint a w1 ∧ Disjoint b w2 ∧
      ∀ c ∈ ({a1, a2, a3, a4} : Finset _), c ≠ a → c ≠ b → ∀ w ∈ W, (c ∩ w).Nonempty) := by
  classical
  let A4 : Finset (Finset (Fin n)) := {a1, a2, a3, a4}
  -- Check if there is a 2-matching (a, w1), (b, w2)
  by_cases h2m : ∃ a ∈ A4, ∃ b ∈ A4, a ≠ b ∧ ∃ w1 ∈ W, ∃ w2 ∈ W, w1 ≠ w2 ∧ Disjoint a w1 ∧ Disjoint b w2
  · obtain ⟨a, ha, b, hb, hab, w1, hw1, w2, hw2, hw12, hd1, hd2⟩ := h2m
    -- Every c ∈ A4 \ {a, b} can ONLY have disjoint neighbors in {w1, w2} (else 3-matching!)
    have hc_in12 : ∀ c ∈ A4, c ≠ a → c ≠ b → ∀ w ∈ W, w ≠ w1 → w ≠ w2 → (c ∩ w).Nonempty := by
      intro c hc hca hcb w hw hww1 hww2
      by_contra hnot
      exact hno3 a b c ha hb hc hab hca.symm hcb.symm w1 w2 w hw1 hw2 hw hw12 hww1.symm hww2.symm
        ⟨hd1, hd2, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)⟩
    -- Check whether a and b have disjoint neighbors outside {w1, w2}
    by_cases ha_out : ∃ w ∈ W, w ≠ w1 ∧ w ≠ w2 ∧ Disjoint a w
    · obtain ⟨wa, hwa, hwa1, hwa2, hdawa⟩ := ha_out
      by_cases hb_out : ∃ w ∈ W, w ≠ w1 ∧ w ≠ w2 ∧ Disjoint b w
      · obtain ⟨wb, hwb, hwb1, hwb2, hdbwb⟩ := hb_out
        -- Both a and b hit outside {w1, w2}! Then ANY c ∈ A4 \ {a, b} MUST miss ALL of W!
        refine Or.inr (Or.inr ⟨a, ha, b, hb, hab, w1, hw1, w2, hw2, hw12, hd1, hd2, ?_⟩)
        intro c hc hca hcb w hw
        by_contra hnot
        have hdcw : Disjoint c w := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
        by_cases hww1 : w = w1
        · subst hww1; exact hno3 a b c ha hb hc hab hca.symm hcb.symm wa w2 w hwa hw2 hw hwa2 hwa1 hw12.symm ⟨hdawa, hd2, hdcw⟩
        · by_cases hww2 : w = w2
          · subst hww2; exact hno3 a b c ha hb hc hab hca.symm hcb.symm w1 wb w hw1 hwb hw hwb1.symm hw12 hwb2 ⟨hd1, hdbwb, hdcw⟩
          · exact (hc_in12 c hc hca hcb w hw hww1 hww2).ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdcw)
      · -- a hits wa outside {w1, w2}, while b ONLY hits inside {w1, w2}!
        -- If any c ∈ A4 \ {a, b} hits w1, then (a, wa), (b, w2), (c, w1) is a 3-matching!
        -- So every c ∈ A4 \ {a, b} misses w1 AND misses W \ {w1, w2}, hence ONLY hits w2!
        -- Wait: what if b ALSO hits w1? If b hits w1 AND some c hits w2 -> (a, wa), (b, w1), (c, w2) is a 3-matching!
        push Not at hb_out
        by_cases hbw1 : Disjoint b w1
        · -- b hits both w1 and w2, so EVERY c ∈ A4 \ {a, b} misses ALL of W -> Case 3!
          refine Or.inr (Or.inr ⟨a, ha, b, hb, hab, w1, hw1, w2, hw2, hw12, hd1, hd2, ?_⟩)
          intro c hc hca hcb w hw
          by_contra hnot
          have hdcw : Disjoint c w := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
          by_cases hww1 : w = w1
          · subst hww1; exact hno3 a b c ha hb hc hab hca.symm hcb.symm wa w2 w hwa hw2 hw hwa2 hwa1 hw12.symm ⟨hdawa, hd2, hdcw⟩
          · by_cases hww2 : w = w2
            · subst hww2; exact hno3 a b c ha hb hc hab hca.symm hcb.symm wa w1 w hwa hw1 hw hwa1 hwa2 hw12 ⟨hdawa, hbw1, hdcw⟩
            · exact (hc_in12 c hc hca hcb w hw hww1 hww2).ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdcw)
        · -- b ONLY hits w2, and every c ∈ A4 \ {a, b} ONLY hits w2 -> Case 2 with (a, w2, wa)!
          refine Or.inr (Or.inl ⟨a, ha, w2, hw2, wa, hwa, hwa2.symm, hdawa, ?_⟩)
          intro c hc hca w hw hww2
          by_cases hcb : c = b
          · subst hcb
            by_cases hww1 : w = w1
            · subst hww1; exact Finset.not_disjoint_iff_nonempty_inter.mp hbw1
            · exact Finset.not_disjoint_iff_nonempty_inter.mp (hb_out w hw hww1 hww2)
          · by_cases hww1 : w = w1
            · subst hww1; by_contra hnot
              exact hno3 a b c ha hb hc hab hca.symm (Ne.symm hcb) wa w2 w hwa hw2 hw hwa2 hwa1 hw12.symm
                ⟨hdawa, hd2, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)⟩
            · exact hc_in12 c hc hca hcb w hw hww1 hww2
    · push Not at ha_out
      by_cases hb_out : ∃ w ∈ W, w ≠ w1 ∧ w ≠ w2 ∧ Disjoint b w
      · obtain ⟨wb, hwb, hwb1, hwb2, hdbwb⟩ := hb_out
        by_cases haw2 : Disjoint a w2
        · refine Or.inr (Or.inr ⟨a, ha, b, hb, hab, w1, hw1, w2, hw2, hw12, hd1, hd2, ?_⟩)
          intro c hc hca hcb w hw
          by_contra hnot
          have hdcw : Disjoint c w := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
          by_cases hww1 : w = w1
          · subst hww1; exact hno3 a b c ha hb hc hab hca.symm hcb.symm w2 wb w hw2 hwb hw hwb2.symm hw12.symm hwb1 ⟨haw2, hdbwb, hdcw⟩
          · by_cases hww2 : w = w2
            · subst hww2; exact hno3 a b c ha hb hc hab hca.symm hcb.symm w1 wb w hw1 hwb hw hwb1.symm hw12 hwb2 ⟨hd1, hdbwb, hdcw⟩
            · exact (hc_in12 c hc hca hcb w hw hww1 hww2).ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdcw)
        · refine Or.inr (Or.inl ⟨b, hb, w1, hw1, wb, hwb, hwb1.symm, hdbwb, ?_⟩)
          intro c hc hcb w hw hww1
          by_cases hca : c = a
          · subst hca
            by_cases hww2 : w = w2
            · subst hww2; exact Finset.not_disjoint_iff_nonempty_inter.mp haw2
            · exact Finset.not_disjoint_iff_nonempty_inter.mp (ha_out w hw hww1 hww2)
          · by_cases hww2 : w = w2
            · subst hww2; by_contra hnot
              exact hno3 a b c ha hb hc hab (Ne.symm hca) hcb.symm w1 wb w hw1 hwb hw hwb1.symm hw12 hwb2
                ⟨hd1, hdbwb, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)⟩
            · exact hc_in12 c hc hca hcb w hw hww1 hww2
      · -- Neither a nor b hits outside {w1, w2} -> Case 1 with {w1, w2}!
        push Not at hb_out
        refine Or.inl ⟨w1, hw1, w2, hw2, hw12, ?_⟩
        intro c hc w hw hww1 hww2
        by_cases hca : c = a
        · subst hca; exact Finset.not_disjoint_iff_nonempty_inter.mp (ha_out w hw hww1 hww2)
        · by_cases hcb : c = b
          · subst hcb; exact Finset.not_disjoint_iff_nonempty_inter.mp (hb_out w hw hww1 hww2)
          · exact hc_in12 c hc hca hcb w hw hww1 hww2
  · -- No 2-matching between A4 and W! Either at most 1 vertex of W is hit, or at most 1 vertex of A4 hits W!
    push Not at h2m
    by_cases h1m : ∃ a ∈ A4, ∃ w1 ∈ W, Disjoint a w1
    · obtain ⟨a, ha, w1, hw1, hd1⟩ := h1m
      by_cases ha2 : ∃ w2 ∈ W, w2 ≠ w1 ∧ Disjoint a w2
      · obtain ⟨w2, hw2, hw21, hd2⟩ := ha2
        -- a hits both w1 and w2 -> NO other b ∈ A4 can hit ANY w ∈ W!
        refine Or.inr (Or.inl ⟨a, ha, w1, hw1, w2, hw2, hw21.symm, hd2, ?_⟩)
        intro b hb hba w hw hww1
        by_contra hnot
        exact h2m a ha b hb hba.symm w1 hw1 w hw hww1.symm hd1
          (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot))
      · -- Every b ∈ A4 can ONLY hit w1! Pad w1 with any w2 ∈ W.erase w1 -> Case 1!
        push Not at ha2
        obtain ⟨w2, hw2E⟩ := Finset.card_pos.mp (by have := Finset.card_erase_add_one hw1; omega : 0 < (W.erase w1).card)
        obtain ⟨hw21, hw2⟩ := Finset.mem_erase.mp hw2E
        refine Or.inl ⟨w1, hw1, w2, hw2, hw21.symm, ?_⟩
        intro b hb w hw hww1 _
        by_cases hba : b = a
        · subst hba; exact Finset.not_disjoint_iff_nonempty_inter.mp (ha2 w hw hww1)
        · by_contra hnot
          exact h2m a ha b hb (Ne.symm hba) w1 hw1 w hw hww1.symm hd1
            (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot))
    · push Not at h1m
      obtain ⟨J, hJW, hJ2⟩ := Finset.exists_subset_card_eq hW2
      obtain ⟨w1, w2, hw12, hJeq⟩ := Finset.card_eq_two.mp hJ2
      refine Or.inl ⟨w1, hJW (hJeq ▸ Finset.mem_insert_self w1 _),
        w2, hJW (hJeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2)), hw12, ?_⟩
      intro a ha w hw _ _
      exact Finset.not_disjoint_iff_nonempty_inter.mp (h1m a ha w hw)

/-- **Exact Sharp Elimination of `|S0| = n + 5` (`not_S0_card_eq_n_add_5`)**:
For ANY `n ≥ 13`, ANY non-`n`-colorable `S0` of `≥ 3`-blocks with `α(H[S0]) ≤ n - 1` and
`∃ a ∈ S0, nb S0 a + a.card < S0.card` (so `Δ(H[S0]) ≥ 3`) CANNOT have `S0.card = n + 5`! -/
private theorem not_S0_card_eq_n_add_5 {n : ℕ} (hn : 13 ≤ n)
    (S0 : Finset (Finset (Fin n))) (hcard5 : S0.card = n + 5)
    (hsize3 : ∀ a ∈ S0, 3 ≤ a.card)
    (hloc : ∃ a ∈ S0, ((S0.erase a).filter fun b => (a ∩ b).Nonempty).card + a.card < S0.card)
    (hcap : CapK S0 (n - 1))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (M : Finset (Finset (Fin n) × Finset (Fin n))) (hM : IsMatch S0 M)
    (hmax : ∀ M', IsMatch S0 M' → M'.card ≤ M.card)
    (hMge4 : 4 ≤ M.card) (hMle4 : M.card + n + 1 ≤ S0.card) : False := by
  classical
  have hM4 : M.card = 4 := by omega
  let W := S0 \ VM M
  have hWcard : W.card = n - 3 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (VM_sub hM)
    rw [VM_card hM] at h1; dsimp only [W]; omega
  have hWinter : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).Nonempty := fun u hu v hv => W_pairwise_inter hM hmax hu hv
  -- Extract 4 matching edges p1..p4
  obtain ⟨p1, hp1⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
  have hM3' : (M.erase p1).card = 3 := by have := Finset.card_erase_add_one hp1; omega
  obtain ⟨p2, p3, p4, hp23, hp24, hp34, hM3eq⟩ := Finset.card_eq_three.mp hM3'
  have hp2 : p2 ∈ M := (Finset.mem_erase.mp (hM3eq ▸ Finset.mem_insert_self p2 _)).2
  have hp3 : p3 ∈ M := (Finset.mem_erase.mp (hM3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p3 _))).2
  have hp4 : p4 ∈ M := (Finset.mem_erase.mp (hM3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p4)))).2
  have hp12 : p1 ≠ p2 := (Finset.mem_erase.mp (hM3eq ▸ Finset.mem_insert_self p2 _)).1.symm
  have hp13 : p1 ≠ p3 := (Finset.mem_erase.mp (hM3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p3 _))).1.symm
  have hp14 : p1 ≠ p4 := (Finset.mem_erase.mp (hM3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p4)))).1.symm
  have hM4eq : M = {p1, p2, p3, p4} := by
    ext q; by_cases hq1 : q = p1
    · subst hq1; simp [hp1]
    · have : q ∈ M.erase p1 ↔ q ∈ M := by simp [Finset.mem_erase, hq1]
      rw [← this, hM3eq]; simp [hq1]
  -- Each edge p ∈ M has an endpoint b intersecting EVERY w ∈ W (else K_3 + 3 K_2 saves 5!)
  have horient : ∀ p q r s : Finset (Fin n) × Finset (Fin n),
      ({p, q, r, s} : Finset _) = M →
      ∃ a b : Finset (Fin n), ((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) ∧ ∀ w ∈ W, (b ∩ w).Nonempty := by
    intro p q r s heqM
    have hp : p ∈ M := heqM ▸ Finset.mem_insert_self p _
    have hq : q ∈ M := heqM ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self q _)
    have hr : r ∈ M := heqM ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self r _))
    have hs : s ∈ M := heqM ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self s)))
    by_cases h1 : ∀ w ∈ W, (p.1 ∩ w).Nonempty
    · exact ⟨p.2, p.1, Or.inr ⟨rfl, rfl⟩, h1⟩
    · by_cases h2 : ∀ w ∈ W, (p.2 ∩ w).Nonempty
      · exact ⟨p.1, p.2, Or.inl ⟨rfl, rfl⟩, h2⟩
      · push Not at h1 h2
        obtain ⟨w1, hw1, hd1'⟩ := h1; obtain ⟨w2, hw2, hd2'⟩ := h2
        have hd1 : Disjoint p.1 w1 := Finset.disjoint_iff_inter_eq_empty.mpr hd1'
        have hd2 : Disjoint p.2 w2 := Finset.disjoint_iff_inter_eq_empty.mpr hd2'
        have hw12 : w1 = w2 := match_edge_unique_W_disj hM hmax hp hw1 hw2 hd1 hd2
        subst hw12
        -- {w1, p.1, p.2} (1) + {q.1, q.2} (1) + {r.1, r.2} (1) + {s.1, s.2} (1) = ColK (insert w1 (VM M)) 4!
        let T9 := insert w1 (VM M)
        have hT9sub : T9 ⊆ S0 := Finset.insert_subset (Finset.mem_sdiff.mp hw1).1 (VM_sub hM)
        have hT9card : T9.card = 9 := by
          dsimp only [T9]; rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hw1).2, VM_card hM]; omega
        have hcol4 : ColK T9 4 := by
          have hc := colK_union (colK_of_triple hd1.symm hd2.symm (hM.2.1 p hp).2)
            (colK_union (colK_of_pair (hM.2.1 q hq).2) (colK_union (colK_of_pair (hM.2.1 r hr).2) (colK_of_pair (hM.2.1 s hs).2)))
          refine colK_mono (fun x hx => ?_) hc
          rcases Finset.mem_insert.mp hx with rfl | hxVM
          · exact Finset.mem_union_left _ (by simp)
          · obtain ⟨e, he, hxe⟩ := mem_VM_iff.mp hxVM
            rw [← heqM] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl
            · exact Finset.mem_union_left _ (by simp [hxe])
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [hxe]))
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [hxe])))
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [hxe])))
        have hrest : (S0 \ T9).card + 4 ≤ n := by
          have := Finset.card_sdiff_add_card_eq_card hT9sub; omega
        exact (not_colK_of_rest (by omega) S0 T9 hT9sub hbad hcol4 hrest).elim
  obtain ⟨a1, b1, hab1, hb1W⟩ := horient p1 p2 p3 p4 hM4eq.symm
  obtain ⟨a2, b2, hab2, hb2W⟩ := horient p2 p1 p3 p4 (by rw [hM4eq]; ext t; simp; grind)
  obtain ⟨a3, b3, hab3, hb3W⟩ := horient p3 p1 p2 p4 (by rw [hM4eq]; ext t; simp; grind)
  obtain ⟨a4, b4, hab4, hb4W⟩ := horient p4 p1 p2 p3 (by rw [hM4eq]; ext t; simp; grind)
  have hVMeq : VM M = {a1, b1, a2, b2, a3, b3, a4, b4} := by
    ext t; simp only [mem_VM_iff, hM4eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨q, rfl | rfl | rfl | rfl, ht⟩
      · rcases hab1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ht with rfl | rfl <;> simp [h1, h2]
      · rcases hab2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ht with rfl | rfl <;> simp [h1, h2]
      · rcases hab3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ht with rfl | rfl <;> simp [h1, h2]
      · rcases hab4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ht with rfl | rfl <;> simp [h1, h2]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨p1, Or.inl rfl, hab1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
      · exact ⟨p1, Or.inl rfl, hab1.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
      · exact ⟨p2, Or.inr (Or.inl rfl), hab2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
      · exact ⟨p2, Or.inr (Or.inl rfl), hab2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
      · exact ⟨p3, Or.inr (Or.inr (Or.inl rfl)), hab3.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
      · exact ⟨p3, Or.inr (Or.inr (Or.inl rfl)), hab3.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
      · exact ⟨p4, Or.inr (Or.inr (Or.inr rfl)), hab4.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
      · exact ⟨p4, Or.inr (Or.inr (Or.inr rfl)), hab4.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩
  have hdiff : ∀ {p q : Finset (Fin n) × Finset (Fin n)}, p ∈ M → q ∈ M → p ≠ q →
      ∀ {u v}, (u = p.1 ∨ u = p.2) → (v = q.1 ∨ v = q.2) → u ≠ v := fun {p q} hp hq hpq {u v} hu hv h => hpq (unique_match_edge hM hp hq hu (h ▸ hv))
  have ha1p : a1 = p1.1 ∨ a1 = p1.2 := hab1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hb1p : b1 = p1.1 ∨ b1 = p1.2 := hab1.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have ha2p : a2 = p2.1 ∨ a2 = p2.2 := hab2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hb2p : b2 = p2.1 ∨ b2 = p2.2 := hab2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have ha3p : a3 = p3.1 ∨ a3 = p3.2 := hab3.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hb3p : b3 = p3.1 ∨ b3 = p3.2 := hab3.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have ha4p : a4 = p4.1 ∨ a4 = p4.2 := hab4.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hb4p : b4 = p4.1 ∨ b4 = p4.2 := hab4.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have hb12 : b1 ≠ b2 := hdiff hp1 hp2 hp12 hb1p hb2p
  have hb13 : b1 ≠ b3 := hdiff hp1 hp3 hp13 hb1p hb3p
  have hb14 : b1 ≠ b4 := hdiff hp1 hp4 hp14 hb1p hb4p
  have hb23 : b2 ≠ b3 := hdiff hp2 hp3 hp23 hb2p hb3p
  have hb24 : b2 ≠ b4 := hdiff hp2 hp4 hp24 hb2p hb4p
  have hb34 : b3 ≠ b4 := hdiff hp3 hp4 hp34 hb3p hb4p
  -- B = {b1, b2, b3, b4} misses W (|W| = n - 3) -> CapK B 2 -> ColK B 2!
  have hBcol2 : ColK ({b1, b2, b3, b4} : Finset (Finset (Fin n))) 2 := by
    let B4 : Finset (Finset (Fin n)) := {b1, b2, b3, b4}
    have hBsub : B4 ⊆ S0 := fun x hx => VM_sub hM (hVMeq.symm ▸ by simp only [B4, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind)
    have hBW : Disjoint B4 W := Finset.disjoint_left.mpr fun x hx hxw =>
      (Finset.mem_sdiff.mp hxw).2 (hVMeq.symm ▸ by simp only [B4, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind)
    have hBmiss : ∀ x ∈ B4, ∀ w ∈ W, (x ∩ w).Nonempty := fun x hx w hw => by
      simp only [B4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hb1W w hw
      · exact hb2W w hw
      · exact hb3W w hw
      · exact hb4W w hw
    have hBcap : CapK B4 2 := by
      have h := capK_of_missing_clique hcap hBsub Finset.sdiff_subset hBW hWinter hBmiss
      rw [hWcard] at h; exact fun I hI hi => by have := h I hI hi; omega
    -- Any 4-vertex B4 with CapK B4 2 has either a 2-matching or a K_3 -> ColK B4 2!
    have hno3 : ∀ u v z : Finset (Fin n), u ∈ B4 → v ∈ B4 → z ∈ B4 → u ≠ v → u ≠ z → v ≠ z →
        Disjoint u v ∨ Disjoint u z ∨ Disjoint v z := by
      intro u v z hu hv hz huv huz hvz
      by_contra hno; push Not at hno
      have h3 : ({u, v, z} : Finset (Finset (Fin n))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, huz]), Finset.card_pair hvz]
      have hle := hBcap {u, v, z} (fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> assumption) (fun s hs t ht hst => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
        rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
        · exact (hst rfl).elim
        · exact Finset.not_disjoint_iff_nonempty_inter.mp hno.1
        · exact Finset.not_disjoint_iff_nonempty_inter.mp hno.2.1
        · rw [Finset.inter_comm]; exact Finset.not_disjoint_iff_nonempty_inter.mp hno.1
        · exact (hst rfl).elim
        · exact Finset.not_disjoint_iff_nonempty_inter.mp hno.2.2
        · rw [Finset.inter_comm]; exact Finset.not_disjoint_iff_nonempty_inter.mp hno.2.1
        · rw [Finset.inter_comm]; exact Finset.not_disjoint_iff_nonempty_inter.mp hno.2.2
        · exact (hst rfl).elim)
      omega
    have hmk2 : ∀ u v x y : Finset (Fin n), ({u, v, x, y} : Finset _) = B4 → Disjoint u v → Disjoint x y → ColK B4 2 :=
      fun u v x y heq d1 d2 => colK_mono (fun t ht => by rw [← heq] at ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢; rcases ht with rfl | rfl | rfl | rfl <;> simp)
        (colK_union (colK_of_pair d1) (colK_of_pair d2))
    have hmk3 : ∀ u v x y : Finset (Fin n), ({u, v, x, y} : Finset _) = B4 → Disjoint u v → Disjoint u x → Disjoint v x → ColK B4 2 :=
      fun u v x y heq d1 d2 d3 => colK_mono (fun t ht => by rw [← heq] at ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢; rcases ht with rfl | rfl | rfl | rfl <;> simp)
        (colK_union (colK_of_triple d1 d2 d3) (colK_singleton y))
    have hB1324 : ({b1, b3, b2, b4} : Finset _) = B4 := by ext t; simp only [B4, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    have hB1423 : ({b1, b4, b2, b3} : Finset _) = B4 := by ext t; simp only [B4, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    have hB1243 : ({b1, b2, b4, b3} : Finset _) = B4 := by ext t; simp only [B4, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    have hB1342 : ({b1, b3, b4, b2} : Finset _) = B4 := by ext t; simp only [B4, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    have hB2341 : ({b2, b3, b4, b1} : Finset _) = B4 := by ext t; simp only [B4, Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    rcases hno3 b1 b2 b3 (by simp [B4]) (by simp [B4]) (by simp [B4]) hb12 hb13 hb23 with d12 | d13 | d23
    · by_cases d34 : Disjoint b3 b4
      · exact hmk2 b1 b2 b3 b4 rfl d12 d34
      · rcases hno3 b1 b3 b4 (by simp [B4]) (by simp [B4]) (by simp [B4]) hb13 hb14 hb34 with d13 | d14 | d34'
        · by_cases d24 : Disjoint b2 b4
          · exact hmk2 b1 b3 b2 b4 hB1324 d13 d24
          · rcases hno3 b2 b3 b4 (by simp [B4]) (by simp [B4]) (by simp [B4]) hb23 hb24 hb34 with d23 | d24' | d34'
            · exact hmk3 b1 b2 b3 b4 rfl d12 d13 d23
            · exact (d24 d24').elim
            · exact (d34 d34').elim
        · by_cases d23 : Disjoint b2 b3
          · exact hmk2 b1 b4 b2 b3 hB1423 d14 d23
          · rcases hno3 b2 b3 b4 (by simp [B4]) (by simp [B4]) (by simp [B4]) hb23 hb24 hb34 with d23' | d24 | d34'
            · exact (d23 d23').elim
            · exact hmk3 b1 b2 b4 b3 hB1243 d12 d14 d24
            · exact (d34 d34').elim
        · exact (d34 d34').elim
    · by_cases d24 : Disjoint b2 b4
      · exact hmk2 b1 b3 b2 b4 hB1324 d13 d24
      · rcases hno3 b1 b2 b4 (by simp [B4]) (by simp [B4]) (by simp [B4]) hb12 hb14 hb24 with d12 | d14 | d24'
        · by_cases d34 : Disjoint b3 b4
          · exact hmk2 b1 b2 b3 b4 rfl d12 d34
          · rcases hno3 b2 b3 b4 (by simp [B4]) (by simp [B4]) (by simp [B4]) hb23 hb24 hb34 with d23 | d24' | d34'
            · exact hmk3 b1 b2 b3 b4 rfl d12 d13 d23
            · exact (d24 d24').elim
            · exact (d34 d34').elim
        · by_cases d23 : Disjoint b2 b3
          · exact hmk2 b1 b4 b2 b3 hB1423 d14 d23
          · rcases hno3 b2 b3 b4 (by simp [B4]) (by simp [B4]) (by simp [B4]) hb23 hb24 hb34 with d23' | d24' | d34
            · exact (d23 d23').elim
            · exact (d24 d24').elim
            · exact hmk3 b1 b3 b4 b2 hB1342 d13 d14 d34
        · exact (d24 d24').elim
    · by_cases d14 : Disjoint b1 b4
      · exact hmk2 b1 b4 b2 b3 hB1423 d14 d23
      · rcases hno3 b1 b2 b4 (by simp [B4]) (by simp [B4]) (by simp [B4]) hb12 hb14 hb24 with d12 | d14' | d24
        · by_cases d34 : Disjoint b3 b4
          · exact hmk2 b1 b2 b3 b4 rfl d12 d34
          · rcases hno3 b1 b3 b4 (by simp [B4]) (by simp [B4]) (by simp [B4]) hb13 hb14 hb34 with d13 | d14' | d34'
            · exact hmk3 b1 b2 b3 b4 rfl d12 d13 d23
            · exact (d14 d14').elim
            · exact (d34 d34').elim
        · exact (d14 d14').elim
        · rcases hno3 b1 b3 b4 (by simp [B4]) (by simp [B4]) (by simp [B4]) hb13 hb14 hb34 with d13 | d14' | d34
          · exact hmk2 b1 b3 b2 b4 hB1324 d13 d24
          · exact (d14 d14').elim
          · exact hmk3 b2 b3 b4 b1 hB2341 d23 d24 d34
  -- Therefore {a1, a2, a3, a4} CANNOT have a 3-matching into W (else ColK (VM M ∪ {w1, w2, w3}) 6 on 11 verts -> saves 5!)
  have hno3_AW : ∀ (x y z : Finset (Fin n)),
      x ∈ ({a1, a2, a3, a4} : Finset _) → y ∈ ({a1, a2, a3, a4} : Finset _) → z ∈ ({a1, a2, a3, a4} : Finset _) →
      x ≠ y → x ≠ z → y ≠ z →
      ∀ (w1 w2 w3 : Finset (Fin n)), w1 ∈ W → w2 ∈ W → w3 ∈ W → w1 ≠ w2 → w1 ≠ w3 → w2 ≠ w3 →
      ¬ (Disjoint x w1 ∧ Disjoint y w2 ∧ Disjoint z w3) := by
    intro x y z hx hy hz hxy hxz hyz w1 w2 w3 hw1 hw2 hw3 hw12 hw13 hw23 ⟨d1, d2, d3⟩
    -- Find the 4th vertex t ∈ {a1, a2, a3, a4} \ {x, y, z}
    let T11 := insert w1 (insert w2 (insert w3 (VM M)))
    have hT11sub : T11 ⊆ S0 := Finset.insert_subset (Finset.mem_sdiff.mp hw1).1
      (Finset.insert_subset (Finset.mem_sdiff.mp hw2).1 (Finset.insert_subset (Finset.mem_sdiff.mp hw3).1 (VM_sub hM)))
    have hT11card : T11.card = 11 := by
      dsimp only [T11]
      rw [Finset.card_insert_of_notMem (by simp [hw12, hw13, (Finset.mem_sdiff.mp hw1).2]),
          Finset.card_insert_of_notMem (by simp [hw23, (Finset.mem_sdiff.mp hw2).2]),
          Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hw3).2, VM_card hM]
      omega
    have h4th : ∃ t : Finset (Fin n), ({x, y, z, t} : Finset _) = {a1, a2, a3, a4} := by
      have hsub : ({x, y, z} : Finset _) ⊆ {a1, a2, a3, a4} := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have h3 : ({x, y, z} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
      have h4 : ({a1, a2, a3, a4} : Finset _).card = 4 := by
        have ha12 : a1 ≠ a2 := hdiff hp1 hp2 hp12 ha1p ha2p
        have ha13 : a1 ≠ a3 := hdiff hp1 hp3 hp13 ha1p ha3p
        have ha14 : a1 ≠ a4 := hdiff hp1 hp4 hp14 ha1p ha4p
        have ha23 : a2 ≠ a3 := hdiff hp2 hp3 hp23 ha2p ha3p
        have ha24 : a2 ≠ a4 := hdiff hp2 hp4 hp24 ha2p ha4p
        have ha34 : a3 ≠ a4 := hdiff hp3 hp4 hp34 ha3p ha4p
        rw [Finset.card_insert_of_notMem (by simp [ha12, ha13, ha14]),
            Finset.card_insert_of_notMem (by simp [ha23, ha24]), Finset.card_pair ha34]
      have hdiff1 : (({a1, a2, a3, a4} : Finset _) \ {x, y, z}).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hsub; omega
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hdiff1
      refine ⟨t, ?_⟩
      have hu : ({x, y, z} : Finset _) ∪ ({a1, a2, a3, a4} \ {x, y, z}) = {a1, a2, a3, a4} :=
        Finset.union_sdiff_of_subset hsub
      rw [ht] at hu; rw [← hu]; ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
             fun h => by rcases h with (rfl | rfl | rfl) | rfl <;> simp⟩
    obtain ⟨t, ht4⟩ := h4th
    -- ColK T11 6: B4 (2) + {x, w1} (1) + {y, w2} (1) + {z, w3} (1) + {t} (1) = 6!
    have hcol6 : ColK T11 6 :=
      colK_mono (fun u hu => by
        dsimp only [T11] at hu
        rw [hVMeq] at hu
        have ha4 : ∀ v ∈ ({a1, a2, a3, a4} : Finset _), v ∈ ({x, y, z, t} : Finset _) := fun v hv => ht4.symm ▸ hv
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu ha4 ⊢
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr rfl))))
        · rcases ha4 u (Or.inl rfl) with rfl | rfl | rfl | rfl <;> simp
        · exact Or.inl (Or.inl rfl)
        · rcases ha4 u (Or.inr (Or.inl rfl)) with rfl | rfl | rfl | rfl <;> simp
        · exact Or.inl (Or.inr (Or.inl rfl))
        · rcases ha4 u (Or.inr (Or.inr (Or.inl rfl))) with rfl | rfl | rfl | rfl <;> simp
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · rcases ha4 u (Or.inr (Or.inr (Or.inr rfl))) with rfl | rfl | rfl | rfl <;> simp
        · exact Or.inl (Or.inr (Or.inr (Or.inr rfl))))
        (colK_union hBcol2 (colK_union (colK_of_pair d1) (colK_union (colK_of_pair d2) (colK_union (colK_of_pair d3) (colK_singleton t)))))
    have hrest : (S0 \ T11).card + 6 ≤ n := by have := Finset.card_sdiff_add_card_eq_card hT11sub; omega
    exact not_colK_of_rest (by omega) S0 T11 hT11sub hbad hcol6 hrest
  -- Apply elementary 4-vertex König cover!
  rcases konig_4_no_3match W (by omega) a1 a2 a3 a4 hno3_AW with
    ⟨w1, hw1, w2, hw2, hw12, hmiss12⟩ |
    ⟨a, ha, w1, hw1, w2, hw2, hw12, hdaw2, hmiss1⟩ |
    ⟨a, ha, b, hb, hab, w1, hw1, w2, hw2, hw12, hdaw1, hdbw2, hmiss0⟩
  · -- CASE 1: All 8 vertices of VM M miss W' = W \ {w1, w2} (card n - 5)!
    -- So T10 = insert w1 (insert w2 (VM M)) has card 10, CapK T10 4, and Δ(H[T10]) >= 3!
    let T10 := insert w1 (insert w2 (VM M))
    let W' := (W.erase w1).erase w2
    have hT10sub : T10 ⊆ S0 := Finset.insert_subset (Finset.mem_sdiff.mp hw1).1
      (Finset.insert_subset (Finset.mem_sdiff.mp hw2).1 (VM_sub hM))
    have hT10card : T10.card = 10 := by
      dsimp only [T10]
      rw [Finset.card_insert_of_notMem (by simp [hw12, (Finset.mem_sdiff.mp hw1).2]),
          Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hw2).2, VM_card hM]; omega
    have hW'eq : W' = S0 \ T10 := by
      ext x; simp only [W', W, T10, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; grind
    have hW'card : W'.card = n - 5 := by
      rw [hW'eq]; have := Finset.card_sdiff_add_card_eq_card hT10sub; omega
    have hT10_miss_W' : ∀ x ∈ T10, ∀ w ∈ W', (x ∩ w).Nonempty := by
      intro x hx w hw
      obtain ⟨hww2, hwe1⟩ := Finset.mem_erase.mp hw
      obtain ⟨hww1, hwW⟩ := Finset.mem_erase.mp hwe1
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hWinter x hw1 w hwW hww1.symm
      · rcases Finset.mem_insert.mp hx1 with rfl | hxVM
        · exact hWinter x hw2 w hwW hww2.symm
        · rw [hVMeq] at hxVM; simp only [Finset.mem_insert, Finset.mem_singleton] at hxVM
          rcases hxVM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmiss12 x (by simp) w hwW hww1 hww2
          · exact hb1W w hwW
          · exact hmiss12 x (by simp) w hwW hww1 hww2
          · exact hb2W w hwW
          · exact hmiss12 x (by simp) w hwW hww1 hww2
          · exact hb3W w hwW
          · exact hmiss12 x (by simp) w hwW hww1 hww2
          · exact hb4W w hwW
    have hT10cap : CapK T10 4 := by
      have hW'sub : W' ⊆ S0 := by rw [hW'eq]; exact Finset.sdiff_subset
      have hdisj : Disjoint T10 W' := by rw [hW'eq]; exact Finset.disjoint_sdiff
      have hW'int : ∀ u ∈ W', ∀ v ∈ W', u ≠ v → (u ∩ v).Nonempty := fun u hu v hv =>
        hWinter u (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2 v (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
      have h := capK_of_missing_clique hcap hT10sub hW'sub hdisj hW'int hT10_miss_W'
      rw [hW'card] at h; exact fun I hI hi => by have := h I hI hi; omega
    have hcol5 : ColK T10 5 := by
      by_cases htf : TriFree T10
      · -- Local-degree hypothesis gives v ∈ S0 with deg_H(v) >= 3; since W' is completely isolated in H[S0], v ∈ T10 and its ≥3 disjoint neighbors lie in T10!
        obtain ⟨v, hvS0, hvloc⟩ := hloc
        have hv3_all : 3 ≤ ((S0.erase v).filter fun u => Disjoint v u).card := by
          have hvsz := hsize3 v hvS0
          have hpart : ((S0.erase v).filter fun u => (v ∩ u).Nonempty).card +
              ((S0.erase v).filter fun u => Disjoint v u).card = (S0.erase v).card := by
            have hd : Disjoint ((S0.erase v).filter fun u => (v ∩ u).Nonempty) ((S0.erase v).filter fun u => Disjoint v u) := by
              rw [Finset.disjoint_left]; intro u h1 h2
              exact (Finset.mem_filter.mp h1).2.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (Finset.mem_filter.mp h2).2)
            rw [← Finset.card_union_of_disjoint hd]
            congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hu; by_cases h : Disjoint v u; exact Or.inr ⟨hu, h⟩; exact Or.inl ⟨hu, Finset.not_disjoint_iff_nonempty_inter.mp h⟩
          have her := Finset.card_erase_add_one hvS0
          omega
        have hvT10 : v ∈ T10 := by
          by_contra hvN
          have hvW' : v ∈ W' := hW'eq.symm ▸ Finset.mem_sdiff.mpr ⟨hvS0, hvN⟩
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < ((S0.erase v).filter fun u => Disjoint v u).card)
          obtain ⟨huE, hdvu⟩ := Finset.mem_filter.mp hu
          obtain ⟨huv, huS0⟩ := Finset.mem_erase.mp huE
          by_cases huT10 : u ∈ T10
          · exact (hT10_miss_W' u huT10 v hvW').ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdvu.symm)
          · have huW' : u ∈ W' := hW'eq.symm ▸ Finset.mem_sdiff.mpr ⟨huS0, huT10⟩
            exact (hWinter v (Finset.mem_erase.mp (Finset.mem_erase.mp hvW').2).2
              u (Finset.mem_erase.mp (Finset.mem_erase.mp huW').2).2 huv.symm).ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdvu)
        have hsub_nb : (S0.erase v).filter (fun u => Disjoint v u) ⊆ (T10.erase v).filter (fun u => Disjoint v u) := by
          intro u hu
          obtain ⟨huE, hdvu⟩ := Finset.mem_filter.mp hu
          obtain ⟨huv, huS0⟩ := Finset.mem_erase.mp huE
          have huT10 : u ∈ T10 := by
            by_contra huN
            have huW' : u ∈ W' := hW'eq.symm ▸ Finset.mem_sdiff.mpr ⟨huS0, huN⟩
            exact (hT10_miss_W' v hvT10 u huW').ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hdvu)
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huv, huT10⟩, hdvu⟩
        exact colK_10_of_tf_alpha_le_4_deg3 hT10card htf hT10cap ⟨v, hvT10, hv3_all.trans (Finset.card_le_card hsub_nb)⟩
      · exact colK_10_of_K3_and_alpha_le_4 hT10card hT10cap htf
    exact not_colK_of_rest (by omega) S0 T10 hT10sub hbad hcol5 (by rw [← hW'eq, hW'card]; omega)
  · -- CASE 2: a ∈ A4 hits w2 ∈ W \ {w1}, while ALL 8 vertices of T8 = insert w1 ((VM M).erase a) miss W' = W.erase w1 (card n - 4)!
    -- By Lemma D (colK_8_of_alpha_le_3), ColK T8 4! Plus {a, w2} (1) = ColK (T8 ∪ {a, w2}) 5 on 10 vertices -> saves 5!
    have haVM : a ∈ VM M := hVMeq.symm ▸ by simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; grind
    let T8 := insert w1 ((VM M).erase a)
    let W' := W.erase w1
    have hT8sub : T8 ⊆ S0 := Finset.insert_subset (Finset.mem_sdiff.mp hw1).1 ((Finset.erase_subset _ _).trans (VM_sub hM))
    have hT8card : T8.card = 8 := by
      dsimp only [T8]
      have hw1N : w1 ∉ (VM M).erase a := fun h => (Finset.mem_sdiff.mp hw1).2 (Finset.mem_erase.mp h).2
      rw [Finset.card_insert_of_notMem hw1N]
      have := Finset.card_erase_add_one haVM; rw [VM_card hM] at this; omega
    have hW'card : W'.card = n - 4 := by have := Finset.card_erase_add_one hw1; dsimp only [W']; omega
    have hT8_miss_W' : ∀ x ∈ T8, ∀ w ∈ W', (x ∩ w).Nonempty := by
      intro x hx w hw
      obtain ⟨hww1, hwW⟩ := Finset.mem_erase.mp hw
      rcases Finset.mem_insert.mp hx with rfl | hxE
      · exact hWinter x hw1 w hwW hww1.symm
      · obtain ⟨hxa, hxVM⟩ := Finset.mem_erase.mp hxE
        rw [hVMeq] at hxVM; simp only [Finset.mem_insert, Finset.mem_singleton] at hxVM
        rcases hxVM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmiss1 x (by simp) hxa w hwW hww1
        · exact hb1W w hwW
        · exact hmiss1 x (by simp) hxa w hwW hww1
        · exact hb2W w hwW
        · exact hmiss1 x (by simp) hxa w hwW hww1
        · exact hb3W w hwW
        · exact hmiss1 x (by simp) hxa w hwW hww1
        · exact hb4W w hwW
    have hT8cap : CapK T8 3 := by
      have hW'sub : W' ⊆ S0 := (Finset.erase_subset _ _).trans Finset.sdiff_subset
      have hdisj : Disjoint T8 W' := Finset.disjoint_left.mpr fun x hx hxw => by
        obtain ⟨hxw1, hxW⟩ := Finset.mem_erase.mp hxw
        rcases Finset.mem_insert.mp hx with rfl | hxE
        · exact hxw1 rfl
        · exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_erase.mp hxE).2
      have hW'int : ∀ u ∈ W', ∀ v ∈ W', u ≠ v → (u ∩ v).Nonempty := fun u hu v hv =>
        hWinter u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2
      have h := capK_of_missing_clique hcap hT8sub hW'sub hdisj hW'int hT8_miss_W'
      rw [hW'card] at h; exact fun I hI hi => by have := h I hI hi; omega
    have hcol4 : ColK T8 4 := colK_8_of_alpha_le_3 hT8card hT8cap
    let T10 := T8 ∪ {a, w2}
    have hT10sub : T10 ⊆ S0 := Finset.union_subset hT8sub (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact VM_sub hM haVM; exact (Finset.mem_sdiff.mp hw2).1)
    have hT10card : T10.card = 10 := by
      have hdisj : Disjoint T8 {a, w2} := Finset.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases Finset.mem_insert.mp hx1 with rfl | hxE
        · rcases hx2 with rfl | h
          · exact (Finset.mem_sdiff.mp hw1).2 haVM
          · exact hw12 h
        · rcases hx2 with h | h
          · exact (Finset.mem_erase.mp hxE).1 h
          · exact (Finset.mem_sdiff.mp hw2).2 (h ▸ (Finset.mem_erase.mp hxE).2)
      have haw2 : a ≠ w2 := fun h => (Finset.mem_sdiff.mp hw2).2 (h ▸ haVM)
      dsimp only [T10]; rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair haw2, hT8card]
    have hrest : (S0 \ T10).card + 5 ≤ n := by have := Finset.card_sdiff_add_card_eq_card hT10sub; omega
    exact not_colK_of_rest (by omega) S0 T10 hT10sub hbad (colK_union hcol4 (colK_of_pair hdaw2)) hrest
  · -- CASE 3: a ≠ b hit w1 ≠ w2, while ALL 6 vertices of T6 = ((VM M).erase a).erase b miss ALL of W (card n - 3)!
    -- By Lemma C (colK_6_of_alpha_le_2), ColK T6 3! Plus {a, w1} (1) + {b, w2} (1) = ColK T10 5 on 10 vertices -> saves 5!
    have haVM : a ∈ VM M := hVMeq.symm ▸ by simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; grind
    have hbVM : b ∈ VM M := hVMeq.symm ▸ by simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢; grind
    let T6 := ((VM M).erase a).erase b
    have hT6sub : T6 ⊆ S0 := ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans (VM_sub hM)
    have hT6card : T6.card = 6 := by
      have hb_in : b ∈ (VM M).erase a := Finset.mem_erase.mpr ⟨hab.symm, hbVM⟩
      have c1 := Finset.card_erase_add_one haVM
      have c2 := Finset.card_erase_add_one hb_in
      rw [VM_card hM] at c1; dsimp only [T6]; omega
    have hT6_miss_W : ∀ x ∈ T6, ∀ w ∈ W, (x ∩ w).Nonempty := by
      intro x hx w hw
      obtain ⟨hxb, hxe1⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxa, hxVM⟩ := Finset.mem_erase.mp hxe1
      rw [hVMeq] at hxVM; simp only [Finset.mem_insert, Finset.mem_singleton] at hxVM
      rcases hxVM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmiss0 x (by simp) hxa hxb w hw
      · exact hb1W w hw
      · exact hmiss0 x (by simp) hxa hxb w hw
      · exact hb2W w hw
      · exact hmiss0 x (by simp) hxa hxb w hw
      · exact hb3W w hw
      · exact hmiss0 x (by simp) hxa hxb w hw
      · exact hb4W w hw
    have hT6cap : CapK T6 2 := by
      have hdisj : Disjoint T6 W := Finset.disjoint_left.mpr fun x hx hxw =>
        (Finset.mem_sdiff.mp hxw).2 (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      have h := capK_of_missing_clique hcap hT6sub Finset.sdiff_subset hdisj hWinter hT6_miss_W
      rw [hWcard] at h; exact fun I hI hi => by have := h I hI hi; omega
    have hcol3 : ColK T6 3 := colK_6_of_alpha_le_2 hT6card hT6cap
    let T10 := T6 ∪ ({a, w1} ∪ {b, w2})
    have hT10sub : T10 ⊆ S0 := Finset.union_subset hT6sub (Finset.union_subset
      (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact VM_sub hM haVM; exact (Finset.mem_sdiff.mp hw1).1)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact VM_sub hM hbVM; exact (Finset.mem_sdiff.mp hw2).1))
    have hT10card : T10.card = 10 := by
      have haw1 : a ≠ w1 := fun h => (Finset.mem_sdiff.mp hw1).2 (h ▸ haVM)
      have hbw2 : b ≠ w2 := fun h => (Finset.mem_sdiff.mp hw2).2 (h ▸ hbVM)
      have hd12 : Disjoint ({a, w1} : Finset (Finset (Fin n))) {b, w2} := Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h
        · exact hab h
        · exact (Finset.mem_sdiff.mp hw2).2 (h ▸ haVM)
        · exact (Finset.mem_sdiff.mp hw1).2 (h.symm ▸ hbVM)
        · exact hw12 h
      have hd6 : Disjoint T6 ({a, w1} ∪ {b, w2}) := Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨hxb, hxe1⟩ := Finset.mem_erase.mp h1
        obtain ⟨hxa, hxVM⟩ := Finset.mem_erase.mp hxe1
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with (h | h) | (h | h)
        · exact hxa h
        · exact (Finset.mem_sdiff.mp hw1).2 (h ▸ hxVM)
        · exact hxb h
        · exact (Finset.mem_sdiff.mp hw2).2 (h ▸ hxVM)
      dsimp only [T10]
      rw [Finset.card_union_of_disjoint hd6, Finset.card_union_of_disjoint hd12,
          Finset.card_pair haw1, Finset.card_pair hbw2, hT6card]
    have hrest : (S0 \ T10).card + 5 ≤ n := by have := Finset.card_sdiff_add_card_eq_card hT10sub; omega
    exact not_colK_of_rest (by omega) S0 T10 hT10sub hbad
      (colK_union hcol3 (colK_union (colK_of_pair hdaw1) (colK_of_pair hdbw2))) hrest

/-- **Alon-Tarsi Obstruction on `L(S0)` (`not_alon_tarsi_S0`)**:
If `L(S0)` admits an Alon-Tarsi orientation `A ⊆ S0 ×ˢ S0` (`EE(A) ≠ EO(A)`) with `outdeg_A(a) < n`
for all `a ∈ S0`, then `S0` is `n`-colorable, contradicting `¬ col S0`! -/
private theorem not_alon_tarsi_S0 {n : ℕ} (hn : 0 < n)
    (S0 : Finset (Finset (Fin n)))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (A : Finset (Finset (Fin n) × Finset (Fin n)))
    (hAsub : A ⊆ S0 ×ˢ S0)
    (hAcov : ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A)
    (hEE_EO :
      let F := A.powerset.filter fun H => ∀ v ∈ S0, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card
      (F.filter (Even ·.card)).card ≠ (F.filter (Odd ·.card)).card)
    (hout : ∀ a ∈ S0, (A.filter (·.1 = a)).card < n) : False := by
  have hlist : ∀ a ∈ S0, (A.filter fun e => e.1 = a).card < (Finset.univ : Finset (Fin n)).card := by
    intro a ha; rw [Finset.card_univ, Fintype.card_fin]; exact hout a ha
  obtain ⟨c, _, hcprop⟩ := alon_tarsi_list_coloring hn S0 A hAsub hAcov hEE_EO (fun _ => Finset.univ) hlist
  exact hbad ⟨c, hcprop⟩

end E19TargetAS0Wave8


open Finset E19TargetAS0Wave8 in
open scoped Classical in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n L hn_min
  rintro ⟨S0, hS0L3, hloc, hcap, hbad, M, hM, hmax, hMge4, hMup, hdisj⟩
  exfalso
  rcases hdisj with h5 | ⟨A, hAsub, hAcov, hEE_EO, hout⟩
  · exact not_S0_card_eq_n_add_5 (by omega) S0 h5
      (fun a ha => (Finset.mem_filter.mp (hS0L3 ha)).2) hloc hcap hbad M hM hmax hMge4 hMup
  · exact not_alon_tarsi_S0 (by omega) S0 hbad A hAsub hAcov hEE_EO hout
