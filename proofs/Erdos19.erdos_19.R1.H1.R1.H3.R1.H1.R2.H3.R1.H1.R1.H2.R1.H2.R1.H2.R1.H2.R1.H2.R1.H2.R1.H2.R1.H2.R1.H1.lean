import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`D_b = 3` Wave 9):
Proves Exact-`cLU` High-Slack Peeling + Bidirectional Erdős-Rubin-Taylor Degree-Choosability
(`2`-Connected Cherry + Exact-List Different-List Non-Cut Edge) + Alon-Tarsi Polynomial List-Coloring (`EE(A) ≠ EO(A)`). -/

open Finset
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

namespace E19ERT

/-- Cut-based connectedness of the intersection graph on a finite family of blocks `G`. -/
def Conn {n : ℕ} (G : Finset (Finset (Fin n))) : Prop :=
  ∀ X ⊆ G, X.Nonempty → (G \ X).Nonempty →
    ∃ x ∈ X, ∃ y ∈ G \ X, (x ∩ y).Nonempty

/-- `k`-step BFS reachability from `y` inside `G`. -/
def reach {n : ℕ} (G : Finset (Finset (Fin n))) (y : Finset (Fin n)) : ℕ → Finset (Finset (Fin n))
  | 0 => {y}
  | k + 1 =>
    let R := reach G y k
    R ∪ G.filter fun u => ∃ v ∈ R, (u ∩ v).Nonempty

private lemma reach_sub {n : ℕ} {G : Finset (Finset (Fin n))} {y : Finset (Fin n)} (hy : y ∈ G) :
    ∀ k, reach G y k ⊆ G
  | 0 => Finset.singleton_subset_iff.mpr hy
  | k + 1 => Finset.union_subset (reach_sub hy k) (Finset.filter_subset _ _)

private lemma reach_mono {n : ℕ} {G : Finset (Finset (Fin n))} {y : Finset (Fin n)} :
    ∀ k, reach G y k ⊆ reach G y (k + 1)
  | _ => Finset.subset_union_left

private lemma reach_mono_le {n : ℕ} {G : Finset (Finset (Fin n))} {y : Finset (Fin n)}
    {j k : ℕ} (h : j ≤ k) : reach G y j ⊆ reach G y k := by
  induction h with
  | refl => exact Subset.refl _
  | step _ ih => exact ih.trans (reach_mono _)

private lemma mem_reach_self {n : ℕ} {G : Finset (Finset (Fin n))} {y : Finset (Fin n)} :
    ∀ k, y ∈ reach G y k
  | 0 => Finset.mem_singleton_self y
  | k + 1 => Finset.mem_union_left _ (mem_reach_self k)

private lemma reach_step_mem {n : ℕ} {G : Finset (Finset (Fin n))} {y u v : Finset (Fin n)}
    {k : ℕ} (hu : u ∈ G) (hv : v ∈ reach G y k) (hmeet : (u ∩ v).Nonempty) :
    u ∈ reach G y (k + 1) :=
  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, v, hv, hmeet⟩)

private lemma reach_card_full {n : ℕ} {G : Finset (Finset (Fin n))} {y : Finset (Fin n)}
    (hy : y ∈ G) (hconn : Conn G) : reach G y G.card = G := by
  -- Show by induction on k that either reach G y k = G or k + 1 ≤ (reach G y k).card
  have hgrow : ∀ k, reach G y k = G ∨ k + 1 ≤ (reach G y k).card := by
    intro k
    induction k with
    | zero => exact Or.inr (by simp [reach])
    | succ k ih =>
      rcases ih with hfull | hge
      · left; exact Finset.Subset.antisymm (reach_sub hy (k + 1)) (hfull.symm.subset.trans (reach_mono k))
      · by_cases heq : reach G y k = G
        · left; exact Finset.Subset.antisymm (reach_sub hy (k + 1)) (heq.symm.subset.trans (reach_mono k))
        · right
          have hsub := reach_sub hy k
          have hdiff : (G \ reach G y k).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
            exact heq (Finset.Subset.antisymm hsub hempty)
          obtain ⟨v, hvR, u, huD, hmeet⟩ := hconn (reach G y k) hsub ⟨y, mem_reach_self k⟩ hdiff
          obtain ⟨huG, huNR⟩ := Finset.mem_sdiff.mp huD
          have huR1 : u ∈ reach G y (k + 1) := reach_step_mem huG hvR (by rw [Finset.inter_comm]; exact hmeet)
          have hlt : (reach G y k).card < (reach G y (k + 1)).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨reach_mono k, fun h => huNR (h ▸ huR1)⟩)
          omega
  rcases hgrow G.card with hfull | hge
  · exact hfull
  · have hle := Finset.card_le_card (reach_sub hy G.card); omega

/-- Every connected graph `G` with `2 ≤ G.card` and `y ∈ G` has a non-cut vertex `z ∈ G.erase y`
such that `Conn (G.erase z)` and `z` has at least one neighbor in `G.erase z`. -/
private lemma exists_noncut_ne {n : ℕ} {G : Finset (Finset (Fin n))} {y : Finset (Fin n)}
    (hy : y ∈ G) (h2 : 2 ≤ G.card) (hconn : Conn G) :
    ∃ z ∈ G.erase y, Conn (G.erase z) ∧ ∃ w ∈ G.erase z, (z ∩ w).Nonempty := by
  have hex : ∀ u ∈ G, ∃ k, u ∈ reach G y k := fun u hu =>
    ⟨G.card, (reach_card_full hy hconn).symm ▸ hu⟩
  let dist (u : Finset (Fin n)) : ℕ := if h : u ∈ G then Nat.find (hex u h) else 0
  have hdist_mem : ∀ u (hu : u ∈ G), u ∈ reach G y (dist u) := fun u hu => by
    dsimp only [dist]; rw [dif_pos hu]; exact Nat.find_spec (hex u hu)
  have hdist_min : ∀ u (hu : u ∈ G) k, u ∈ reach G y k → dist u ≤ k := fun u hu k hk => by
    dsimp only [dist]; rw [dif_pos hu]; exact Nat.find_min' (hex u hu) hk
  have hdist_y : dist y = 0 := Nat.eq_zero_of_le_zero (hdist_min y hy 0 (mem_reach_self 0))
  obtain ⟨z, hzG, hz_max⟩ := Finset.exists_max_image G dist ⟨y, hy⟩
  have hz_ne_y : z ≠ y := by
    intro hzy
    obtain ⟨w, hwE⟩ := Finset.card_pos.mp (by have := Finset.card_erase_add_one hy; omega : 0 < (G.erase y).card)
    obtain ⟨hwy, hwG⟩ := Finset.mem_erase.mp hwE
    have hdw0 : dist w = 0 := by have := hz_max w hwG; rw [hzy, hdist_y] at this; omega
    have hw0 := hdist_mem w hwG
    rw [hdw0] at hw0; simp [reach] at hw0; exact hwy hw0
  have hdz_pos : 0 < dist z := by
    by_contra h0
    have hdz0 : dist z = 0 := by omega
    have hz0 := hdist_mem z hzG
    rw [hdz0] at hz0; simp [reach] at hz0; exact hz_ne_y hz0
  -- Every u ∈ G with dist u > 0 has a predecessor v ∈ G with dist v < dist u and (u ∩ v).Nonempty
  have hpred : ∀ u ∈ G, 0 < dist u → ∃ v ∈ G, dist v < dist u ∧ (u ∩ v).Nonempty := by
    intro u hu hpos
    have huR := hdist_mem u hu
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    rw [hm] at huR
    rcases Finset.mem_union.mp huR with hprev | hnew
    · have hle := hdist_min u hu m hprev; omega
    · obtain ⟨_, v, hvR, hmeet⟩ := Finset.mem_filter.mp hnew
      have hvG := reach_sub hy m hvR
      have hdv := hdist_min v hvG m hvR
      exact ⟨v, hvG, by omega, hmeet⟩
  obtain ⟨w, hwG, hdw_lt, hzw_meet⟩ := hpred z hzG hdz_pos
  have hw_ne_z : w ≠ z := fun h => by rw [h] at hdw_lt; omega
  refine ⟨z, Finset.mem_erase.mpr ⟨hz_ne_y, hzG⟩, ?_, w, Finset.mem_erase.mpr ⟨hw_ne_z, hwG⟩, hzw_meet⟩
  -- Prove Conn (G.erase z): every u ∈ G.erase z reaches y in G.erase z!
  have hreach_er : ∀ k, ∀ u ∈ G.erase z, dist u ≤ k → u ∈ reach (G.erase z) y k := by
    intro k
    induction k with
    | zero =>
      intro u hu hd0
      have huG := (Finset.mem_erase.mp hu).2
      have hdu0 : dist u = 0 := by omega
      have hu0 := hdist_mem u huG
      rw [hdu0] at hu0; simp [reach] at hu0; subst hu0; exact mem_reach_self 0
    | succ k ih =>
      intro u hu hle
      by_cases hdu0 : dist u = 0
      · exact reach_mono k (ih u hu (by omega))
      · obtain ⟨v, hvG, hdv_lt, huv⟩ := hpred u (Finset.mem_erase.mp hu).2 (by omega)
        have hv_ne_z : v ≠ z := fun h => by
          have := hz_max u (Finset.mem_erase.mp hu).2; rw [h] at hdv_lt; omega
        have hvE : v ∈ G.erase z := Finset.mem_erase.mpr ⟨hv_ne_z, hvG⟩
        exact reach_step_mem hu (ih v hvE (by omega)) huv
  intro X hXsub hXne hDne
  have hyE : y ∈ G.erase z := Finset.mem_erase.mpr ⟨hz_ne_y.symm, hy⟩
  -- Either y ∈ X or y ∈ (G.erase z) \ X; pick a vertex on the other side and follow reach_er
  have hcross : ∀ A B : Finset (Finset (Fin n)), A ⊆ G.erase z → B = (G.erase z) \ A →
      y ∈ A → B.Nonempty → ∃ a ∈ A, ∃ b ∈ B, (a ∩ b).Nonempty := by
    intro A B hA hB hyA hBne
    by_contra hno; push Not at hno
    have hstep : ∀ k, reach (G.erase z) y k ⊆ A := by
      intro k
      induction k with
      | zero => exact Finset.singleton_subset_iff.mpr hyA
      | succ k ih =>
        intro u hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact ih h1
        · obtain ⟨huE, v, hvR, huv⟩ := Finset.mem_filter.mp h2
          by_contra huNA
          have huB : u ∈ B := by rw [hB]; exact Finset.mem_sdiff.mpr ⟨huE, huNA⟩
          exact huv.ne_empty (by rw [Finset.inter_comm]; exact hno v (ih hvR) u huB)
    obtain ⟨b, hbB⟩ := hBne
    have hbE : b ∈ G.erase z := by rw [hB] at hbB; exact (Finset.mem_sdiff.mp hbB).1
    have hbA : b ∈ A := hstep (dist b) (hreach_er (dist b) b hbE le_rfl)
    rw [hB] at hbB; exact (Finset.mem_sdiff.mp hbB).2 hbA
  by_cases hyX : y ∈ X
  · exact hcross X ((G.erase z) \ X) hXsub rfl hyX hDne
  · have hyD : y ∈ (G.erase z) \ X := Finset.mem_sdiff.mpr ⟨hyE, hyX⟩
    have hDsub : (G.erase z) \ X ⊆ G.erase z := Finset.sdiff_subset
    have hXeq : X = (G.erase z) \ ((G.erase z) \ X) := by
      ext u; simp only [Finset.mem_sdiff]
      exact ⟨fun h => ⟨hXsub h, fun ⟨_, hn⟩ => hn h⟩, fun ⟨hu, hn⟩ => by by_contra h; exact hn ⟨hu, h⟩⟩
    obtain ⟨b, hbD, a, haX, hmeet⟩ := hcross ((G.erase z) \ X) X hDsub hXeq hyD hXne
    exact ⟨a, haX, b, hbD, by rw [Finset.inter_comm]; exact hmeet⟩

/-- Connected graph with `deg_G(u) ≤ |L u|` everywhere and strict slack `deg_G(y) < |L y|` at one vertex `y ∈ G`
is `L`-list-colorable! -/
theorem connected_one_slack_list_color {n : ℕ} :
    ∀ (m : ℕ) (G : Finset (Finset (Fin n))) (L : Finset (Fin n) → Finset (Fin n)) (y : Finset (Fin n)),
      G.card = m → y ∈ G → Conn G →
      (∀ u ∈ G, ((G.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L u).card) →
      ((G.erase y).filter fun v => (y ∩ v).Nonempty).card < (L y).card →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ u ∈ G, c u ∈ L u) ∧
        (∀ u ∈ G, ∀ v ∈ G, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
  intro m
  induction m with
  | zero => intro G _ y h0 hy; have := Finset.card_pos.mpr ⟨y, hy⟩; omega
  | succ m ih =>
    intro G L y hcard hy hconn hle hlt
    by_cases hm0 : m = 0
    · subst hm0
      have hG1 : G = {y} := by
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
        rw [hu] at hy; rw [Finset.mem_singleton.mp hy]; exact hu
      obtain ⟨cy, hcy⟩ := Finset.card_pos.mp (by omega : 0 < (L y).card)
      refine ⟨fun _ => cy, ?_, ?_⟩
      · intro u hu; rw [hG1, Finset.mem_singleton] at hu; subst hu; exact hcy
      · intro u hu v hv huv; rw [hG1, Finset.mem_singleton] at hu hv; exact (huv (hu.trans hv.symm)).elim
    · have h2 : 2 ≤ G.card := by omega
      obtain ⟨z, hzE, hconn_er, w, hwE, hzw⟩ := exists_noncut_ne hy h2 hconn
      obtain ⟨hzy, hzG⟩ := Finset.mem_erase.mp hzE
      have hdz_pos : 0 < ((G.erase z).filter fun v => (z ∩ v).Nonempty).card :=
        Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwE, hzw⟩⟩
      have hLz_pos : 0 < (L z).card := lt_of_lt_of_le hdz_pos (hle z hzG)
      obtain ⟨cz, hcz⟩ := Finset.card_pos.mp hLz_pos
      let L' (u : Finset (Fin n)) : Finset (Fin n) :=
        if (u ∩ z).Nonempty then (L u).erase cz else L u
      have hdeg_step : ∀ u ∈ G.erase z,
          (((G.erase z).erase u).filter fun v => (u ∩ v).Nonempty).card +
            (if (u ∩ z).Nonempty then 1 else 0) =
          ((G.erase u).filter fun v => (u ∩ v).Nonempty).card := by
        intro u hu
        have huz : u ≠ z := (Finset.mem_erase.mp hu).1
        have hzEu : z ∈ G.erase u := Finset.mem_erase.mpr ⟨huz.symm, hzG⟩
        by_cases hmeet : (u ∩ z).Nonempty
        · rw [if_pos hmeet]
          have hmem : z ∈ (G.erase u).filter fun v => (u ∩ v).Nonempty := Finset.mem_filter.mpr ⟨hzEu, hmeet⟩
          have heq : ((G.erase z).erase u).filter (fun v => (u ∩ v).Nonempty) =
              ((G.erase u).filter fun v => (u ∩ v).Nonempty).erase z := by
            ext v; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq]; exact Finset.card_erase_add_one hmem
        · rw [if_neg hmeet, Nat.add_zero]
          congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hvu, _, hvG⟩, huv⟩; exact ⟨⟨hvu, hvG⟩, huv⟩
          · rintro ⟨⟨hvu, hvG⟩, huv⟩
            exact ⟨⟨hvu, fun hvz => hmeet (hvz ▸ huv), hvG⟩, huv⟩
      have hL'_card : ∀ u, (L u).card ≤ (L' u).card + (if (u ∩ z).Nonempty then 1 else 0) := fun u => by
        dsimp only [L']
        by_cases hmeet : (u ∩ z).Nonempty
        · rw [if_pos hmeet, if_pos hmeet]
          by_cases hc : cz ∈ L u
          · have := Finset.card_erase_add_one hc; omega
          · rw [Finset.erase_eq_of_notMem hc]; omega
        · rw [if_neg hmeet, if_neg hmeet]; omega
      have hyE : y ∈ G.erase z := Finset.mem_erase.mpr ⟨hzy.symm, hy⟩
      have hcard_er : (G.erase z).card = m := by have := Finset.card_erase_add_one hzG; omega
      have hle' : ∀ u ∈ G.erase z, (((G.erase z).erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L' u).card := fun u hu => by
        have h1 := hdeg_step u hu; have h2 := hL'_card u; have h3 := hle u (Finset.mem_erase.mp hu).2; omega
      have hlt' : (((G.erase z).erase y).filter fun v => (y ∩ v).Nonempty).card < (L' y).card := by
        have h1 := hdeg_step y hyE; have h2 := hL'_card y; omega
      obtain ⟨c', hc'L, hc'p⟩ := ih (G.erase z) L' y hcard_er hyE hconn_er hle' hlt'
      refine ⟨fun u => if u = z then cz else c' u, ?_, ?_⟩
      · intro u hu; dsimp only
        by_cases huz : u = z
        · subst huz; rw [if_pos rfl]; exact hcz
        · rw [if_neg huz]
          have hc := hc'L u (Finset.mem_erase.mpr ⟨huz, hu⟩)
          dsimp only [L'] at hc
          split_ifs at hc
          · exact Finset.erase_subset _ _ hc
          · exact hc
      · intro u hu v hv huv hmeet heq; dsimp only at heq
        by_cases huz : u = z <;> by_cases hvz : v = z
        · exact huv (huz.trans hvz.symm)
        · subst huz; rw [if_pos rfl, if_neg hvz] at heq
          have hc := hc'L v (Finset.mem_erase.mpr ⟨hvz, hv⟩)
          dsimp only [L'] at hc
          rw [if_pos (by rw [Finset.inter_comm]; exact hmeet)] at hc
          exact (Finset.mem_erase.mp hc).1 heq.symm
        · subst hvz; rw [if_neg huz, if_pos rfl] at heq
          have hc := hc'L u (Finset.mem_erase.mpr ⟨huz, hu⟩)
          dsimp only [L'] at hc
          rw [if_pos hmeet] at hc
          exact (Finset.mem_erase.mp hc).1 heq
        · rw [if_neg huz, if_neg hvz] at heq
          exact hc'p u (Finset.mem_erase.mpr ⟨huz, hu⟩) v (Finset.mem_erase.mpr ⟨hvz, hv⟩) huv hmeet heq

/-- **Different-List Non-Cut Edge Theorem**:
If `∀ u ∈ G, deg_G(u) ≤ |L u|` and there is an edge `(x, y)` with `c ∈ L x \ L y` and `Conn (G.erase x)`,
then `G` is `L`-list-colorable! -/
theorem degree_list_color_of_diff_list_noncut {n : ℕ}
    {G : Finset (Finset (Fin n))} {L : Finset (Fin n) → Finset (Fin n)}
    (hle : ∀ u ∈ G, ((G.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L u).card)
    {x y : Finset (Fin n)} (hx : x ∈ G) (hy : y ∈ G) (hxy : x ≠ y) (hmeet : (x ∩ y).Nonempty)
    {cx : Fin n} (hcx : cx ∈ L x) (hcy : cx ∉ L y) (hconn : Conn (G.erase x)) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ u ∈ G, c u ∈ L u) ∧
      (∀ u ∈ G, ∀ v ∈ G, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
  let L' (u : Finset (Fin n)) : Finset (Fin n) := if (u ∩ x).Nonempty then (L u).erase cx else L u
  have hdeg_step : ∀ u ∈ G.erase x,
      (((G.erase x).erase u).filter fun v => (u ∩ v).Nonempty).card +
        (if (u ∩ x).Nonempty then 1 else 0) =
      ((G.erase u).filter fun v => (u ∩ v).Nonempty).card := by
    intro u hu
    have hux : u ≠ x := (Finset.mem_erase.mp hu).1
    have hxEu : x ∈ G.erase u := Finset.mem_erase.mpr ⟨hux.symm, hx⟩
    by_cases hm : (u ∩ x).Nonempty
    · rw [if_pos hm]
      have hmem : x ∈ (G.erase u).filter fun v => (u ∩ v).Nonempty := Finset.mem_filter.mpr ⟨hxEu, hm⟩
      have heq : ((G.erase x).erase u).filter (fun v => (u ∩ v).Nonempty) =
          ((G.erase u).filter fun v => (u ∩ v).Nonempty).erase x := by
        ext v; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq]; exact Finset.card_erase_add_one hmem
    · rw [if_neg hm, Nat.add_zero]
      congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨hvu, _, hvG⟩, huv⟩ => ⟨⟨hvu, hvG⟩, huv⟩,
             fun ⟨⟨hvu, hvG⟩, huv⟩ => ⟨⟨hvu, fun hvx => hm (hvx ▸ huv), hvG⟩, huv⟩⟩
  have hL'_card : ∀ u, (L u).card ≤ (L' u).card + (if (u ∩ x).Nonempty then 1 else 0) := fun u => by
    dsimp only [L']; by_cases hm : (u ∩ x).Nonempty
    · rw [if_pos hm, if_pos hm]
      by_cases hc : cx ∈ L u
      · have := Finset.card_erase_add_one hc; omega
      · rw [Finset.erase_eq_of_notMem hc]; omega
    · rw [if_neg hm, if_neg hm]; omega
  have hyE : y ∈ G.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hLy_eq : L' y = L y := by
    dsimp only [L']; rw [if_pos (by rw [Finset.inter_comm]; exact hmeet), Finset.erase_eq_of_notMem hcy]
  have hle' : ∀ u ∈ G.erase x, (((G.erase x).erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L' u).card := fun u hu => by
    have h1 := hdeg_step u hu; have h2 := hL'_card u; have h3 := hle u (Finset.mem_erase.mp hu).2; omega
  have hlt' : (((G.erase x).erase y).filter fun v => (y ∩ v).Nonempty).card < (L' y).card := by
    have h1 := hdeg_step y hyE
    rw [if_pos (by rw [Finset.inter_comm]; exact hmeet)] at h1
    have h3 := hle y hy; rw [hLy_eq]; omega
  obtain ⟨c', hc'L, hc'p⟩ := connected_one_slack_list_color (G.erase x).card (G.erase x) L' y rfl hyE hconn hle' hlt'
  refine ⟨fun u => if u = x then cx else c' u, ?_, ?_⟩
  · intro u hu; dsimp only
    by_cases hux : u = x
    · subst hux; rw [if_pos rfl]; exact hcx
    · rw [if_neg hux]; have hc := hc'L u (Finset.mem_erase.mpr ⟨hux, hu⟩)
      dsimp only [L'] at hc; split_ifs at hc; exact Finset.erase_subset _ _ hc; exact hc
  · intro u hu v hv huv hm heq; dsimp only at heq
    by_cases hux : u = x <;> by_cases hvx : v = x
    · exact huv (hux.trans hvx.symm)
    · subst hux; rw [if_pos rfl, if_neg hvx] at heq
      have hc := hc'L v (Finset.mem_erase.mpr ⟨hvx, hv⟩)
      dsimp only [L'] at hc; rw [if_pos (by rw [Finset.inter_comm]; exact hm)] at hc
      exact (Finset.mem_erase.mp hc).1 heq.symm
    · subst hvx; rw [if_neg hux, if_pos rfl] at heq
      have hc := hc'L u (Finset.mem_erase.mpr ⟨hux, hu⟩)
      dsimp only [L'] at hc; rw [if_pos hm] at hc
      exact (Finset.mem_erase.mp hc).1 heq
    · rw [if_neg hux, if_neg hvx] at heq
      exact hc'p u (Finset.mem_erase.mpr ⟨hux, hu⟩) v (Finset.mem_erase.mpr ⟨hvx, hv⟩) huv hm heq

/-- **2-Connected Cherry Theorem (Erdős-Rubin-Taylor Degree-Choosability)**:
If `∀ z ∈ G, deg_G(z) ≤ |L z|` and `{u, v, w} ⊆ G` is a 2-connected cherry
(`(u ∩ v).Nonempty`, `(v ∩ w).Nonempty`, `Disjoint u w`, `Conn ((G.erase u).erase w)`, `Conn (G.erase v)`),
then `G` is `L`-list-colorable for ANY lists `L`! -/
theorem degree_list_color_of_cherry_2conn {n : ℕ}
    {G : Finset (Finset (Fin n))} {L : Finset (Fin n) → Finset (Fin n)}
    (hle : ∀ z ∈ G, ((G.erase z).filter fun t => (z ∩ t).Nonempty).card ≤ (L z).card)
    {u v w : Finset (Fin n)} (hu : u ∈ G) (hv : v ∈ G) (hw : w ∈ G)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hmuv : (u ∩ v).Nonempty) (hmvw : (v ∩ w).Nonempty) (hduw : Disjoint u w)
    (hconn_uw : Conn ((G.erase u).erase w)) (hconn_v : Conn (G.erase v)) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ z ∈ G, c z ∈ L z) ∧
      (∀ x ∈ G, ∀ y ∈ G, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y) := by
  by_cases hcommon : (L u ∩ L w).Nonempty
  · obtain ⟨c0, hc0⟩ := hcommon
    obtain ⟨hc0u, hc0w⟩ := Finset.mem_inter.mp hc0
    let G' := (G.erase u).erase w
    let L' (z : Finset (Fin n)) : Finset (Fin n) :=
      if (z ∩ u).Nonempty ∨ (z ∩ w).Nonempty then (L z).erase c0 else L z
    have hdeg_drop : ∀ z ∈ G',
        ((G'.erase z).filter fun t => (z ∩ t).Nonempty).card +
          (if (z ∩ u).Nonempty then 1 else 0) + (if (z ∩ w).Nonempty then 1 else 0) =
        ((G.erase z).filter fun t => (z ∩ t).Nonempty).card := by
      intro z hz
      obtain ⟨hzw, hz1⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzu, hzG⟩ := Finset.mem_erase.mp hz1
      let N := (G.erase z).filter fun t => (z ∩ t).Nonempty
      let N' := (G'.erase z).filter fun t => (z ∩ t).Nonempty
      have hsub : N' ⊆ N := fun t ht => by
        obtain ⟨htE, hmt⟩ := Finset.mem_filter.mp ht
        obtain ⟨htz, htG'⟩ := Finset.mem_erase.mp htE
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨htz, (Finset.mem_erase.mp (Finset.mem_erase.mp htG').2).2⟩, hmt⟩
      have hsd : (N \ N').card = (if (z ∩ u).Nonempty then 1 else 0) + (if (z ∩ w).Nonempty then 1 else 0) := by
        have heq : N \ N' = ({u, w} : Finset _).filter fun t => (z ∩ t).Nonempty := by
          ext t; simp only [N, N', G', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨⟨htz, htG⟩, hmt⟩, hnot⟩
            refine ⟨?_, hmt⟩
            by_contra hnuw; push Not at hnuw
            exact hnot ⟨⟨htz, hnuw.2, hnuw.1, htG⟩, hmt⟩
          · rintro ⟨rfl | rfl, hmt⟩
            · exact ⟨⟨⟨hzu.symm, hu⟩, hmt⟩, fun h => h.1.2.2.1 rfl⟩
            · exact ⟨⟨⟨hzw.symm, hw⟩, hmt⟩, fun h => h.1.2.1 rfl⟩
        rw [heq]
        by_cases h1 : (z ∩ u).Nonempty <;> by_cases h2 : (z ∩ w).Nonempty
        · rw [if_pos h1, if_pos h2]
          have : ({u, w} : Finset _).filter (fun t => (z ∩ t).Nonempty) = {u, w} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
          rw [this, Finset.card_pair huw]
        · rw [if_pos h1, if_neg h2]
          have : ({u, w} : Finset _).filter (fun t => (z ∩ t).Nonempty) = {u} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hm⟩ => h.resolve_right (fun hw' => h2 (hw' ▸ hm)), fun h => ⟨Or.inl h, h ▸ h1⟩⟩
          rw [this, Finset.card_singleton]
        · rw [if_neg h1, if_pos h2]
          have : ({u, w} : Finset _).filter (fun t => (z ∩ t).Nonempty) = {w} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hm⟩ => h.resolve_left (fun hu' => h1 (hu' ▸ hm)), fun h => ⟨Or.inr h, h ▸ h2⟩⟩
          rw [this, Finset.card_singleton]
        · rw [if_neg h1, if_neg h2]
          have : ({u, w} : Finset _).filter (fun t => (z ∩ t).Nonempty) = ∅ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl | rfl, hm⟩; exact h1 hm; exact h2 hm
          rw [this, Finset.card_empty]
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      dsimp only [N, N'] at hadd hsd; omega
    have hL'_card : ∀ z, (L z).card ≤ (L' z).card + (if (z ∩ u).Nonempty ∨ (z ∩ w).Nonempty then 1 else 0) := fun z => by
      dsimp only [L']; by_cases hm : (z ∩ u).Nonempty ∨ (z ∩ w).Nonempty
      · rw [if_pos hm, if_pos hm]
        by_cases hc : c0 ∈ L z
        · have := Finset.card_erase_add_one hc; omega
        · rw [Finset.erase_eq_of_notMem hc]; omega
      · rw [if_neg hm, if_neg hm]; omega
    have hvG' : v ∈ G' := Finset.mem_erase.mpr ⟨hvw, Finset.mem_erase.mpr ⟨huv.symm, hv⟩⟩
    have hle' : ∀ z ∈ G', ((G'.erase z).filter fun t => (z ∩ t).Nonempty).card ≤ (L' z).card := fun z hz => by
      have h1 := hdeg_drop z hz; have h2 := hL'_card z
      have h3 := hle z (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
      by_cases a : (z ∩ u).Nonempty <;> by_cases b : (z ∩ w).Nonempty <;> simp [a, b] at h1 h2 <;> omega
    have hlt' : ((G'.erase v).filter fun t => (v ∩ t).Nonempty).card < (L' v).card := by
      have h1 := hdeg_drop v hvG'; have h2 := hL'_card v; have h3 := hle v hv
      have hm1 : (v ∩ u).Nonempty := by rw [Finset.inter_comm]; exact hmuv
      simp [hm1, hmvw] at h1 h2; omega
    obtain ⟨c', hc'L, hc'p⟩ := connected_one_slack_list_color G'.card G' L' v rfl hvG' hconn_uw hle' hlt'
    refine ⟨fun z => if z = u ∨ z = w then c0 else c' z, ?_, ?_⟩
    · intro z hz; dsimp only
      by_cases hzuw : z = u ∨ z = w
      · rw [if_pos hzuw]; rcases hzuw with rfl | rfl; exact hc0u; exact hc0w
      · rw [if_neg hzuw]; push Not at hzuw
        have hc := hc'L z (Finset.mem_erase.mpr ⟨hzuw.2, Finset.mem_erase.mpr ⟨hzuw.1, hz⟩⟩)
        dsimp only [L'] at hc; split_ifs at hc; exact Finset.erase_subset _ _ hc; exact hc
    · intro x hx y hy hxy hm heq; dsimp only at heq
      by_cases hxuw : x = u ∨ x = w <;> by_cases hyuw : y = u ∨ y = w
      · rcases hxuw with rfl | rfl <;> rcases hyuw with rfl | rfl
        · exact hxy rfl
        · exact hm.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hduw)
        · exact hm.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hduw.symm)
        · exact hxy rfl
      · rw [if_pos hxuw, if_neg hyuw] at heq; push Not at hyuw
        have hc := hc'L y (Finset.mem_erase.mpr ⟨hyuw.2, Finset.mem_erase.mpr ⟨hyuw.1, hy⟩⟩)
        dsimp only [L'] at hc
        have hmy : (y ∩ u).Nonempty ∨ (y ∩ w).Nonempty := by
          rcases hxuw with rfl | rfl
          · exact Or.inl (by rw [Finset.inter_comm]; exact hm)
          · exact Or.inr (by rw [Finset.inter_comm]; exact hm)
        rw [if_pos hmy] at hc; exact (Finset.mem_erase.mp hc).1 heq.symm
      · rw [if_neg hxuw, if_pos hyuw] at heq; push Not at hxuw
        have hc := hc'L x (Finset.mem_erase.mpr ⟨hxuw.2, Finset.mem_erase.mpr ⟨hxuw.1, hx⟩⟩)
        dsimp only [L'] at hc
        have hmx : (x ∩ u).Nonempty ∨ (x ∩ w).Nonempty := by
          rcases hyuw with rfl | rfl; exact Or.inl hm; exact Or.inr hm
        rw [if_pos hmx] at hc; exact (Finset.mem_erase.mp hc).1 heq
      · rw [if_neg hxuw, if_neg hyuw] at heq; push Not at hxuw hyuw
        exact hc'p x (Finset.mem_erase.mpr ⟨hxuw.2, Finset.mem_erase.mpr ⟨hxuw.1, hx⟩⟩)
          y (Finset.mem_erase.mpr ⟨hyuw.2, Finset.mem_erase.mpr ⟨hyuw.1, hy⟩⟩) hxy hm heq
  · -- L u ∩ L w = ∅! Pick cw ∈ L w (nonempty since v is adjacent to w!).
    have hdw_pos : 0 < ((G.erase w).filter fun t => (w ∩ t).Nonempty).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvw, hv⟩, by rw [Finset.inter_comm]; exact hmvw⟩⟩
    obtain ⟨cw, hcw⟩ := Finset.card_pos.mp (lt_of_lt_of_le hdw_pos (hle w hw))
    by_cases hcwv : cw ∈ L v
    · have hcwu : cw ∉ L u := fun h => hcommon ⟨cw, Finset.mem_inter.mpr ⟨h, hcw⟩⟩
      exact degree_list_color_of_diff_list_noncut hle hv hu huv.symm (by rw [Finset.inter_comm]; exact hmuv) hcwv hcwu hconn_v
    · -- cw ∈ L w \ L v, and G.erase w is connected (since (G.erase u).erase w is connected, contains v, and u meets v)!
      have hconn_w : Conn (G.erase w) := by
        intro X hXsub hXne hDne
        by_cases huX : u ∈ X
        · by_cases hX1 : X = {u}
          · subst hX1
            have hvD : v ∈ (G.erase w) \ {u} := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvw, hv⟩, by simp [huv.symm]⟩
            exact ⟨u, Finset.mem_singleton_self u, v, hvD, hmuv⟩
          · have hX'ne : (X.erase u).Nonempty := by
              obtain ⟨a, haX, hau⟩ : ∃ a ∈ X, a ≠ u := by
                by_contra hno; push Not at hno
                exact hX1 (Finset.Subset.antisymm (fun a ha => Finset.mem_singleton.mpr (hno a ha))
                  (Finset.singleton_subset_iff.mpr huX))
              exact ⟨a, Finset.mem_erase.mpr ⟨hau, haX⟩⟩
            have hX'sub : X.erase u ⊆ (G.erase u).erase w := fun a ha => by
              obtain ⟨hau, haX⟩ := Finset.mem_erase.mp ha
              obtain ⟨haw, haG⟩ := Finset.mem_erase.mp (hXsub haX)
              exact Finset.mem_erase.mpr ⟨haw, Finset.mem_erase.mpr ⟨hau, haG⟩⟩
            have hD'eq : ((G.erase u).erase w) \ (X.erase u) = (G.erase w) \ X := by
              ext a; simp only [Finset.mem_sdiff, Finset.mem_erase]
              constructor
              · rintro ⟨⟨haw, hau, haG⟩, hna⟩; exact ⟨⟨haw, haG⟩, fun haX => hna ⟨hau, haX⟩⟩
              · rintro ⟨⟨haw, haG⟩, hna⟩
                exact ⟨⟨haw, fun hau => hna (hau ▸ huX), haG⟩, fun ⟨_, haX⟩ => hna haX⟩
            obtain ⟨x, hx', y, hy', hm⟩ := hconn_uw (X.erase u) hX'sub hX'ne (hD'eq.symm ▸ hDne)
            exact ⟨x, (Finset.mem_erase.mp hx').2, y, hD'eq ▸ hy', hm⟩
        · by_cases hD1 : (G.erase w) \ X = {u}
          · have hvX : v ∈ X := by
              by_contra hvNX
              have hvD : v ∈ (G.erase w) \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvw, hv⟩, hvNX⟩
              rw [hD1, Finset.mem_singleton] at hvD; exact huv hvD.symm
            exact ⟨v, hvX, u, hD1.symm ▸ Finset.mem_singleton_self u, by rw [Finset.inter_comm]; exact hmuv⟩
          · have hX'sub : X ⊆ (G.erase u).erase w := fun a ha => by
              obtain ⟨haw, haG⟩ := Finset.mem_erase.mp (hXsub ha)
              exact Finset.mem_erase.mpr ⟨haw, Finset.mem_erase.mpr ⟨fun hau => huX (hau ▸ ha), haG⟩⟩
            have hD'eq : ((G.erase u).erase w) \ X = ((G.erase w) \ X).erase u := by
              ext a; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
            have hD'ne : (((G.erase w) \ X).erase u).Nonempty := by
              obtain ⟨a, haD, hau⟩ : ∃ a ∈ (G.erase w) \ X, a ≠ u := by
                by_contra hno; push Not at hno
                have huD : u ∈ (G.erase w) \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huw, hu⟩, huX⟩
                exact hD1 (Finset.Subset.antisymm (fun a ha => Finset.mem_singleton.mpr (hno a ha))
                  (Finset.singleton_subset_iff.mpr huD))
              exact ⟨a, Finset.mem_erase.mpr ⟨hau, haD⟩⟩
            obtain ⟨x, hxX, y, hyD', hm⟩ := hconn_uw X hX'sub hXne (hD'eq.symm ▸ hD'ne)
            exact ⟨x, hxX, y, (Finset.mem_erase.mp (hD'eq ▸ hyD')).2, hm⟩
      exact degree_list_color_of_diff_list_noncut hle hw hv hvw.symm (by rw [Finset.inter_comm]; exact hmvw) hcw hcwv hconn_w

end E19ERT

namespace E19TargetBWave9

open Finset E19AlonTarsi E19ERT
open scoped Classical

/-- Exact-`cLU` High-Slack greedy peeling of `G2 \ G0` onto an already-colored core `G0 ⊆ G2`. -/
private theorem peel_G2_onto_G0 {n : ℕ}
    (LU G0 G2 : Finset (Finset (Fin n))) (hG0 : G0 ⊆ G2)
    (γb : Fin n) (cLU c0 : Finset (Fin n) → Fin n)
    (hc0_b : ∀ e ∈ G0, c0 e ≠ γb)
    (hc0_p : ∀ e ∈ G0, ∀ f ∈ G0, e ≠ f → (e ∩ f).Nonempty → c0 e ≠ c0 f)
    (hc0_LU : ∀ e ∈ G0, ∀ a ∈ LU, (e ∩ a).Nonempty → c0 e ≠ cLU a)
    (hpeel : ∀ S ⊆ G2 \ G0, S.Nonempty →
      ∃ e ∈ S, (((G0 ∪ S).erase e).filter fun f => (e ∩ f).Nonempty).card +
        (((LU.filter fun a => (e ∩ a).Nonempty).image cLU).erase γb).card < n - 1) :
    ∃ c2 : Finset (Fin n) → Fin n,
      (∀ e ∈ G2, c2 e ≠ γb) ∧
      (∀ e ∈ G2, ∀ f ∈ G2, e ≠ f → (e ∩ f).Nonempty → c2 e ≠ c2 f) ∧
      (∀ e ∈ G2, ∀ a ∈ LU, (e ∩ a).Nonempty → c2 e ≠ cLU a) := by
  classical
  have hind : ∀ k : ℕ, ∀ S ⊆ G2 \ G0, S.card = k →
      ∃ cS : Finset (Fin n) → Fin n,
        (∀ e ∈ G0 ∪ S, cS e ≠ γb) ∧
        (∀ e ∈ G0 ∪ S, ∀ f ∈ G0 ∪ S, e ≠ f → (e ∩ f).Nonempty → cS e ≠ cS f) ∧
        (∀ e ∈ G0 ∪ S, ∀ a ∈ LU, (e ∩ a).Nonempty → cS e ≠ cLU a) := by
    intro k
    induction k with
    | zero =>
      intro S _ hk
      have hSe : S = ∅ := Finset.card_eq_zero.mp hk
      subst hSe; rw [Finset.union_empty]; exact ⟨c0, hc0_b, hc0_p, hc0_LU⟩
    | succ k ih =>
      intro S hSsub hScard
      obtain ⟨e, heS, hlt⟩ := hpeel S hSsub (Finset.card_pos.mp (by omega))
      have heNG0 : e ∉ G0 := (Finset.mem_sdiff.mp (hSsub heS)).2
      have hSer_sub : S.erase e ⊆ G2 \ G0 := (Finset.erase_subset _ _).trans hSsub
      have hSer_card : (S.erase e).card = k := by have := Finset.card_erase_add_one heS; omega
      obtain ⟨c', hc'_b, hc'_p, hc'_LU⟩ := ih (S.erase e) hSer_sub hSer_card
      have hU_eq : (G0 ∪ S).erase e = G0 ∪ S.erase e := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union]
        exact ⟨fun ⟨hxe, h⟩ => h.elim (fun hg => Or.inl hg) (fun hs => Or.inr ⟨hxe, hs⟩),
               fun h => h.elim (fun hg => ⟨fun h' => heNG0 (h' ▸ hg), Or.inl hg⟩)
                 (fun ⟨hxe, hs⟩ => ⟨hxe, Or.inr hs⟩)⟩
      let F := (((G0 ∪ S.erase e).filter fun f => (e ∩ f).Nonempty).image c' ∪
                ((LU.filter fun a => (e ∩ a).Nonempty).image cLU)).erase γb
      have hFsub : F ⊆ Finset.univ.erase γb := fun x hx =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
      have hFsub2 : F ⊆ (((G0 ∪ S.erase e).filter fun f => (e ∩ f).Nonempty).image c') ∪
          (((LU.filter fun a => (e ∩ a).Nonempty).image cLU).erase γb) := by
        intro x hx; obtain ⟨hxg, hxu⟩ := Finset.mem_erase.mp hx
        rcases Finset.mem_union.mp hxu with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxg, h2⟩)
      have hFcard : F.card ≤ (((G0 ∪ S).erase e).filter fun f => (e ∩ f).Nonempty).card +
          (((LU.filter fun a => (e ∩ a).Nonempty).image cLU).erase γb).card := by
        rw [hU_eq]
        exact (Finset.card_le_card hFsub2).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right Finset.card_image_le _))
      have hfree_pos : 0 < ((Finset.univ.erase γb) \ F).card := by
        rw [Finset.card_sdiff_of_subset hFsub, Finset.card_erase_of_mem (Finset.mem_univ γb),
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨ce, hce⟩ := Finset.card_pos.mp hfree_pos
      have hce_ne : ce ≠ γb := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hce).1).1
      have hce_notF : ce ∉ F := (Finset.mem_sdiff.mp hce).2
      refine ⟨fun x => if x = e then ce else c' x, ?_, ?_, ?_⟩
      · intro x hx; dsimp only
        by_cases hxe : x = e
        · subst hxe; rw [if_pos rfl]; exact hce_ne
        · rw [if_neg hxe]; exact hc'_b x (hU_eq ▸ Finset.mem_erase.mpr ⟨hxe, hx⟩)
      · intro x hx y hy hxy hmeet heq; dsimp only at heq
        by_cases hxe : x = e <;> by_cases hye : y = e
        · exact hxy (hxe.trans hye.symm)
        · have hy' : y ∈ G0 ∪ S.erase e := hU_eq ▸ Finset.mem_erase.mpr ⟨hye, hy⟩
          rw [if_pos hxe, if_neg hye] at heq; subst hxe
          exact hce_notF (Finset.mem_erase.mpr ⟨hce_ne, Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy', hmeet⟩, heq.symm⟩)⟩)
        · have hx' : x ∈ G0 ∪ S.erase e := hU_eq ▸ Finset.mem_erase.mpr ⟨hxe, hx⟩
          rw [if_neg hxe, if_pos hye] at heq; subst hye
          exact hce_notF (Finset.mem_erase.mpr ⟨hce_ne, Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx', by rw [Finset.inter_comm]; exact hmeet⟩, heq⟩)⟩)
        · rw [if_neg hxe, if_neg hye] at heq
          exact hc'_p x (hU_eq ▸ Finset.mem_erase.mpr ⟨hxe, hx⟩)
            y (hU_eq ▸ Finset.mem_erase.mpr ⟨hye, hy⟩) hxy hmeet heq
      · intro x hx a ha hmeet heq; dsimp only at heq
        by_cases hxe : x = e
        · subst hxe; rw [if_pos rfl] at heq
          exact hce_notF (Finset.mem_erase.mpr ⟨hce_ne, Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hmeet⟩, heq.symm⟩)⟩)
        · rw [if_neg hxe] at heq
          exact hc'_LU x (hU_eq ▸ Finset.mem_erase.mpr ⟨hxe, hx⟩) a ha hmeet heq
  obtain ⟨c2, h1, h2, h3⟩ := hind (G2 \ G0).card (G2 \ G0) Subset.rfl rfl
  rw [Finset.union_sdiff_of_subset hG0] at h1 h2 h3
  exact ⟨c2, h1, h2, h3⟩

/-- Color `Gat ⊆ G2` via Alon-Tarsi (`EE(A) ≠ EO(A)`), avoiding `γb`, `cLU(LU)`, and already-colored `G_prev ⊆ G2`. -/
private theorem color_Gat_avoiding {n : ℕ} (hn : 0 < n)
    (LU G_prev Gat : Finset (Finset (Fin n)))
    (γb : Fin n) (cLU c_prev : Finset (Fin n) → Fin n)
    (A : Finset (Finset (Fin n) × Finset (Fin n)))
    (hAsub : A ⊆ Gat ×ˢ Gat)
    (hAcov : ∀ x ∈ Gat, ∀ y ∈ Gat, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A)
    (hEE_EO :
      let Eul := A.powerset.filter fun H => ∀ v ∈ Gat, (H.filter fun e => e.1 = v).card = (H.filter fun e => e.2 = v).card
      (Eul.filter fun H => Even H.card).card ≠ (Eul.filter fun H => Odd H.card).card)
    (hout : ∀ e ∈ Gat,
      (A.filter fun f => f.1 = e).card +
      (G_prev.filter fun f => (e ∩ f).Nonempty).card +
      (((LU.filter fun a => (e ∩ a).Nonempty).image cLU).erase γb).card < n - 1) :
    ∃ cA : Finset (Fin n) → Fin n,
      (∀ e ∈ Gat, cA e ≠ γb) ∧
      (∀ a ∈ Gat, ∀ b ∈ Gat, a ≠ b → (a ∩ b).Nonempty → cA a ≠ cA b) ∧
      (∀ e ∈ Gat, ∀ f ∈ G_prev, (e ∩ f).Nonempty → cA e ≠ c_prev f) ∧
      (∀ e ∈ Gat, ∀ a ∈ LU, (e ∩ a).Nonempty → cA e ≠ cLU a) := by
  classical
  let lists (e : Finset (Fin n)) : Finset (Fin n) :=
    (Finset.univ.erase γb) \
      ((LU.filter fun a => (e ∩ a).Nonempty).image cLU ∪
       (G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev)
  have hlist : ∀ e ∈ Gat, (A.filter fun f => f.1 = e).card < (lists e).card := by
    intro e he
    let F := ((LU.filter fun a => (e ∩ a).Nonempty).image cLU ∪
              (G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev).erase γb
    have hset : lists e = (Finset.univ.erase γb) \ F := by
      ext x; simp only [lists, F, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ]; tauto
    have hsub : F ⊆ Finset.univ.erase γb := fun x hx =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    have hFsub : F ⊆ (((LU.filter fun a => (e ∩ a).Nonempty).image cLU).erase γb) ∪
        ((G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev) := by
      intro x hx; obtain ⟨hxg, hxu⟩ := Finset.mem_erase.mp hx
      rcases Finset.mem_union.mp hxu with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxg, h1⟩)
      · exact Finset.mem_union_right _ h2
    have hFcard : F.card ≤ (((LU.filter fun a => (e ∩ a).Nonempty).image cLU).erase γb).card +
        (G_prev.filter fun f => (e ∩ f).Nonempty).card :=
      (Finset.card_le_card hFsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_image_le _))
    have hlc : (lists e).card = (n - 1) - F.card := by
      rw [hset, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ γb),
        Finset.card_univ, Fintype.card_fin]
    have ho := hout e he; omega
  obtain ⟨cA, hcAL, hcAprop⟩ := alon_tarsi_list_coloring hn Gat A hAsub hAcov hEE_EO lists hlist
  refine ⟨cA, ?_, hcAprop, ?_, ?_⟩
  · intro e he; exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hcAL e he)).1).1
  · intro e he f hf hmeet heq
    have hnot := (Finset.mem_sdiff.mp (hcAL e he)).2
    exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hmeet⟩, heq.symm⟩))
  · intro e he a ha hmeet heq
    have hnot := (Finset.mem_sdiff.mp (hcAL e he)).2
    exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hmeet⟩, heq.symm⟩))

/-- Color `Gb ⊆ G2` via Erdős-Rubin-Taylor Degree-Choosability (2-Connected Cherry or Exact-List Different-List Non-Cut Edge),
avoiding `γb`, `cLU(LU)`, and already-colored `G_prev ⊆ G2`. -/
private theorem color_Gb_avoiding {n : ℕ}
    (LU G_prev Gb : Finset (Finset (Fin n)))
    (γb : Fin n) (cLU c_prev : Finset (Fin n) → Fin n)
    (hdeg : ∀ e ∈ Gb,
      ((Gb.erase e).filter fun f => (e ∩ f).Nonempty).card +
      (G_prev.filter fun f => (e ∩ f).Nonempty).card +
      (((LU.filter fun a => (e ∩ a).Nonempty).image cLU).erase γb).card ≤ n - 1)
    (hstruct : Gb = ∅ ∨
      (∃ u ∈ Gb, ∃ v ∈ Gb, ∃ w ∈ Gb, (u ∩ v).Nonempty ∧ (v ∩ w).Nonempty ∧ Disjoint u w ∧
        Conn ((Gb.erase u).erase w) ∧ Conn (Gb.erase v)) ∨
      (G_prev = ∅ ∧ ∃ x ∈ Gb, ∃ y ∈ Gb, (x ∩ y).Nonempty ∧
        ((((LU.filter fun a => (y ∩ a).Nonempty).image cLU).erase γb) \
         (((LU.filter fun a => (x ∩ a).Nonempty).image cLU).erase γb)).Nonempty ∧
        Conn (Gb.erase x))) :
    ∃ cB : Finset (Fin n) → Fin n,
      (∀ e ∈ Gb, cB e ≠ γb) ∧
      (∀ a ∈ Gb, ∀ b ∈ Gb, a ≠ b → (a ∩ b).Nonempty → cB a ≠ cB b) ∧
      (∀ e ∈ Gb, ∀ f ∈ G_prev, (e ∩ f).Nonempty → cB e ≠ c_prev f) ∧
      (∀ e ∈ Gb, ∀ a ∈ LU, (e ∩ a).Nonempty → cB e ≠ cLU a) := by
  classical
  let lists (e : Finset (Fin n)) : Finset (Fin n) :=
    (Finset.univ.erase γb) \
      ((LU.filter fun a => (e ∩ a).Nonempty).image cLU ∪
       (G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev)
  have hlist : ∀ e ∈ Gb, ((Gb.erase e).filter fun f => (e ∩ f).Nonempty).card ≤ (lists e).card := by
    intro e he
    let F := ((LU.filter fun a => (e ∩ a).Nonempty).image cLU ∪
              (G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev).erase γb
    have hset : lists e = (Finset.univ.erase γb) \ F := by
      ext x; simp only [lists, F, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ]; tauto
    have hsub : F ⊆ Finset.univ.erase γb := fun x hx =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    have hFsub : F ⊆ (((LU.filter fun a => (e ∩ a).Nonempty).image cLU).erase γb) ∪
        ((G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev) := by
      intro x hx; obtain ⟨hxg, hxu⟩ := Finset.mem_erase.mp hx
      rcases Finset.mem_union.mp hxu with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxg, h1⟩)
      · exact Finset.mem_union_right _ h2
    have hFcard : F.card ≤ (((LU.filter fun a => (e ∩ a).Nonempty).image cLU).erase γb).card +
        (G_prev.filter fun f => (e ∩ f).Nonempty).card :=
      (Finset.card_le_card hFsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_image_le _))
    have hlc : (lists e).card = (n - 1) - F.card := by
      rw [hset, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ γb),
        Finset.card_univ, Fintype.card_fin]
    have hd := hdeg e he; omega
  have hex : ∃ cB : Finset (Fin n) → Fin n,
      (∀ e ∈ Gb, cB e ∈ lists e) ∧
      (∀ a ∈ Gb, ∀ b ∈ Gb, a ≠ b → (a ∩ b).Nonempty → cB a ≠ cB b) := by
    rcases hstruct with rfl | ⟨u, hu, v, hv, w, hw, hmuv, hmvw, hduw, hc_uw, hc_v⟩ |
        ⟨hGp, x, hx, y, hy, hmxy, ⟨cx, hcx_diff⟩, hcx_conn⟩
    · exact ⟨fun _ => γb, by simp, by simp⟩
    · have huv : u ≠ v := fun h => by
        subst h; obtain ⟨z, hz⟩ := hmvw
        exact Finset.not_disjoint_iff.mpr ⟨z, (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩ hduw
      have hvw : v ≠ w := fun h => by
        subst h; obtain ⟨z, hz⟩ := hmuv
        exact Finset.not_disjoint_iff.mpr ⟨z, (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩ hduw
      have huw : u ≠ w := fun h => by
        subst h; obtain ⟨z, hz⟩ := hmuv
        exact Finset.not_disjoint_iff.mpr ⟨z, (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).1⟩ hduw
      exact degree_list_color_of_cherry_2conn hlist hu hv hw huv hvw huw hmuv hmvw hduw hc_uw hc_v
    · obtain ⟨hcy_in, hcx_not⟩ := Finset.mem_sdiff.mp hcx_diff
      have hxy : x ≠ y := fun h => by subst h; exact hcx_not hcy_in
      obtain ⟨hcxne, hcy_img⟩ := Finset.mem_erase.mp hcy_in
      have hcx_in : cx ∈ lists x := by
        subst hGp; simp only [lists, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, Finset.mem_union,
          Finset.mem_image, Finset.mem_filter, Finset.notMem_empty, false_and, exists_false, or_false]
        refine ⟨⟨hcxne, trivial⟩, ?_⟩
        intro hmem; exact hcx_not (Finset.mem_erase.mpr ⟨hcxne, Finset.mem_image.mpr (by
          rcases hmem with ⟨a, ⟨ha, hma⟩, hca⟩; exact ⟨a, Finset.mem_filter.mpr ⟨ha, hma⟩, hca⟩)⟩)
      have hcy_out : cx ∉ lists y := by
        intro h; exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hcy_img)
      exact degree_list_color_of_diff_list_noncut hlist hx hy hxy hmxy hcx_in hcy_out hcx_conn
  obtain ⟨cB, hcBL, hcBprop⟩ := hex
  refine ⟨cB, ?_, hcBprop, ?_, ?_⟩
  · intro e he; exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hcBL e he)).1).1
  · intro e he f hf hmeet heq
    have hnot := (Finset.mem_sdiff.mp (hcBL e he)).2
    exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hmeet⟩, heq.symm⟩))
  · intro e he a ha hmeet heq
    have hnot := (Finset.mem_sdiff.mp (hcBL e he)).2
    exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hmeet⟩, heq.symm⟩))

/-- **Target B Wave 9 Master Coloring Theorem (`color_of_exact_cLU_peel_deglist_at`)**:
Colors `L = {b} ∪ LU ∪ G2` via ANY proper `n`-coloring `cLU` of `LU` avoiding `γb` on `b`-incident blocks,
exact-`cLU` High-Slack peeling of `G2 \ G0`, and Bidirectional Erdős-Rubin-Taylor Degree-Choosability +
Alon-Tarsi Polynomial List-Coloring (`EE(A) ≠ EO(A)`) on `G0 = Ga ∪ Gb ⊆ G2`! -/
private theorem color_of_exact_cLU_peel_deglist_at {n : ℕ} (hn : 2 ≤ n)
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n)) (_hbL : b ∈ L)
    (γb : Fin n) (cLU : Finset (Fin n) → Fin n)
    (G0 Ga : Finset (Finset (Fin n)))
    (A : Finset (Finset (Fin n) × Finset (Fin n)))
    (hcLU_b : let U := Finset.univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
      ∀ a ∈ LU, (a ∩ b).Nonempty → cLU a ≠ γb)
    (hcLU_prop : let U := Finset.univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
      ∀ a ∈ LU, ∀ c ∈ LU, a ≠ c → (a ∩ c).Nonempty → cLU a ≠ cLU c)
    (hG0G2 : let U := Finset.univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
      G0 ⊆ (L.erase b) \ LU)
    (_hGaG0 : Ga ⊆ G0)
    (hAsub : A ⊆ Ga ×ˢ Ga)
    (hAcov : ∀ x ∈ Ga, ∀ y ∈ Ga, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A)
    (hEE_EO :
      let fc {α} (T : Finset α) p := (T.filter p).card
      let F := A.powerset.filter fun H => ∀ v ∈ Ga, fc H (·.1 = v) = fc H (·.2 = v)
      fc F (Even ·.card) ≠ fc F (Odd ·.card))
    (hpeel :
      let U := Finset.univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
      let G2 := (L.erase b) \ LU
      let mt (x y : Finset (Fin n)) := (x ∩ y).Nonempty
      let fc {α} (T : Finset α) p := (T.filter p).card
      let C e := ((LU.filter (mt e)).image cLU).erase γb
      ∀ S ⊆ G2 \ G0, S.Nonempty → ∃ e ∈ S, fc ((G0 ∪ S).erase e) (mt e) + (C e).card < n - 1)
    (hcore :
      let U := Finset.univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
      let mt (x y : Finset (Fin n)) := (x ∩ y).Nonempty
      let fc {α} (T : Finset α) p := (T.filter p).card
      let C e := ((LU.filter (mt e)).image cLU).erase γb
      let Gb := G0 \ Ga
      let cn (T : Finset (Finset (Fin n))) :=
        ∀ X ⊆ T, X.Nonempty → (T \ X).Nonempty → ∃ x ∈ X, ∃ y ∈ T \ X, mt x y
      let ch := ∃ u ∈ Gb, ∃ v ∈ Gb, ∃ w ∈ Gb,
        mt u v ∧ mt v w ∧ Disjoint u w ∧ cn ((Gb.erase u).erase w) ∧ cn (Gb.erase v)
      let dl := ∃ x ∈ Gb, ∃ y ∈ Gb, mt x y ∧ (C y \ C x).Nonempty ∧ cn (Gb.erase x)
      let aO (T : Finset (Finset (Fin n))) := ∀ e ∈ Ga, fc A (·.1 = e) + fc T (mt e) + (C e).card < n - 1
      let eO (T : Finset (Finset (Fin n))) := ∀ e ∈ Gb, fc (Gb.erase e) (mt e) + fc T (mt e) + (C e).card ≤ n - 1
      (aO ∅ ∧ eO Ga ∧ (Gb = ∅ ∨ ch)) ∨ (eO ∅ ∧ (Gb = ∅ ∨ ch ∨ dl) ∧ aO Gb)) :
    ∃ c : L → Fin n, ∀ X Y : L, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c X ≠ c Y := by
  classical
  let U := Finset.univ \ b
  let LU := (L.erase b).filter fun e => 2 ≤ (e ∩ U).card
  let G2 := (L.erase b) \ LU
  let Gb := G0 \ Ga
  have hEE_EO' :
      (let F := A.powerset.filter fun H => ∀ v ∈ Ga, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card
       (F.filter (Even ·.card)).card ≠ (F.filter (Odd ·.card)).card) := by
    have hF : (A.powerset.filter fun H => ∀ v ∈ Ga, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card) =
        (A.powerset.filter fun H => ∀ v ∈ Ga,
          (@Finset.filter _ (·.1 = v) (fun _ => Classical.propDecidable _) H).card =
          (@Finset.filter _ (·.2 = v) (fun _ => Classical.propDecidable _) H).card) := by
      apply Finset.filter_congr; intro H _
      constructor <;> intro h v hv <;> convert h v hv
    dsimp only at hEE_EO ⊢
    rw [hF]; convert hEE_EO
  have hpeel' : ∀ S ⊆ G2 \ G0, S.Nonempty →
      ∃ e ∈ S, (((G0 ∪ S).erase e).filter fun f => (e ∩ f).Nonempty).card +
        (((LU.filter fun a => (e ∩ a).Nonempty).image cLU).erase γb).card < n - 1 := by
    intro S hS hSne; obtain ⟨e, he, hlt⟩ := hpeel S hS hSne
    exact ⟨e, he, by simpa only [Finset.filter_congr_decidable] using hlt⟩
  have hcore_col : ∃ c0 : Finset (Fin n) → Fin n,
      (∀ e ∈ G0, c0 e ≠ γb) ∧
      (∀ e ∈ G0, ∀ f ∈ G0, e ≠ f → (e ∩ f).Nonempty → c0 e ≠ c0 f) ∧
      (∀ e ∈ G0, ∀ a ∈ LU, (e ∩ a).Nonempty → c0 e ≠ cLU a) := by
    rcases hcore with ⟨hat0, hertA, hch⟩ | ⟨hert0, hchdl, hatB⟩
    · obtain ⟨cA, hcAb, hcAp, _, hcALU⟩ :=
        color_Gat_avoiding (by omega) LU ∅ Ga γb cLU (fun _ => γb) A hAsub hAcov hEE_EO'
          (fun e he => by convert hat0 e he)
      obtain ⟨cB, hcBb, hcBp, hcBA, hcBLU⟩ :=
        color_Gb_avoiding LU Ga Gb γb cLU cA
          (fun e he => by simpa only [Finset.filter_congr_decidable] using hertA e he)
          (hch.elim Or.inl (fun h => Or.inr (Or.inl h)))
      refine ⟨fun e => if e ∈ Ga then cA e else cB e, ?_, ?_, ?_⟩
      · intro e he; dsimp only
        by_cases h1 : e ∈ Ga
        · rw [if_pos h1]; exact hcAb e h1
        · rw [if_neg h1]; exact hcBb e (Finset.mem_sdiff.mpr ⟨he, h1⟩)
      · intro e he f hf hef hmeet heq; dsimp only at heq
        by_cases h1 : e ∈ Ga <;> by_cases h2 : f ∈ Ga
        · rw [if_pos h1, if_pos h2] at heq; exact hcAp e h1 f h2 hef hmeet heq
        · rw [if_pos h1, if_neg h2] at heq
          exact hcBA f (Finset.mem_sdiff.mpr ⟨hf, h2⟩) e h1 (by rw [Finset.inter_comm]; exact hmeet) heq.symm
        · rw [if_neg h1, if_pos h2] at heq
          exact hcBA e (Finset.mem_sdiff.mpr ⟨he, h1⟩) f h2 hmeet heq
        · rw [if_neg h1, if_neg h2] at heq
          exact hcBp e (Finset.mem_sdiff.mpr ⟨he, h1⟩) f (Finset.mem_sdiff.mpr ⟨hf, h2⟩) hef hmeet heq
      · intro e he a ha hmeet heq; dsimp only at heq
        by_cases h1 : e ∈ Ga
        · rw [if_pos h1] at heq; exact hcALU e h1 a ha hmeet heq
        · rw [if_neg h1] at heq; exact hcBLU e (Finset.mem_sdiff.mpr ⟨he, h1⟩) a ha hmeet heq
    · obtain ⟨cB, hcBb, hcBp, _, hcBLU⟩ :=
        color_Gb_avoiding LU ∅ Gb γb cLU (fun _ => γb)
          (fun e he => by simpa only [Finset.filter_empty, Finset.card_empty, add_zero, Finset.filter_congr_decidable] using hert0 e he)
          (by rcases hchdl with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨rfl, h⟩))
      obtain ⟨cA, hcAb, hcAp, hcAB, hcALU⟩ :=
        color_Gat_avoiding (by omega) LU Gb Ga γb cLU cB A hAsub hAcov hEE_EO'
          (fun e he => by
            have h := hatB e he; dsimp only at h
            convert h)
      refine ⟨fun e => if e ∈ Ga then cA e else cB e, ?_, ?_, ?_⟩
      · intro e he; dsimp only
        by_cases h1 : e ∈ Ga
        · rw [if_pos h1]; exact hcAb e h1
        · rw [if_neg h1]; exact hcBb e (Finset.mem_sdiff.mpr ⟨he, h1⟩)
      · intro e he f hf hef hmeet heq; dsimp only at heq
        by_cases h1 : e ∈ Ga <;> by_cases h2 : f ∈ Ga
        · rw [if_pos h1, if_pos h2] at heq; exact hcAp e h1 f h2 hef hmeet heq
        · rw [if_pos h1, if_neg h2] at heq
          exact hcAB e h1 f (Finset.mem_sdiff.mpr ⟨hf, h2⟩) hmeet heq
        · rw [if_neg h1, if_pos h2] at heq
          exact hcAB f h2 e (Finset.mem_sdiff.mpr ⟨he, h1⟩) (by rw [Finset.inter_comm]; exact hmeet) heq.symm
        · rw [if_neg h1, if_neg h2] at heq
          exact hcBp e (Finset.mem_sdiff.mpr ⟨he, h1⟩) f (Finset.mem_sdiff.mpr ⟨hf, h2⟩) hef hmeet heq
      · intro e he a ha hmeet heq; dsimp only at heq
        by_cases h1 : e ∈ Ga
        · rw [if_pos h1] at heq; exact hcALU e h1 a ha hmeet heq
        · rw [if_neg h1] at heq; exact hcBLU e (Finset.mem_sdiff.mpr ⟨he, h1⟩) a ha hmeet heq
  obtain ⟨c0, hc0_b, hc0_p, hc0_LU⟩ := hcore_col
  obtain ⟨c2, hc2_b, hc2_p, hc2_LU⟩ := peel_G2_onto_G0 LU G0 G2 hG0G2 γb cLU c0 hc0_b hc0_p hc0_LU hpeel'
  refine ⟨fun X => if X.1 = b then γb else if X.1 ∈ LU then cLU X.1 else c2 X.1, ?_⟩
  intro X Y hXY hmeet heq; dsimp only at heq
  have hne : X.1 ≠ Y.1 := fun h => hXY (Subtype.ext h)
  have hmem_G2 : ∀ Z : L, Z.1 ≠ b → Z.1 ∉ LU → Z.1 ∈ G2 := fun Z hZb hZLU =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hZb, Z.2⟩, hZLU⟩
  by_cases hXb : X.1 = b <;> by_cases hYb : Y.1 = b
  · exact hne (hXb.trans hYb.symm)
  · rw [if_pos hXb, if_neg hYb] at heq
    by_cases hYLU : Y.1 ∈ LU
    · rw [if_pos hYLU] at heq
      exact hcLU_b Y.1 hYLU (by rw [Finset.inter_comm, ← hXb]; exact hmeet) heq.symm
    · rw [if_neg hYLU] at heq
      exact hc2_b Y.1 (hmem_G2 Y hYb hYLU) heq.symm
  · rw [if_neg hXb, if_pos hYb] at heq
    by_cases hXLU : X.1 ∈ LU
    · rw [if_pos hXLU] at heq
      exact hcLU_b X.1 hXLU (by rw [← hYb]; exact hmeet) heq
    · rw [if_neg hXLU] at heq
      exact hc2_b X.1 (hmem_G2 X hXb hXLU) heq
  · rw [if_neg hXb, if_neg hYb] at heq
    by_cases hXLU : X.1 ∈ LU <;> by_cases hYLU : Y.1 ∈ LU
    · rw [if_pos hXLU, if_pos hYLU] at heq; exact hcLU_prop X.1 hXLU Y.1 hYLU hne hmeet heq
    · rw [if_pos hXLU, if_neg hYLU] at heq
      exact hc2_LU Y.1 (hmem_G2 Y hYb hYLU) X.1 hXLU (by rw [Finset.inter_comm]; exact hmeet) heq.symm
    · rw [if_neg hXLU, if_pos hYLU] at heq
      exact hc2_LU X.1 (hmem_G2 X hXb hXLU) Y.1 hYLU hmeet heq
    · rw [if_neg hXLU, if_neg hYLU] at heq
      exact hc2_p X.1 (hmem_G2 X hXb hXLU) Y.1 (hmem_G2 Y hYb hYLU) hne hmeet heq

end E19TargetBWave9


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n L hn ⟨b, hbL, γb, cLU, G0, Ga, A, hcLU_b, hcLU_p, hG0G2, hGaG0, hAsub, hAcov, hEE_EO, hpeel, hcore⟩
  exact E19TargetBWave9.color_of_exact_cLU_peel_deglist_at (by omega) L b hbL γb cLU G0 Ga A
    hcLU_b hcLU_p hG0G2 hGaG0 hAsub hAcov hEE_EO hpeel hcore
